using System.Buffers.Binary;
using System.Reflection;
using System.Text;

namespace Reglur.Driver;

/// <summary>
/// A stretch of source code that the C# compiler made a flag for: where it starts and where it
/// ends. Lines and columns count from 1, as editors show them. The end is the position just after
/// the last character.
/// </summary>
/// <param name="File">The project's identifier and source path, or a legacy file name.</param>
internal readonly record struct SourceRange(string File, int Line, int Column, int EndLine, int EndColumn)
{
    public bool Generated => File.EndsWith(".g.cs", StringComparison.OrdinalIgnoreCase);

    /// <summary>Where the stretch starts, as the runner is told.</summary>
    public string Place => $"{File}:{Line}:{Column}";
}

/// <summary>
/// Which stretch of source code each flag of each method stands for, in an assembly that the C#
/// compiler built with <c>Instrument=TestCoverage</c>.
/// <para>
/// The compiler puts this into the assembly as a resource named <c>&lt;DynamicAnalysisData&gt;</c>.
/// Its layout is not documented. It was taken from the compiler's source
/// (<c>DynamicAnalysisDataWriter</c> in Roslyn's <c>MetadataWriter.DynamicAnalysis.cs</c>) and
/// checked against what the compiler writes:
/// </para>
/// <code>
/// "DAMD", byte 0, byte 2                  the version, 0.2
/// int32 documents, int32 methods          how many rows the two tables have
/// int32 guidHeapSize, int32 blobHeapSize  in bytes
/// documents x (name: blob, hashAlgorithm: guid, hash: blob)
/// methods x (spans: blob)                 one for each row of the assembly's MethodDef table, in
///                                         its order. 0 for a method without flags
/// the GUID heap, then the blob heap
/// </code>
/// <para>
/// Numbers are little-endian. A reference to a blob is the offset of the blob in the blob heap,
/// in 2 bytes if the heap is no bigger than 65535 bytes and in 4 otherwise. A reference to a GUID
/// is its number, from 1, in 2 bytes if the GUID heap is no bigger than 65535 bytes. A blob starts
/// with its length. That length, and every number inside a blob, is a compressed integer as
/// ECMA-335 II.23.2 describes them.
/// </para>
/// <para>
/// A document's name is a separator character and then, for each part of the path, a reference to
/// a blob with the part's text in UTF-8. A method's spans are the number of a document, from 1,
/// and then for each span: how many lines it covers beyond its first, and how many columns its
/// end is to the right of its start (signed, unless it is all on one line); then where it starts.
/// For the first span that is the line and the column. For every later one it is how far they
/// are from the start of the span before, both signed. Lines and columns count from 0 here. In
/// place of a span there may be two zeros and the number of a document: the spans after it are in
/// that document.
/// </para>
/// </summary>
internal sealed class ProbeMap
{
    /// <summary>The name of the resource the compiler writes.</summary>
    public const string Resource = "<DynamicAnalysisData>";

    private const byte MajorVersion = 0;
    private const byte MinorVersion = 2;
    private readonly ReadOnlyMemory<byte> _methodTable;
    private readonly ReadOnlyMemory<byte> _blobHeap;
    private readonly int _blobReferenceSize;

    private ProbeMap(byte[] data)
    {
        var signature = "DAMD"u8;
        var headerSize = signature.Length + (2 * sizeof(byte)) + (4 * sizeof(int));
        if (data.Length < headerSize || !data.AsSpan().StartsWith(signature))
        {
            throw new InvalidDataException($"The resource {Resource} does not start as expected.");
        }

        var header = new Cursor(data.AsSpan(signature.Length));
        var major = header.Byte();
        var minor = header.Byte();
        if (major != MajorVersion || minor != MinorVersion)
        {
            throw new InvalidDataException(
                $"The resource {Resource} has version {major}.{minor}, and only {MajorVersion}.{MinorVersion} is understood.");
        }

        var documents = header.Int32();
        Methods = header.Int32();
        var guidHeapSize = header.Int32();
        var blobHeapSize = header.Int32();

        _blobReferenceSize = ReferenceSize(blobHeapSize);
        // Document rows contain the name, hash algorithm and hash, in that order.
        var documentRowSize = _blobReferenceSize + ReferenceSize(guidHeapSize) + _blobReferenceSize;
        var methodTableStart = headerSize + ((long)documents * documentRowSize);
        var methodTableSize = (long)Methods * _blobReferenceSize;
        var blobHeapStart = methodTableStart + methodTableSize + guidHeapSize;
        if (documents < 0 || Methods < 0 || guidHeapSize < 0 || blobHeapSize < 0
            || blobHeapStart + blobHeapSize != data.Length)
        {
            throw new InvalidDataException($"The resource {Resource} is not as long as it says it is.");
        }

        // Nothing here is negative and the sum is the length of an array, so each part fits.
        _methodTable = data.AsMemory((int)methodTableStart, (int)methodTableSize);
        _blobHeap = data.AsMemory((int)blobHeapStart, blobHeapSize);

        var documentTable = data.AsSpan(headerSize, (int)methodTableStart - headerSize);
        var files = new string[documents];
        for (var document = 0; document < documents; document++)
        {
            var row = documentTable[(document * documentRowSize)..];
            files[document] = FileName(BlobReference(row));
        }

        Files = files;
    }

    /// <summary>How many methods the assembly has. A method's row is its number in the MethodDef table less 1.</summary>
    public int Methods { get; }

    /// <summary>Portable source identities in document order.</summary>
    public IReadOnlyList<string> Files { get; }

    /// <summary>What the compiler put into this assembly, or nothing if the assembly was built without flags.</summary>
    /// <exception cref="InvalidDataException">The resource is there and cannot be understood.</exception>
    public static ProbeMap? Read(Assembly assembly)
    {
        ArgumentNullException.ThrowIfNull(assembly);
        using var resource = assembly.GetManifestResourceStream(Resource);
        if (resource is null)
        {
            return null;
        }

        var data = new byte[resource.Length];
        resource.ReadExactly(data);
        return new(data);
    }

    /// <summary>The same, from the resource's bytes.</summary>
    public static ProbeMap Read(byte[] data)
    {
        ArgumentNullException.ThrowIfNull(data);
        return new(data);
    }

    /// <summary>
    /// The spans of one method, in the order of its flags: the span at index i is what flag i
    /// stands for. Empty for a method without flags.
    /// </summary>
    /// <exception cref="InvalidDataException">The method's spans cannot be understood.</exception>
    public SourceRange[] Of(int row)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(row);
        ArgumentOutOfRangeException.ThrowIfGreaterThanOrEqual(row, Methods);
        var at = BlobReference(_methodTable.Span[(row * _blobReferenceSize)..]);
        if (at == 0)
        {
            return [];
        }

        try
        {
            var blob = new Cursor(Blob(at));
            var spans = new List<SourceRange>();
            var file = File(blob.Number());
            while (!blob.AtEnd)
            {
                var lines = blob.Number();
                var columns = lines == 0 ? blob.Number() : blob.Signed();
                if (lines == 0 && columns == 0)
                {
                    file = File(blob.Number());
                    continue;
                }

                // Only the first start is absolute and zero-based. Deltas also cross file boundaries.
                var line = spans.Count == 0 ? blob.Number() + 1 : spans[^1].Line + blob.Signed();
                var column = spans.Count == 0 ? blob.Number() + 1 : spans[^1].Column + blob.Signed();
                spans.Add(new(file, line, column, line + lines, column + columns));
            }

            return [.. spans];
        }
        catch (Exception problem) when (problem is IndexOutOfRangeException or ArgumentException)
        {
            throw new InvalidDataException($"The resource {Resource} is cut short in the spans of method {row + 1}.", problem);
        }
    }

    private string File(int document) =>
        document >= 1 && document <= Files.Count
            ? Files[document - 1]
            : throw new InvalidDataException($"The resource {Resource} names document {document}, and has {Files.Count}.");

    private string FileName(int nameAt)
    {
        try
        {
            // The name is cut into parts at one kind of separator. A path that mixes both kinds
            // has the other kind left inside its parts.
            var name = new Cursor(Blob(nameAt));
            name.Byte();
            var parts = new List<string>();
            while (!name.AtEnd)
            {
                parts.Add(Encoding.UTF8.GetString(Blob(name.Number())));
            }

            var path = string.Join('/', parts).Replace('\\', '/');
            const string root = "/_reglur/";
            if (path.StartsWith(root, StringComparison.Ordinal))
            {
                var split = path.IndexOf('/', root.Length);
                if (split > root.Length) return path[root.Length..split] + ":" + path[(split + 1)..];
            }

            return path[(path.LastIndexOf('/') + 1)..];
        }
        catch (Exception problem) when (problem is IndexOutOfRangeException or ArgumentException)
        {
            throw new InvalidDataException($"The resource {Resource} is cut short in the name of a document.", problem);
        }
    }

    private static int ReferenceSize(int heapSize) => heapSize <= ushort.MaxValue ? sizeof(ushort) : sizeof(int);

    private int BlobReference(ReadOnlySpan<byte> row) =>
        _blobReferenceSize == sizeof(ushort)
            ? BinaryPrimitives.ReadUInt16LittleEndian(row)
            : BinaryPrimitives.ReadInt32LittleEndian(row);

    private ReadOnlySpan<byte> Blob(int at)
    {
        var blob = new Cursor(_blobHeap.Span[at..]);
        var size = blob.Number();
        return blob.Remaining[..size];
    }

    /// <summary>Reads the fixed-width header and the compressed integers in blobs.</summary>
    private ref struct Cursor(ReadOnlySpan<byte> bytes)
    {
        public ReadOnlySpan<byte> Remaining { get; private set; } = bytes;

        public readonly bool AtEnd => Remaining.IsEmpty;

        private ReadOnlySpan<byte> Take(int size)
        {
            var result = Remaining[..size];
            Remaining = Remaining[size..];
            return result;
        }

        public byte Byte() => Take(sizeof(byte))[0];

        public int Int32() => BinaryPrimitives.ReadInt32LittleEndian(Take(sizeof(int)));

        /// <summary>A compressed integer that is 0 or more: 1, 2 or 4 bytes, the first one saying which.</summary>
        public int Number() => Number(out _);

        /// <summary>
        /// A compressed integer that may be negative. Its lowest bit is its sign, and the bits
        /// above that are the low bits of the number in two's complement.
        /// </summary>
        public int Signed()
        {
            var number = Number(out var bits);
            var value = number >> 1;
            return (number & 1) == 0 ? value : value - (1 << (bits - 1));
        }

        private int Number(out int bits)
        {
            // ECMA-335 II.23.2: prefixes 0, 10 and 110 leave 7, 14 and 29 payload bits.
            // Unlike the header, compressed integers put the most significant byte first.
            var (encoded, payloadBits) = Remaining[0] switch
            {
                < 0b1000_0000 => ((int)Byte(), 7),
                < 0b1100_0000 => (BinaryPrimitives.ReadUInt16BigEndian(Take(sizeof(ushort))), 14),
                _ => (BinaryPrimitives.ReadInt32BigEndian(Take(sizeof(int))), 29),
            };
            bits = payloadBits;
            return encoded & ((1 << bits) - 1);
        }
    }
}
