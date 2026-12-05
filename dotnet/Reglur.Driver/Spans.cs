using System.Reflection;
using System.Text;

namespace Reglur.Driver;

/// <summary>
/// A stretch of source code that the C# compiler made a flag for: where it starts and where it
/// ends. Lines and columns count from 1, as editors show them. The end is the position just after
/// the last character.
/// </summary>
/// <param name="File">The file's name, without its directory.</param>
internal readonly record struct Span(string File, int Line, int Column, int EndLine, int EndColumn)
{
    /// <summary>Where the stretch starts, as the runner is told: <c>file name:line:column</c>.</summary>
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
internal sealed class Spans
{
    /// <summary>The name of the resource the compiler writes.</summary>
    public const string Resource = "<DynamicAnalysisData>";

    private readonly byte[] _data;
    private readonly int _methodTable;
    private readonly int _reference;
    private readonly int _blobHeap;
    private readonly int _blobHeapSize;

    private Spans(byte[] data)
    {
        _data = data;
        if (data.Length < 22 || data[0] != 'D' || data[1] != 'A' || data[2] != 'M' || data[3] != 'D')
        {
            throw new InvalidDataException($"The resource {Resource} does not start as expected.");
        }

        if (data[4] != 0 || data[5] != 2)
        {
            throw new InvalidDataException(
                $"The resource {Resource} has version {data[4]}.{data[5]}, and only 0.2 is understood.");
        }

        var documents = BitConverter.ToInt32(data, 6);
        Methods = BitConverter.ToInt32(data, 10);
        var guidHeapSize = BitConverter.ToInt32(data, 14);
        _blobHeapSize = BitConverter.ToInt32(data, 18);
        _reference = _blobHeapSize <= ushort.MaxValue ? 2 : 4;
        var guidReference = guidHeapSize <= ushort.MaxValue ? 2 : 4;
        var documentRow = (2 * _reference) + guidReference;
        var methodTable = 22 + ((long)documents * documentRow);
        var heaps = methodTable + ((long)Methods * _reference);
        if (documents < 0 || Methods < 0 || guidHeapSize < 0 || _blobHeapSize < 0
            || heaps + guidHeapSize + _blobHeapSize != data.Length)
        {
            throw new InvalidDataException($"The resource {Resource} is not as long as it says it is.");
        }

        // Nothing here is negative and the sum is the length of an array, so each part fits.
        _methodTable = (int)methodTable;
        _blobHeap = (int)heaps + guidHeapSize;

        var files = new string[documents];
        for (var document = 0; document < documents; document++)
        {
            files[document] = FileName(Reference(22 + (document * documentRow)));
        }

        Files = files;
    }

    /// <summary>How many methods the assembly has. A method's row is its number in the MethodDef table less 1.</summary>
    public int Methods { get; }

    /// <summary>The names of the source files, without their directories.</summary>
    public IReadOnlyList<string> Files { get; }

    /// <summary>What the compiler put into this assembly, or nothing if the assembly was built without flags.</summary>
    /// <exception cref="InvalidDataException">The resource is there and cannot be understood.</exception>
    public static Spans? Read(Assembly assembly)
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
    public static Spans Read(byte[] data)
    {
        ArgumentNullException.ThrowIfNull(data);
        return new(data);
    }

    /// <summary>
    /// The spans of one method, in the order of its flags: the span at index i is what flag i
    /// stands for. Empty for a method without flags.
    /// </summary>
    /// <exception cref="InvalidDataException">The method's spans cannot be understood.</exception>
    public Span[] Of(int row)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(row);
        ArgumentOutOfRangeException.ThrowIfGreaterThanOrEqual(row, Methods);
        var at = Reference(_methodTable + (row * _reference));
        if (at == 0)
        {
            return [];
        }

        try
        {
            var blob = new Cursor(Blob(at));
            var spans = new List<Span>();
            var file = File(blob.Number());
            int line = -1, column = 0;
            while (!blob.AtEnd)
            {
                var lines = blob.Number();
                var columns = lines == 0 ? blob.Number() : blob.Signed();
                if (lines == 0 && columns == 0)
                {
                    file = File(blob.Number());
                    continue;
                }

                if (line < 0)
                {
                    line = blob.Number();
                    column = blob.Number();
                }
                else
                {
                    line += blob.Signed();
                    column += blob.Signed();
                }

                spans.Add(new(file, line + 1, column + 1, line + lines + 1, column + columns + 1));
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
            var last = "";
            while (!name.AtEnd)
            {
                last = Encoding.UTF8.GetString(Blob(name.Number()));
            }

            return last[(last.LastIndexOfAny(['/', '\\']) + 1)..];
        }
        catch (Exception problem) when (problem is IndexOutOfRangeException or ArgumentException)
        {
            throw new InvalidDataException($"The resource {Resource} is cut short in the name of a document.", problem);
        }
    }

    private int Reference(int at) =>
        _reference == 2 ? BitConverter.ToUInt16(_data, at) : BitConverter.ToInt32(_data, at);

    private ReadOnlySpan<byte> Blob(int at)
    {
        var heap = _data.AsSpan(_blobHeap, _blobHeapSize);
        var length = new Cursor(heap[at..]);
        var size = length.Number();
        return heap.Slice(at + length.Read, size);
    }

    /// <summary>Reads the numbers in a blob, one after the other.</summary>
    private ref struct Cursor(ReadOnlySpan<byte> bytes)
    {
        private readonly ReadOnlySpan<byte> _bytes = bytes;

        public int Read { get; private set; }

        public readonly bool AtEnd => Read >= _bytes.Length;

        public byte Byte() => _bytes[Read++];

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
            var first = Byte();
            if ((first & 0x80) == 0)
            {
                bits = 7;
                return first;
            }

            if ((first & 0x40) == 0)
            {
                bits = 14;
                return ((first & 0x3F) << 8) | Byte();
            }

            bits = 29;
            return ((first & 0x1F) << 24) | (Byte() << 16) | (Byte() << 8) | Byte();
        }
    }
}
