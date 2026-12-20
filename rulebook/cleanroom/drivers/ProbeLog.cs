using System;
using System.Collections.Generic;
using System.IO;
using System.Reflection;
using System.Text;
using System.Text.Json.Nodes;
using System.Threading;

namespace Reglur.Driver;

internal sealed class ProbeLog
{
    private readonly HashSet<Assembly> inspected = [];
    private readonly HashSet<string> reported = new(StringComparer.Ordinal);
    private readonly List<Coverage> sources = [];

    internal JsonArray? Collect()
    {
        foreach (var assembly in AppDomain.CurrentDomain.GetAssemblies())
        {
            if (assembly.IsDynamic || !inspected.Add(assembly)) continue;
            try
            {
                var helper = assembly.GetType("Microsoft.CodeAnalysis.Runtime.Instrumentation");
                const BindingFlags flags = BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;
                if (helper?.GetField("Payloads", flags)?.GetValue(null) is not bool[][][] pages ||
                    helper.GetField("Changes", flags)?.GetValue(null) is not int[] { Length: > 0 } changes)
                    continue;
                using var data = assembly.GetManifestResourceStream("<DynamicAnalysisData>");
                if (data != null) sources.Add(new Coverage(pages, changes, data));
            }
            catch (Exception e) when (e is not OutOfMemoryException)
            {
                // Optional coverage must not fail the step for an unreadable assembly.
            }
        }
        JsonArray? result = null;
        foreach (var source in sources)
            foreach (var place in source.Hits())
                if (reported.Add(place)) (result ??= new JsonArray()).Add(JsonValue.Create(place));
        return result;
    }

    private sealed class Coverage
    {
        private readonly bool[][][] pages;
        private readonly int[] changes;
        private readonly byte[] heap;
        private readonly string[] documents;
        private readonly int[] offsets;
        private readonly List<(bool[] Flags, int Index, string Place)> pending = [];
        private int version;

        internal Coverage(bool[][][] pages, int[] changes, Stream data)
        {
            this.pages = pages;
            this.changes = changes;
            using var input = new BinaryReader(data);
            if (!input.ReadBytes(6).AsSpan().SequenceEqual("DAMD\0\u0002"u8)) throw new InvalidDataException();
            int files = input.ReadInt32(), methods = input.ReadInt32();
            int guids = input.ReadInt32(), blobs = input.ReadInt32();
            int width = blobs > 65535 ? 4 : 2;
            int guidWidth = guids > 65535 ? 4 : 2;
            long size = 22L + (long)files * (2 * width + guidWidth) + (long)methods * width + guids + blobs;
            if (files < 0 || methods < 0 || guids < 0 || blobs < 0 || size != data.Length)
                throw new InvalidDataException();
            int Offset() => width == 2 ? input.ReadUInt16() : input.ReadInt32();
            var names = new int[files];
            for (int i = 0; i < files; ++i)
            {
                names[i] = Offset();
                data.Position += guidWidth + width;
            }
            offsets = new int[methods];
            for (int i = 0; i < methods; ++i) offsets[i] = Offset();
            data.Position += guids;
            heap = input.ReadBytes(blobs);
            documents = Array.ConvertAll(names, FileName);
        }

        private ReadOnlySpan<byte> Blob(int offset)
        {
            ReadOnlySpan<byte> rest = heap.AsSpan(offset);
            int size = Number(ref rest);
            return rest[..size];
        }

        private static int Number(ref ReadOnlySpan<byte> bytes, bool signed = false)
        {
            int first = bytes[0];
            int count = first switch { < 128 => 1, < 192 => 2, < 224 => 4, _ => throw new InvalidDataException() };
            int value = first & (count == 1 ? 127 : count == 2 ? 63 : 31);
            for (int i = 1; i < count; ++i) value = value * 256 + bytes[i];
            bytes = bytes[count..];
            if (!signed) return value;
            int sign = count == 1 ? 64 : count == 2 ? 8192 : 1 << 28;
            return (value >> 1) - (value & 1) * sign;
        }

        private string FileName(int offset)
        {
            var path = Blob(offset)[1..];
            int last = 0;
            while (!path.IsEmpty) last = Number(ref path);
            return Encoding.UTF8.GetString(Blob(last)).Replace('\\', '/').Split('/')[^1];
        }

        private void Register(int offset, bool[] flags)
        {
            var bytes = Blob(offset);
            string file = documents[Number(ref bytes) - 1];
            int line = 1, column = 1, index = 0;
            while (!bytes.IsEmpty)
            {
                int height = Number(ref bytes);
                int width = Number(ref bytes, height != 0);
                if (height == 0 && width == 0)
                {
                    file = documents[Number(ref bytes) - 1];
                    continue;
                }
                line += Number(ref bytes, index != 0);
                column += Number(ref bytes, index != 0);
                if (index < flags.Length && !file.EndsWith(".g.cs", StringComparison.OrdinalIgnoreCase))
                    pending.Add((flags, index, $"{file}:{line}:{column}"));
                ++index;
            }
        }

        internal IEnumerable<string> Hits()
        {
            int current = Volatile.Read(ref changes[0]);
            if (current != version)
            {
                version = current;
                for (int i = 0; i < offsets.Length; ++i)
                {
                    int row = i + 1;
                    if (offsets[i] == 0 || row / 4096 >= pages.Length ||
                        pages[row / 4096] is not { } page || row % 4096 >= page.Length ||
                        page[row % 4096] is not { } flags) continue;
                    int previous = pending.Count;
                    try { Register(offsets[i], flags); }
                    catch (Exception e) when (e is InvalidDataException or ArgumentException or IndexOutOfRangeException)
                    {
                        pending.RemoveRange(previous, pending.Count - previous);
                    }
                    offsets[i] = 0;
                }
            }
            for (int i = pending.Count - 1; i >= 0; --i)
            {
                var (flags, index, place) = pending[i];
                if (!flags[index]) continue;
                pending[i] = pending[^1];
                pending.RemoveAt(pending.Count - 1);
                yield return place;
            }
        }
    }
}
