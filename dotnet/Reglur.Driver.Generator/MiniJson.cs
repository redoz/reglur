using System;
using System.Collections.Generic;
using System.Globalization;
using System.Text;

namespace Reglur.Driver.Generator;

/// <summary>
/// Just enough JSON reading for a vocabulary file. A generator cannot count on System.Text.Json
/// being there to load. Objects become dictionaries, arrays lists, numbers longs.
/// </summary>
internal sealed class MiniJson
{
    private readonly string _text;
    private int _at;

    private MiniJson(string text) => _text = text;

    public static object? Parse(string text)
    {
        var reader = new MiniJson(text);
        var value = reader.Value(0);
        reader.Blanks();
        return reader._at == text.Length ? value : throw reader.Wrong("something after the end");
    }

    private object? Value(int depth)
    {
        Blanks();
        if (_at >= _text.Length)
        {
            throw Wrong("the text ends too soon");
        }

        if (depth >= 128 && _text[_at] is '{' or '[')
        {
            throw Wrong("more than 128 nested containers");
        }
        switch (_text[_at])
        {
            case '{':
                return Object(depth + 1);
            case '[':
                return Array(depth + 1);
            case '"':
                return Text();
            case 't':
                Word("true");
                return true;
            case 'f':
                Word("false");
                return false;
            case 'n':
                Word("null");
                return null;
            default:
                return Number();
        }
    }

    private Dictionary<string, object?> Object(int depth)
    {
        var entries = new Dictionary<string, object?>(StringComparer.Ordinal);
        _at++;
        Blanks();
        if (Peek() == '}')
        {
            _at++;
            return entries;
        }

        while (true)
        {
            Blanks();
            var name = Text();
            Blanks();
            Expect(':');
            if (entries.ContainsKey(name)) throw Wrong("a repeated object key");
            entries.Add(name, Value(depth));
            Blanks();
            if (Peek() == ',')
            {
                _at++;
                continue;
            }

            Expect('}');
            return entries;
        }
    }

    private List<object?> Array(int depth)
    {
        var items = new List<object?>();
        _at++;
        Blanks();
        if (Peek() == ']')
        {
            _at++;
            return items;
        }

        while (true)
        {
            items.Add(Value(depth));
            Blanks();
            if (Peek() == ',')
            {
                _at++;
                continue;
            }

            Expect(']');
            return items;
        }
    }

    private string Text()
    {
        Expect('"');
        var text = new StringBuilder();
        while (true)
        {
            if (_at >= _text.Length)
            {
                throw Wrong("text that never ends");
            }

            var next = _text[_at++];
            if (next == '"')
            {
                var decoded = text.ToString();
                for (var i = 0; i < decoded.Length; i++)
                {
                    if (!char.IsSurrogate(decoded[i])) continue;
                    if (!char.IsSurrogatePair(decoded, i)) throw Wrong("an unpaired surrogate");
                    i++;
                }
                return decoded;
            }

            if (next != '\\')
            {
                if (next < ' ') throw Wrong("an unescaped control character");
                text.Append(next);
                continue;
            }

            if (_at >= _text.Length)
            {
                throw Wrong("text that never ends");
            }

            var escaped = _text[_at++];
            switch (escaped)
            {
                case 'n': text.Append('\n'); break;
                case 't': text.Append('\t'); break;
                case 'r': text.Append('\r'); break;
                case 'b': text.Append('\b'); break;
                case 'f': text.Append('\f'); break;
                case 'u':
                    if (_at + 4 > _text.Length
                        || !int.TryParse(_text.Substring(_at, 4), NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var code))
                    {
                        throw Wrong("a broken \\u escape");
                    }

                    text.Append((char)code);
                    _at += 4;
                    break;
                case '"': case '\\': case '/': text.Append(escaped); break;
                default: throw Wrong("an unknown escape");
            }
        }
    }

    private long Number()
    {
        var start = _at;
        if (Peek() == '-') _at++;
        if (Peek() == '0') _at++;
        else while (Peek() is >= '0' and <= '9')
        {
            _at++;
        }

        return long.TryParse(_text.Substring(start, _at - start), NumberStyles.AllowLeadingSign, CultureInfo.InvariantCulture, out var number)
            ? number
            : throw Wrong("something that is not a whole number");
    }

    private void Word(string word)
    {
        if (string.CompareOrdinal(_text, _at, word, 0, word.Length) != 0)
        {
            throw Wrong($"something that is not '{word}'");
        }

        _at += word.Length;
    }

    private void Blanks()
    {
        while (Peek() is ' ' or '\n' or '\r' or '\t')
        {
            _at++;
        }
    }

    private char Peek() => _at < _text.Length ? _text[_at] : '\0';

    private void Expect(char expected)
    {
        if (Peek() != expected)
        {
            throw Wrong($"no '{expected}' where one was expected");
        }

        _at++;
    }

    private VocabularyException Wrong(string what) => new($"it is not JSON: {what}, at character {_at}");
}

/// <summary>A vocabulary file that cannot be turned into code, with why.</summary>
internal sealed class VocabularyException(string message) : Exception(message);
