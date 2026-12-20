using System;
using System.Collections.Generic;
using System.Linq;

namespace Reglur.Driver.Generator;

// A rulebook's vocabulary, as read from a *.rulebook.json file. docs/vocabulary.md describes the file.

internal abstract class TypeRef;

/// <summary>"nat", "int", "string" or "bool".</summary>
internal sealed class Simple(string name) : TypeRef
{
    public string Name { get; } = name;
}

/// <summary>
/// A name the system under test chooses, such as a booking's number. Travels as text, and is a
/// <c>string</c> in the code that is written.
/// </summary>
internal sealed class Handle(string kind) : TypeRef
{
    /// <summary>The kind of thing named, such as "booking".</summary>
    public string Kind { get; } = kind;
}

internal sealed class ListOf(TypeRef item) : TypeRef
{
    public TypeRef Item { get; } = item;
}

internal sealed class OptionOf(TypeRef item) : TypeRef
{
    public TypeRef Item { get; } = item;
}

/// <summary>One of the types listed under "types".</summary>
internal sealed class Named(string name) : TypeRef
{
    public string Name { get; } = name;
}

internal sealed class Field(string name, TypeRef type)
{
    public string Name { get; } = name;

    public TypeRef Type { get; } = type;
}

/// <summary>One case of a choice, or one action with its inputs.</summary>
internal sealed class Case(string name, IReadOnlyList<Field> fields)
{
    public string Name { get; } = name;

    public IReadOnlyList<Field> Fields { get; } = fields;
}

internal abstract class TypeDef;

internal sealed class RecordDef(IReadOnlyList<Field> fields) : TypeDef
{
    public IReadOnlyList<Field> Fields { get; } = fields;

    // A positional record cannot redeclare its own copy constructor.
    public bool NeedsInitializer(string owner) =>
        Fields.Count == 1 &&
        (Fields[0].Type is OptionOf option ? option.Item : Fields[0].Type) is Named named &&
        named.Name == owner;
}

internal sealed class ChoiceDef(IReadOnlyList<Case> cases) : TypeDef
{
    public IReadOnlyList<Case> Cases { get; } = cases;

    /// <summary>Whether no case carries anything, so that a plain enum will do.</summary>
    public bool IsPlain => Cases.All(one => one.Fields.Count == 0);
}

internal sealed class ObserverDef(string name, string shownAs, bool slow, Named view)
{
    public string Name { get; } = name;

    public string ShownAs { get; } = shownAs;

    public bool Slow { get; } = slow;

    public Named View { get; } = view;
}

internal sealed class Vocabulary
{
    private Vocabulary(
        string rulebook, string fingerprint, IReadOnlyList<Case> actions, TypeRef returned, TypeRef? announced,
        IReadOnlyList<ObserverDef> observers, IReadOnlyDictionary<string, TypeDef> types)
    {
        Rulebook = rulebook;
        Fingerprint = fingerprint;
        Actions = actions;
        Returned = returned;
        Announced = announced;
        Observers = observers;
        Types = types;
    }

    public string Rulebook { get; }

    public string Fingerprint { get; }

    public IReadOnlyList<Case> Actions { get; }

    public TypeRef Returned { get; }

    public TypeRef? Announced { get; }

    public IReadOnlyList<ObserverDef> Observers { get; }

    public IReadOnlyDictionary<string, TypeDef> Types { get; }

    public static Vocabulary Parse(string text)
    {
        var file = Entries(MiniJson.Parse(text), "the file");
        if (!(file.TryGetValue("reglur", out var version) && version is long and 1))
        {
            throw new VocabularyException("its \"reglur\" entry is not 1, the only shape this generator reads");
        }

        var types = new SortedDictionary<string, TypeDef>(StringComparer.Ordinal);
        foreach (var entry in Entries(Get(file, "types"), "\"types\""))
        {
            var definition = Entries(entry.Value, $"the type \"{entry.Key}\"");
            if (definition.Count == 1 && definition.TryGetValue("record", out var fields))
            {
                types[entry.Key] = new RecordDef(Fields(fields));
            }
            else if (definition.Count == 1 && definition.TryGetValue("choice", out var cases))
            {
                types[entry.Key] = new ChoiceDef(
                    [.. Items(cases, "a choice").Select(one => ReadCase(one, "fields"))]);
            }
            else
            {
                throw new VocabularyException($"the type \"{entry.Key}\" needs exactly one of \"record\" or \"choice\"");
            }
        }

        var vocabulary = new Vocabulary(
            Text(Get(file, "rulebook"), "\"rulebook\""),
            Text(Get(file, "fingerprint"), "\"fingerprint\""),
            [.. Items(Get(file, "actions"), "\"actions\"").Select(action => ReadCase(action, "inputs"))],
            ReadType(Get(file, "returned"), "returned"),
            file.TryGetValue("announced", out var announced) && announced is not null ? ReadType(announced, "announced") : null,
            [.. Items(Get(file, "observers"), "\"observers\"").Select(ReadObserver)],
            types);
        vocabulary.CheckNames();
        vocabulary.CheckFiniteValues();
        return vocabulary;
    }

    private void CheckFiniteValues()
    {
        var known = new HashSet<string>(StringComparer.Ordinal);
        bool Possible(Field field) => field.Type is not Named named || known.Contains(named.Name);

        while (known.Count < Types.Count)
        {
            var before = known.Count;
            foreach (var entry in Types)
            {
                if (entry.Value switch
                {
                    RecordDef record => record.Fields.All(Possible),
                    ChoiceDef choice => choice.Cases.Any(one => one.Fields.All(Possible)),
                    _ => false,
                })
                {
                    known.Add(entry.Key);
                }
            }

            if (known.Count == before)
            {
                var missing = Types.Keys.Except(known)
                    .Where(name => Types[name] is not ChoiceDef { Cases.Count: 0 }).ToArray();
                if (missing.Length == 0) break;
                throw new VocabularyException($"no finite value for {string.Join(", ", missing)}");
            }
        }
    }

    /// <summary>The named types a type mentions, itself included, however deep.</summary>
    public HashSet<string> Reachable(IEnumerable<TypeRef?> from)
    {
        var reached = new HashSet<string>(StringComparer.Ordinal);
        var waiting = new Stack<TypeRef?>(from);
        while (waiting.Count > 0)
        {
            switch (waiting.Pop())
            {
                case ListOf list:
                    waiting.Push(list.Item);
                    break;
                case OptionOf option:
                    waiting.Push(option.Item);
                    break;
                case Named named when reached.Add(named.Name):
                    var fields = Types[named.Name] switch
                    {
                        RecordDef record => record.Fields,
                        ChoiceDef choice => choice.Cases.SelectMany(one => one.Fields),
                        _ => [],
                    };
                    foreach (var field in fields)
                    {
                        waiting.Push(field.Type);
                    }

                    break;
            }
        }

        return reached;
    }

    /// <summary>Whether a handle appears anywhere in the vocabulary.</summary>
    public bool HasHandles => Mentioned().Any(type => type is Handle);

    /// <summary>
    /// Every type written anywhere in the file, with the lists and options around it taken off.
    /// </summary>
    private IEnumerable<TypeRef> Mentioned()
    {
        var mentioned = Actions.SelectMany(action => action.Fields).Select(field => field.Type)
            .Concat(Types.Values.SelectMany(type => type switch
            {
                RecordDef record => record.Fields,
                ChoiceDef choice => choice.Cases.SelectMany(one => one.Fields),
                _ => [],
            }).Select(field => field.Type))
            .Concat(Observers.Select(observer => (TypeRef)observer.View))
            .Concat([Returned])
            .Concat(Announced is null ? [] : [Announced]);
        foreach (var type in mentioned)
        {
            var inner = type;
            while (inner is ListOf or OptionOf)
            {
                inner = inner is ListOf list ? list.Item : ((OptionOf)inner).Item;
            }

            yield return inner;
        }
    }

    private void CheckNames()
    {
        foreach (var inner in Mentioned())
        {
            if (inner is Named named && !Types.ContainsKey(named.Name))
            {
                throw new VocabularyException($"it mentions a type \"{named.Name}\" that is not under \"types\"");
            }
        }

        foreach (var observer in Observers)
        {
            if (Types[observer.View.Name] is not RecordDef)
            {
                throw new VocabularyException($"what the observer \"{observer.Name}\" sees is not a record");
            }
        }
    }

    private static ObserverDef ReadObserver(object? value)
    {
        var observer = Entries(value, "an observer");
        var name = Text(Get(observer, "name"), "an observer's name");
        if (ReadType(Get(observer, "view"), "view") is not Named view)
            throw new VocabularyException($"what the observer \"{name}\" sees is not a record");
        var display = Text(Get(observer, "shownAs"), "\"shownAs\"");
        if (Get(observer, "slow") is not bool slow)
            throw new VocabularyException($"\"slow\" for observer \"{name}\" is not a Boolean");
        return new ObserverDef(name, display, slow, view);
    }

    private static Case ReadCase(object? value, string fieldsKey)
    {
        var entries = Entries(value, "a case or an action");
        return new Case(Text(Get(entries, "name"), "a name"), Fields(Get(entries, fieldsKey)));
    }

    private static IReadOnlyList<Field> Fields(object? value) =>
        [.. Items(value, "a list of fields").Select(field =>
        {
            var entries = Entries(field, "a field");
            var name = Text(Get(entries, "name"), "a field's name");
            return new Field(name, ReadType(Get(entries, "type"), $"field \"{name}\""));
        })];

    private static TypeRef ReadType(object? value, string where)
    {
        switch (value)
        {
            case "nat" or "int" or "string" or "bool":
                return new Simple((string)value);
            case Dictionary<string, object?> { Count: 1 } shape when shape.TryGetValue("list", out var item):
                return new ListOf(ReadType(item, where));
            case Dictionary<string, object?> { Count: 1 } shape when shape.TryGetValue("option", out var item):
                var inner = ReadType(item, where);
                return inner is OptionOf
                    ? throw new VocabularyException($"{where}: adjacent options both encode absence as null; use a named choice")
                    : new OptionOf(inner);
            case Dictionary<string, object?> { Count: 1 } shape when shape.TryGetValue("ref", out var name):
                return new Named(Text(name, "the name of a type"));
            case Dictionary<string, object?> { Count: 1 } shape when shape.TryGetValue("handle", out var kind):
                return new Handle(Text(kind, "the kind of a handle"));
            default:
                throw new VocabularyException($"{where}: it uses a kind of type this generator does not know");
        }
    }

    private static object? Get(Dictionary<string, object?> entries, string name) =>
        entries.TryGetValue(name, out var value) ? value : throw new VocabularyException($"it has no \"{name}\" entry where one is needed");

    private static Dictionary<string, object?> Entries(object? value, string what) =>
        value as Dictionary<string, object?> ?? throw new VocabularyException($"{what} is not an object");

    private static List<object?> Items(object? value, string what) =>
        value as List<object?> ?? throw new VocabularyException($"{what} is not a list");

    private static string Text(object? value, string what) =>
        value as string ?? throw new VocabularyException($"{what} is not text");
}
