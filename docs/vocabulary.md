# The vocabulary file, and the conversation with a driver

A driver never learns a rulebook's rules. It learns the vocabulary, from a
JSON file, and then answers the runner's requests one line at a time. This
page describes both. [Vocabulary](../Reglur/Vocabulary.lean) defines the driver
types. [Wire](../Reglur/Wire.lean) and the [runner](../Reglur/Runner/) handle
the exchange. The [driver chapter](https://redoz.github.io/reglur/#chapter-ReglurSpec.Protocol)
defines the contract. [A complete example](https://redoz.github.io/reglur/#chapter-ReglurSpec.Authoring.Worked)
follows two requests from the [online course rulebook](../rulebook/Courses.lean)
through a complete exchange.

## Writing the file

```powershell
lake exe vending vocabulary vending.rulebook.json
```

The file is checked in next to the rulebook. Each language's package generates
the driver's types and stub from it. A build server can check that the file
is still what the rulebook says:

```powershell
lake exe vending vocabulary --check vending.rulebook.json
```

## What is in the file

```json
{
  "reglur": 1,
  "rulebook": "vending machine",
  "fingerprint": "6909313956052799253",
  "actions": [
    { "name": "insert", "inputs": [{ "name": "coin", "type": { "ref": "Coin" } }] },
    { "name": "cancel", "inputs": [] }
  ],
  "returned": { "ref": "Returned" },
  "announced": { "ref": "Notice" },
  "observers": [
    { "name": "display", "shownAs": "the customer display", "slow": false,
      "view": { "ref": "Display" } }
  ],
  "types": {
    "Coin":  { "choice": [{ "name": "nickel", "fields": [] }, { "name": "dime", "fields": [] }] },
    "Coins": { "record": [{ "name": "nickels", "type": "nat" }] }
  }
}
```

| Entry | Meaning |
| --- | --- |
| `reglur` | The version of this file's shape. Now 1. |
| `rulebook` | The rulebook's name, as shown in reports. |
| `fingerprint` | Changes whenever anything else in the file does. Copied, never worked out again. |
| `actions` | All scenario steps with their named inputs, in declaration order. Entries marked `"fixture": true` are setup; omit them when listing business capabilities. Both kinds use `perform` and generate typed driver methods. |
| `returned` | The type of what an action hands back. |
| `announced` | The type of one announcement, or `null` if the rulebook's actions announce nothing. |
| `observers` | Who sees what. `name` is for code, `shownAs` is the name used in the conversation and in reports. A `slow` observer is asked only at thorough steps. `view` accepts any vocabulary type. |
| `types` | Every type the entries above mention, by name. |

A type is one of:

| In the file | Meaning | As JSON in the conversation |
| --- | --- | --- |
| `"nat"` | A whole number, 0 or more | a number |
| `"int"` | A whole number | a number |
| `"string"` | Text | a string |
| `"bool"` | True or false | `true` or `false` |
| `{"list": T}` | Any number of `T`, in order | an array |
| `{"option": T}` | A `T`, or nothing | the value, or `null` |
| `{"ref": "Name"}` | The type of that name under `types` | as that type |
| `{"handle": "kind"}` | A name the SUT chooses, such as a booking's number | a string |

A type under `types` is one of:

| In the file | Meaning | As JSON in the conversation |
| --- | --- | --- |
| `{"record": [fields]}` | All of the named fields | an object with one entry for each field |
| `{"choice": [cases]}` | Exactly one of the cases | a case with no fields is its name as a string: `"accepted"`. A case with fields is an object whose only key is its name: `{"vended": {"change": {...}}}` |

An action travels like a case of a choice: `"cancel"`, or
`{"insert": {"coin": "dime"}}`.

An author-supplied `Lean.ToJson` instance takes precedence over derivation.
The vocabulary and fingerprint still describe the Lean declarations. Keep
the same keys and values, including `null` for an absent option. The driver
can reject a missing key but cannot tell that an encoder substituted another
valid value. See Parcels in [Generating a driver](https://redoz.github.io/reglur/#chapter-ReglurSpec.Protocol.Vocabulary).

Use the original names in the vocabulary and messages. For example, the
Rust method `r#match` receives an action tagged `match`, and the C# input
`@class` reads the key `class`. The generator checks for collisions after
conversion. See [Generating a driver](https://redoz.github.io/reglur/#chapter-ReglurSpec.Protocol.Vocabulary)
for the keyword lists and reserved names in each scope.

For example, `«港»` in Lean is `港` in both the vocabulary and the message.
`skráFerð` becomes `SkráFerð` in C# and `skrá_ferð` in Rust. Both generators
require NFC before and after case conversion and reject collisions. They
never rewrite data or display names to satisfy identifier rules.

Do not put an option immediately inside another option: `none` and
`some none` would both be `null`. Use a named choice to distinguish them.
An optional list of optional values is valid: `null`, `[]` and `[null]`
are different. For recursive records and choices refer to the same named
definition again. Only the data is nested in messages. See
[Generating a driver](https://redoz.github.io/reglur/#chapter-ReglurSpec.Protocol.Vocabulary)
for the native constructors and Rust boxing rules.

Each concrete generic type has its own entry. For example, `Path Nat` and
`Path (Option String)` become `PathOfNat` and `PathOfOptionOfString`. Use
these names as written. A recursive field refers back to the concrete type.
If a parameter takes a type constructor, only completed fields appear in
the vocabulary. In `Series (Tagged String) Bool`, the field `F α` becomes
a reference to `TaggedOfStringBool`. There is no `TaggedOfString` entry.

Every record and every choice with cases must admit a finite value.
An empty list, an absent option or a case with no fields can end recursion.
An explicitly empty choice supplies no value, even though it may be named.

In a Lean `mutual` block, include only the concrete types reached from the
interface. A route can contain a leg that refers back to a route. Each type
has its own entry; the JSON contains the nested values down to the last leg.
See Journeys and Loop in [Generating a driver](https://redoz.github.io/reglur/#chapter-ReglurSpec.Protocol.Vocabulary).

The same rule applies across separate declarations. In Folders, `Contents Entry`
is a record named `ContentsOfEntry`. An empty folder contains `{"children":[]}`,
not a bare array. The list breaks the Rust storage cycle, but its items still
need the `Entry` encoder.

A handle is a name only the SUT can choose, and the text in the file is the
kind of thing it names. The rules count handles 1, 2, 3. The runner pairs each
with the SUT's name the first time the SUT shows one, and translates both ways
from then on, so a driver only ever sees the SUT's own names. A handle the SUT
never named arrives as text starting with `?`, such as `?booking-7`, and the
driver asks the SUT about it as about any name it does not know.

A name the scenario chooses and that belongs to its run alone, an own name, is
`"string"` in the file. The runner has added the run's text to it before a
driver sees it, as in `Jane-k7f3q2-014`, and expects it back the same way. A
driver passes it through.

Lean's `Nat` and `Int` have no upper limit. Rust uses `u32` and `i32`.
C# uses `int` by default. To generate `long` throughout a C# driver, add
these entries to its project:

```xml
<PropertyGroup>
  <ReglurIntegerBits>64</ReglurIntegerBits>
</PropertyGroup>
<ItemGroup>
  <CompilerVisibleProperty Include="ReglurIntegerBits" />
</ItemGroup>
```

Use 32 or 64. Both widths check the signed range and reject negative
naturals on input and output. The upper bound for a natural is 2,147,483,647
or 9,223,372,036,854,775,807 respectively. The wire values remain JSON
integers and the vocabulary fingerprint stays the same. A change to this
setting changes the driver's build, so record its implementation revision.

No name in the file ends in `?`. Lean writes a field with such a name in a way
of its own, so a rulebook that has one is refused when its vocabulary is
worked out.

## The conversation

The runner starts the driver as a separate program. The driver holds the
system under test (SUT), or the way to reach it. Each message is one line
of JSON: requests arrive on the driver's standard input, answers leave on its
standard output. The driver writes nothing else to standard output. Anything
else it wants to say goes to standard error.

| The runner sends | The driver does | The driver answers |
| --- | --- | --- |
| `{"hello": {"protocol": 2, "fingerprint": "..."}}`, once, first | nothing | `{"hello": {"protocol": 2, "fingerprint": "..."}}` with its own fingerprint, the one in the file it was built from |
| `{"start": {"scenario": "someone else gets there first", "run": "k7f3q2-014"}}` | drops the world of the run before, if any, and makes a new one: a fresh SUT of its own, or the way to reach a shared one. `scenario` is the scenario's name. `run` is a short text no other run shares: on a SUT that other runs are using at the same time, the driver puts it in the names of what it makes there (a calendar, a user), so that they cannot collide, and it is what to search the SUT's logs for afterwards | `"started"` |
| `{"perform": {"action": ..., "thorough": true}}` | carries out the action on the running SUT | `{"performed": {"returned": ..., "announced": [...], "sightings": [...]}}` |
| `{"together": {"actions": [..., ...], "thorough": true}}` | carries out all the actions on the running SUT at the same moment, and waits until every one has finished. There are at least two, each written as the `action` of a `perform` | `{"performedTogether": {"returned": [..., ...], "announced": [...], "sightings": [...]}}` |
| `"stop"` | exits with code 0 | nothing |

In the answer to `perform`:

* `returned` is what the action handed back.
* `announced` is everything announced since the previous action, oldest
  first. Send `[]` to confirm silence. A missing field or `null` means unknown
  and leaves the comparison incomplete.
* `sightings` has exactly one entry for each requested observer, in any order:
  `{"observer": "the customer display", "view": {...}}`, where `observer` is
  the observer's `shownAs` and `view` is everything it sees. For example,
  a counter can report `"view": 5`. An optional view can report `"view": null`;
  it still needs a sighting. Slow observers
  are left out unless `thorough` is `true`.

The answer may carry one more entry, `reached`: the places in the SUT's code
that were executed for the first time during this step, by the action or by
the observers asked after it. Locations are strings, in any order. For
example, `"reached": ["Shop:src/Shop/Coins.cs:41:13"]` identifies a project,
repository path, line and column. A place is listed once for as long as the driver's program runs,
not once for each scenario, so what a `start` executed arrives with the first
step after it. The entry is absent when the step reached nothing new, and
always absent from a driver whose SUT was not built to note what it executes.
The answer to `together` may carry it too.

The answer to `together` has the same three entries. `returned` is a list:
what each action handed back, in the order the request listed the actions,
not the order they finished in. `announced` is everything announced while
they ran, in the order it was announced. `sightings` is taken once, after all
the actions have finished.

A rulebook's scenarios use `together` only where they say `together`, so a
driver for a rulebook without such scenarios never sees the request. A driver
that cannot do it, for example one whose SUT is not safe to use from several
threads at once, fails with a clear message, as for anything else it cannot
go on from.

A `perform` or a `together` may carry one more entry, `within`: how long the
driver has to answer, in milliseconds, as a whole number that is 0 or more.
`{"perform": {"action": ..., "thorough": true, "within": 5000}}`. It may be
absent, and then there is no limit. A driver may pass the limit on to the SUT,
and give up when the time is up by failing with a message that says so. A
driver that has not answered a little after the limit is stopped from outside,
and the next scenario gets a fresh one. Either way the scenario is reported as
cut short, which is neither a pass nor a failure.

The runner refuses a driver whose protocol or fingerprint differs from its own.
A driver that cannot go on writes why to standard error and exits with a code
other than 0.

Details that are easy to miss:

* **The end of the input.** If the requests stop without a `"stop"`, the
  driver exits quietly with code 0. That is what happens when the runner
  refuses a fingerprint, and the runner has already said why.
* **A driver written by hand.** One that was not generated from a vocabulary
  file may send `null` as its fingerprint, and the runner then skips that
  check. It may also send `null` for `announced` if it cannot tell what was
  announced. This interrupts the script. `run` and `laws` return 2 for an
  incomplete run unless they found a failure, which takes precedence (1).
  Generated drivers report both the fingerprint and the announcement list.
* **Entries it does not know.** A driver ignores extra entries in a request.
  The runner does not ignore extra entries in a view: an observer that reports
  something the rulebook does not mention has failed.
