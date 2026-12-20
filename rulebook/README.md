# Reglur's own rulebook

The [HTML edition](reglur.html) publishes the checked declarations under
`ReglurSpec`. Use those statements to settle questions of behaviour. Titles,
notes and generated English explain them. A driver run is evidence for its
particular scripts; a theorem covers the cases in its statement.

## Implementing a compatible alternative

Start with [A complete example](reglur.html#chapter-ReglurSpec.Authoring.Worked).
It includes the [compiled Tally source](Fixtures/Tally.lean), its generated
vocabulary and a line-by-line exchange. In the second response try changing
both totals from 5 to 4. The model comparison must fail but the law must pass:
the total still increased from 2.

| What to implement | Where to read |
|---|---|
| Declarations and names | [Writing a rulebook](reglur.html#chapter-ReglurSpec.Authoring), [composition](reglur.html#chapter-ReglurSpec.Composition) |
| Identity, bounds, histories and derived checks | [Domain validation](reglur.html#chapter-ReglurSpec.Validation) |
| Requirements, resolution, recording and replay | [Behaviour](reglur.html#chapter-ReglurSpec.Behaviour), [decisions](reglur.html#chapter-ReglurSpec.Decisions), [recording](reglur.html#chapter-ReglurSpec.Recording), [execution](reglur.html#chapter-ReglurSpec.Execution) |
| Driver integration | [Protocol 2](reglur.html#chapter-ReglurSpec.Protocol), [vocabulary 1](reglur.html#chapter-ReglurSpec.Protocol.Vocabulary) |
| Repeatable generation and coverage | [Exploration](reglur.html#chapter-ReglurSpec.Exploration) |
| Reader, checks and proofs | [Publication](reglur.html#chapter-ReglurSpec.Publication), [evidence](reglur.html#chapter-ReglurSpec.Evidence) |
| CLI options, selection and exit status | [Using a rulebook](reglur.html#chapter-ReglurSpec.Commands) |

Start by compiling `Fixtures/Tally.lean` with the candidate implementation.
Expose its command line as in `TallyMain.lean`. From `rulebook/`, run the
reference checker with that executable. Once the candidate supports the
full self-specification, run the second check against its build of this book:

```sh
lake build compatibility subject
lake exe compatibility --tally /path/to/candidate-tally
lake exe compatibility /path/to/candidate-spec .lake/build/bin/subject
```

The [checker](Compatibility.lean) starts a separate process. For Tally it
acts as a driver, returning totals of 5, 4 and 1 and injecting malformed
replies. For the full book it compares
listing, chapter membership and vocabulary with the reference declarations,
checks stale input and invalid options, checks model and driver laws,
selects two scripts for parallel execution and supplies a faulty resolver
to both `run` and `laws`. Extra arguments are vocabulary
files to validate. Passing these checks establishes interoperability for
these cases, not equivalence for every possible Lean program.

### Where does a reader still have to guess?

This inventory covers public authoring forms and generated driver interfaces.
The links point to the current contract; the last column identifies questions
for an implementer, not guarantees. A compiled example establishes only the
forms it exercises.

| Surface | Published evidence | Remaining gaps |
|---|---|---|
| Driver methods | [Generating a driver](reglur.html#chapter-ReglurSpec.Protocol.Vocabulary): signatures and wire keys for Parcel and Archive; keyword escapes and host collisions for Indexing and Schema; Unicode spelling, validity and collisions for Harbour; Jetty metadata limits | No further gap identified in these examples |
| Generated data types | Same chapter: Freight and Studio constructors, choice matching, field names and `Copy`; Atlas and Dispatch codecs and numeric limits; Orchard, Nursery, Survey and Amendment recursion and option boundaries; Routes, Endless and Tower concrete generics and finite values; Readings and Transform type constructors; Parcels encoder selection and fidelity; Journeys and Loop mutual Lean declarations; Folders and Redirects recursion through user-defined containers | No further gap identified in these examples |
| C# integration | [Protocol](reglur.html#chapter-ReglurSpec.Protocol): Depot driver, factory, session lifetime, cancellation, notices, concurrent dispatch and failure; Weir namespace, file selection and internal types; Silo compiler probes and reporting; Lake vocabulary and naming diagnostics | No further gap identified in these examples |
| Rust integration | [Protocol](reglur.html#chapter-ReglurSpec.Protocol): Depot factory, ownership, step limits and conversation failures; Weir macro arguments, diagnostics, exports, direct session calls, visibility and rebuilds; Meter custom streams and panic reporting; Rainfall competing naming errors | No further gap identified in these examples |
| Domain attributes and `domain_valid%`, `domain_step%`, `domain_laws%` | [Validation](reglur.html#chapter-ReglurSpec.Validation): Aviary annotations, Greenhouse selections and first diagnostics, cardinalities, snapshots, histories, derived checks | No further gap identified in these examples |
| `chapter`, `declare_actions`, `declare_rulebook` | [Composition](reglur.html#chapter-ReglurSpec.Composition) and [Writing a rulebook](reglur.html#chapter-ReglurSpec.Authoring): Quay assembly, ownership, diamond imports, sibling chapter conflicts, Canal field names and term priorities | No further gap identified in these examples |
| `action`, `fixture`, `handler`, `observer` | [Tally](reglur.html#chapter-ReglurSpec.Authoring.Worked) and [Writing a rulebook](reglur.html#chapter-ReglurSpec.Authoring): Bakery binders, defaults, handler selection, title validation, observer naming and Canal diagnostic precedence | No further gap identified in these examples |
| Action blocks | [Behaviour](reglur.html#chapter-ReglurSpec.Behaviour): Press, Pantry and Sorting cover grouped inputs, mismatch endings, scope and error positions; CanalGate covers interleaved declarations, action visibility and block boundaries | No further gap identified in these examples |
| `scenario`, `expect`, reads, `times`, `quickly`, `together` | [Recording](reglur.html#chapter-ReglurSpec.Recording) and [Concurrency](reglur.html#chapter-ReglurSpec.Execution.Concurrency): Mill, Board, Beacon and Tide cover helper signatures, malformed bodies, equality and concurrent failures | No further gap identified in these examples |
| `rule`, `invariant`, `transition`, `rules_for%`, `laws_for%` | [Writing a rulebook](reglur.html#chapter-ReglurSpec.Authoring) and [Composition](reglur.html#chapter-ReglurSpec.Composition): Scale predicate shapes, Canopy name resolution, decision inference, Toll import conflicts and selection errors | No further gap identified in these examples |
| `illustrates`, `evidence` | [Evidence](reglur.html#chapter-ReglurSpec.Evidence) and [Composition](reglur.html#chapter-ReglurSpec.Composition): Scale proof conclusions, axiom dependencies, Toll ownership, late annotations and Canal link error priority | No further gap identified in these examples |
| Pickers, handles and own names | [Exploration](reglur.html#chapter-ReglurSpec.Exploration), [Identity](reglur.html#chapter-ReglurSpec.Execution.Identity) and [Generating a driver](reglur.html#chapter-ReglurSpec.Protocol.Vocabulary): Shoal sampling, Pressroom markers, binding, translation, law decoders, malformed reports and Marina driver lookups | No further gap identified in these examples |

### Which declaration does a short requirement name select?

Run `python -B cleanroom/declarations/compare_requirement_names.py` after
`./run.ps1 -Independent`. The [first reading](cleanroom/declarations/name_reading.py)
of the 325-entry edition borrowed global lookup from domain selections.
Both compilers agreed with those predictions. Further examples distinguished
root names from enclosing names and checked selective opens, protected
declarations, renaming, exports and competing aliases.

The comparison extracts Canopy from the edition. For each selection it
checks the canonical rule or law identity or the first diagnostic's cause
and position. For ambiguous names it also compares the set of qualified
alternatives against the published lookup rules.

### When is a domain declaration valid?

Run `python -B cleanroom/declarations/compare_domain.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/declarations/domain_reading.py) of the 293-entry
edition predicted three extra relationship shorthands and accepted aliases
for values, collections and endpoints. Aviary exposed all six differences.
The independent compiler also postponed many checks until a declaration
was used. The comparison now extracts Aviary from the edition, compiles
each variant in isolation and checks the first cause, line and column.
It exercises the published decisions separately, including conflicts
between invalid fields, bounds, graph states, scope and duplicate roles.

### Which domain selection fails first?

Run `python -B cleanroom/declarations/compare_selections.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/declarations/selection_reading.py) predicted
the same left-to-right selection order for propositions and outside laws.
Greenhouse showed that `domain_laws%` checks all names and roles before
the observer's snapshot and its collections. A later unknown name can
therefore take precedence over a missing collection. For `domain_valid%`
and `domain_step%` the missing collection comes first.

The comparison extracts Greenhouse from the reading edition and runs
`firstSelectionIssue` and `selectionLocation` in both compilers. It
checks the predictions against actual Lean diagnostics and exercises
unregistered observers, ambiguous names, repeated selections, missing
decoders and predicates without decision procedures.

### Which mistake should an author fix first?

Run `python -B cleanroom/declarations/compare_priority.py` after `./run.ps1 -Independent`.
Canal combines mistakes in the same declaration and reverses the order of
requests and field values. The [first reading](cleanroom/declarations/priority_reading.py)
predicted that the first invalid field value in the source would be reported
first. Both compilers originally followed their own record layouts. They also
disagreed on a malformed title with an unknown input, a bad result with an
implicit input, a later handler with extra arguments, and duplicate observer
names. The comparison checks the published priorities and the first diagnostic
by cause, line and column. Additional Lean errors can vary.

### Which module owns an annotation?

Run `python -B cleanroom/declarations/compare_imports.py` after `./run.ps1 -Independent`.
Toll compiles each road separately against the same base module. The
[first reading](cleanroom/declarations/import_reading.py) predicted rejection
of competing titles. The reference originally kept the last title while the
independent compiler published both. Both published duplicate proof entries.

The comparison extracts all four modules from the edition. It checks the
catalog in both import orders, shared imports, a proof whose second conclusion
is tagged on another branch, and the first conflict by role, qualified name
and source position. It also checks that unrelated books can still assemble.

### When does a proposition need a decision procedure?

Run `python -B cleanroom/declarations/compare_annotations.py` after `./run.ps1 -Independent`.
The comparison extracts Scale from the published evidence chapter. The
[first reading](cleanroom/declarations/annotation_reading.py) missed repeated
illustration links and assumed that a repeated conclusion would appear once.
The independent compiler also accepted malformed predicates and proofs
without a requirement until too late. Scale compares declaration and selection
errors by source position, checks the published requirements, and compares
the catalog, proof targets, decision results and outside checks on both sides
of the dial's limit.

### How is a book assembled?

Run `python -B cleanroom/declarations/compare_assembly.py` after `./run.ps1 -Independent`.
Quay reopens a chapter and supplies the book fields out of order. The
[first reading](cleanroom/declarations/assembly_reading.py) predicted unordered
fields. The independent compiler initially imposed a fixed sequence and
accepted only a picker identifier. The published rule now specifies the
ordinary Lean terms, defaults and precedence of competing errors.

The comparison extracts Quay from the edition, varies namespace selection,
initial state and field expressions, and compares chapters, catalog, vocabulary
and predicted examples. For rejected books it checks the first error's source
line and reason, including a bad value before a repeated or unknown key.

### Which declaration inputs become steps and sightings?

Run `python -B cleanroom/declarations/compare.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/declarations/reading.py) expected all step
inputs to be required. Both compilers preserved function defaults but
required fields even when a request structure had defaults. The independent
compiler lost fixture titles and accepted an unrelated handler. Neither
compiler rejected duplicate display names, making sightings ambiguous.

The comparison extracts Bakery from the published book. It checks the
vocabulary, recorded actions, catalog and examples, including exact title
substitution and the distinction between absent and empty titles. Invalid
variants cover registration, action generation, scenario calls and assembly.

### What if recursion crosses a user-defined container?

Run `python -B cleanroom/drivers/compare_nested.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/drivers/folders.py) predicted three named
types, two boxed links and a finite folder tree. Both compilers rejected
the endless redirects. For the valid tree, the reference compiler could
not resolve the list and option encoders, and the independent compiler
timed out. The recursive group crosses declaration boundaries.

The comparison extracts Folders and Redirects from the book. It checks
record and choice wrappers, two layers of the same wrapper, unused type
arguments, conditional encoders and rejection after substitution. Both
generated drivers construct the published values. A second vocabulary
uses the same tree as input to check nested decoding and rejection.

### Which members of a mutual declaration enter the vocabulary?

Run `python -B cleanroom/drivers/compare_mutual.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/drivers/journeys.py) predicted two definitions
and three boxed links for Journeys. Both compilers initially handled the
ordinary cycle and rejected Loop. Deriving for the entire Lean block,
however, bypassed a supplied encoder, required an encoder for an unrelated
member and failed on a type constructor parameter.

The comparison extracts both sources and the C# and Rust consumers from
the book. It checks concrete specializations, optional and list links,
mixed records and choices, reachable fields, native construction and
round trips, including a 20-leg route and malformed nested values.

### What if the author supplies a JSON encoder?

Run `python -B cleanroom/drivers/compare_encoders.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/drivers/encoders.py) predicted that a supplied
encoder would change the message without changing the vocabulary. The
independent compiler originally replaced an Action encoder and derived
instances for parts hidden behind a supplied whole-value encoder.

The comparison extracts Parcels from the book. Both compilers produce the
same vocabulary and fingerprint for eight variants. Two preserve the value,
two produce different JSON the drivers can read, and four produce invalid
requests. It checks the published requirements, instance priority and
generic resolution, then sends the resulting values through independent
codecs and generated C# and Rust drivers.

### What if the parameter takes a type constructor?

Run `python -B cleanroom/drivers/compare_constructors.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/drivers/generic.py) predicted five definitions
for Readings, completing `Tagged String` at the field. Both compilers
initially mistook `List` for a value parameter. Ordinary Lean deriving
also lacked an encoder for the abstract `F α`. The revised compilers
encode completed types, including enclosing records. The comparison
extracts Readings and Transform from the book, checks the two native
consumers and tests where assembly and generation must reject invalid inputs.

### Which recursive types can a driver construct?

Run `python -B cleanroom/drivers/compare_generic.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/drivers/generic.py) predicted one definition
per concrete type and a finite construction for each record or choice.
The label predictions matched the reference compiler. The independent
compiler initially refused parameterized records. Both reference generators
accepted Endless, whose only constructor requires another link. A Rust
regression exposed the distinction between an explicitly empty choice and
a recursive definition with no way to finish.

The comparison extracts Routes, Endless and Tower from the published book,
checks substitutions, aliases and label collisions with both compilers,
and builds the same native consumers with each generator. It compares
finite construction decisions with the executable requirement, including
mutual references, both definition orders and empty choices.

### Where does nesting change the native type?

Run `python -B cleanroom/drivers/compare_recursive.py` after `./run.ps1 -Independent`.
Both Lean compilers read Orchard, Nursery, Survey and the
invalid Amendment from the reading edition. The comparison builds both
native generators' types and codecs, exercises the reference drivers and
checks two additional vocabulary variants: a mutual record/choice cycle
and a record whose only field refers back to itself.

The initial reader predicted boxing for inline Rust cycles and rejection of
adjacent options. The reference generators instead emitted infinitely sized
Rust types or invalid C# nullable syntax, and Rust accepted ambiguous options.
Lean also derived constructor tags for lists and options around a recursive
item. The C# single-field initializer was added after the native compiler
reported a copy-constructor conflict.

### Where do generated driver names live?

Run `python -B cleanroom/drivers/compare_integration.py` after `./run.ps1 -Independent`.
Weir uses a Lean namespace, book title, vocabulary filename, project name
and root namespace that all differ. The [first reading](cleanroom/drivers/integration.py)
missed the SDK default for an omitted root and expected Rust to export
`Run` instead of `session` and `FINGERPRINT`. The comparison compiles
the published callers against each implementation, including a separate
Rust binary using a nested library module. It also checks failed imports,
two sibling invocations, and rebuilding after only the vocabulary changes.

The independent C# generator takes the effective project settings directly.
The [independent Cargo macro](cleanroom/drivers/rulebook.rs) invokes the
Python vocabulary reader at build time. Its runtime and the reference
runtime compile in separate projects.

### Which C# generator error comes first?

Run `python -B cleanroom/drivers/compare_csharp.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/drivers/csharp_reading.py) tried Rust's
diagnostic order on Lake. C# reads definitions before the interface,
requires record views and accepts an empty action list. It checks method
collisions immediately. A forward reference does not move a type's
spelling check ahead of an earlier definition.

The comparison supplies additional texts and project settings directly
to Roslyn and the independent generator. It checks for a single REGLUR001,
its severity, location, file name, first cause and absence of partial source.
It builds successful outputs and reads back their fingerprints. Both Lean
compilers evaluate `csharpDiagnostic`, `csharpVocabulary`, `csharpScope`
and `csharpNaming` on the same cases and competing errors.

### Where does a Rust macro invocation fail?

Run `python -B cleanroom/drivers/compare_macros.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/drivers/macro_reading.py) assumed that any
Rust string escape could appear in the path. Both macros rejected hexadecimal
and Unicode escapes. The independent reader also leaked tracebacks and let
invalid references reach Rust type checking.

The comparison uses the published Weir vocabulary. It checks Cargo's
diagnostic positions, the offending path and the first reason for each
failure, then compiles the valid modules separately. It also invokes
each macro without Cargo's manifest environment and checks the published
argument, precedence and vocabulary rules on both Lean import paths.

### Which Rust name needs fixing first?

Run `python -B cleanroom/drivers/compare_naming.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/drivers/naming_reading.py) assumed that the
order of scopes in the description was diagnostic order and that each
collision was checked immediately. Rainfall contradicted 12 of 17 predictions.
The comparison supplies the same ordered names to `rustNaming` and to both
Cargo macros. It checks the failing invocation, the original invalid
spelling or both colliding names, and the converted name for a collision.

### Can a Rust caller supply its own streams?

Run `python -B cleanroom/drivers/compare_streams.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/drivers/stream_reading.py) guessed a stream
form of `serve`. Neither runtime accepted it. The reference exposed
`reglur_driver::converse`; the independent runtime only used standard I/O.
Meter now shows the public interface and a hand-written `Session`.
The comparison compiles the published caller against each runtime. Short
reads and writes expose when a reply is flushed, whether a later request
is consumed, and what remains after a failure. It checks factory and
session panics with borrowed, owned and non-text payloads, and evaluates
the stream and diagnostic rules with both Lean compilers.

### Which places does a C# step report?

Run `python -B cleanroom/drivers/compare_probes.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/drivers/probe_reading.py) guessed an explicit
`Reach` call and per-step deduplication. The published Silo example uses
compiler instrumentation. Startup, setup and observer hits can all appear
in a step report. Starting another scenario does not clear the driver's
history. The runner ignores setup reports when retaining discoveries.

The comparison builds plain, instrumented and plain again, using the
published Depot vocabulary. It crosses both instrumenters with both
hosts, checks source positions and complete reports, and evaluates the
report histories with both Lean compilers. Mapped source files exercise
duplicate basenames, generated files and Unicode. A transitive project
stays uninstrumented.

### Can independent hosts run the same driver?

Run `python -B cleanroom/drivers/compare_hosts.py` after `./run.ps1`.
It extracts Depot from the reading edition and checks the published C#
and Rust sources against the files compiled with both hosts. The standalone
[generator](cleanroom/drivers/hosts.py) uses the vocabulary, the native
session methods and the independent codecs. Only the reference builds
link the Reglur driver packages. The comparison checks the full ordered
stream of JSON replies, exit status and presence of diagnostics. For the
two-session exchange it waits for each reply before sending another line.

The first 56 conversations had 18 differences. Both initial hosts incorrectly
enforced the runner's greeting and budget obligations. C# accepted ambiguous
request envelopes. Further checks exposed inconsistent greeting body types
and a C# group that could change the SUT before detecting a malformed member.
The revised comparison includes these cases. The native regression test
`A_malformed_group_does_not_start_even_its_valid_members` also inspects the SUT
after rejection, which a terminated conversation cannot show.

### Can independent codecs exchange the same values?

Run `python -B cleanroom/drivers/compare_codecs.py` after `./run.ps1`.
It compiles Atlas and Dispatch from the reading edition. The independent
[generator](cleanroom/drivers/codecgen.py) reads their vocabulary and emits
native readers and writers using .NET's JSON library and a standalone Rust
parser. Neither executable links a Reglur runtime. The comparison sends
the same JSON to each codec and to a reference driver that returns and
announces its input. It checks decoded values, including list order, rather
than object key order or the choice of Unicode escapes.

The initial readers missed Windows console encoding and Rust's treatment
of `-0`. Comparison exposed different validation of ignored fields and a
C# writer that emitted negative naturals. The revised checks cover those
cases, including malformed JSON inside ignored objects. Request depth,
driver exit status and invalid SUT output are checked on the reference
drivers; the standalone codecs process individual values.

### Can another generator supply the same data types?

Run `python -B cleanroom/drivers/compare_types.py` after `./run.ps1` with
.NET 11 and Rust installed. The [type generator](cleanroom/drivers/declarations.py)
reads vocabulary JSON only. The comparison extracts Freight and Studio
from the HTML and compiles the published C# and Rust consumers against
both sets of declarations. It then sends Lean's serialized samples to the
reference drivers and compares responses and notices. Only the reference
drivers supply wire codecs in this exercise.

The first attempt missed C# closed records and the `Case` suffix, and Rust's
conditional `Copy`. The comparison also found that the C# driver accepted
`{"pending":{}}` for the fieldless case `"pending"`. Both drivers now
require the string.

### Where do names change?

Run `python -B cleanroom/drivers/compare_jetty.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/drivers/jetty_reading.py) predicted successful
generation and compilation. Both generators preserved long wire keys, but
.NET rejected metadata names over 1023 UTF-8 bytes. The independent C#
driver also turned action inputs into private properties, imposing a shorter
limit than the parameter itself. Jetty checks all five roles and calls both
C# and both Rust drivers with the original keys.

Run `python -B cleanroom/drivers/compare_unicode.py` after `./run.ps1 -Independent`.
Use Python 3.13 for the independent Unicode 15.1 reader. It checks the
published decisions for all five roles, then compares both Lean compilers,
generated native signatures, wire exchanges and generator diagnostics.
The [table generator](../tools/identifier_data.py) produces the reference
data in `unicode/`. The independent driver reader uses Python's own operations
directly. The independent Lean compiler uses a [separate list of initial
letters](independent/initials.py) with their lowercase spellings. The two
share a Unicode database version, not a spelling algorithm.

The initial reading predicted full case expansion and NFC, but missed the
C# basic multilingual plane limit and allowed invisible joiners. Both Lean
compilers had put quotation marks in some field names even though the JSON
encoder omitted them. The reference compiler also reparsed quoted action
names. Neither compiler initially lowered the first letter of `Þing`,
so the generated step collided with its own request structure. The Rust
generator let subscript digits reach the compiler, and C# did not expand
`ß` to `SS`.

Run `python -B cleanroom/drivers/compare.py` after `./run.ps1` with .NET 11
and Cargo installed. It extracts Parcel and Archive from the published
edition and compiles them to vocabularies. A [vocabulary-only reader](cleanroom/drivers/methods.py)
predicts method signatures. The comparison builds both generated interfaces,
checks the predictions against C# source and Rust API documentation, and
sends identical protocol messages to both Parcel drivers. It also checks
that a renamed action cannot silently share a fixture's method.

The original reading predicted public C# methods and missed Rust's notice
method. The C# generator emitted `Load_batch` instead of `LoadBatch`.
The generated C# method has changed; the JSON key remains `load_batch`.

Run `python -B cleanroom/drivers/compare_names.py` after `./run.ps1 -Independent`.
Both Lean compilers read Indexing and Schema from the published edition.
The same C# and Rust sessions compile against the independent and reference
generators. They accept the original wire keys and reject native spellings
in their place. The comparison also checks the executable spelling rule
against the independent reader and requires generator diagnostics for
invalid names, rather than a failure compiling the emitted code.

The first reading predicted `@class`, `r#match`, `self_` and `Self_`.
Compiler feedback exposed missing rules for C# record and host members,
`var` hiding local type inference, and Rust vocabulary types hiding primitives.
The independent Lean compiler also had to quote names when generating Lean
source for a step such as `«match»`.

### Can a reader implement action blocks?

The first attempt using the published text alone failed to compile both
books against Reglur. The comparison exposed the separate `Reglur.Syntax`
import, the comma before `announce`, the `.refused reason` response and the
generated functions. [Behaviour](reglur.html#chapter-ReglurSpec.Behaviour)
now includes both complete sources and the corrected contract.

From `rulebook/`, run `lake build Reglur.Syntax` and then
`python cleanroom/compare.py`. The checker extracts Press and Pantry from
the HTML, compiles each with the [Lean-only reader](cleanroom/Reglur/Syntax.lean)
and the reference in separate processes, and compares all three outcome
fields. The reader covers these blocks; its revisions used compiler feedback.

Run `python -B cleanroom/compare_blocks.py` after the same build and publication.
Sorting compares named calls and `perform` against [independent predictions](cleanroom/block_reading.py).
The first reading missed `else hand back`. Both compilers originally let
action-local names change `whenever` conditions or shadow the entry model.
Variants check those conflicts, nested fields and patterns, and the first
diagnostic's reason and source position.

Run `python -B cleanroom/compare_interleaved.py` after building `Reglur.Syntax`
and running `./run.ps1 -Independent`. The [first reading](cleanroom/flume_reading.py)
treated [Flume](cleanroom/Flume.lean) as a single command. The reference
accepted interleaved Lean declarations, while the independent reader
rejected them. The reference also accepted an unclosed block.

The comparison extracts CanalGate from the published book. A theorem and
a helper use the first action before the second is declared. Changing
which threshold is visible between actions checks when each `whenever`
is elaborated. The comparison checks complete outcomes, constructor order,
documentation, command boundaries, scope errors and the published decisions.

### Can a reader check scenarios at declaration time?

Run `python cleanroom/scenarios/compare.py` after `./run.ps1`. It extracts
Mill and the invalid declarations from [Recording](reglur.html#chapter-ReglurSpec.Recording).
A separate [Lean-only reader](cleanroom/scenarios/Reglur.lean) checks sequential
scenarios over function actions. The comparison covers titles, step names,
observation modes, compiler error locations and messages. It changes inputs
and moves source lines to check that the errors follow the author’s code.

The first reader rejected an empty title and required printable values for
equality. Reference comparisons showed both restrictions were wrong. The
published rule now distinguishes a missing literal from an empty one and
explains when a failed equality includes the two values.

Run `python -B cleanroom/scenarios/compare_helpers.py` after `./run.ps1 -Independent`.
Beacon checks the two full compilers against the same published source.
The [first reading](cleanroom/scenarios/helper_reading.py) predicted that
setup inside a concurrent group fails at declaration. Both compilers originally
accepted it there. The independent compiler deferred other failures too.
The reference also let a custom `BEq` change an `expect x = y` verdict when
`Repr` was available. Beacon distinguishes that proposition from `x == y`
and checks which order explains a failure after several groups.

Run `python -B cleanroom/scenarios/compare_tide.py` after `./run.ps1 -Independent`.
Tide checks the same bodies as ordinary helpers and tagged scenarios. The
[first reading](cleanroom/scenarios/tide_reading.py) missed Lean's numeral
inference and the valid read `let n := ← returned`. The comparison checks
the first cause and position, including inside lifted reads, and rejects
secondary evaluation errors. It also checks named implicit arguments,
the two recorded scripts and the published decisions on both import paths.

### Can another compiler build this rulebook?

Run `python independent/self.py` after `./run.ps1`. The harness compiles
[ReglurSpec.lean](ReglurSpec.lean) and its imports from the same source
files, including their proofs, guards and examples. A separate Lean import
path resolves `import Reglur` to the [independent implementation](independent/Reglur.lean).
No source rewriting is needed. Remove `.lake/independent/self` for a cold build.

The comparison checks the published book data except for the generator
version, chapter references, vocabulary and execution of every written
script. It also offers every response to each recorded action and compares
each selected check separately. Every check must accept, reject and decline
to judge at least once. Differences are written to `.lake/independent/self`.
Run `./run.ps1 -Independent` to include both executable checks in the suite.
To run them directly, build the separate [Lake package](independent/lakefile.toml).
It has no package dependencies and uses the same `Main.lean`, `TallyMain.lean`,
rulebook and fixture files. From `rulebook/`:

```sh
lake -d independent build
lake exe compatibility independent/.lake/build/bin/candidate .lake/build/bin/subject
lake exe compatibility --tally independent/.lake/build/bin/candidateTally
```

On Windows append `.exe` to the candidate and subject paths. The checker
and driver run outside the independent package. The only data passed
between executables are command arguments, files and protocol messages.

### Can another compiler produce the same scripts?

After `lake build`, run `./independent/compare.ps1` in PowerShell from
`rulebook/`. [Second](independent/Second.lean) imports only Lean. The harness
changes the import in each source and runs the compilers in separate Lean
processes. It compares compact JSON for the complete vocabulary, fingerprint,
scripts, setup flags, responses, announcements, requested views and whether
any model law broke. Neither compiler reads the other's output.

The comparison covers one model per file, sequential and concurrent steps, primitive
types, lists, options, records and choices. [Stock](independent/Stock.lean)
branches on a response and checks that each scenario starts fresh.
[Journal](independent/Journal.lean) uses a slow observer and deliberately
breaks an invariant before clearing the page.

In [Shared board](Fixtures/Board.lean), two writes can leave different
digits. The [replay cases](independent/BoardChecks.lean.inc) give each
implementation the same reports and check the complete set of possible
digits after every step. They also check that a scenario cannot choose
different requests or observation modes depending on the winning writer.
These checks use JSON replies in memory.

### Which names can cross the driver boundary?

Run `python -B cleanroom/declarations/compare_identity.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/declarations/identity_reading.py) predicted
which reports should match but could not determine the model JSON or
how to decode observations for laws. The independent compiler used its
own markers and lacked the decoders. The reference decoders accepted
markers of the wrong kind. A conflicting driver name could also pass
comparison when it happened to equal the diagnostic `(a new pass)`.

The comparison extracts Pressroom from the edition. It checks both
compilers against the published decisions, including malformed markers,
translation of nested requests, captions, law inputs, conflicts in
responses, announcements and sightings, and concurrent allocations.
The first-reading predictions remain separate from the marker rules
learned by comparing the implementations.

Run `python -B cleanroom/drivers/compare_marina.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/drivers/marina_reading.py) predicted ordinary
string arguments and no reserved lookup methods. Both generators agreed.
The independent compiler rejected a named handle kind, and its Rust runtime
could not clone the run for later use.

Marina is a boat harbour. Its first berth has the same spelling as an
unknown handle sent earlier. Both runners exercise the published scenarios
against all four generated hosts. Direct conversations also check the exact
text, rejected markers and fresh registers. Separate callers check the
public run helpers, including borrowed text and null arguments.

### Can another runner talk to the same driver?

From `rulebook/`, run `python independent/transport.py` with Python 3.10+
after `lake build`. The [second runner](independent/Transport.lean) and
the reference runner each compile [Locker keys](Fixtures/Lockers.lean)
and launch a separate [driver](independent/locker_driver.py). The harness
compares exit statuses and every outgoing JSON message, normalising the
random run prefix and checking time budgets separately. The logs are in
`.lake/independent/transport/`.

Two concurrent reservations can leave the same count but assign different
names to key 1. With no announcements or ledger, asking for the first key
is safe; opening it would require guessing. See [Names and identities](reglur.html#chapter-ReglurSpec.Execution.Identity).
The driver also returns malformed replies, closes its pipe and deliberately
misses deadlines. The comparison covers one worker running `run`, including
replacement processes.

### Do parallel workers run the same scripts?

Run `python independent/parallel.py`. Each [driver](independent/worker_driver.py)
in the overlap cases waits until its peers have started. The comparison
checks messages in order within each process, allowing different orders
between processes. [Tickets](Fixtures/Tickets.lean) checks duplicate titles,
selection, generated scripts, per-script customer names and ticket bindings.
[Counter](Fixtures/Counter.lean) combines setup, quick observations and
concurrent additions completed in reverse order.

The harness checks budgets against elapsed time, driver replacement,
per-worker interruption limits and combined verdicts. For a zero run limit
each worker can admit its first script only during the starting millisecond.
The number that get through can differ between executions. Find both sets
of traces in `.lake/independent/parallel/`.

### Can another runner check the driver's observations?

Run `python independent/laws.py`. The [Reservoir](Fixtures/Reservoir.lean)
starts with five litres. If two pours give readings of 12 and 11, the
second loses water even though 11 exceeds the model's first prediction.
The runner has to compare the two actual readings. In [Garden](Fixtures/Garden.lean)
a quick step omits the slow register needed by a selected law. The check
cannot establish a verdict, so the runner replaces the driver.

Compare the protocol messages, first broken law and step per scenario,
interrupted scenarios, completed step counts and exit codes in
`.lake/independent/laws/`. This exercises `laws_for%` invariants and
transitions on one observer, including law selection, concurrent steps,
generated scripts and setup disagreements.

### Can another search reproduce a discovery?

Run `python -B cleanroom/compare_shoal.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/shoal_reading.py) predicted rejection of
empty lists and zero total weights. Both implementations returned the
default after one draw, but `oneOf []` also printed an invalid-index panic.
Shoal uses a nonzero default, a changing choice list and a following draw
to distinguish skipping, retrying and consuming the expected draw. The
comparison checks values and stream states, complete scripts, missing
`Inhabited` instances and the executable selection rules on both paths.

Run `python independent/exploration.py` from `rulebook/` after `lake build`.
The [independent search](independent/Search.lean) reads its own vocabulary
to enumerate targets. The harness compares complete generated scripts for
32 seeds and five length ranges per book, then checks the target names,
initial and written coverage, first witness paths and model counts under
seven search budgets, with and without `--everything`.

[Signal](Fixtures/Signal.lean) distinguishes the length draw used for
random scripts from the first picker draw used in model search.
[Turnstile](Fixtures/Turnstile.lean) uses a weighted picker and setup.
The [probe driver](independent/probe_driver.py) records the actual actions
and reports places reached by the system under test. Compare the scripts,
places files and exit statuses in `.lake/independent/search/`.

Run `python -B cleanroom/compare_hold.py` after `./run.ps1 -Independent`.
The [first reading](cleanroom/hold_reading.py) of the 380-entry edition
predicted the Library hold search from the book without either implementation.
It found the same paths but predicted a separate scenario for every target.
The [revised comparison](cleanroom/compare_hold.py) keeps the original
search and checks the published grouping, formatting and final assertions.
It compares complete model-search output for Library hold, Signal and
Turnstile. It also pastes Library hold suggestions into the book, checks
the recorded steps and changes the lockout response to exercise the assertion.
The second Lean implementation has been revised using reference feedback;
agreement after those revisions is regression evidence, not a blind reading.
See [Exploring behaviour](reglur.html#chapter-ReglurSpec.Exploration).

### Can another compiler assemble separately imported chapters?

Run `python independent/modules.py` after `lake build`. The harness extracts
the eight Lean source blocks from the published chapter and checks them
against the [Harbor files](Fixtures/Harbor/Book.lean). Each compiler builds
the extracted modules in separate processes with
its own object directory under `.lake/independent/modules/`. A final consumer
imports the assembled book. The comparison covers the complete catalog and
its evidence links, direct chapter references, domain decisions, vocabulary,
recorded requests, responses, announcements, observations and law verdicts.

The two paths through Sailing and Return share a Registry. Review reaches
Return without going through Actions. Importing Review first must not change
the already declared actions, even when it changes the order in which the
consumer sees the original declarations. Importing Arrivals first does
change the script order. Weather supplies a different model with the same
step and observer names. See [Rulebook composition](reglur.html#chapter-ReglurSpec.Composition)
for the source of each Harbor module.

### Can another compiler produce the same domain propositions?

Run `python independent/propositions.py` after `lake build`. [Fleet](Fixtures/Fleet.lean)
uses `domain_valid%` and `domain_step%` in a hire decision, two observed laws
and a proof. [Roster](Fixtures/Roster.lean) checks a relationship between
workers and independent lifecycles for shifts and training. Its proofs use
the generated conjunctions directly, including a relationship for which
no decision procedure is supplied.

Both compilers must accept the proofs, reject seven invalid uses and match
an independent prediction for four propositions on each of 2,665 snapshot
pairs. The publication comparison below also checks Fleet’s printed Lean,
references, proof links, predictions and selected checks.

### Can another publisher produce the same reading edition?

Run `python independent/publication.py` after `lake build`. Open either
edition in `.lake/independent/publication/`. The [second publisher](independent/Publication.lean)
reads elaborated declarations and records the written scenarios itself.
The comparison checks the embedded data apart from the generator version,
including the checked statements, reference offsets, readings, example
predictions and evidence targets.

[Dispatch](Fixtures/Dispatch.lean) gives two laws the same title and proves
two conclusions under a third requirement as a hypothesis. [Garden](Fixtures/Garden.lean)
distinguishes keeping every old entry from forbidding additions, and includes
setup, a slow observer and concurrent planting. Signal checks a book without
chapters.

[Library](Fixtures/Library.lean) adds values, entities, directional bounds,
a snapshot and a lifecycle. The comparison evaluates all seven derived checks
on 144 pairs of snapshots, including repeated keys, and checks rejection of
invalid declarations. [Warehouse](Fixtures/Warehouse.lean) covers guarded
decisions, related records, updates, transfers and appends. A second version
changes the propositions under the same titles to check arithmetic direction
and fallback to Lean. The comparisons establish agreement for these sources;
they do not cover every Lean expression or arbitrary combinations of checks.

With the Python `playwright` package installed, add `--browser PATH` pointing
to a Chromium executable. This also follows chapter links in both offline
editions, compares visible sections, item codes and evidence destinations,
and follows the loan transition to the step that illustrates it.

## Reading the evidence

Try **Reversing the
requirements cannot resolve a conflict**. Neither order gives one rule
priority over the other. Then open **Accept a range of 1 to 1 but reject a
range of 2 to 1** and expand the two rows to inspect the actual declarations.
The responses in the book are the model's predictions.

Follow the **Illustrates** link from the conflict example. The rule links
to its executable check and to the proof for every list of requirements.
The [evidence rules](ReglurSpec/Evidence.lean) specify what earns each link.

What does it mean for a rulebook to declare an entity? Its identity must
name one of its fields. That applies to **EntityDefinition itself**: each
entity declaration has a `name`, and `name` is its identity.

Start with [the domain](ReglurSpec/Domain.lean). A relationship has two
ends and a cardinality at each end. Its source and target must each name
one entity. Those references are themselves two Reglur relationships,
`sourceEntity` and `targetEntity`.

## What checks what?

1. [Inspection](ReglurSpec/Inspect.lean) reads the actual registered entity
   and relationship declarations under `ReglurSpec`, including their Lean
   fields, keys and bounds. `describe_domain% ReglurSpec` turns them into a
   `DomainDefinition` at build time.
2. [The validation rules](ReglurSpec/Validation.lean) describe when to accept
   a domain and when to reject it. `answer_is_forced` proves that, for any
   domain, exactly the predicted response satisfies these requirements.
   Lean also checks that the reflected
   domain includes its own entity and relationship declarations and satisfies
   that predicate. The scenarios also try altered copies with missing fields,
   missing endpoints, duplicate names and impossible bounds.
3. [The driver](Driver.lean) runs Reglur's `domain_valid%` on those
   definitions. It uses the same field and bounds checks as the annotation
   handlers. It does not import the rulebook's prediction.
4. [The decision rules](ReglurSpec/Decisions.lean) ask whether to include a
   chapter. With both inclusion and omission available, the requirements can
   force one answer, allow either, or conflict. A second `answer_is_forced`
   proof covers every list of these requirements. The driver uses Reglur's
   `Rules.resolve` on the two alternatives, independently of that prediction.
5. [The book](ReglurSpec.lean) applies the matching rules to each observed
   action and response. These are the checks listed in the HTML edition.
   The build also checks that the domain at the end of the book is still
   the one exercised by the scenarios.

The [composition chapter](ReglurSpec/Chapters.lean) checks that the actual
table of contents has every declared chapter in scope, with its original
title and nearest enclosing parent, exactly once. These checks run during
the Lean build, separately from the driver. The book also checks ownership across files and ordinary
helper namespaces. Run `lake exe spec chapters` to see the hierarchy.

The [authoring and recording rules](ReglurSpec/Rulebooks.lean) describe
the book, the paths a scenario can follow and the single script a driver
can replay. [Inspection of the edition](ReglurSpec/Edition.lean) applies
them to this very book, including its generated vocabulary and examples.
The [behaviour](ReglurSpec/Behaviour.lean) and [execution](ReglurSpec/Execution.lean)
chapters state what the model and runner owe the reader. A published rule
can have no driver check. For instance, Lean proves the time budget directly
for every combination of step, scenario and run limits.

The [direct Lean tests](../tests/ReglurTests/) still
check the compiler's treatment of actual Lean source, including diagnostics.

## Run it

From the repository root:

```powershell
.\rulebook\run.ps1
```

Or, from this directory, to run just the self-check:

```sh
lake build spec subject
lake exe spec report reglur.html
lake exe spec laws
lake exe spec run .lake/build/bin/subject
lake exe spec laws .lake/build/bin/subject
```

On Windows add `.exe` to the driver path. The script regenerates the HTML
edition and checks that ignoring all but the first requirement causes a
failure on conflicting rules. It also runs the
[shop fixture](Fixtures/README.md) and checks that deliberately disabling
a bound produces the expected counterexample. That fixture exercises the
validation of *instances* rather than the declarations that describe them.
