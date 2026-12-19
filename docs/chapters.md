# Organising a rulebook into chapters

Declare a chapter once, inside its Lean namespace. The description is
optional. Here is how [Reglur's own book](../rulebook/ReglurSpec/Validation.lean)
groups the scenarios about relationships:

```lean
namespace ReglurSpec.Validation

chapter "Domain validation" where
  description := "Which entity and relationship declarations are well formed?"

namespace Relationships
chapter "Relationships"
end Relationships

end ReglurSpec.Validation
```

In another file, import the first and reopen
`ReglurSpec.Validation.Relationships` to add to that chapter. A helper
namespace such as `Endpoints` inside it needs no `chapter` declaration.
Its contents belong to Relationships too.

`declare_rulebook` gathers chapters below its own namespace from the
modules imported so far. The namespace is the chapter's identity. Two
chapters may have the same title, but a namespace cannot declare two
chapters. The nearest enclosing chapter is the parent. Declarations with
no enclosing chapter belong to the book itself.

From `rulebook/`, run `lake exe spec chapters` to see the table of contents.
`rulebook.chapters` gives the same information as data. Use
`rulebook.ownerOf` with a qualified Lean declaration name to find its
chapter; `none` means there is no enclosing chapter in this book.

## What does a reference mean?

If a transfer receipt contains an account defined in Accounts, the Transfers
chapter references Accounts. Reglur looks for direct Lean references in the
types and bodies of registered rules, laws, actions, observers, scenarios and domain
declarations, including constructors. You don't need a second list of
imports. It does not follow chains of helper definitions or infer business
dependencies from prose.

Ownership answers “where do I find it?” It does not change which actions
run, which laws apply, or how conflicts are resolved. Moving a scenario to
a chapter does not exempt it from any law.
