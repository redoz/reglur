# Shop validation fixture

Start with [domain validation](Shop/Validation.lean). What should
Reglur say about an order with no lines? What about a shop with no orders?
An order needs one to twenty lines, but a shop need not have any orders.
The first snapshot fails and the second passes.

The subject here is Reglur's validator. Orders are the example we put
through it. We ask about the same snapshot with different requirements:
keys alone, an unrestricted relationship, a required owner for each line,
then a minimum and maximum for each order too.

## Run it

From `rulebook/`, `./run.ps1` builds both programs and checks the rules,
the real validator, and a deliberately faulty driver. To run the ordinary
checks by hand:

```sh
lake build
lake exe shop laws
lake exe shop run .lake/build/bin/shopDriver
lake exe shop laws .lake/build/bin/shopDriver
```

On Windows add `.exe` to the driver path.

## What counts as evidence?

- The [rules and scenarios](Shop/Validation.lean) determine the expected responses
  using ordinary lists. They do not call the validator. Five written stories
  and 150 seeded examples exercise both sides of the bounds.
- The [driver](Shop/Driver.lean) is a separate Lean program. It imports the
  [wire types](Shop/Domain.lean), not the rules. It calls the actual
  `domain_valid%` expressions and reports the verdicts, including after
  reversing each collection and changing prices.
- The [outside laws](Shop/Laws.lean) check the actual responses
  directly. For instance, imposing more bounds cannot repair a snapshot
  with duplicate identities.
- Lean checks two proofs in the driver for **every** shop: the unrestricted
  relationship adds nothing to key checks, and the tighter relationship
  implies the required owner for each line. These proofs do not use the runner.
- The negative check substitutes the weaker relationship for the tighter
  one and demands a failure on the twenty-first line. A crash or timeout
  does not count.

For the next capability, start with the promise and a failing example.
Determine the expected response independently of the code being checked. Retain the
[direct Lean tests](../../tests/ReglurTests/) too: a mistake in the runner
could otherwise hide a mistake in the system it is checking.
