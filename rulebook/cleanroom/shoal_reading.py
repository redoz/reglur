"""First reading of Exploration.draw and length in the 370-entry edition."""


def draw(state, limit):
    state = (state * 6364136223846793005 + 1442695040888963407) % 2**64
    # Lean Nat.mod n 0 = n.
    return (state >> 32) % limit if limit else state >> 32, state


def examples():
    # Assume the documented nonempty and positive-total requirements are
    # enforced at declaration, even when the offending choice is not run.
    yield "zero", "Reglur.Gen.below 0", "draw"
    yield "empty", "Reglur.Gen.oneOf ([] : List Nat)", "reject"
    yield "empty weighted", "Reglur.Gen.weighted ([] : List (Nat × Reglur.Gen Nat))", "reject"
    yield "weightless", "Reglur.Gen.weighted [(0, pure 7), (0, pure 8)]", "reject"
    yield "skip", "Reglur.Gen.weighted [(0, Reglur.Gen.oneOf []), (1, pure 9)]", "reject"
    yield "singleton", "Reglur.Gen.oneOf [5]", "draw"
