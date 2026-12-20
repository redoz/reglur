"""Predictions from Recording and Concurrency in the 359-entry edition.

Each pair is the expected first cause and the token at which to report it.
None means the definition elaborates without evaluating the helper.
"""
cases = [
    ("count", 'times "two" reading', "type", '"two"'),
    ("body", "times 0 42", "type", "42"),
    ("quick", "quickly true", "type", "true"),
    ("group", "together reading", "type", "reading"),
    ("quickResult", "quickly reading", "type", "reading"),
    ("bind", "do\n  let n : String ← reading\n  pure ()", "type", "reading"),
    ("response", "do\n  let n : String ← returned\n  pure ()", "type", "returned"),
    ("notice", "do\n  let n : List Nat ← announced\n  pure ()", "type", "announced"),
    ("observer", "do\n  let _ ← see 4\n  pure ()", "type", "4"),
    ("wrongModel", "do\n  let _ ← see foreignGauge\n  pure ()", "type", "foreignGauge"),
    ("condition", 'do\n  expect "high"', "type", '"high"'),
    ("equality", 'do\n  expect (← returned) = "high"', "type", '"high"'),
    ("helper", 'expectEqual 2 "two"', "type", '"two"'),
    ("decision", "do\n  expect unknownLevel", "Decidable", "expect"),
    ("that", "expectThat unknownLevel", "Decidable", "expectThat"),
    ("repr", "expectEqual hidden hidden", "Repr", "expectEqual"),
    ("beq", "expectEqual opaqueLevel opaqueLevel", "BEq", "expectEqual"),
    ("message", "expectThat True (otherwise := 1)", "type", "1"),
    ("verdict", "verify false", "type", "false"),
    ("failure", "fail 0", "type", "0"),
    ("argument", "times (amount := 2) reading", "argument", "amount"),
    ("noRead", "do\n  let n := ← returned\n  pure ()", "syntax", "←"),
    ("missing", "do\n  expect", "syntax", "expect"),
    ("absent", "do\n  expect (← returned) = 2", None, None),
    ("empty", "together (pure ())", None, None),
    ("zero", "times 0 (fail \"high\" : Scenario Nat)", None, None),
    ("unused", "do\n  expect False", None, None),
    ("earlier", 'do\n  expect False\n  verify false', "type", "false"),
]

extras = """
def foreignGauge : Reglur.Observer String Nat where
  name := "other"
  sees s := s.length
opaque unknownLevel : Prop
structure Hidden where
  n : Nat
deriving BEq
def hidden := Hidden.mk 1
structure OpaqueLevel where
  n : Nat
deriving Repr
def opaqueLevel := OpaqueLevel.mk 1
"""
