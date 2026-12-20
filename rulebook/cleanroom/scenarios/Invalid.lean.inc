@[scenario "Wrong amount"]
def wrong : Scenario Unit := do
  grind 3
  weigh
  expect (← returned) = 6
  expect False

@[scenario "Too little"]
def tooLittle : Scenario Unit := do
  let actual ← grind 2
  expect actual > 4

@[scenario "Unmeasured"]
def unmeasured : Scenario Unit := do
  expect (← returned) = 8

@[scenario "No notice yet"]
def unread : Scenario Unit := do
  expect (← announced) = []

@[scenario "A response is not a scenario"]
def number : Nat := 8

@[scenario "Requires input"]
def parameter (count : Nat) : Scenario Unit := grind count

@[scenario "Returns an amount"]
def result : Scenario Nat := weigh

@[scenario "Nested equality"]
def nested : Scenario Unit := do
  let actual ← grind 2
  expect (actual = 7)

@[scenario "Two conditions"]
def compound : Scenario Unit := do
  let actual ← grind 2
  expect actual = 1 ∨ actual = 9

@[scenario "Failure in a loop"]
def exhausted : Scenario Unit := do
  times 4 do
    let taken ← grind 3
    expect taken = 3

structure Quantity where
  sacks : Nat
deriving DecidableEq

@[scenario "No printable values"]
def unprintable : Scenario Unit := do
  expect Quantity.mk 2 = Quantity.mk 3

@[scenario "Boolean comparison"]
def boolean : Scenario Unit := do
  expect (← see scale).grain == 7

@[scenario "Notices"]
def notices : Scenario Unit := do
  weigh
  expect (← announced) =
    ["ground"]

@[scenario "Quotation"]
def quotation : Scenario Unit := do
  expect "whole" = "ground"

@[scenario]
def missingTitle : Scenario Unit := weigh
