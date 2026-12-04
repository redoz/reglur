import Reglur
import Vending.Rules

/-!
# Things that must always be true

The scenarios in `Scenarios.lean` check particular situations. The statements
here are about every possible machine and every possible action, and each one
comes with a proof that Lean has checked. A statement without a finished proof
would be marked `sorry`, and the build would warn about it.

The statements to read are the ones under "The laws". The ones under "Stepping
stones" exist only to make those proofs go through.
-/

namespace Vending

/-! ## What "sound" means -/

/-- A machine whose money adds up. -/
structure World.Sound (world : World) : Prop where
  /-- Every coin in the machine is either the customer's credit or takings. -/
  conserved : world.coins.value = world.credit + world.takings
  /-- The machine holds coins that add up to the customer's credit. -/
  refundable : (world.coins.makeChange world.credit).isSome

/-! ## Stepping stones -/

theorem Coins.mem_handfuls {coins handful : Coins} :
    handful ∈ coins.handfuls ↔
      handful.nickels ≤ coins.nickels ∧ handful.dimes ≤ coins.dimes
        ∧ handful.quarters ≤ coins.quarters := by
  simp only [Coins.handfuls, Coins.downFrom, List.mem_flatMap, List.mem_map, List.mem_reverse,
    List.mem_range]
  constructor
  · rintro ⟨quarters, hq, dimes, hd, nickels, hn, rfl⟩
    dsimp only
    omega
  · rintro ⟨hn, hd, hq⟩
    exact ⟨handful.quarters, by omega, handful.dimes, by omega, handful.nickels, by omega, rfl⟩

/-- Change is worth exactly what was asked for, and is made of coins the
machine has. -/
theorem Coins.makeChange_some {coins change : Coins} {amount : Nat}
    (h : coins.makeChange amount = some change) :
    change.value = amount ∧ change.nickels ≤ coins.nickels ∧ change.dimes ≤ coins.dimes
      ∧ change.quarters ≤ coins.quarters := by
  unfold Coins.makeChange at h
  have hworth := List.find?_some h
  have hmember := List.mem_of_find?_eq_some h
  exact ⟨by simpa using hworth, Coins.mem_handfuls.mp hmember⟩

/-- An amount can be paid exactly when some handful of the coins adds up to it. -/
theorem Coins.canPay_iff {coins : Coins} {amount : Nat} :
    (coins.makeChange amount).isSome ↔
      ∃ handful : Coins, handful.nickels ≤ coins.nickels ∧ handful.dimes ≤ coins.dimes
        ∧ handful.quarters ≤ coins.quarters ∧ handful.value = amount := by
  simp [Coins.makeChange, Coins.mem_handfuls, and_assoc]

theorem Coins.canPay_zero (coins : Coins) : (coins.makeChange 0).isSome :=
  Coins.canPay_iff.mpr ⟨noCoins, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl⟩

theorem Coins.value_plus (coins : Coins) (coin : Coin) :
    (coins.plus coin).value = coins.value + coin.cents := by
  cases coin <;> simp only [Coins.plus, Coins.value, Coin.cents] <;> omega

/-- If an amount could be paid, then with one more coin in the machine that
much more can be paid. -/
theorem Coins.canPay_plus {coins : Coins} {amount : Nat} (coin : Coin)
    (h : (coins.makeChange amount).isSome) :
    ((coins.plus coin).makeChange (amount + coin.cents)).isSome := by
  rw [Coins.canPay_iff] at h ⊢
  obtain ⟨handful, hn, hd, hq, hvalue⟩ := h
  refine ⟨handful.plus coin, ?_, ?_, ?_, by rw [Coins.value_plus, hvalue]⟩
  all_goals cases coin <;> simp only [Coins.plus] <;> omega

theorem Coins.value_without {coins taken : Coins} (hn : taken.nickels ≤ coins.nickels)
    (hd : taken.dimes ≤ coins.dimes) (hq : taken.quarters ≤ coins.quarters) :
    (coins.without taken).value = coins.value - taken.value := by
  simp only [Coins.without, Coins.value]
  omega

theorem insert_sound (world : World) (coin : Coin) (h : world.Sound) :
    (world.insert coin).world.Sound := by
  unfold World.insert
  split
  · exact h
  · exact ⟨by simp [Coins.value_plus, h.conserved]; omega, Coins.canPay_plus coin h.refundable⟩

theorem select_sound (world : World) (slot : Nat) (h : world.Sound) :
    (world.select slot).world.Sound := by
  have hconserved := h.conserved
  unfold World.select
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h
  · next change hchange =>
    obtain ⟨hvalue, hn, hd, hq⟩ := Coins.makeChange_some hchange
    refine ⟨?_, Coins.canPay_zero _⟩
    simp [Coins.value_without hn hd hq]
    omega

theorem cancel_sound (world : World) (h : world.Sound) : world.cancel.world.Sound := by
  have hconserved := h.conserved
  unfold World.cancel
  split
  · exact h
  · next refund hrefund =>
    obtain ⟨hvalue, hn, hd, hq⟩ := Coins.makeChange_some hrefund
    refine ⟨?_, Coins.canPay_zero _⟩
    simp [Coins.value_without hn hd hq]
    omega

theorem restock_sound (world : World) (slot count : Nat) (h : world.Sound) :
    (world.restock slot count).world.Sound := by
  unfold World.restock
  split
  · exact h
  split
  · exact h
  · exact ⟨h.conserved, h.refundable⟩

theorem collectCoins_sound (world : World) (h : world.Sound) :
    world.collectCoins.world.Sound := by
  unfold World.collectCoins
  split
  · exact h
  · next hcredit =>
    have hnone : world.credit = 0 := by omega
    exact ⟨by simp [noCoins, Coins.value, hnone], by simpa [hnone] using Coins.canPay_zero noCoins⟩

/-! ## The laws -/

/-- A new machine is sound. -/
theorem fresh_sound : World.fresh.Sound :=
  ⟨rfl, Coins.canPay_zero _⟩

/-- No action can turn a sound machine into a broken one. So every coin in the
machine is always either the customer's credit or takings. -/
theorem stays_sound (world : World) (action : Action) (h : world.Sound) :
    (perform world action).world.Sound := by
  cases action with
  | insert coin => exact insert_sound world coin h
  | select slot => exact select_sound world slot h
  | cancel => exact cancel_sound world h
  | restock slot count => exact restock_sound world slot count h
  | collectCoins => exact collectCoins_sound world h

/-- Whatever is done to a new machine, and however much of it, the machine
stays sound. This holds at every step of every scenario. -/
theorem always_sound (actions : List Action) :
    (Reglur.after perform World.fresh actions).Sound :=
  Reglur.always fresh_sound stays_sound actions

/-- A refused action changes nothing at all. -/
theorem refused_changes_nothing (world : World) (action : Action) (reason : Refusal)
    (h : (perform world action).returned = .refused reason) :
    (perform world action).world = world := by
  cases action
  all_goals simp only [perform, World.insert, World.select, World.cancel, World.restock,
    World.collectCoins, refuse] at h ⊢
  all_goals repeat' split
  all_goals simp_all

/-- A refused action announces nothing. -/
theorem refused_announces_nothing (world : World) (action : Action) (reason : Refusal)
    (h : (perform world action).returned = .refused reason) :
    (perform world action).announced = [] := by
  cases action
  all_goals simp only [perform, World.insert, World.select, World.cancel, World.restock,
    World.collectCoins, refuse] at h ⊢
  all_goals repeat' split
  all_goals simp_all

/-- A sound machine never refuses to give the credit back, and gives back
exactly the credit. -/
theorem cancel_never_refuses (world : World) (h : world.Sound) :
    ∃ refund, world.cancel.returned = .refunded refund ∧ refund.value = world.credit := by
  have hcan := h.refundable
  unfold World.cancel
  split
  · next hnone => simp [hnone] at hcan
  · next refund hrefund => exact ⟨refund, rfl, (Coins.makeChange_some hrefund).1⟩

/-- The change from a sale and the price add up to the credit. -/
theorem change_is_exact (world : World) (slot : Nat) (change : Coins)
    (h : (world.select slot).returned = .vended change) :
    change.value + priceOf slot = world.credit := by
  unfold World.select at h
  split at h
  · simp [refuse] at h
  split at h
  · simp [refuse] at h
  split at h
  · simp [refuse] at h
  split at h
  · simp [refuse] at h
  · next given hgiven =>
    simp only [Returned.vended.injEq] at h
    subst h
    have hvalue := (Coins.makeChange_some hgiven).1
    omega

end Vending
