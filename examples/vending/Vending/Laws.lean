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
structure Model.Sound (model : Model) : Prop where
  /-- Every coin in the machine is either the customer's credit or takings. -/
  conserved : model.coins.value = model.credit + model.takings
  /-- The machine holds coins that add up to the customer's credit. -/
  refundable : (model.coins.makeChange model.credit).isSome

/-! ## Stepping stones -/

theorem Coins.mem_handfuls {coins handful : Coins}
    : handful ∈ coins.handfuls
      ↔ handful.nickels ≤ coins.nickels ∧ handful.dimes ≤ coins.dimes
        ∧ handful.quarters ≤ coins.quarters := by
  simp only [Coins.handfuls, Coins.downFrom, List.mem_flatMap, List.mem_map, List.mem_reverse,
    List.mem_range]
  constructor
  · rintro ⟨quarters, hq, dimes, hd, nickels, hn, rfl⟩
    dsimp only
    omega
  · rintro ⟨hn, hd, hq⟩
    exact ⟨handful.quarters, by omega, handful.dimes, by omega, handful.nickels, by omega, rfl⟩

/--
Change is worth exactly what was asked for, and is made of coins the
machine has.
-/
theorem Coins.makeChange_some
    {coins change : Coins} {amount : Nat} (h : coins.makeChange amount = some change)
    : change.value = amount ∧ change.nickels ≤ coins.nickels ∧ change.dimes ≤ coins.dimes
      ∧ change.quarters ≤ coins.quarters := by
  unfold Coins.makeChange at h
  have hworth := List.find?_some h
  have hmember := List.mem_of_find?_eq_some h
  exact ⟨by simpa using hworth, Coins.mem_handfuls.mp hmember⟩

/-- An amount can be paid exactly when some handful of the coins adds up to it. -/
theorem Coins.canPay_iff {coins : Coins} {amount : Nat}
    : (coins.makeChange amount).isSome
      ↔ ∃ handful : Coins,
        handful.nickels ≤ coins.nickels ∧ handful.dimes ≤ coins.dimes
          ∧ handful.quarters ≤ coins.quarters ∧ handful.value = amount := by
  simp [Coins.makeChange, Coins.mem_handfuls, and_assoc]

theorem Coins.canPay_zero (coins : Coins) : (coins.makeChange 0).isSome :=
  Coins.canPay_iff.mpr ⟨noCoins, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl⟩

theorem Coins.value_plus (coins : Coins) (coin : Coin)
    : (coins.plus coin).value = coins.value + coin.cents := by
  cases coin <;> simp only [Coins.plus, Coins.value, Coin.cents] <;> omega

/--
If an amount could be paid, then with one more coin in the machine that
much more can be paid.
-/
theorem Coins.canPay_plus
    {coins : Coins} {amount : Nat} (coin : Coin) (h : (coins.makeChange amount).isSome)
    : ((coins.plus coin).makeChange (amount + coin.cents)).isSome := by
  rw [Coins.canPay_iff] at h ⊢
  obtain ⟨handful, hn, hd, hq, hvalue⟩ := h
  refine ⟨handful.plus coin, ?_, ?_, ?_, by rw [Coins.value_plus, hvalue]⟩
  all_goals cases coin <;> simp only [Coins.plus] <;> omega

theorem Coins.value_without
    {coins taken : Coins} (hn : taken.nickels ≤ coins.nickels) (hd : taken.dimes ≤ coins.dimes)
    (hq : taken.quarters ≤ coins.quarters)
    : (coins.without taken).value = coins.value - taken.value := by
  simp only [Coins.without, Coins.value]
  omega

theorem insert_sound (model : Model) (coin : Coin) (h : model.Sound)
    : (model.insert coin).model.Sound := by
  unfold Model.insert
  split
  · exact h
  · exact ⟨by simp [Coins.value_plus, h.conserved]; omega, Coins.canPay_plus coin h.refundable⟩

theorem select_sound (model : Model) (slot : Nat) (h : model.Sound)
    : (model.select slot).model.Sound := by
  have hconserved := h.conserved
  unfold Model.select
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

theorem cancel_sound (model : Model) (h : model.Sound) : model.cancel.model.Sound := by
  have hconserved := h.conserved
  unfold Model.cancel
  split
  · exact h
  · next refund hrefund =>
      obtain ⟨hvalue, hn, hd, hq⟩ := Coins.makeChange_some hrefund
      refine ⟨?_, Coins.canPay_zero _⟩
      simp [Coins.value_without hn hd hq]
      omega

theorem restock_sound (model : Model) (slot count : Nat) (h : model.Sound)
    : (model.restock slot count).model.Sound := by
  unfold Model.restock
  split
  · exact h
  split
  · exact h
  · exact ⟨h.conserved, h.refundable⟩

theorem collectCoins_sound (model : Model) (h : model.Sound) : model.collectCoins.model.Sound := by
  unfold Model.collectCoins
  split
  · exact h
  · next hcredit =>
      have hnone : model.credit = 0 := by omega
      exact
        ⟨by simp [noCoins, Coins.value, hnone], by simpa [hnone] using Coins.canPay_zero noCoins⟩

/-! ## The laws -/

/-- A new machine is sound. -/
theorem fresh_sound : Model.fresh.Sound := ⟨rfl, Coins.canPay_zero _⟩

/--
No action can turn a sound machine into a broken one. So every coin in the
machine is always either the customer's credit or takings.
-/
theorem stays_sound (model : Model) (action : Action) (h : model.Sound)
    : (perform model action).model.Sound := by
  cases action with
  | insert coin => exact insert_sound model coin h
  | select slot => exact select_sound model slot h
  | cancel => exact cancel_sound model h
  | restock slot count => exact restock_sound model slot count h
  | collectCoins => exact collectCoins_sound model h

/--
Whatever is done to a new machine, and however much of it, the machine
stays sound. This holds at every step of every scenario.
-/
theorem always_sound (actions : List Action) : (Reglur.after perform Model.fresh actions).Sound :=
  Reglur.always fresh_sound stays_sound actions

/-- A refused action changes nothing at all. -/
theorem refused_changes_nothing
    (model : Model) (action : Action) (reason : Refusal)
    (h : (perform model action).returned = .refused reason)
    : (perform model action).model = model := by
  cases action
  all_goals
    simp only [perform, Model.insert, Model.select, Model.cancel, Model.restock, Model.collectCoins,
        refuse]
      at h ⊢
  all_goals repeat' split
  all_goals simp_all

/-- A refused action announces nothing. -/
theorem refused_announces_nothing
    (model : Model) (action : Action) (reason : Refusal)
    (h : (perform model action).returned = .refused reason)
    : (perform model action).announced = [] := by
  cases action
  all_goals
    simp only [perform, Model.insert, Model.select, Model.cancel, Model.restock, Model.collectCoins,
        refuse]
      at h ⊢
  all_goals repeat' split
  all_goals simp_all

/--
A sound machine never refuses to give the credit back, and gives back
exactly the credit.
-/
theorem cancel_never_refuses (model : Model) (h : model.Sound)
    : ∃ refund, model.cancel.returned = .refunded refund ∧ refund.value = model.credit := by
  have hcan := h.refundable
  unfold Model.cancel
  split
  · next hnone => simp [hnone] at hcan
  · next refund hrefund => exact ⟨refund, rfl, (Coins.makeChange_some hrefund).1⟩

/-- The change from a sale and the price add up to the credit. -/
theorem change_is_exact
    (model : Model) (slot : Nat) (change : Coins)
    (h : (model.select slot).returned = .vended change)
    : change.value + priceOf slot = model.credit := by
  unfold Model.select at h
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
