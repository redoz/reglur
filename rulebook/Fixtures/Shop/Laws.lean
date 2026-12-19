import Fixtures.Shop.Validation

namespace ShopFixture

open Lean

/-- These checks use the answers we observed, never the rulebook's prediction. -/
def law (title : String) (holds : Snapshot → Verdicts → Bool) : Reglur.Law :=
  (Reglur.Law.ofCheck title fun seen => do
    let some action := seen.action | return none
    let shop ← (← action.getObjVal? "validate").getObjValAs? Snapshot "shop"
    return some (holds shop (← fromJson? seen.returned)))

def validationLaws : List Reglur.Law := [
  law "the derived laws agree with snapshot validity" fun _ answer =>
    answer.violations.isEmpty == answer.oneToTwenty,
  law "a repeated identity invalidates the snapshot" fun shop answer =>
    !answer.keysOnly || (shop.orders.Nodup && (shop.lines.map (·.id)).Nodup),
  law "unrestricted relationships impose no extra conditions" fun _ answer =>
    answer.unrestricted == answer.keysOnly,
  law "adding relationship bounds cannot repair an invalid snapshot" fun _ answer =>
    (!answer.oneToTwenty || answer.everyLineHasAnOrder) &&
    (!answer.everyLineHasAnOrder || answer.keysOnly),
  law "reversing either collection preserves validity" fun _ answer =>
    answer.ordersReversed == answer.oneToTwenty && answer.linesReversed == answer.oneToTwenty,
  law "changing prices cannot affect a relationship based on order numbers" fun _ answer =>
    answer.pricesChanged == answer.oneToTwenty,
  law "every accepted line names an existing order when ownership is required" fun shop answer =>
    !answer.everyLineHasAnOrder || shop.lines.all fun line => shop.orders.contains line.orderNumber,
  law "even an order with no matching lines is subject to the minimum" fun shop answer =>
    !answer.oneToTwenty || shop.orders.all fun order =>
      shop.lines.any (·.orderNumber == order),
  law "no order may have more than twenty lines under the tighter bounds" fun shop answer =>
    !answer.oneToTwenty || shop.orders.all fun order =>
      shop.lines.countP (·.orderNumber == order) ≤ 20
]

end ShopFixture
