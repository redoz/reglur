import Fixtures.Shop.Laws

namespace ShopFixture

declare_rulebook "Shop fixture" where
  laws := validationLaws
  pickAction := pickSnapshot
  randomScenarios := 150
  shortest := 1
  longest := 2

end ShopFixture

def main (args : List String) : IO UInt32 :=
  ShopFixture.rulebook.main args
