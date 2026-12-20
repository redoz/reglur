import Fixtures.Harbor.Return

namespace Harbor.Review
chapter "Registry"

@[evidence "Allocation includes both identity checks"]
theorem keys (r : Registry.Register) (h : Registry.allocated r) : Registry.identified r :=
  h.1.1

end Harbor.Review
