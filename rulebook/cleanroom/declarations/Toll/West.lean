import Toll.Base

namespace Toll.West
chapter "West road"
attribute [evidence "A free crossing costs nothing"] Toll.Charges.zero
attribute [illustrates [Toll.Charges.paid]] Toll.Charges.crossing
end Toll.West
