// Drives the real VendingMachine for the "vending machine" rulebook.
// The runner starts this program and talks to it over standard input and output.

using Vending.Driver;
using Vending.Driver.Rulebook;

return Driver.Serve(() => new MachineDriver());
