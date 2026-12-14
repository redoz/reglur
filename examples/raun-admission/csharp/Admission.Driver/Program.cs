// Drives Raun's run loop for the "admission" rulebook.
// The runner starts this program and talks to it over standard input and output.

using Admission.Driver;
using Admission.Driver.Rulebook;

return Driver.Serve(_ => new LoopDriver());