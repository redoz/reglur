// Drives the appointments API for the "appointments" rulebook, over HTTP.
// The runner starts this program and talks to it over standard input and output.
// The API is already running somewhere, and other runs may be using it at the same time.
//
//     Appointments.Driver http://localhost:5199

using Appointments.Driver;
using Appointments.Driver.Rulebook;

if (args is not [var address] || !Uri.TryCreate(address, UriKind.Absolute, out var server))
{
    Console.Error.WriteLine("usage: Appointments.Driver URL-OF-THE-API");
    return 2;
}

return Driver.Serve(run => new CalendarDriver(server, run));