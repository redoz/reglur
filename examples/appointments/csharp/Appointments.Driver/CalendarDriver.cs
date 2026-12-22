using System.Net;
using System.Net.Http.Json;
using System.Text.Json.Nodes;
using Reglur.Driver;

namespace Appointments.Driver;

/// <summary>
/// Carries out the rulebook's actions on the appointments API, over HTTP, and reports what the
/// rulebook's observers see. The API is shared: each run makes a calendar of its own. Its
/// customers' names arrive already marked with the run, so no other run uses them, and are passed
/// on as they are. Types written <c>Rulebook.X</c> are the rulebook's, generated from its
/// vocabulary.
/// </summary>
internal sealed class CalendarDriver : Rulebook.Driver
{
    // One set of connections for every run this program drives.
    private static readonly SocketsHttpHandler Connections = new();

    private readonly HttpClient _http;
    private readonly Run _run;
    private readonly string _calendar;

    // Steps taken together call the methods below from several threads at once. The requests to
    // the API go out side by side; only the look at the outbox afterwards is done one at a time.
    private readonly Lock _outbox = new();
    private int _noticesSeen;

    public CalendarDriver(Uri server, Run run)
    {
        _run = run;
        _http = new HttpClient(Connections, disposeHandler: false) { BaseAddress = server };
        // Not something the API asks for. It is there to be found in the API's logs.
        _http.DefaultRequestHeaders.Add("X-Run", run.Id);

        var (status, created) = Call(HttpMethod.Post, "calendars");
        _calendar = status == HttpStatusCode.Created
            ? Text(created, "id")
            : throw new InvalidOperationException($"Could not make a calendar: {(int)status} {created?.ToJsonString()}");
    }

    protected override Rulebook.Returned Search(int day, int duration, int notBefore)
    {
        var (status, body) = Call(HttpMethod.Get, $"{Calendar_}/openings?day={day}&duration={duration}&notBefore={notBefore}");
        return Report(status == HttpStatusCode.OK
            ? new Rulebook.Returned.Offered([.. List(body).Select(SlotOf)])
            : Refused(status, body));
    }

    protected override Rulebook.Returned Book(string @as, Rulebook.Slot slot)
    {
        var request = new JsonObject { ["day"] = slot.Day, ["start"] = slot.Start, ["duration"] = slot.Duration };
        var (status, body) = Call(HttpMethod.Post, $"{Calendar_}/bookings", request, customer: @as);
        return Report(status == HttpStatusCode.Created
            ? new Rulebook.Returned.Booked(Text(body, "id"))
            : Refused(status, body));
    }

    protected override Rulebook.Returned Cancel(string @as, string number)
    {
        // A number the API never gave out arrives as text such as "?booking-7", and is asked about like any other.
        var (status, body) = Call(
            HttpMethod.Delete, $"{Calendar_}/bookings/{Uri.EscapeDataString(number)}", customer: @as);
        return Report(status == HttpStatusCode.NoContent
            ? new Rulebook.Returned.Cancelled()
            : Refused(status, body));
    }

    protected override Rulebook.Returned Wait(int minutes)
    {
        var (status, body) = Call(
            HttpMethod.Post, $"{Calendar_}/clock/advance", new JsonObject { ["minutes"] = minutes });
        return Report(status == HttpStatusCode.NoContent
            ? new Rulebook.Returned.Waited()
            : Refused(status, body));
    }

    protected override Rulebook.Calendar Calendar()
    {
        var bookings = List(Expect(HttpStatusCode.OK, HttpMethod.Get, $"{Calendar_}/bookings"));
        return new([.. bookings.Select(booking => new Rulebook.Booking(
            Text(booking, "id"), Text(booking, "customer"), SlotOf(booking?["slot"])))]);
    }

    protected override Rulebook.FrontDesk FrontDesk()
    {
        var desk = Expect(HttpStatusCode.OK, HttpMethod.Get, $"{Calendar_}/front-desk");
        return new(
            Number(desk, "day"), Number(desk, "time"), Number(desk, "bookings"), Number(desk, "bookedMinutes"),
            desk?["nextOpening"] is { } opening ? opening.GetValue<int>() : null);
    }

    private string Calendar_ => $"calendars/{Uri.EscapeDataString(_calendar)}";

    /// <summary>Passes on whatever the API has sent out since the last look, then hands back the result.</summary>
    private Rulebook.Returned Report(Rulebook.Returned returned)
    {
        using var alone = _outbox.EnterScope();
        var notices = List(Expect(HttpStatusCode.OK, HttpMethod.Get, $"{Calendar_}/outbox"));
        foreach (var notice in notices.Skip(_noticesSeen))
        {
            var (booking, customer) = (Text(notice, "bookingId"), Text(notice, "customer"));
            Announce(Text(notice, "kind") switch
            {
                "confirmation" => new Rulebook.Notice.ConfirmationSent(booking, customer),
                "cancellation" => new Rulebook.Notice.CancellationSent(booking, customer),
                "reminder" => new Rulebook.Notice.ReminderSent(booking, customer),
                var kind => throw new InvalidOperationException($"The rulebook has no notice '{kind}'."),
            });
        }

        _noticesSeen = notices.Count;
        return returned;
    }

    private static Rulebook.Returned Refused(HttpStatusCode status, JsonNode? body) =>
        body?["reason"] is null
            ? throw new InvalidOperationException($"The API answered {(int)status} without a reason: {body?.ToJsonString()}")
            : new Rulebook.Returned.Refused(Text(body, "reason") switch
            {
                "invalidDuration" => Rulebook.Refusal.InvalidDuration,
                "offTheGrid" => Rulebook.Refusal.OffTheGrid,
                "outsideHours" => Rulebook.Refusal.OutsideHours,
                "inThePast" => Rulebook.Refusal.InThePast,
                "taken" => Rulebook.Refusal.Taken,
                "unknownBooking" => Rulebook.Refusal.UnknownBooking,
                "notYours" => Rulebook.Refusal.NotYours,
                "alreadyStarted" => Rulebook.Refusal.AlreadyStarted,
                var reason => throw new InvalidOperationException($"The rulebook has no refusal '{reason}' ({(int)status})."),
            });

    private static Rulebook.Slot SlotOf(JsonNode? slot) =>
        new(Number(slot, "day"), Number(slot, "start"), Number(slot, "duration"));

    private JsonNode? Expect(HttpStatusCode expected, HttpMethod method, string path)
    {
        var (status, body) = Call(method, path);
        return status == expected
            ? body
            : throw new InvalidOperationException($"{method} {path} answered {(int)status}: {body?.ToJsonString()}");
    }

    private (HttpStatusCode Status, JsonNode? Body) Call(
        HttpMethod method, string path, JsonNode? body = null, string? customer = null)
    {
        using var request = new HttpRequestMessage(method, path);
        if (body is not null)
        {
            request.Content = JsonContent.Create(body);
        }

        if (customer is not null)
        {
            request.Headers.Add("X-Customer", customer);
        }

        using var response = _http.Send(request, Cancellation);
        using var reader = new StreamReader(response.Content.ReadAsStream());
        var text = reader.ReadToEnd();
        return (response.StatusCode, text.Length == 0 ? null : JsonNode.Parse(text));
    }

    private static JsonArray List(JsonNode? node) =>
        node as JsonArray ?? throw new InvalidOperationException($"Expected a list, got {node?.ToJsonString() ?? "nothing"}.");

    private static string Text(JsonNode? node, string name) =>
        node?[name]?.GetValue<string>() ?? throw new InvalidOperationException($"Expected a '{name}' in {node?.ToJsonString() ?? "nothing"}.");

    private static int Number(JsonNode? node, string name) =>
        node?[name]?.GetValue<int>() ?? throw new InvalidOperationException($"Expected a '{name}' in {node?.ToJsonString() ?? "nothing"}.");
}