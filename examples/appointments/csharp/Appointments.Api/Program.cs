using System.Globalization;
using System.Text.Json;
using Appointments.Api.Booking;

var builder = WebApplication.CreateBuilder(args);
builder.Services.AddSingleton<Practice>();

var app = builder.Build();

app.MapPost("/calendars", (Practice practice) =>
{
    var calendar = practice.CreateCalendar();
    return Results.Json(new IdResponse(calendar.Id), statusCode: StatusCodes.Status201Created);
});

app.MapGet("/calendars/{calendarId}/openings", (string calendarId, HttpRequest request, Practice practice) =>
{
    if (!practice.TryGetCalendar(calendarId, out var calendar)) return Http.UnknownCalendar();

    if (!Http.TryQueryInteger(request, "day", required: true, out var day) ||
        !Http.TryQueryInteger(request, "duration", required: true, out var duration) ||
        !Http.TryQueryInteger(request, "notBefore", required: false, out var notBefore))
        return Http.Malformed();

    var refusal = calendar.Search(day, duration, notBefore, out var openings);
    return refusal is null ? Results.Json(openings) : Http.Refused(refusal);
});

app.MapPost("/calendars/{calendarId}/bookings", async (string calendarId, HttpRequest request, Practice practice) =>
{
    if (!Http.TryCustomer(request, out var customer)) return Http.Unauthenticated();
    if (!practice.TryGetCalendar(calendarId, out var calendar)) return Http.UnknownCalendar();

    using var body = await Http.ReadJsonObject(request);
    if (body is null ||
        !Http.TryInteger(body, "day", out var day) ||
        !Http.TryInteger(body, "start", out var start) ||
        !Http.TryInteger(body, "duration", out var duration))
        return Http.Malformed();

    var refusal = calendar.Book(customer, new Slot(day, start, duration), out var bookingId);
    return refusal is null
        ? Results.Json(new IdResponse(bookingId), statusCode: StatusCodes.Status201Created)
        : Http.Refused(refusal);
});

app.MapDelete("/calendars/{calendarId}/bookings/{bookingId}", (string calendarId, string bookingId, HttpRequest request, Practice practice) =>
{
    if (!Http.TryCustomer(request, out var customer)) return Http.Unauthenticated();
    if (!practice.TryGetCalendar(calendarId, out var calendar)) return Http.UnknownCalendar();

    var refusal = calendar.Cancel(customer, bookingId);
    return refusal is null ? Results.NoContent() : Http.Refused(refusal);
});

app.MapGet("/calendars/{calendarId}/bookings", (string calendarId, Practice practice) =>
    practice.TryGetCalendar(calendarId, out var calendar) ? Results.Json(calendar.Bookings()) : Http.UnknownCalendar());

app.MapGet("/calendars/{calendarId}/front-desk", (string calendarId, Practice practice) =>
    practice.TryGetCalendar(calendarId, out var calendar) ? Results.Json(calendar.FrontDesk()) : Http.UnknownCalendar());

app.MapGet("/calendars/{calendarId}/outbox", (string calendarId, Practice practice) =>
    practice.TryGetCalendar(calendarId, out var calendar) ? Results.Json(calendar.Outbox()) : Http.UnknownCalendar());

app.MapPost("/calendars/{calendarId}/clock/advance", async (string calendarId, HttpRequest request, Practice practice) =>
{
    if (!practice.TryGetCalendar(calendarId, out var calendar)) return Http.UnknownCalendar();

    using var body = await Http.ReadJsonObject(request);
    if (body is null || !Http.TryInteger(body, "minutes", out var minutes) || minutes < 0)
        return Http.Malformed();

    return calendar.Advance(minutes) is null ? Results.NoContent() : Http.Malformed();
});

app.Run();

internal sealed record IdResponse(string Id);

internal sealed record ReasonResponse(string Reason);

internal static class Http
{
    public static IResult UnknownCalendar() =>
        Results.Json(new ReasonResponse("unknownCalendar"), statusCode: StatusCodes.Status404NotFound);

    public static IResult Malformed() =>
        Results.Json(new ReasonResponse("malformed"), statusCode: StatusCodes.Status400BadRequest);

    public static IResult Unauthenticated() =>
        Results.Json(new ReasonResponse("missingCustomer"), statusCode: StatusCodes.Status401Unauthorized);

    public static IResult Refused(string reason) =>
        Results.Json(new ReasonResponse(reason), statusCode: reason switch
        {
            Refusal.Taken or Refusal.AlreadyStarted => StatusCodes.Status409Conflict,
            Refusal.UnknownBooking => StatusCodes.Status404NotFound,
            Refusal.NotYours => StatusCodes.Status403Forbidden,
            _ => StatusCodes.Status422UnprocessableEntity,
        });

    public static bool TryCustomer(HttpRequest request, out string customer)
    {
        customer = request.Headers["X-Customer"].ToString();
        return customer.Length > 0;
    }

    /// <summary>Reads an integer query parameter. An absent optional parameter reads as 0.</summary>
    public static bool TryQueryInteger(HttpRequest request, string name, bool required, out long value)
    {
        value = 0;
        var values = request.Query[name];
        if (values.Count == 0) return !required;
        return values.Count == 1 &&
               long.TryParse(values[0], NumberStyles.AllowLeadingSign, CultureInfo.InvariantCulture, out value);
    }

    /// <summary>Reads the request body as a JSON object; null when it is not one.</summary>
    public static async Task<JsonDocument?> ReadJsonObject(HttpRequest request)
    {
        JsonDocument document;
        try
        {
            document = await JsonDocument.ParseAsync(request.Body, cancellationToken: request.HttpContext.RequestAborted);
        }
        catch (JsonException)
        {
            return null;
        }

        if (document.RootElement.ValueKind == JsonValueKind.Object) return document;
        document.Dispose();
        return null;
    }

    public static bool TryInteger(JsonDocument body, string name, out long value)
    {
        value = 0;
        return body.RootElement.TryGetProperty(name, out var property) &&
               property.ValueKind == JsonValueKind.Number &&
               property.TryGetInt64(out value);
    }
}
