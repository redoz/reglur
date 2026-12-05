using System.Collections.Concurrent;
using System.Diagnostics.CodeAnalysis;
using System.Security.Cryptography;

namespace Appointments.Api.Booking;

/// <summary>
/// Issues ids that are unique for the lifetime of the server. Each id is a fixed-width
/// random part (so ids cannot be guessed or enumerated) followed by a server-wide sequence
/// number (so no id is ever issued twice).
/// </summary>
public sealed class IdGenerator
{
    private long _sequence;

    public string NextBookingId() => Next("bk_");

    public string NextCalendarId() => Next("cal_");

    private string Next(string prefix)
    {
        var sequence = Interlocked.Increment(ref _sequence);
        var random = Convert.ToHexStringLower(RandomNumberGenerator.GetBytes(6));
        return $"{prefix}{random}{sequence:x6}";
    }
}

/// <summary>All calendars on this server.</summary>
public sealed class Practice
{
    private readonly ConcurrentDictionary<string, Calendar> _calendars = new(StringComparer.Ordinal);
    private readonly IdGenerator _ids = new();

    public Calendar CreateCalendar()
    {
        var calendar = new Calendar(_ids.NextCalendarId(), _ids);
        _calendars[calendar.Id] = calendar;
        return calendar;
    }

    public bool TryGetCalendar(string id, [NotNullWhen(true)] out Calendar? calendar) =>
        _calendars.TryGetValue(id, out calendar);
}
