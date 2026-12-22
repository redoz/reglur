namespace Appointments.Api.Booking;

/// <summary>
/// One practitioner's calendar: its clock, its bookings and the notices it has sent.
/// Every public member is atomic; all state is guarded by a single lock per calendar,
/// so different calendars never contend with each other.
/// </summary>
public sealed class Calendar
{
    private sealed record Entry(string Id, string Customer, Slot Slot, Int128 StartsAt);

    private readonly object _gate = new();
    private readonly IdGenerator _ids;
    private readonly Dictionary<string, Entry> _byId = new(StringComparer.Ordinal);
    private readonly Dictionary<long, List<Entry>> _byDay = new();
    private readonly List<Notice> _outbox = new();
    private long _bookedMinutes;

    /// <summary>Minutes since midnight of day 0.</summary>
    private long _now = Rules.InitialClock;

    public Calendar(string id, IdGenerator ids)
    {
        Id = id;
        _ids = ids;
    }

    public string Id { get; }

    /// <summary>The earliest openings (at most three) of the given duration on the given day.</summary>
    /// <returns>A refusal reason, or null when <paramref name="openings"/> holds the answer.</returns>
    public string? Search(long day, long duration, long notBefore, out IReadOnlyList<Slot> openings)
    {
        openings = Array.Empty<Slot>();
        if (!Rules.IsValidDuration(duration)) return Refusal.InvalidDuration;

        var found = new List<Slot>(Rules.MaxOffers);
        lock (_gate)
        {
            var first = Math.Max(Rules.Opens, RoundUpToQuarter(Math.Min(notBefore, Rules.Closes)));
            for (var start = first; start + duration <= Rules.Closes && found.Count < Rules.MaxOffers; start += Rules.Quarter)
            {
                var slot = new Slot(day, start, duration);
                if (StartsAt(slot) >= _now && IsFree(slot)) found.Add(slot);
            }
        }

        openings = found;
        return null;
    }

    /// <returns>A refusal reason, or null when the booking was made and <paramref name="bookingId"/> is set.</returns>
    public string? Book(string customer, Slot slot, out string bookingId)
    {
        bookingId = "";
        if (!Rules.IsValidDuration(slot.Duration)) return Refusal.InvalidDuration;
        if (slot.Start % Rules.Quarter != 0) return Refusal.OffTheGrid;
        if (slot.Start < Rules.Opens || slot.Start + slot.Duration > Rules.Closes) return Refusal.OutsideHours;

        var startsAt = StartsAt(slot);
        lock (_gate)
        {
            if (startsAt < _now) return Refusal.InThePast;
            if (!IsFree(slot)) return Refusal.Taken;

            var entry = new Entry(_ids.NextBookingId(), customer, slot, startsAt);
            _byId.Add(entry.Id, entry);
            if (!_byDay.TryGetValue(slot.Day, out var sameDay)) _byDay[slot.Day] = sameDay = new List<Entry>();
            sameDay.Add(entry);
            _bookedMinutes += slot.Duration;
            _outbox.Add(new Notice(NoticeKind.Confirmation, entry.Id, customer));
            bookingId = entry.Id;
            return null;
        }
    }

    /// <returns>A refusal reason, or null when the booking was cancelled.</returns>
    public string? Cancel(string customer, string bookingId)
    {
        lock (_gate)
        {
            if (!_byId.TryGetValue(bookingId, out var entry)) return Refusal.UnknownBooking;
            if (!string.Equals(entry.Customer, customer, StringComparison.Ordinal)) return Refusal.NotYours;
            if (_now >= entry.StartsAt) return Refusal.AlreadyStarted;

            _byId.Remove(bookingId);
            var sameDay = _byDay[entry.Slot.Day];
            sameDay.Remove(entry);
            if (sameDay.Count == 0) _byDay.Remove(entry.Slot.Day);
            _bookedMinutes -= entry.Slot.Duration;
            _outbox.Add(new Notice(NoticeKind.Cancellation, entry.Id, entry.Customer));
            return null;
        }
    }

    /// <summary>
    /// Moves the clock forward and sends the reminders whose moment the clock reaches:
    /// those due strictly after the old reading and at or before the new one. A booking
    /// made at or after its due moment therefore never gets a reminder.
    /// </summary>
    /// <returns>A refusal reason, or null when the clock was moved.</returns>
    public string? Advance(long minutes)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(minutes);
        lock (_gate)
        {
            if (minutes > long.MaxValue - _now) return Refusal.ClockOverflow;
            var from = _now;
            var to = _now + minutes;
            _now = to;
            if (to == from) return null;

            var due = _byId.Values
                .Where(e => e.StartsAt - Rules.ReminderLead > from && e.StartsAt - Rules.ReminderLead <= to)
                .OrderBy(e => e.StartsAt);
            foreach (var entry in due)
                _outbox.Add(new Notice(NoticeKind.Reminder, entry.Id, entry.Customer));
            return null;
        }
    }

    public IReadOnlyList<BookingView> Bookings()
    {
        lock (_gate)
        {
            return _byId.Values
                .OrderBy(e => e.StartsAt)
                .Select(e => new BookingView(e.Id, e.Customer, e.Slot))
                .ToArray();
        }
    }

    public IReadOnlyList<Notice> Outbox()
    {
        lock (_gate) return _outbox.ToArray();
    }

    public FrontDesk FrontDesk()
    {
        lock (_gate)
        {
            var day = _now / Rules.MinutesPerDay;
            var time = _now % Rules.MinutesPerDay;

            long? next = null;
            for (var start = Math.Max(Rules.Opens, RoundUpToQuarter(time)); start + Rules.Quarter <= Rules.Closes; start += Rules.Quarter)
            {
                if (!IsFree(new Slot(day, start, Rules.Quarter))) continue;
                next = start;
                break;
            }

            return new FrontDesk(day, time, _byId.Count, _bookedMinutes, next);
        }
    }

    private static Int128 StartsAt(Slot slot) => (Int128)slot.Day * Rules.MinutesPerDay + slot.Start;

    /// <summary>Smallest multiple of 15 that is not below <paramref name="minutes"/> (which may be negative).</summary>
    private static long RoundUpToQuarter(long minutes)
    {
        var remainder = minutes % Rules.Quarter;
        if (remainder == 0) return minutes;
        return remainder > 0 ? minutes + (Rules.Quarter - remainder) : minutes - remainder;
    }

    /// <summary>True when the slot overlaps no booking. Caller holds the lock.</summary>
    private bool IsFree(Slot slot)
    {
        if (!_byDay.TryGetValue(slot.Day, out var sameDay)) return true;
        foreach (var other in sameDay)
        {
            if (slot.Start < other.Slot.Start + other.Slot.Duration && other.Slot.Start < slot.Start + slot.Duration)
                return false;
        }
        return true;
    }
}
