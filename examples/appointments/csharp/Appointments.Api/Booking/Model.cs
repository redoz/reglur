namespace Appointments.Api.Booking;

/// <summary>A day number, a start time in minutes since midnight, and a duration in minutes.</summary>
public readonly record struct Slot(long Day, long Start, long Duration);

public sealed record BookingView(string Id, string Customer, Slot Slot);

public sealed record Notice(string Kind, string BookingId, string Customer);

public sealed record FrontDesk(long Day, long Time, int Bookings, long BookedMinutes, long? NextOpening);

/// <summary>The reasons a request can be refused, as they appear on the wire.</summary>
public static class Refusal
{
    public const string InvalidDuration = "invalidDuration";
    public const string OffTheGrid = "offTheGrid";
    public const string OutsideHours = "outsideHours";
    public const string InThePast = "inThePast";
    public const string Taken = "taken";
    public const string UnknownBooking = "unknownBooking";
    public const string NotYours = "notYours";
    public const string AlreadyStarted = "alreadyStarted";
    public const string ClockOverflow = "clockOverflow";
}

public static class NoticeKind
{
    public const string Confirmation = "confirmation";
    public const string Cancellation = "cancellation";
    public const string Reminder = "reminder";
}

public static class Rules
{
    public const long MinutesPerDay = 24 * 60;
    public const long Opens = 9 * 60;
    public const long Closes = 17 * 60;
    public const long Quarter = 15;
    public const long MaxDuration = 120;
    public const long ReminderLead = 24 * 60;
    public const int MaxOffers = 3;
    public const long InitialClock = 8 * 60;

    public static bool IsValidDuration(long duration) =>
        duration > 0 && duration <= MaxDuration && duration % Quarter == 0;
}
