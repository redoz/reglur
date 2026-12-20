namespace Sample.Rulebook;

internal static class Freight
{
    internal static Ticket Copy(Ticket item) => item switch
    {
        Ticket.Pending => new Ticket.Pending(),
        Ticket.TicketCase(var load, var signer) => new Ticket.TicketCase(
            new Manifest(load.RouteId, load.Priority, load.ViaStops, load.CustomsCode), signer),
        Ticket.SentBack returned => new Ticket.SentBack(returned.Reasons)
    };

    internal static Ticket Sample() =>
        new Ticket.TicketCase(new Manifest("A", Priority.NextDay, [4, 3], null), "B");
}
