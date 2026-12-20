use sample::{Manifest, Priority, Ticket};

pub fn copy(item: Ticket) -> Ticket {
    match item {
        Ticket::Pending => Ticket::Pending,
        Ticket::Ticket { load, signed_by } => Ticket::Ticket {
            load: Manifest {
                route_id: load.route_id,
                priority: load.priority,
                via_stops: load.via_stops,
                customs_code: load.customs_code,
            },
            signed_by,
        },
        Ticket::SentBack { reasons } => Ticket::SentBack { reasons },
    }
}

pub fn sample_ticket() -> Ticket {
    Ticket::Ticket {
        load: Manifest {
            route_id: "A".into(),
            priority: Priority::NextDay,
            via_stops: vec![4, 3],
            customs_code: None,
        },
        signed_by: Some("B".into()),
    }
}
