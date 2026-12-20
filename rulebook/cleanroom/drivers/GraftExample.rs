use sample::{Graft, Plant};

pub fn copy(item: Plant) -> Plant {
    match item {
        Plant::Seed => Plant::Seed,
        Plant::Cutting { parent, year } => {
            let Graft { origin, nearby } = *parent;
            Plant::Cutting {
                parent: Box::new(Graft {
                    origin: origin.map(|p| Box::new(copy(*p))),
                    nearby: nearby.into_iter().map(copy).collect(),
                }),
                year,
            }
        }
    }
}
