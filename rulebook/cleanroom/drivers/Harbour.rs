use sample::{Ferð, Átt};

pub fn copy(trip: Ferð) -> Ferð {
    Ferð {
        áfangastaður: match trip.áfangastaður {
            Átt::Norður => Átt::Norður,
            Átt::Suður { höfn } => Átt::Suður { höfn },
        },
        fjöldi: trip.fjöldi,
        γραμμή_id: trip.γραμμή_id,
        港: trip.港,
    }
}
