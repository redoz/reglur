use sample::{PathOfNat, PathOfOptionOfString, PlanOfNatOptionOfString};

pub fn copy(plan: PlanOfNatOptionOfString) -> PlanOfNatOptionOfString {
    PlanOfNatOptionOfString {
        outward: numbered(plan.outward),
        home: named(plan.home),
        alternative: numbered(plan.alternative),
    }
}

fn numbered(leg: PathOfNat) -> PathOfNat {
    match leg {
        PathOfNat::Stop => PathOfNat::Stop,
        PathOfNat::Via { point, rest } => PathOfNat::Via {
            point,
            rest: Box::new(numbered(*rest)),
        },
    }
}

fn named(leg: PathOfOptionOfString) -> PathOfOptionOfString {
    match leg {
        PathOfOptionOfString::Stop => PathOfOptionOfString::Stop,
        PathOfOptionOfString::Via { point, rest } => PathOfOptionOfString::Via {
            point,
            rest: Box::new(named(*rest)),
        },
    }
}
