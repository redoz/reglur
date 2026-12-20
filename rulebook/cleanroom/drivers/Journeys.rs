use sample::{LegOfString, RouteOfString};

pub fn copy(route: RouteOfString) -> RouteOfString {
    match route {
        RouteOfString::Finish => RouteOfString::Finish,
        RouteOfString::Pause { rest } => RouteOfString::Pause {
            rest: Box::new(copy(*rest)),
        },
        RouteOfString::Travel { leg } => {
            let LegOfString::Via { port, next } = *leg;
            RouteOfString::Travel {
                leg: Box::new(LegOfString::Via {
                    port,
                    next: Box::new(copy(*next)),
                }),
            }
        }
    }
}
