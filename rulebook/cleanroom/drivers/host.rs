fn object<const N: usize>(entries: [(&str, Json); N]) -> Json {
    Json::Object(entries.into_iter().map(|(k, v)| (k.into(), v)).collect())
}

pub struct Run {
    id: String,
    scenario: String,
}

impl Run {
    pub fn id(&self) -> &str {
        &self.id
    }
    pub fn scenario(&self) -> &str {
        &self.scenario
    }
    pub fn name(&self, plain: &str) -> String {
        format!("{plain}-{}", self.id)
    }
    pub fn plain<'a>(&self, name: &'a str) -> &'a str {
        name.strip_suffix(&format!("-{}", self.id)).unwrap_or(name)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Performed {
    pub returned: Json,
    pub announced: Vec<Json>,
    pub sightings: Vec<Sighting>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sighting {
    pub observer: String,
    pub view: Json,
}

pub trait Session {
    fn perform(
        &mut self,
        action: &Json,
        thorough: bool,
        limit: Option<std::time::Duration>,
    ) -> std::result::Result<Performed, String>;
}

impl Performed {
    fn message(self) -> Json {
        let views = self
            .sightings
            .into_iter()
            .map(|s| object([("observer", Json::String(s.observer)), ("view", s.view)]))
            .collect();
        object([
            ("returned", self.returned),
            ("announced", Json::Array(self.announced)),
            ("sightings", Json::Array(views)),
        ])
    }
}

fn converse<S: Session>(
    fingerprint: &str,
    mut start: impl FnMut(&Run) -> S,
) -> std::result::Result<(), String> {
    use std::io::Write;
    let mut session = None;
    for line in std::io::stdin().lines() {
        let message = parse(&line.map_err(|_| "bad input")?)?;
        let reply = match message.choice()? {
            ("stop", None) => break,
            ("hello", Some(Json::Object(_))) => object([(
                "hello",
                object([
                    ("protocol", Json::Number(2)),
                    ("fingerprint", Json::String(fingerprint.into())),
                ]),
            )]),
            (tag, Some(body @ Json::Object(fields))) => match tag {
                "start" => {
                    let run = Run {
                        id: body.field("run")?,
                        scenario: body.field("scenario")?,
                    };
                    drop(session.take());
                    session = Some(start(&run));
                    Json::String("started".into())
                }
                "perform" => {
                    let world = session.as_mut().ok_or("no start")?;
                    let Some(Json::Bool(thorough)) = fields.get("thorough") else {
                        return Err("expected thorough".into());
                    };
                    let call = fields.get("action").ok_or("no action")?;
                    let limit = match fields.get("within") {
                        None => None,
                        Some(Json::Number(n)) if *n >= 0 => {
                            Some(std::time::Duration::from_millis(*n as u64))
                        }
                        _ => return Err("invalid budget".into()),
                    };
                    object([(
                        "performed",
                        world.perform(call, *thorough, limit)?.message(),
                    )])
                }
                "together" => return Err("concurrent groups unsupported".into()),
                _ => return Err("unknown request".into()),
            },
            _ => return Err("unexpected request".into()),
        };
        println!("{}", reply.render());
        std::io::stdout().flush().map_err(|_| "cannot reply")?;
    }
    Ok(())
}

pub fn serve<S: Session>(
    fingerprint: &str,
    start: impl FnMut(&Run) -> S,
) -> std::process::ExitCode {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        converse(fingerprint, start)
    }))
    .unwrap_or_else(|_| Err("driver callback failed".into()))
    {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(problem) => {
            eprintln!("{problem}");
            std::process::ExitCode::FAILURE
        }
    }
}
