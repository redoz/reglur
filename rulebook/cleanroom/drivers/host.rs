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

fn converse<D: Driver>(mut start: impl FnMut(&Run) -> D) -> Result<()> {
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
                    ("fingerprint", Json::Text(FINGERPRINT.into())),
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
                    Json::Text("started".into())
                }
                "perform" => {
                    let world = session.as_mut().ok_or("no start")?;
                    let Some(Json::Bool(thorough)) = fields.get("thorough") else {
                        return Err("expected thorough");
                    };
                    let call = Payload::read(fields.get("action").ok_or("no action")?)?;
                    world.limit(match fields.get("within") {
                        None => None,
                        Some(Json::Number(n)) if *n >= 0 => {
                            Some(std::time::Duration::from_millis(*n as u64))
                        }
                        _ => return Err("invalid budget"),
                    });
                    object([("performed", report(world, call, *thorough))])
                }
                "together" => return Err("concurrent groups unsupported"),
                _ => return Err("unknown request"),
            },
            _ => return Err("unexpected request"),
        };
        println!("{}", reply.render());
        std::io::stdout().flush().map_err(|_| "cannot reply")?;
    }
    Ok(())
}

fn serve<D: Driver>(start: impl FnMut(&Run) -> D) -> std::process::ExitCode {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| converse(start)))
        .unwrap_or(Err("driver callback failed"))
    {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(problem) => {
            eprintln!("{problem}");
            std::process::ExitCode::FAILURE
        }
    }
}
