fn main() -> std::process::ExitCode {
    serve(|_| Session {
        latest: Entry {
            class: Scope::Self_,
            r#type: String::new(),
            event: 0,
        },
        notices: vec![],
    })
}

struct Session {
    latest: Entry,
    notices: Vec<Entry>,
}

impl Driver for Session {
    fn r#match(&mut self, class: Scope, r#type: String, event: u32) -> Entry {
        self.latest = Entry {
            class,
            r#type,
            event,
        };
        self.notices.push(self.latest.clone());
        self.latest.clone()
    }

    fn self_(&mut self, r#ref: bool, params: String) -> Entry {
        if r#ref {
            self.notices.push(Entry {
                r#type: params,
                ..self.latest.clone()
            });
        }
        self.latest.clone()
    }

    fn r#async(&mut self) -> Entry {
        self.latest.clone()
    }

    fn announced(&mut self) -> Vec<Entry> {
        std::mem::take(&mut self.notices)
    }
}
