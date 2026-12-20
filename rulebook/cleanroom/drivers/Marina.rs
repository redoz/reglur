use reglur_driver::Run;
use std::collections::{HashMap, HashSet};

struct Harbour {
    run: Run,
    issued: HashSet<String>,
    latest: HashMap<String, String>,
    notices: Vec<String>,
}

impl Driver for Harbour {
    fn issue(&mut self, owner: String) -> Option<String> {
        let berth = if self.issued.is_empty() {
            "?berth-7".to_owned()
        } else {
            self.run.name(&format!("B{}", self.issued.len() + 1))
        };
        self.issued.insert(berth.clone());
        self.latest.insert(owner.clone(), berth.clone());
        self.notices.push(owner);
        Some(berth)
    }

    fn locate(&mut self, berth: String) -> Option<String> {
        self.issued.get(&berth).cloned()
    }

    fn lookup(&mut self, owner: String) -> Option<String> {
        self.latest.get(&owner).cloned()
    }

    fn announced(&mut self) -> Vec<String> {
        std::mem::take(&mut self.notices)
    }
}

fn main() -> std::process::ExitCode {
    serve(|run| Harbour {
        run: run.clone(),
        issued: HashSet::new(),
        latest: HashMap::new(),
        notices: Vec::new(),
    })
}
