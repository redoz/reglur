//! One run of one scenario, and the names that belong to it.

/// One run of one scenario, as the runner names it when it says start.
///
/// A system under test (SUT) that is shared, such as a server that other
/// runs are using at the same time, has to keep the runs apart. A driver
/// does that by making its own calendar, users and so on for each run, with
/// names that cannot collide: [`Run::name`] makes such a name. The
/// [`id`](Run::id) is also what to search the SUT's logs for afterwards.
///
/// A driver whose SUT is made fresh for every run, and shared with nobody,
/// can ignore the run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Run {
    id: String,
    scenario: String,
}

impl Run {
    /// The run of the scenario called `scenario` that the runner calls `id`.
    pub fn new(id: impl Into<String>, scenario: impl Into<String>) -> Run {
        Run {
            id: id.into(),
            scenario: scenario.into(),
        }
    }

    /// A short text that no other run shares, such as `k7f3q2-014`.
    pub fn id(&self) -> &str {
        &self.id
    }

    /// The name of the scenario, such as `someone else gets there first`.
    pub fn scenario(&self) -> &str {
        &self.scenario
    }

    /// A name that no other run will use: `plain`, then `-`, then the
    /// [`id`](Run::id). `Jane` becomes `Jane-k7f3q2-014`.
    pub fn name(&self, plain: &str) -> String {
        format!("{plain}-{}", self.id)
    }

    /// The name that [`name`](Run::name) was given: `Jane-k7f3q2-014`
    /// becomes `Jane` again. A text that does not end the way this run's
    /// names do is handed back unchanged.
    pub fn plain<'a>(&self, name: &'a str) -> &'a str {
        name.strip_suffix(self.id.as_str())
            .and_then(|rest| rest.strip_suffix('-'))
            .unwrap_or(name)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_run_holds_its_id_and_the_name_of_its_scenario() {
        let run = Run::new("k7f3q2-014", "someone else gets there first");
        assert_eq!(run.id(), "k7f3q2-014");
        assert_eq!(run.scenario(), "someone else gets there first");

        let from_strings = Run::new("k7f3q2-014".to_string(), String::from("a scenario"));
        assert_eq!(from_strings.id(), "k7f3q2-014");
        assert_eq!(from_strings.scenario(), "a scenario");
    }

    #[test]
    fn a_name_ends_in_the_id_of_the_run() {
        let run = Run::new("k7f3q2-014", "a scenario");
        assert_eq!(run.name("Jane"), "Jane-k7f3q2-014");
        assert_eq!(run.name("the front desk"), "the front desk-k7f3q2-014");
        assert_eq!(run.name(""), "-k7f3q2-014");
    }

    #[test]
    fn two_runs_give_the_same_plain_name_different_names() {
        let one = Run::new("k7f3q2-014", "a scenario");
        let other = Run::new("k7f3q2-015", "a scenario");
        assert_ne!(one.name("Jane"), other.name("Jane"));
    }

    #[test]
    fn the_plain_name_is_the_name_without_the_id() {
        let run = Run::new("k7f3q2-014", "a scenario");
        assert_eq!(run.plain("Jane-k7f3q2-014"), "Jane");
        assert_eq!(run.plain(&run.name("Mary-Jane")), "Mary-Jane");
        assert_eq!(run.plain(&run.name("")), "");
        // Only one ending is taken off.
        assert_eq!(run.plain(&run.name(&run.name("Jane"))), run.name("Jane"));
    }

    #[test]
    fn a_text_without_the_ending_is_its_own_plain_name() {
        let run = Run::new("k7f3q2-014", "a scenario");
        for text in [
            "Jane",
            "",
            "Jane-k7f3q2-015",
            "Janek7f3q2-014",
            "k7f3q2-014",
            "Jane-k7f3q2-014 ",
            "Jane-K7F3Q2-014",
        ] {
            assert_eq!(run.plain(text), text, "{text:?}");
        }
    }
}
