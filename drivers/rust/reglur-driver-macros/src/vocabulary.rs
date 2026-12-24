//! Reading a vocabulary file. `docs/vocabulary.md` describes what is in one.

use crate::json::Json;

/// The version of the file's shape that this macro reads.
const VERSION: i64 = 1;

/// Where the entries at the top of the file are, in error messages.
const FILE: &str = "the file";

/// Everything in a vocabulary file.
pub struct Vocabulary {
    pub rulebook: String,
    pub fingerprint: String,
    pub actions: Vec<Action>,
    pub returned: Type,
    pub announced: Option<Type>,
    pub observers: Vec<Observer>,
    /// The named types, in the file's order.
    pub types: Vec<(String, Definition)>,
}

pub struct Action {
    pub name: String,
    pub inputs: Vec<Field>,
}

pub struct Observer {
    pub name: String,
    pub shown_as: String,
    pub slow: bool,
    pub view: Type,
}

/// A named part of a record, of a case or of an action.
pub struct Field {
    pub name: String,
    pub ty: Type,
}

pub enum Type {
    Nat,
    Int,
    String,
    Bool,
    List(Box<Type>),
    Option(Box<Type>),
    Ref(String),
    /// A name that the system under test chooses. The text is the kind of
    /// thing named, such as `booking`.
    Handle(String),
}

/// What a name under `types` stands for.
pub enum Definition {
    Record(Vec<Field>),
    Choice(Vec<Case>),
}

pub struct Case {
    pub name: String,
    pub fields: Vec<Field>,
}

impl Vocabulary {
    /// Reads the text of a vocabulary file. The error says which part of the
    /// file is wrong.
    pub fn read(text: &str) -> Result<Vocabulary, String> {
        let file = Json::parse(text).map_err(|problem| format!("it is not JSON: {problem}"))?;
        match file.get("reglur") {
            Some(Json::Number(VERSION)) => {}
            Some(version) => {
                return Err(format!(
                    "it is version {version} of the vocabulary file, \
                     and this macro reads version {VERSION}"
                ))
            }
            None => return Err("it has no \"reglur\" entry: is it a vocabulary file?".to_string()),
        }

        let types = match entry(&file, FILE, "types")? {
            Json::Object(types) => types,
            other => return Err(wrong("types", "an object", other)),
        };
        let reader = Reader {
            type_names: types.iter().map(|(name, _)| name.as_str()).collect(),
        };

        let vocabulary = Vocabulary {
            rulebook: string(&file, FILE, "rulebook")?,
            fingerprint: string(&file, FILE, "fingerprint")?,
            actions: each(&file, FILE, "actions", |action, at| {
                Ok(Action {
                    name: string(action, at, "name")?,
                    inputs: reader.fields(action, at, "inputs")?,
                })
            })?,
            returned: reader.type_under(&file, FILE, "returned")?,
            announced: match entry(&file, FILE, "announced")? {
                Json::Null => None,
                _ => Some(reader.type_under(&file, FILE, "announced")?),
            },
            observers: each(&file, FILE, "observers", |observer, at| {
                Ok(Observer {
                    name: string(observer, at, "name")?,
                    shown_as: string(observer, at, "shownAs")?,
                    slow: match entry(observer, at, "slow")? {
                        Json::Bool(slow) => *slow,
                        other => return Err(wrong(&child(at, "slow"), "true or false", other)),
                    },
                    view: reader.type_under(observer, at, "view")?,
                })
            })?,
            types: types
                .iter()
                .map(|(name, definition)| {
                    let at = format!("types.{name}");
                    Ok((name.clone(), reader.definition(definition, &at)?))
                })
                .collect::<Result<_, String>>()?,
        };
        vocabulary.check_finite_values()?;
        Ok(vocabulary)
    }

    fn check_finite_values(&self) -> Result<(), String> {
        let mut known = std::collections::HashSet::new();
        while known.len() < self.types.len() {
            let before = known.len();
            for (name, definition) in &self.types {
                let possible = |field: &Field| match &field.ty {
                    Type::Ref(target) => known.contains(target),
                    _ => true,
                };
                let ready = match definition {
                    Definition::Record(fields) => fields.iter().all(possible),
                    Definition::Choice(cases) => {
                        cases.iter().any(|c| c.fields.iter().all(possible))
                    }
                };
                if ready {
                    known.insert(name);
                }
            }
            if before == known.len() {
                let missing = self
                    .types
                    .iter()
                    .filter(|(name, def)| {
                        !known.contains(name)
                            && !matches!(def, Definition::Choice(c) if c.is_empty())
                    })
                    .map(|(name, _)| name.as_str())
                    .collect::<Vec<_>>();
                if missing.is_empty() {
                    break;
                }
                return Err(format!("no finite value for {}", missing.join(", ")));
            }
        }
        Ok(())
    }

    /// What a name under `types` stands for. Reading the file has checked
    /// that every name a [`Type::Ref`] holds is there.
    pub fn definition(&self, name: &str) -> &Definition {
        self.types
            .iter()
            .find(|(known, _)| known == name)
            .map(|(_, definition)| definition)
            .expect("a type that the file mentions is listed in it")
    }
}

struct Reader<'a> {
    /// The names under `types`.
    type_names: Vec<&'a str>,
}

impl Reader<'_> {
    /// The type under `key` of the entry at `at`.
    fn type_under(&self, json: &Json, at: &str, key: &str) -> Result<Type, String> {
        self.read_type(entry(json, at, key)?, &child(at, key))
    }

    fn read_type(&self, json: &Json, at: &str) -> Result<Type, String> {
        let unsupported = || format!("{at}: {json} is not a type this macro supports");
        let (wrapper, inner) = match json {
            Json::String(name) => {
                return match name.as_str() {
                    "nat" => Ok(Type::Nat),
                    "int" => Ok(Type::Int),
                    "string" => Ok(Type::String),
                    "bool" => Ok(Type::Bool),
                    _ => Err(unsupported()),
                }
            }
            Json::Object(entries) if entries.len() == 1 => (entries[0].0.as_str(), &entries[0].1),
            _ => return Err(unsupported()),
        };
        match (wrapper, inner) {
            ("list", item) => Ok(Type::List(Box::new(self.read_type(item, at)?))),
            ("option", inner) => match self.read_type(inner, at)? {
                Type::Option(_) => Err(format!(
                    "{at}: adjacent options both encode absence as null; use a named choice"
                )),
                item => Ok(Type::Option(Box::new(item))),
            },
            ("ref", Json::String(name)) if self.type_names.contains(&name.as_str()) => {
                Ok(Type::Ref(name.clone()))
            }
            ("ref", Json::String(name)) => Err(format!(
                "{at}: the type {name:?} is not listed under \"types\""
            )),
            ("handle", Json::String(kind)) => Ok(Type::Handle(kind.clone())),
            _ => Err(unsupported()),
        }
    }

    fn definition(&self, json: &Json, at: &str) -> Result<Definition, String> {
        let kind = match json {
            Json::Object(entries) if entries.len() == 1 => entries[0].0.as_str(),
            _ => "",
        };
        match kind {
            "record" => Ok(Definition::Record(self.fields(json, at, "record")?)),
            "choice" => Ok(Definition::Choice(each(json, at, "choice", |case, at| {
                Ok(Case {
                    name: string(case, at, "name")?,
                    fields: self.fields(case, at, "fields")?,
                })
            })?)),
            _ => Err(format!(
                "{at}: {json} is not a kind of type this macro supports"
            )),
        }
    }

    /// The list of named and typed parts under `key`.
    fn fields(&self, json: &Json, at: &str, key: &str) -> Result<Vec<Field>, String> {
        each(json, at, key, |field, at| {
            Ok(Field {
                name: string(field, at, "name")?,
                ty: self.type_under(field, at, "type")?,
            })
        })
    }
}

/// Where the entry `key` of the entry at `at` is.
fn child(at: &str, key: &str) -> String {
    if at == FILE {
        key.to_string()
    } else {
        format!("{at}.{key}")
    }
}

fn entry<'a>(json: &'a Json, at: &str, key: &str) -> Result<&'a Json, String> {
    json.get(key)
        .ok_or_else(|| format!("{at} has no {key:?} entry"))
}

fn string(json: &Json, at: &str, key: &str) -> Result<String, String> {
    match entry(json, at, key)? {
        Json::String(value) => Ok(value.clone()),
        other => Err(wrong(&child(at, key), "a string", other)),
    }
}

/// Reads every item of the list under `key`. `read` is given each item and
/// where it is.
fn each<T>(
    json: &Json,
    at: &str,
    key: &str,
    read: impl Fn(&Json, &str) -> Result<T, String>,
) -> Result<Vec<T>, String> {
    let list = entry(json, at, key)?;
    let at = child(at, key);
    match list {
        Json::Array(items) => items
            .iter()
            .enumerate()
            .map(|(index, item)| read(item, &format!("{at}[{index}]")))
            .collect(),
        other => Err(wrong(&at, "a list", other)),
    }
}

fn wrong(at: &str, expected: &str, found: &Json) -> String {
    format!("{at} should be {expected}, and is {found}")
}

#[cfg(test)]
mod tests {
    use super::*;

    const SMALL: &str = r#"{
        "reglur": 1,
        "rulebook": "small",
        "fingerprint": "7",
        "actions": [
            {"name": "push", "inputs": [{"name": "item", "type": {"ref": "Item"}}]},
            {"name": "pop", "inputs": []}
        ],
        "returned": {"option": {"ref": "Item"}},
        "announced": null,
        "observers": [
            {"name": "top", "shownAs": "the top of the stack", "slow": false, "view": {"ref": "Top"}}
        ],
        "types": {
            "Item": {"choice": [{"name": "red", "fields": []}, {"name": "numbered", "fields": [{"name": "number", "type": "int"}]}]},
            "Top": {"record": [{"name": "items", "type": {"list": {"ref": "Item"}}}, {"name": "label", "type": "string"}]}
        }
    }"#;

    fn problem_with(text: &str) -> String {
        match Vocabulary::read(text) {
            Ok(_) => panic!("the file was read without a problem"),
            Err(problem) => problem,
        }
    }

    #[test]
    fn recursive_records_need_a_finite_value_and_unambiguous_nulls() {
        let top_with = |ty: &str| SMALL.replace(r#""type": "string""#, &format!(r#""type": {ty}"#));
        Vocabulary::read(&top_with(r#"{"option":{"ref":"Top"}}"#)).unwrap();
        assert!(problem_with(&top_with(r#"{"ref":"Top"}"#)).contains("no finite value for Top"));
        assert!(
            problem_with(&top_with(r#"{"option":{"option":"int"}}"#)).contains("adjacent options")
        );
    }

    #[test]
    fn reads_every_part_of_the_file() {
        let vocabulary = Vocabulary::read(SMALL).unwrap();
        assert_eq!(vocabulary.rulebook, "small");
        assert_eq!(vocabulary.fingerprint, "7");

        assert_eq!(vocabulary.actions.len(), 2);
        assert_eq!(vocabulary.actions[0].name, "push");
        assert_eq!(vocabulary.actions[0].inputs[0].name, "item");
        assert!(matches!(&vocabulary.actions[0].inputs[0].ty, Type::Ref(name) if name == "Item"));
        assert!(vocabulary.actions[1].inputs.is_empty());

        assert!(
            matches!(&vocabulary.returned, Type::Option(inner) if matches!(**inner, Type::Ref(_)))
        );
        assert!(vocabulary.announced.is_none());

        assert_eq!(vocabulary.observers[0].name, "top");
        assert_eq!(vocabulary.observers[0].shown_as, "the top of the stack");
        assert!(!vocabulary.observers[0].slow);

        assert_eq!(vocabulary.types[0].0, "Item");
        let Definition::Choice(cases) = vocabulary.definition("Item") else {
            panic!("Item is a choice");
        };
        assert_eq!(cases[1].name, "numbered");
        assert!(matches!(cases[1].fields[0].ty, Type::Int));
        let Definition::Record(fields) = vocabulary.definition("Top") else {
            panic!("Top is a record");
        };
        assert!(matches!(&fields[0].ty, Type::List(_)));
        assert!(matches!(fields[1].ty, Type::String));
    }

    #[test]
    fn reads_the_type_of_an_announcement() {
        let text = SMALL.replace("\"announced\": null", "\"announced\": \"bool\"");
        let vocabulary = Vocabulary::read(&text).unwrap();
        assert!(matches!(vocabulary.announced, Some(Type::Bool)));
    }

    #[test]
    fn reads_a_handle_wherever_a_type_can_be() {
        let is_handle = |ty: &Type, kind: &str| matches!(ty, Type::Handle(found) if found == kind);

        let text = SMALL
            .replace("{\"ref\": \"Item\"}}]}", "{\"handle\": \"item\"}}]}")
            .replace(
                "\"returned\": {\"option\": {\"ref\": \"Item\"}}",
                "\"returned\": {\"option\": {\"handle\": \"item\"}}",
            )
            .replace(
                "\"announced\": null",
                "\"announced\": {\"handle\": \"box\"}",
            )
            .replace("\"int\"", "{\"handle\": \"order number\"}")
            .replace(
                "{\"list\": {\"ref\": \"Item\"}}",
                "{\"list\": {\"handle\": \"item\"}}",
            )
            .replace("\"type\": \"string\"", "\"type\": {\"handle\": \"\"}");
        let vocabulary = Vocabulary::read(&text).unwrap();

        assert!(is_handle(&vocabulary.actions[0].inputs[0].ty, "item"));
        assert!(matches!(&vocabulary.returned, Type::Option(inner) if is_handle(inner, "item")));
        assert!(matches!(&vocabulary.announced, Some(announced) if is_handle(announced, "box")));
        let Definition::Choice(cases) = vocabulary.definition("Item") else {
            panic!("Item is a choice");
        };
        assert!(is_handle(&cases[1].fields[0].ty, "order number"));
        let Definition::Record(fields) = vocabulary.definition("Top") else {
            panic!("Top is a record");
        };
        assert!(matches!(&fields[0].ty, Type::List(item) if is_handle(item, "item")));
        assert!(is_handle(&fields[1].ty, ""));
    }

    #[test]
    fn refuses_a_handle_whose_kind_is_not_text() {
        assert_eq!(
            problem_with(&SMALL.replace("\"int\"", "{\"handle\": 7}")),
            "types.Item.choice[1].fields[0].type: {\"handle\":7} is not a type this macro supports"
        );
        assert_eq!(
            problem_with(&SMALL.replace("\"int\"", "\"handle\"")),
            "types.Item.choice[1].fields[0].type: \"handle\" is not a type this macro supports"
        );
        assert_eq!(
            problem_with(&SMALL.replace("\"int\"", "{\"handle\": {\"ref\": \"Item\"}}")),
            "types.Item.choice[1].fields[0].type: {\"handle\":{\"ref\":\"Item\"}} \
             is not a type this macro supports"
        );
    }

    #[test]
    fn refuses_text_that_is_not_json() {
        assert_eq!(
            problem_with("{\"reglur\": 1,"),
            "it is not JSON: expected a key in quotes at line 1, column 14"
        );
    }

    #[test]
    fn refuses_another_version_of_the_file() {
        assert_eq!(
            problem_with(&SMALL.replace("\"reglur\": 1", "\"reglur\": 2")),
            "it is version 2 of the vocabulary file, and this macro reads version 1"
        );
        assert_eq!(
            problem_with("{\"name\": \"some other file\"}"),
            "it has no \"reglur\" entry: is it a vocabulary file?"
        );
        assert_eq!(
            problem_with("[]"),
            "it has no \"reglur\" entry: is it a vocabulary file?"
        );
    }

    #[test]
    fn refuses_a_type_it_does_not_support() {
        assert_eq!(
            problem_with(&SMALL.replace("\"int\"", "{\"map\": \"int\"}")),
            "types.Item.choice[1].fields[0].type: {\"map\":\"int\"} is not a type this macro supports"
        );
        assert_eq!(
            problem_with(&SMALL.replace("\"int\"", "\"float\"")),
            "types.Item.choice[1].fields[0].type: \"float\" is not a type this macro supports"
        );
        assert_eq!(
            problem_with(&SMALL.replace("{\"record\": [", "{\"tuple\": [")),
            "types.Top: {\"tuple\":[{\"name\":\"items\",\"type\":{\"list\":{\"ref\":\"Item\"}}},\
             {\"name\":\"label\",\"type\":\"string\"}]} is not a kind of type this macro supports"
        );
    }

    #[test]
    fn refuses_a_type_that_is_not_listed() {
        assert_eq!(
            problem_with(&SMALL.replace(
                "\"view\": {\"ref\": \"Top\"}",
                "\"view\": {\"ref\": \"Bottom\"}"
            )),
            "observers[0].view: the type \"Bottom\" is not listed under \"types\""
        );
    }

    #[test]
    fn says_which_entry_is_missing_or_wrong() {
        assert_eq!(
            problem_with(&SMALL.replace("\"fingerprint\": \"7\",", "")),
            "the file has no \"fingerprint\" entry"
        );
        assert_eq!(
            problem_with(&SMALL.replace("\"fingerprint\": \"7\"", "\"fingerprint\": 7")),
            "fingerprint should be a string, and is 7"
        );
        assert_eq!(
            problem_with(&SMALL.replace("\"slow\": false", "\"slow\": \"no\"")),
            "observers[0].slow should be true or false, and is \"no\""
        );
        assert_eq!(
            problem_with(
                &SMALL.replace("{\"name\": \"pop\", \"inputs\": []}", "{\"name\": \"pop\"}")
            ),
            "actions[1] has no \"inputs\" entry"
        );
        assert_eq!(
            problem_with(&SMALL.replace("\"inputs\": []", "\"inputs\": {}")),
            "actions[1].inputs should be a list, and is {}"
        );
        assert_eq!(
            problem_with(&SMALL.replace("{\"name\": \"red\", \"fields\": []}", "{\"fields\": []}")),
            "types.Item.choice[0] has no \"name\" entry"
        );
    }
}
