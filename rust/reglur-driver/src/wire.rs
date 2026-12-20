//! How a rulebook's values travel as JSON. `docs/vocabulary.md` has the
//! rules; the code that `rulebook!` generates follows them with what is here.

use crate::{Json, Sighting};

/// A value that can be sent to the runner.
pub trait ToJson {
    fn to_json(&self) -> Json;
}

/// A value that the runner can send.
pub trait FromJson: Sized {
    /// The error says what was expected and what arrived instead.
    fn from_json(json: &Json) -> Result<Self, String>;
}

macro_rules! whole_number {
    ($number:ty) => {
        impl ToJson for $number {
            fn to_json(&self) -> Json {
                Json::Number(i64::from(*self))
            }
        }

        impl FromJson for $number {
            fn from_json(json: &Json) -> Result<Self, String> {
                let expected = || {
                    let (least, most) = (<$number>::MIN, <$number>::MAX);
                    format!("expected a whole number from {least} to {most}, found {json}")
                };
                match json {
                    Json::Number(number) => <$number>::try_from(*number).map_err(|_| expected()),
                    _ => Err(expected()),
                }
            }
        }
    };
}

whole_number!(u32);
whole_number!(i32);

impl ToJson for bool {
    fn to_json(&self) -> Json {
        Json::Bool(*self)
    }
}

impl FromJson for bool {
    fn from_json(json: &Json) -> Result<Self, String> {
        match json {
            Json::Bool(value) => Ok(*value),
            other => Err(format!("expected true or false, found {other}")),
        }
    }
}

impl ToJson for String {
    fn to_json(&self) -> Json {
        Json::String(self.clone())
    }
}

impl FromJson for String {
    fn from_json(json: &Json) -> Result<Self, String> {
        match json {
            Json::String(value) => Ok(value.clone()),
            other => Err(format!("expected a string, found {other}")),
        }
    }
}

impl<T: ToJson> ToJson for Box<T> {
    fn to_json(&self) -> Json {
        self.as_ref().to_json()
    }
}

impl<T: FromJson> FromJson for Box<T> {
    fn from_json(json: &Json) -> Result<Self, String> {
        T::from_json(json).map(Box::new)
    }
}

impl<T: ToJson> ToJson for Vec<T> {
    fn to_json(&self) -> Json {
        Json::Array(self.iter().map(T::to_json).collect())
    }
}

impl<T: FromJson> FromJson for Vec<T> {
    fn from_json(json: &Json) -> Result<Self, String> {
        match json {
            Json::Array(items) => items
                .iter()
                .enumerate()
                .map(|(index, item)| {
                    T::from_json(item).map_err(|problem| format!("item {index}: {problem}"))
                })
                .collect(),
            other => Err(format!("expected a list, found {other}")),
        }
    }
}

/// Nothing travels as `null`.
impl<T: ToJson> ToJson for Option<T> {
    fn to_json(&self) -> Json {
        self.as_ref().map_or(Json::Null, T::to_json)
    }
}

impl<T: FromJson> FromJson for Option<T> {
    fn from_json(json: &Json) -> Result<Self, String> {
        match json {
            Json::Null => Ok(None),
            value => T::from_json(value).map(Some),
        }
    }
}

/// Reads one field of a record, of a case or of an action. `fields` is the
/// object that holds it and `owner` is what the fields belong to, for the
/// error message.
pub fn field<T: FromJson>(fields: &Json, owner: &str, name: &str) -> Result<T, String> {
    if !matches!(fields, Json::Object(_)) {
        return Err(format!(
            "expected the fields of {owner} in an object, found {fields}"
        ));
    }
    let value = fields
        .get(name)
        .ok_or_else(|| format!("{owner}.{name} is missing from {fields}"))?;
    T::from_json(value).map_err(|problem| format!("{owner}.{name}: {problem}"))
}

/// A case of a choice that has fields, such as `{"vended": {"change": ..}}`.
/// A case without fields travels as just its name, in a string.
pub fn case<'a>(name: &str, fields: impl IntoIterator<Item = (&'a str, Json)>) -> Json {
    Json::object([(name, Json::object(fields))])
}

/// Takes apart a case of a choice, or an action, which travels like one: its
/// name, and its fields if it came with any. `None` if `json` is neither a
/// string nor an object with one entry.
pub fn case_parts(json: &Json) -> Option<(&str, Option<&Json>)> {
    match json {
        Json::String(name) => Some((name, None)),
        Json::Object(entries) => match entries.as_slice() {
            [(name, fields)] => Some((name, Some(fields))),
            _ => None,
        },
        _ => None,
    }
}

/// The error for JSON that is none of the cases of the choice `choice`.
pub fn not_a_case(json: &Json, choice: &str) -> String {
    format!("{json} is not a case of {choice}")
}

/// The error for JSON that is none of the rulebook's actions.
pub fn not_an_action(json: &Json) -> String {
    format!("{json} is not an action this driver knows")
}

/// What the observer called `observer` in reports sees.
pub fn sighting(observer: &str, view: &impl ToJson) -> Sighting {
    Sighting {
        observer: observer.to_string(),
        view: view.to_json(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn json(text: &str) -> Json {
        Json::parse(text).unwrap()
    }

    fn read<T: FromJson>(text: &str) -> Result<T, String> {
        T::from_json(&json(text))
    }

    #[test]
    fn plain_values_travel_as_the_vocabulary_says() {
        assert_eq!(7u32.to_json().to_string(), "7");
        assert_eq!((-7i32).to_json().to_string(), "-7");
        assert_eq!(true.to_json().to_string(), "true");
        assert_eq!("dime".to_string().to_json().to_string(), "\"dime\"");
        assert_eq!(vec![1u32, 2, 3].to_json().to_string(), "[1,2,3]");
        assert_eq!(Vec::<bool>::new().to_json().to_string(), "[]");
        assert_eq!(Some(5u32).to_json().to_string(), "5");
        assert_eq!(None::<u32>.to_json().to_string(), "null");
        assert_eq!(
            vec![Some("a".to_string()), None].to_json().to_string(),
            "[\"a\",null]"
        );
    }

    #[test]
    fn plain_values_are_read_back() {
        assert_eq!(read::<u32>("4294967295"), Ok(u32::MAX));
        assert_eq!(read::<i32>("-2147483648"), Ok(i32::MIN));
        assert_eq!(read::<bool>("false"), Ok(false));
        assert_eq!(read::<String>("\"dime\""), Ok("dime".to_string()));
        assert_eq!(read::<Vec<i32>>("[1, -2]"), Ok(vec![1, -2]));
        assert_eq!(read::<Option<u32>>("null"), Ok(None));
        assert_eq!(read::<Option<u32>>("3"), Ok(Some(3)));
        assert_eq!(
            read::<Vec<Option<bool>>>("[true, null]"),
            Ok(vec![Some(true), None])
        );
    }

    #[test]
    fn a_number_that_does_not_fit_is_refused() {
        assert_eq!(
            read::<u32>("-1"),
            Err("expected a whole number from 0 to 4294967295, found -1".to_string())
        );
        assert_eq!(
            read::<u32>("4294967296"),
            Err("expected a whole number from 0 to 4294967295, found 4294967296".to_string())
        );
        assert_eq!(
            read::<i32>("2147483648"),
            Err(
                "expected a whole number from -2147483648 to 2147483647, found 2147483648"
                    .to_string()
            )
        );
    }

    #[test]
    fn a_value_of_the_wrong_kind_is_refused() {
        assert_eq!(
            read::<u32>("\"7\""),
            Err("expected a whole number from 0 to 4294967295, found \"7\"".to_string())
        );
        assert_eq!(
            read::<bool>("1"),
            Err("expected true or false, found 1".to_string())
        );
        assert_eq!(
            read::<String>("null"),
            Err("expected a string, found null".to_string())
        );
        assert_eq!(
            read::<Vec<u32>>("{}"),
            Err("expected a list, found {}".to_string())
        );
        assert_eq!(
            read::<Vec<u32>>("[1, true]"),
            Err("item 1: expected a whole number from 0 to 4294967295, found true".to_string())
        );
    }

    #[test]
    fn a_field_is_found_wherever_it_is_in_the_object() {
        let fields = json("{\"count\": 2, \"slot\": 1}");
        assert_eq!(field::<u32>(&fields, "restock", "slot"), Ok(1));
        assert_eq!(field::<u32>(&fields, "restock", "count"), Ok(2));
    }

    #[test]
    fn a_field_that_is_missing_or_wrong_is_named() {
        let fields = json("{\"slot\": -1}");
        assert_eq!(
            field::<u32>(&fields, "restock", "count"),
            Err("restock.count is missing from {\"slot\":-1}".to_string())
        );
        assert_eq!(
            field::<u32>(&fields, "restock", "slot"),
            Err("restock.slot: expected a whole number from 0 to 4294967295, found -1".to_string())
        );
        assert_eq!(
            field::<u32>(&json("[1]"), "restock", "slot"),
            Err("expected the fields of restock in an object, found [1]".to_string())
        );
    }

    #[test]
    fn a_case_travels_as_its_name_or_as_an_object_with_one_entry() {
        assert_eq!(
            case("vended", [("change", 5u32.to_json())]).to_string(),
            "{\"vended\":{\"change\":5}}"
        );

        assert_eq!(case_parts(&json("\"accepted\"")), Some(("accepted", None)));
        let vended = json("{\"vended\": {\"change\": 5}}");
        assert_eq!(
            case_parts(&vended),
            Some(("vended", Some(&json("{\"change\": 5}"))))
        );
        for neither in [
            "{}",
            "{\"a\": {}, \"b\": {}}",
            "[\"accepted\"]",
            "1",
            "null",
        ] {
            assert_eq!(case_parts(&json(neither)), None, "{neither}");
        }
    }

    #[test]
    fn a_sighting_holds_the_view_as_json() {
        let sighting = sighting("the customer display", &vec![true, false]);
        assert_eq!(sighting.observer, "the customer display");
        assert_eq!(sighting.view.to_string(), "[true,false]");
    }
}
