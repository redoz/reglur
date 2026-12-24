//! Writing the Rust code for a vocabulary: its types, the `Driver` trait and
//! the functions that run the conversation.
//!
//! The code is written as text. Everything it uses from outside is named by
//! its full path, so that a type in the vocabulary called `Option` or
//! `String` cannot get in the way.

use crate::names;
use crate::vocabulary::{Case, Definition, Field, Type, Vocabulary};

const JSON: &str = "::reglur_driver::Json";
const WIRE: &str = "::reglur_driver::wire";
const STRING: &str = "::std::string::String";
const RESULT: &str = "::std::result::Result";
const OPTION: &str = "::std::option::Option";
const VEC: &str = "::std::vec::Vec";
const DURATION: &str = "::std::time::Duration";

/// The name of the generated trait, which no type in the vocabulary may have.
const TRAIT: &str = "Driver";

/// The Rust code for a vocabulary.
pub fn code(vocabulary: &Vocabulary) -> Result<String, String> {
    let type_names = vocabulary
        .types
        .iter()
        .map(|(name, _)| Ok(("the type", name.as_str(), names::type_name(name)?)))
        .collect::<Result<Vec<_>, String>>()?;
    distinct(&type_names)?;
    if type_names.iter().any(|(_, _, rust)| rust == TRAIT) {
        return Err(format!(
            "a type cannot be called {TRAIT:?}: that is the name of the trait this macro generates"
        ));
    }

    let mut code = String::new();
    for (name, definition) in &vocabulary.types {
        let doc = format!(
            "`{name}`, as the rulebook {:?} defines it.",
            vocabulary.rulebook
        );
        let copy = if definition_is_copy(vocabulary, definition, &mut vec![name.as_str()]) {
            "Copy, "
        } else {
            ""
        };
        code += &format!("#[doc = {doc:?}]\n#[derive(Debug, Clone, {copy}PartialEq, Eq)]\n");
        code += &match definition {
            Definition::Record(fields) => record(vocabulary, name, fields)?,
            Definition::Choice(cases) => choice(vocabulary, name, cases)?,
        };
    }
    code += &driver_trait(vocabulary)?;
    code += &conversation(vocabulary)?;
    Ok(code)
}

fn record(vocabulary: &Vocabulary, name: &str, fields: &[Field]) -> Result<String, String> {
    let rust_name = names::type_name(name)?;
    let rust_fields = field_names(&format!("the field of {name}"), fields)?;

    let mut declared = String::new();
    let mut written = String::new();
    let mut read = String::new();
    for (field, rust_field) in fields.iter().zip(&rust_fields) {
        let wire_name = &field.name;
        let ty = field_type(vocabulary, name, &field.ty)?;
        declared += &format!("    pub {rust_field}: {ty},\n");
        written +=
            &format!("            ({wire_name:?}, {WIRE}::ToJson::to_json(&self.{rust_field})),\n");
        read +=
            &format!("            {rust_field}: {WIRE}::field(json, {name:?}, {wire_name:?})?,\n");
    }
    let json = if fields.is_empty() { "_json" } else { "json" };

    Ok(format!(
        "pub struct {rust_name} {{
{declared}}}
impl {WIRE}::ToJson for {rust_name} {{
    fn to_json(&self) -> {JSON} {{
        {JSON}::object([
{written}        ])
    }}
}}
impl {WIRE}::FromJson for {rust_name} {{
    fn from_json({json}: &{JSON}) -> {RESULT}<Self, {STRING}> {{
        {RESULT}::Ok(Self {{
{read}        }})
    }}
}}
"
    ))
}

fn choice(vocabulary: &Vocabulary, name: &str, cases: &[Case]) -> Result<String, String> {
    let rust_name = names::type_name(name)?;
    let variants = cases
        .iter()
        .map(|case| Ok(("the case", case.name.as_str(), names::variant(&case.name)?)))
        .collect::<Result<Vec<_>, String>>()?;
    distinct(&variants)?;

    let mut declared = String::new();
    let mut written = String::new();
    let mut read = String::new();
    for (case, (_, _, variant)) in cases.iter().zip(&variants) {
        let wire_name = &case.name;
        if case.fields.is_empty() {
            declared += &format!("    {variant},\n");
            written += &format!(
                "            Self::{variant} => {JSON}::String({STRING}::from({wire_name:?})),\n"
            );
            read += &format!(
                "            {OPTION}::Some(({wire_name:?}, {OPTION}::None)) => \
                 {RESULT}::Ok(Self::{variant}),\n"
            );
            continue;
        }

        let owner = format!("{name}.{wire_name}");
        let rust_fields = field_names(&format!("the field of {owner}"), &case.fields)?;
        let mut declared_fields = String::new();
        let mut bound_fields = String::new();
        let mut written_fields = String::new();
        let mut read_fields = String::new();
        for (index, (field, rust_field)) in case.fields.iter().zip(&rust_fields).enumerate() {
            let field_name = &field.name;
            let ty = field_type(vocabulary, name, &field.ty)?;
            declared_fields += &format!("{rust_field}: {ty}, ");
            // Bound to numbered names, so that no field can hide a name this
            // code uses.
            bound_fields += &format!("{rust_field}: f{index}, ");
            written_fields += &format!("({field_name:?}, {WIRE}::ToJson::to_json(f{index})), ");
            read_fields +=
                &format!("{rust_field}: {WIRE}::field(fields, {owner:?}, {field_name:?})?, ");
        }
        declared += &format!("    {variant} {{ {declared_fields}}},\n");
        written += &format!(
            "            Self::{variant} {{ {bound_fields}}} => \
             {WIRE}::case({wire_name:?}, [{written_fields}]),\n"
        );
        read += &format!(
            "            {OPTION}::Some(({wire_name:?}, {OPTION}::Some(fields))) => \
             {RESULT}::Ok(Self::{variant} {{ {read_fields}}}),\n"
        );
    }

    let not_a_case = format!("{RESULT}::Err({WIRE}::not_a_case(json, {name:?}))");
    // A choice with no cases has no values. A reference to one cannot be
    // matched on without looking through the reference first.
    let (this, read) = if cases.is_empty() {
        ("*self", not_a_case)
    } else {
        (
            "self",
            format!(
                "match {WIRE}::case_parts(json) {{
{read}            _ => {not_a_case},
        }}"
            ),
        )
    };
    Ok(format!(
        "pub enum {rust_name} {{
{declared}}}
impl {WIRE}::ToJson for {rust_name} {{
    fn to_json(&self) -> {JSON} {{
        match {this} {{
{written}        }}
    }}
}}
impl {WIRE}::FromJson for {rust_name} {{
    fn from_json(json: &{JSON}) -> {RESULT}<Self, {STRING}> {{
        {read}
    }}
}}
"
    ))
}

fn driver_trait(vocabulary: &Vocabulary) -> Result<String, String> {
    let methods = method_names(vocabulary)?;
    let (action_methods, observer_methods) = methods.split_at(vocabulary.actions.len());
    let returned = rust_type(&vocabulary.returned)?;

    let mut declared = String::new();
    for (action, method) in vocabulary.actions.iter().zip(action_methods) {
        let inputs = field_names(&format!("the input of {}", action.name), &action.inputs)?;
        let mut parameters = String::new();
        for (input, rust_input) in action.inputs.iter().zip(&inputs) {
            parameters += &format!(", {rust_input}: {}", rust_type(&input.ty)?);
        }
        let doc = format!(
            "Carries out the action `{}` on the system under test.",
            action.name
        );
        declared += &format!(
            "    #[doc = {doc:?}]\n    fn {method}(&mut self{parameters}) -> {returned};\n"
        );
    }
    for (observer, method) in vocabulary.observers.iter().zip(observer_methods) {
        let slow = if observer.slow {
            " Slow: asked only at thorough steps."
        } else {
            ""
        };
        let doc = format!(
            "Everything the observer {:?} sees.{slow}",
            observer.shown_as
        );
        let view = rust_type(&observer.view)?;
        declared += &format!("    #[doc = {doc:?}]\n    fn {method}(&mut self) -> {view};\n");
    }
    if let Some(announced) = &vocabulary.announced {
        let doc = "Everything announced since this was last asked, oldest first.";
        let announced = rust_type(announced)?;
        declared +=
            &format!("    #[doc = {doc:?}]\n    fn announced(&mut self) -> {VEC}<{announced}>;\n");
    }
    let limit_doc = "Told how long the runner gives the step that is about to be carried \
                     out, before each action. `None` means the runner gave no limit.\n\n\
                     A driver whose calls into the system under test may block stores the \
                     limit here and uses it as their timeout. When the time is up it \
                     returns an error or panics, which ends the driver with a message. A \
                     driver that does not is stopped from outside a moment after the \
                     limit. The scenario is reported as cut short either way.\n\n\
                     Does nothing unless a driver writes its own.";
    declared += &format!(
        "    #[doc = {limit_doc:?}]\n    #[allow(unused_variables)]\n    \
         fn limit(&mut self, limit: {OPTION}<{DURATION}>) {{}}\n"
    );

    let mut doc = format!(
        "What a driver for the rulebook {:?} must be able to do: carry out every \
         action on the system under test, and report what every observer sees.\n\n\
         Every method for an action or an observer is required. When the rulebook \
         gains an action or an observer, a driver stops compiling until it has it \
         too.\n\n\
         The runner gives each step a time limit, and `limit` is told it before the \
         action is carried out. A driver whose calls into the system under test may \
         block stores the limit there, uses it as their timeout, and returns an \
         error or panics when the time is up, which ends the driver with a message. \
         A driver that does not is stopped from outside a moment later. The scenario \
         is reported as cut short either way. A driver whose calls cannot block \
         leaves `limit` as it is.",
        vocabulary.rulebook
    );
    let kinds = handle_kinds(vocabulary);
    if let Some(first) = kinds.first() {
        let listed = kinds
            .iter()
            .map(|kind| format!("`{kind}`"))
            .collect::<Vec<_>>()
            .join(", ");
        doc += &format!(
            "\n\nSome of the values are handles: names that the system under test \
             chooses. This rulebook has handles for: {listed}. A handle is a `String`. \
             One that the system under test never gave out arrives as text beginning \
             with `?`, such as `?{first}-7`. Ask the system under test about it as \
             about any name it does not know."
        );
    }
    Ok(format!(
        "#[doc = {doc:?}]\npub trait {TRAIT} {{\n{declared}}}\n"
    ))
}

/// `FINGERPRINT`, `session` and `serve`.
fn conversation(vocabulary: &Vocabulary) -> Result<String, String> {
    if vocabulary.actions.is_empty() {
        return Err("it lists no actions, so there is nothing for a driver to do".to_string());
    }
    let methods = method_names(vocabulary)?;
    let (action_methods, observer_methods) = methods.split_at(vocabulary.actions.len());

    let mut actions = String::new();
    for (action, method) in vocabulary.actions.iter().zip(action_methods) {
        let name = &action.name;
        if action.inputs.is_empty() {
            actions += &format!(
                "                {OPTION}::Some(({name:?}, {OPTION}::None)) => \
                 {TRAIT}::{method}(&mut self.0),\n"
            );
            continue;
        }
        let mut inputs = String::new();
        for input in &action.inputs {
            inputs += &format!(", {WIRE}::field(inputs, {name:?}, {:?})?", input.name);
        }
        actions += &format!(
            "                {OPTION}::Some(({name:?}, {OPTION}::Some(inputs))) => \
             {TRAIT}::{method}(&mut self.0{inputs}),\n"
        );
    }

    let announced = if vocabulary.announced.is_some() {
        format!("{TRAIT}::announced(&mut self.0).iter().map({WIRE}::ToJson::to_json).collect()")
    } else {
        format!("{VEC}::new()")
    };

    let mut quick = String::new();
    let mut slow = String::new();
    for (observer, method) in vocabulary.observers.iter().zip(observer_methods) {
        let sighting = format!(
            "{WIRE}::sighting({:?}, &{TRAIT}::{method}(&mut self.0))",
            observer.shown_as
        );
        if observer.slow {
            slow += &format!("                sightings.push({sighting});\n");
        } else {
            quick += &format!("                {sighting},\n");
        }
    }
    let (thorough, sightings) = if slow.is_empty() {
        (
            "_thorough",
            format!("let sightings = ::std::vec![\n{quick}            ];"),
        )
    } else {
        (
            "thorough",
            format!(
                "let mut sightings = ::std::vec![\n{quick}            ];
            if thorough {{\n{slow}            }}"
            ),
        )
    };

    let fingerprint = &vocabulary.fingerprint;
    let fingerprint_doc = "The fingerprint of the vocabulary file this code was generated from. \
                           The runner refuses a driver whose fingerprint is not its own.";
    let session_doc = format!(
        "Wraps a driver as one side of the conversation with the runner: it turns \
         each request into calls of [`{TRAIT}`]'s methods, and what they give back \
         into the answer.\n\n[`serve`] does this for you. Use `session` with \
         `reglur_driver::converse` to hold the conversation somewhere other than \
         standard input and output, as a test might."
    );
    let serve_doc = "Holds the conversation with the runner on standard input and output, \
                     until the runner says stop. `start` makes a fresh system under test; it is \
                     called at the start of every scenario, with the run that is starting. \
                     On a system under test that other runs are using at the same time, make \
                     the names it needs with `run.name(..)`, so that they cannot collide.\n\n\
                     Return what this returns from `main`. If the conversation cannot go \
                     on, the reason has been written to standard error.";
    Ok(format!(
        "#[doc = {fingerprint_doc:?}]
#[allow(dead_code)]
pub const FINGERPRINT: &::std::primitive::str = {fingerprint:?};

#[doc = {session_doc:?}]
#[allow(dead_code)]
pub fn session<D: {TRAIT}>(driver: D) -> impl ::reglur_driver::Session {{
    struct Running<D>(D);
    impl<D: {TRAIT}> ::reglur_driver::Session for Running<D> {{
        fn perform(
            &mut self,
            action: &{JSON},
            {thorough}: ::std::primitive::bool,
            limit: {OPTION}<{DURATION}>,
        ) -> {RESULT}<::reglur_driver::Performed, {STRING}> {{
            {TRAIT}::limit(&mut self.0, limit);
            let returned = match {WIRE}::case_parts(action) {{
{actions}                _ => return {RESULT}::Err({WIRE}::not_an_action(action)),
            }};
            let returned = {WIRE}::ToJson::to_json(&returned);
            let announced = {announced};
            {sightings}
            {RESULT}::Ok(::reglur_driver::Performed {{
                returned,
                announced,
                sightings,
            }})
        }}
    }}
    Running(driver)
}}

#[doc = {serve_doc:?}]
#[allow(dead_code)]
pub fn serve<D: {TRAIT}>(
    mut start: impl ::std::ops::FnMut(&::reglur_driver::Run) -> D,
) -> ::std::process::ExitCode {{
    ::reglur_driver::serve(FINGERPRINT, move |run| session(start(run)))
}}
"
    ))
}

/// The names of the trait's methods: one for each action, then one for each
/// observer. Refuses an action or an observer that would be called what one
/// of the trait's own methods, `announced` and `limit`, is called.
fn method_names(vocabulary: &Vocabulary) -> Result<Vec<String>, String> {
    let mut methods = Vec::new();
    for action in &vocabulary.actions {
        methods.push((
            "the action",
            action.name.as_str(),
            names::field(&action.name)?,
        ));
    }
    for observer in &vocabulary.observers {
        methods.push((
            "the observer",
            observer.name.as_str(),
            names::field(&observer.name)?,
        ));
    }
    if vocabulary.announced.is_some() {
        methods.push((
            "the method for what was",
            "announced",
            "announced".to_string(),
        ));
    }
    methods.push(("the method for the time", "limit", "limit".to_string()));
    distinct(&methods)?;
    methods.truncate(vocabulary.actions.len() + vocabulary.observers.len());
    Ok(methods.into_iter().map(|(_, _, rust)| rust).collect())
}

fn field_names(what: &str, fields: &[Field]) -> Result<Vec<String>, String> {
    let named = fields
        .iter()
        .map(|field| Ok((what, field.name.as_str(), names::field(&field.name)?)))
        .collect::<Result<Vec<_>, String>>()?;
    distinct(&named)?;
    Ok(named.into_iter().map(|(_, _, rust)| rust).collect())
}

/// Refuses two names in the file that become the same name in Rust. Each
/// item is what the name is the name of, the name in the file, and the name
/// in Rust.
fn distinct(named: &[(&str, &str, String)]) -> Result<(), String> {
    for (index, (what, name, rust)) in named.iter().enumerate() {
        if let Some((earlier_what, earlier, _)) = named[..index]
            .iter()
            .find(|(_, _, earlier_rust)| earlier_rust == rust)
        {
            return Err(format!(
                "{earlier_what} {earlier:?} and {what} {name:?} \
                 would both be called `{rust}` in Rust"
            ));
        }
    }
    Ok(())
}

/// Option stores its item inline. A Vec already stores its elements elsewhere.
fn inline_reference(ty: &Type) -> Option<&str> {
    match ty {
        Type::Ref(name) => Some(name),
        Type::Option(inner) => inline_reference(inner),
        _ => None,
    }
}

/// Box each inline reference whose target contains its owner, directly or indirectly.
fn field_type(vocabulary: &Vocabulary, owner: &str, ty: &Type) -> Result<String, String> {
    let Some(target) = inline_reference(ty) else {
        return rust_type(ty);
    };
    let mut pending = vec![target];
    let mut seen = std::collections::HashSet::new();
    while let Some(name) = pending.pop() {
        if name == owner {
            let boxed = format!("::std::boxed::Box<{}>", names::type_name(target)?);
            return Ok(if matches!(ty, Type::Option(_)) {
                format!("{OPTION}<{boxed}>")
            } else {
                boxed
            });
        }
        if seen.insert(name) {
            pending.extend(
                definition_fields(vocabulary.definition(name))
                    .filter_map(|field| inline_reference(&field.ty)),
            );
        }
    }
    rust_type(ty)
}

fn rust_type(ty: &Type) -> Result<String, String> {
    Ok(match ty {
        Type::Nat => "::std::primitive::u32".to_string(),
        Type::Int => "::std::primitive::i32".to_string(),
        Type::String => STRING.to_string(),
        Type::Bool => "::std::primitive::bool".to_string(),
        Type::List(item) => format!("{VEC}<{}>", rust_type(item)?),
        Type::Option(inner) => format!("{OPTION}<{}>", rust_type(inner)?),
        Type::Ref(name) => names::type_name(name)?,
        // A handle is the name the system under test gave, as text.
        Type::Handle(_) => STRING.to_string(),
    })
}

/// The kinds of thing that the vocabulary's handles name, each once, in the
/// file's order.
fn handle_kinds(vocabulary: &Vocabulary) -> Vec<&str> {
    fn add<'a>(ty: &'a Type, kinds: &mut Vec<&'a str>) {
        match ty {
            Type::Handle(kind) if !kinds.contains(&kind.as_str()) => kinds.push(kind),
            Type::List(inner) | Type::Option(inner) => add(inner, kinds),
            _ => {}
        }
    }

    let mut kinds = Vec::new();
    let inputs = vocabulary.actions.iter().flat_map(|action| &action.inputs);
    for input in inputs {
        add(&input.ty, &mut kinds);
    }
    add(&vocabulary.returned, &mut kinds);
    if let Some(announced) = &vocabulary.announced {
        add(announced, &mut kinds);
    }
    for (_, definition) in &vocabulary.types {
        for field in definition_fields(definition) {
            add(&field.ty, &mut kinds);
        }
    }
    kinds
}

/// Every field of a record, or of every case of a choice.
fn definition_fields(definition: &Definition) -> Box<dyn Iterator<Item = &Field> + '_> {
    match definition {
        Definition::Record(fields) => Box::new(fields.iter()),
        Definition::Choice(cases) => Box::new(cases.iter().flat_map(|case| &case.fields)),
    }
}

/// Whether the Rust type can be `Copy`. `within` holds the named types this
/// one is being looked at as a part of: a type that contains itself is not
/// `Copy`.
fn is_copy<'a>(vocabulary: &'a Vocabulary, ty: &'a Type, within: &mut Vec<&'a str>) -> bool {
    match ty {
        Type::Nat | Type::Int | Type::Bool => true,
        Type::String | Type::Handle(_) | Type::List(_) => false,
        Type::Option(inner) => is_copy(vocabulary, inner, within),
        Type::Ref(name) => {
            if within.contains(&name.as_str()) {
                return false;
            }
            within.push(name);
            let copy = definition_is_copy(vocabulary, vocabulary.definition(name), within);
            within.pop();
            copy
        }
    }
}

fn definition_is_copy<'a>(
    vocabulary: &'a Vocabulary,
    definition: &'a Definition,
    within: &mut Vec<&'a str>,
) -> bool {
    definition_fields(definition).all(|field| is_copy(vocabulary, &field.ty, within))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SMALL: &str = r#"{
        "reglur": 1,
        "rulebook": "small",
        "fingerprint": "7",
        "actions": [
            {"name": "push", "inputs": [{"name": "item", "type": {"ref": "Item"}}, {"name": "howMany", "type": "nat"}]},
            {"name": "popAll", "inputs": []}
        ],
        "returned": {"option": {"ref": "Item"}},
        "announced": {"ref": "Item"},
        "observers": [
            {"name": "top", "shownAs": "the top of the stack", "slow": false, "view": {"ref": "Top"}},
            {"name": "onDisk", "shownAs": "the saved stack", "slow": true, "view": {"ref": "Top"}}
        ],
        "types": {
            "Item": {"choice": [{"name": "red", "fields": []}, {"name": "numbered", "fields": [{"name": "number", "type": "int"}]}]},
            "Top": {"record": [{"name": "items", "type": {"list": {"ref": "Item"}}}, {"name": "label", "type": "string"}]}
        }
    }"#;

    fn generated(text: &str) -> Result<String, String> {
        code(&Vocabulary::read(text).unwrap())
    }

    /// The text with every run of white space made one space, so that a test
    /// does not depend on how the code is laid out.
    fn squeezed(code: &str) -> String {
        code.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    #[test]
    fn the_trait_has_a_required_method_for_every_action_and_observer() {
        let code = squeezed(&generated(SMALL).unwrap());
        for method in [
            "fn push(&mut self, item: Item, how_many: ::std::primitive::u32) -> ::std::option::Option<Item>;",
            "fn pop_all(&mut self) -> ::std::option::Option<Item>;",
            "fn top(&mut self) -> Top;",
            "fn on_disk(&mut self) -> Top;",
            "fn announced(&mut self) -> ::std::vec::Vec<Item>;",
        ] {
            assert!(code.contains(method), "{method} is not in {code}");
        }
    }

    #[test]
    fn the_trait_has_a_method_for_the_limit_that_a_driver_may_leave_out() {
        let code = squeezed(&generated(SMALL).unwrap());
        assert!(
            code.contains(
                "#[allow(unused_variables)] \
                 fn limit(&mut self, limit: ::std::option::Option<::std::time::Duration>) {}"
            ),
            "{code}"
        );
    }

    #[test]
    fn the_limit_is_told_before_the_action_is_carried_out() {
        let code = squeezed(&generated(SMALL).unwrap());
        assert!(
            code.contains(
                "fn perform( &mut self, action: &::reglur_driver::Json, thorough: ::std::primitive::bool, \
                 limit: ::std::option::Option<::std::time::Duration>, ) \
                 -> ::std::result::Result<::reglur_driver::Performed, ::std::string::String> { \
                 Driver::limit(&mut self.0, limit); \
                 let returned = match ::reglur_driver::wire::case_parts(action) {"
            ),
            "{code}"
        );
        assert_eq!(code.matches("Driver::limit(").count(), 1);
    }

    #[test]
    fn the_trait_says_what_the_limit_is_for() {
        let code = generated(SMALL).unwrap();
        assert!(code.contains("The runner gives each step a time limit"));
        assert!(code.contains("uses it as their timeout"));
        assert!(code.contains("The scenario is reported as cut short either way."));
    }

    #[test]
    fn nothing_is_asked_about_announcements_when_there_are_none() {
        let code =
            generated(&SMALL.replace("\"announced\": {\"ref\": \"Item\"}", "\"announced\": null"))
                .unwrap();
        assert!(!code.contains("announced(&mut self"));
        assert!(code.contains("let announced = ::std::vec::Vec::new();"));
    }

    #[test]
    fn types_are_declared_as_the_file_names_them() {
        let code = squeezed(&generated(SMALL).unwrap());
        assert!(code.contains(
            "#[derive(Debug, Clone, Copy, PartialEq, Eq)] \
             pub enum Item { Red, Numbered { number: ::std::primitive::i32, }, }"
        ));
        assert!(code.contains(
            "#[derive(Debug, Clone, PartialEq, Eq)] \
             pub struct Top { pub items: ::std::vec::Vec<Item>, pub label: ::std::string::String, }"
        ));
    }

    #[test]
    fn names_on_the_wire_stay_as_they_are_in_the_file() {
        let code = generated(SMALL).unwrap();
        assert!(code.contains("Some((\"popAll\", ::std::option::Option::None))"));
        assert!(code.contains("field(inputs, \"push\", \"howMany\")"));
        assert!(code.contains("sighting(\"the saved stack\", &Driver::on_disk(&mut self.0))"));
        assert!(code.contains("pub const FINGERPRINT: &::std::primitive::str = \"7\";"));
    }

    #[test]
    fn only_slow_observers_wait_for_a_thorough_step() {
        let code = squeezed(&generated(SMALL).unwrap());
        assert!(code.contains(
            "let mut sightings = ::std::vec![ \
             ::reglur_driver::wire::sighting(\"the top of the stack\", &Driver::top(&mut self.0)), ]; \
             if thorough { sightings.push(::reglur_driver::wire::sighting(\"the saved stack\", \
             &Driver::on_disk(&mut self.0))); }"
        ));

        let none_slow = generated(&SMALL.replace("\"slow\": true", "\"slow\": false")).unwrap();
        assert!(none_slow.contains("_thorough: ::std::primitive::bool"));
        assert!(!none_slow.contains("if thorough"));
    }

    /// `SMALL` with handles in it: as an input of `push`, in a case of
    /// `Item`, and in a list and on its own in `Top`.
    fn with_handles() -> String {
        SMALL
            .replace(
                "{\"name\": \"howMany\", \"type\": \"nat\"}",
                "{\"name\": \"shelf\", \"type\": {\"handle\": \"shelf\"}}",
            )
            .replace("\"int\"", "{\"handle\": \"order\"}")
            .replace(
                "{\"list\": {\"ref\": \"Item\"}}",
                "{\"list\": {\"handle\": \"shelf\"}}",
            )
            .replace(
                "\"type\": \"string\"",
                "\"type\": {\"option\": {\"handle\": \"label\"}}",
            )
    }

    #[test]
    fn a_handle_is_a_string_wherever_it_is() {
        let code = squeezed(&generated(&with_handles()).unwrap());
        for declared in [
            "fn push(&mut self, item: Item, shelf: ::std::string::String) -> ::std::option::Option<Item>;",
            "#[derive(Debug, Clone, PartialEq, Eq)] \
             pub enum Item { Red, Numbered { number: ::std::string::String, }, }",
            "pub struct Top { pub items: ::std::vec::Vec<::std::string::String>, \
             pub label: ::std::option::Option<::std::string::String>, }",
        ] {
            assert!(code.contains(declared), "{declared} is not in {code}");
        }
        // Read and written with the same code as any other field.
        assert!(code.contains("field(inputs, \"push\", \"shelf\")"));
        assert!(code.contains(
            "number: ::reglur_driver::wire::field(fields, \"Item.numbered\", \"number\")?"
        ));
    }

    #[test]
    fn the_trait_says_what_a_handle_that_was_never_given_out_looks_like() {
        let code = generated(&with_handles()).unwrap();
        assert!(code.contains("This rulebook has handles for: `shelf`, `order`, `label`."));
        assert!(code.contains("arrives as text beginning with `?`, such as `?shelf-7`."));

        assert!(!generated(SMALL).unwrap().contains("handles"));
    }

    #[test]
    fn the_start_of_a_scenario_is_given_its_run() {
        let code = squeezed(&generated(SMALL).unwrap());
        assert!(code.contains(
            "pub fn serve<D: Driver>( mut start: impl ::std::ops::FnMut(&::reglur_driver::Run) -> D, ) \
             -> ::std::process::ExitCode { \
             ::reglur_driver::serve(FINGERPRINT, move |run| session(start(run))) }"
        ));
    }

    #[test]
    fn mutual_recursion_boxes_inline_links_but_not_lists() {
        let text = SMALL
            .replace(r#""type": "int""#, r#""type": {"ref": "Top"}"#)
            .replace(
                r#""type": "string""#,
                r#""type": {"option": {"ref": "Item"}}"#,
            );
        let code = squeezed(&generated(&text).unwrap());
        assert!(code.contains("number: ::std::boxed::Box<Top>"));
        assert!(code.contains("label: ::std::option::Option<::std::boxed::Box<Item>>"));
        assert!(code.contains("items: ::std::vec::Vec<Item>"));
    }

    #[test]
    fn a_type_that_holds_itself_in_a_list_is_not_copy() {
        let text = SMALL.replace(
            "{\"name\": \"number\", \"type\": \"int\"}",
            "{\"name\": \"inside\", \"type\": {\"list\": {\"ref\": \"Item\"}}}",
        );
        let code = squeezed(&generated(&text).unwrap());
        assert!(code.contains("#[derive(Debug, Clone, PartialEq, Eq)] pub enum Item"));
    }

    #[test]
    fn two_names_that_become_one_in_rust_are_refused() {
        assert_eq!(
            generated(&SMALL.replace("\"popAll\"", "\"top\"")).unwrap_err(),
            "the action \"top\" and the observer \"top\" would both be called `top` in Rust"
        );
        assert_eq!(
            generated(&SMALL.replace("\"popAll\"", "\"announced\"")).unwrap_err(),
            "the action \"announced\" and the method for what was \"announced\" \
             would both be called `announced` in Rust"
        );
        assert_eq!(
            generated(&SMALL.replace("\"popAll\"", "\"limit\"")).unwrap_err(),
            "the action \"limit\" and the method for the time \"limit\" \
             would both be called `limit` in Rust"
        );
        assert_eq!(
            generated(&SMALL.replace("\"onDisk\"", "\"Limit\"")).unwrap_err(),
            "the observer \"Limit\" and the method for the time \"limit\" \
             would both be called `limit` in Rust"
        );
        // An input or a field may be called `limit`: only methods collide.
        assert!(generated(&SMALL.replace("\"howMany\"", "\"limit\"")).is_ok());
        assert_eq!(
            generated(&SMALL.replace("\"howMany\"", "\"Item\"")).unwrap_err(),
            "the input of push \"item\" and the input of push \"Item\" \
             would both be called `item` in Rust"
        );
        assert_eq!(
            generated(&SMALL.replace("\"numbered\"", "\"Red\"")).unwrap_err(),
            "the case \"red\" and the case \"Red\" would both be called `Red` in Rust"
        );
    }

    #[test]
    fn names_that_rust_cannot_use_are_refused() {
        assert_eq!(
            generated(&SMALL.replace("\"popAll\"", "\"pop'\"")).unwrap_err(),
            "the name \"pop'\" cannot be made into a Rust name"
        );
        assert!(generated(&SMALL.replace("Top", "Driver"))
            .unwrap_err()
            .starts_with("a type cannot be called \"Driver\""));
    }

    #[test]
    fn a_vocabulary_without_actions_is_refused() {
        let start = SMALL.find("\"actions\"").unwrap();
        let end = SMALL.find("\"returned\"").unwrap();
        let text = format!("{}\"actions\": [], {}", &SMALL[..start], &SMALL[end..]);
        assert_eq!(
            generated(&text).unwrap_err(),
            "it lists no actions, so there is nothing for a driver to do"
        );
    }
}
