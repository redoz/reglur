fn main() {
    for line in std::io::stdin().lines().map_while(std::result::Result::ok) {
        match parse(&line).and_then(|value| Payload::read(&value)) {
            Ok(output) => println!("{}", output.write().render()),
            Err(_) => println!("invalid"),
        }
    }
}
