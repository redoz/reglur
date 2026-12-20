fn main() -> std::process::ExitCode {
    serve(|_| Session::default())
}

#[derive(Default)]
struct Session {
    stock: u32,
    labels: Vec<String>,
}

impl Driver for Session {
    fn fill(&mut self, quantity: u32) -> u32 {
        self.stock = quantity;
        quantity
    }

    fn receive(&mut self, quantity: u32, labels: Vec<String>) -> u32 {
        self.stock += quantity;
        self.labels.extend(labels);
        quantity
    }

    fn count_stock(&mut self) -> u32 {
        self.stock
    }

    fn shelf(&mut self) -> Balance {
        Balance { units: self.stock }
    }

    fn audit(&mut self) -> Balance {
        self.shelf()
    }

    fn announced(&mut self) -> Vec<String> {
        std::mem::take(&mut self.labels)
    }
}
