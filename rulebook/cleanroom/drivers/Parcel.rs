use sample::{serve, Driver, Reading};

#[derive(Default)]
struct Scanner {
    scanned: u32,
    notices: Vec<String>,
}

impl Driver for Scanner {
    fn load_batch(&mut self, size: u32) -> u32 {
        self.scanned = size;
        size
    }

    fn scan2_d_label(&mut self) -> u32 {
        let previous = self.scanned;
        self.scanned += 1;
        previous
    }

    fn read_http_code(&mut self, parcel_id: String, use_cache: bool) -> u32 {
        if !use_cache {
            self.notices.push(parcel_id);
        }
        self.scanned
    }

    fn rack2_view(&mut self) -> Reading {
        Reading {
            scanned: self.scanned,
        }
    }

    fn announced(&mut self) -> Vec<String> {
        std::mem::take(&mut self.notices)
    }
}

fn main() -> std::process::ExitCode {
    serve(|_| Scanner::default())
}
