fn main() -> std::process::ExitCode {
    serve(|_| Session(vec![]))
}

struct Session(Vec<r#struct>);

impl Driver for Session {
    fn r#return(&mut self, r#struct: r#struct) -> r#struct {
        let result = r#struct {
            namespace: r#struct.namespace,
            r#use: r#struct.r#use,
        };
        self.0.push(result.clone());
        result
    }

    fn announced(&mut self) -> Vec<r#struct> {
        std::mem::take(&mut self.0)
    }
}
