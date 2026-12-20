use sample::Canopy;

pub fn copy(index: u32) -> Canopy {
    let empty = Canopy::Fork {
        branches: vec![],
        tip: None,
    };
    match index {
        1 => empty,
        2 => Canopy::Fork {
            branches: vec![Canopy::Bud, Canopy::Bud],
            tip: Some(Box::new(empty)),
        },
        _ => Canopy::Bud,
    }
}
