use sample::{Finish, Ink, Swatch};

pub fn copy(item: Swatch) -> Swatch {
    Swatch {
        r#type: item.r#type,
        class: item.class,
        layers: item.layers.iter().copied().collect(),
        offset: item.offset,
    }
}

pub fn sample_swatch() -> Swatch {
    Swatch {
        r#type: Finish::HighGloss,
        class: "film".into(),
        layers: vec![
            Ink::Clear,
            Ink::RGBColor {
                red_level: 2,
                green_level: 3,
                blue_level: 4,
            },
        ],
        offset: None,
    }
}
