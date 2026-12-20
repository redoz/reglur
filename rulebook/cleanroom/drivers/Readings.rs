use sample::{
    SeriesOfListNat, SeriesOfOptionNat, SeriesOfTaggedOfStringBool, Station, TaggedOfStringBool,
};

pub fn copy(item: Station) -> Station {
    let sensor = item.sensor.readings;
    Station {
        history: SeriesOfListNat {
            readings: item.history.readings,
        },
        latest: SeriesOfOptionNat {
            readings: item.latest.readings,
        },
        sensor: SeriesOfTaggedOfStringBool {
            readings: TaggedOfStringBool {
                key: sensor.key,
                value: sensor.value,
            },
        },
    }
}
