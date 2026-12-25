import Reglur.Diagram.Canvas

namespace Reglur.Diagram

/-- A list map emits one announcement per item, including repeated items. -/
def reaction (collection announcement : String) : Option String := do
  guard (collection.length ≤ 20 && announcement.length ≤ 23)
  return canvas 672 172 <|
    heading 8 53 230 66 collection.capitalize
      ++ "<path d=\"M238 86H266V40H392m-8 -5l8 5-8 5M266 86V132H392m-8 -5l8 5-8 5\"/>"
      ++ lineLabel 327 30 "If empty" 15 ++ lineLabel 327 122 "For each item" 15
      ++ heading 396 10 268 60 "No announcements" ++ heading 396 102 268 60 announcement

end Reglur.Diagram
