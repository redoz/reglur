import Reglur.Diagram.Canvas

namespace Reglur.Diagram

/-- A list map emits one announcement per item, including repeated items. -/
def reaction (collection announcement : String) : Option String := do
  guard (collection.length ≤ 20 && announcement.length ≤ 23)
  return canvas 672 172 <|
    "<rect x=\"8\" y=\"53\" width=\"230\" height=\"66\" rx=\"8\"/>" ++
    text 123 92 collection.capitalize "identity" 17 ++
    "<path d=\"M238 86H266V40H392m-8 -5l8 5-8 5M266 86V132H392m-8 -5l8 5-8 5\"/>" ++
    text 327 30 "If empty" "condition" 15 ++ text 327 122 "For each item" "condition" 15 ++
    "<rect x=\"396\" y=\"10\" width=\"268\" height=\"60\" rx=\"8\"/>" ++
    text 530 46 "No announcements" "answer" 17 ++
    "<rect x=\"396\" y=\"102\" width=\"268\" height=\"60\" rx=\"8\" fill=\"#e3eee8\"/>" ++
    text 530 138 announcement "answer" 17

end Reglur.Diagram
