/-!
Small SVG vocabulary shared by the standalone print and screen drawings.
Labels are text, never SVG markup.
-/
namespace Reglur.Diagram

private def escape (s : String) : String :=
  ((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"

def text (x y : Nat) (s kind : String) (size : Nat) (stroke : String := "none") :=
  s!"<text class=\"{kind}\" x=\"{x}\" y=\"{y}\" font-size=\"{size}\" fill=\"#203c3b\" \
    stroke=\"{stroke}\">{escape s}</text>"

def box (x y w h : Nat) (kind fill stroke : String) :=
  s!"<rect class=\"{kind}\" x=\"{x}\" y=\"{y}\" width=\"{w}\" height=\"{h}\" fill=\"{fill}\" \
    stroke=\"{stroke}\" stroke-width=\"1\"/>"

def cardBody (x y width height : Nat) := box x y width height "card-body" "#ffffff" "#b6d2c8"

def heading (x y width height : Nat) (title : String) (size : Nat := 17) :=
  box x y width height "card-heading" "#e5f0e9" "#b6d2c8"
    ++ s!"<line x1=\"{x}\" x2=\"{x + width}\" y1=\"{y}\" y2=\"{y}\" stroke=\"#437e71\"/>"
    ++ "<g font-weight=\"bold\">" ++ text (x + width / 2) (y + height / 2 + 6) title "identity" size
    ++ "</g>"

-- Finish the whole outline before drawing any ink. Per-glyph paint order
-- lets the next letter's stroke cut into the preceding letter in print.
def lineLabel (x y : Nat) (label : String) (size : Nat := 16) :=
  "<g font-style=\"italic\" font-weight=\"400\">"
    ++ s!"<text class=\"edge-outline\" aria-hidden=\"true\" x=\"{x}\" y=\"{y}\" \
      font-size=\"{size}\" \
      fill=\"none\" stroke=\"#ffffff\" stroke-width=\"6\">{escape label}</text>"
    ++ text x y label "edge-label" size ++ "</g>"

def canvas (width height : Nat) (body : String) :=
  s!"<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 {width} {height}\" "
    ++ "font-family=\"Libertinus Serif\" text-anchor=\"middle\" stroke=\"#216960\" \
      stroke-width=\"1.6\" "
    ++ "stroke-linecap=\"round\" stroke-linejoin=\"round\" fill=\"none\">" ++ body ++ "</svg>"

end Reglur.Diagram
