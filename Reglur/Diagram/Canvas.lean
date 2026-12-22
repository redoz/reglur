/-! Small SVG vocabulary shared by the standalone print and screen drawings.
    Labels are text, never SVG markup. -/
namespace Reglur.Diagram

private def escape (s : String) : String :=
  ((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"

def text (x y : Nat) (s kind : String) (size : Nat) :=
  s!"<text class=\"{kind}\" x=\"{x}\" y=\"{y}\" font-size=\"{size}\" fill=\"#203c3b\" stroke=\"none\">{escape s}</text>"

def canvas (width height : Nat) (body : String) :=
  s!"<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 {width} {height}\" " ++
    "font-family=\"Libertinus Serif\" text-anchor=\"middle\" stroke=\"#216960\" stroke-width=\"1.6\" " ++
    "stroke-linecap=\"round\" stroke-linejoin=\"round\" fill=\"none\">" ++ body ++ "</svg>"

end Reglur.Diagram
