open Pantry Lean
#eval IO.println (toJson ((List.range 7).flatMap fun stock =>
  (List.range 4).flatMap fun held => (List.range 9).map fun amount =>
    let o := perform ⟨stock,held⟩ (.reserve amount)
    (o.returned,o.announced,o.model.stock,o.model.held))).compress
