open Press Lean
def samples := [0,1,2,3,6,9].flatMap fun paper =>
  [0,5].flatMap fun printed => [false,true].map fun paused => Model.mk paper printed paused
def requests : List Action :=
  ([0,1,2,3].flatMap fun copies =>
    [0,1,2,3].map fun pages => .printPages (copies := copies) (pages := pages)) ++
  [.refill none,.refill (some 0),.refill (some 2),.halt]
#eval IO.println (toJson (samples.flatMap fun m => requests.map fun request =>
  let o := perform m request
  (o.returned,o.announced,o.model.paper,o.model.printed,o.model.paused))).compress
