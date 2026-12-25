import Reglur.Wire

open Lean

namespace DriverProtocol

/-- Both validation drivers answer one stateless question per step. -/
def serveAction {Output : Type} [ToJson Output] (perform : Json → Except String Output)
    : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let send (reply : Json) := do
    output.putStrLn reply.compress
    output.flush
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let request ← IO.ofExcept (Json.parse line)
    if request == Json.str "stop" then break
    if let .ok hello := request.getObjVal? "hello" then
      let version ← IO.ofExcept (hello.getObjValAs? Nat "protocol")
      unless version == Reglur.protocol do
        throw (IO.userError "unsupported protocol")
      send (Json.mkObj
        [("hello", Json.mkObj [("protocol", toJson Reglur.protocol), ("fingerprint", .null)])])
    else if (request.getObjVal? "start").isOk then
      send (.str "started")
    else
      let answer ←
        IO.ofExcept do
          let action ← (← request.getObjVal? "perform").getObjVal? "action"
          perform action
      send (Json.mkObj [(
        "performed",
        Json.mkObj [("returned", toJson answer), ("announced", .arr #[]), ("sightings", .arr #[])]
      )])

def serve
    {Input Output : Type} [FromJson Input] [ToJson Output]
    (argument : String) (validate : Input → Except String Output)
    : IO Unit :=
  serveAction fun action => do
    validate (← (← action.getObjVal? "validate").getObjValAs? Input argument)

end DriverProtocol
