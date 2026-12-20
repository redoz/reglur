"""Compare encoder selection, actual action JSON and driver decoding separately."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import codecgen
from compare import root
from compare_generic import paths, run_lean
from compare_recursive import published
from compare_types import drivers, exercise
from encoders import cases, labels, receive, shipment


def without_encoder(source):
    return source[:source.index("instance :")] + source[source.index("structure Shipment"):]


def variants(source):
    yield "derived", without_encoder(source)
    yield "explicit", source
    yield "extra", source.replace('("zone",', '("printed", .bool true), ("zone",')
    yield "substituted", source.replace("Lean.toJson label.zone", '.str "north"')
    yield "missing", source.replace(":= Lean.Json.mkObj [", """:=
    if label.priority.isNone then Lean.Json.mkObj [("zone", Lean.toJson label.zone)]
    else Lean.Json.mkObj [""")
    yield "renamed", source.replace('"zone"', '"area"')
    yield "wrong type", source.replace("Lean.toJson label.priority", '.str "high"')
    yield "scalar", source[:source.index("Lean.Json.mkObj")] + "Lean.toJson label.zone\n\n" + source[source.index("structure Shipment"):]


def compiled(text, path):
    p = run_lean(text + """
open Parcels
#eval IO.println (Lean.toJson (rulebook.vocabulary.get!, samples.map Action.send)).compress
""", path)
    if p.returncode:
        raise ValueError(f"{path}: {p.stdout} {p.stderr}")
    raw, actions = json.loads(p.stdout)
    return json.loads(raw), actions


def compare_values(source):
    file = None
    inputs, outputs, invalid = [], [], []
    for name, text in variants(source):
        expected = [shipment(items, cases[name]) for items in ([], labels)]
        for path in paths:
            vocabulary, actions = compiled(text, path)
            if file is None:
                file = vocabulary
            if vocabulary != file or actions != [{"send": {"item": v}} for v in expected]:
                raise ValueError((path, name, vocabulary, actions))
        value = actions[1]["send"]["item"]
        decoded = receive(value)
        if decoded is None:
            invalid.append(value)
        else:
            inputs.append(value)
            outputs.append(decoded)
    print("Both compilers matched eight encoder predictions with one vocabulary and fingerprint")
    return file, inputs, outputs, invalid


def precedence(source, file):
    bare = without_encoder(source)
    outer = bare.replace("structure Model", """instance : Lean.ToJson Shipment := ⟨fun _ => .str "packed"⟩
structure Model""")
    action = source.replace("declare_rulebook", """instance : Lean.ToJson Action := ⟨fun _ => .str "sent"⟩
declare_rulebook""")
    conditional = without_encoder(action).replace("instance : Lean.ToJson Action",
                                                 "instance [Lean.ToJson Label] : Lean.ToJson Action")
    generic = bare.replace("structure Shipment where\n  labels : List Label", """structure Batch (α : Type) where
  labels : List α""").replace("structure Model", """instance [Lean.ToJson α] : Lean.ToJson (Batch α) :=
  ⟨fun _ => .str "batch"⟩
abbrev Shipment := Batch Label
structure Model""")
    priority = source.replace("structure Shipment", """local instance (priority := high) : Lean.ToJson Label :=
  ⟨fun _ => .str "local"⟩
structure Shipment""")
    for path in paths:
        for text, expected in [(action, "sent"), (conditional, "sent"), (outer, {"send": {"item": "packed"}}),
                               (generic, {"send": {"item": "batch"}}),
                               (priority, {"send": {"item": {"labels": ["local", "local"]}}})]:
            vocabulary, actions = compiled(text, path)
            if actions[1] != expected or (text != generic and vocabulary != file):
                raise ValueError((path, actions, expected))
        # A supplied whole encoder leaves its parts alone unless separately needed.
        p = run_lean(outer + "\n#synth Lean.ToJson Parcels.Label", path)
        if not p.returncode or "failed to synthesize" not in p.stdout or "Parcels.Label" not in p.stdout:
            raise ValueError(p.stdout + p.stderr)
        independent = outer.replace("Shipment Shipment :=", "Shipment Label :=").replace(
            "[item], m", "item.labels, m")
        compiled(independent + "\nexample : Lean.ToJson Parcels.Label := inferInstance", path)
        bad = outer.split("def samples")[0].replace("Option Nat", "Option (Option Nat)") + "end Parcels"
        p = run_lean(bad, path)
        if not p.returncode or "adjacent options" not in p.stdout:
            raise ValueError(p.stdout + p.stderr)
    print("Action, whole value, generic and local priority matched; hidden, shared and invalid fields checked")


def obligations(values):
    raw = json.dumps(values)
    source = f'''import ReglurSpec.Vocabulary
open Lean ReglurSpec.Protocol.Vocabulary
example : encoderSelection ⟨true, false⟩ .existing := by unfold encoderSelection; decide
example : encoderSelection ⟨false, true⟩ .existing := by unfold encoderSelection; decide
example : encoderSelection ⟨false, false⟩ .derived := by unfold encoderSelection; decide
local instance (a b : Json) : Decidable (faithfulEncoding a b) := by
  unfold faithfulEncoding
  infer_instance
#eval show IO Unit from do
  let items := (Json.parse r#"{raw}"#).toOption.get!.getArr?.toOption.get!
  IO.println (toJson (items.map fun item => decide (faithfulEncoding items[0]! item))).compress
'''
    p = run_lean(source, os.pathsep.join(map(str, [paths[0], root / "rulebook/.lake/build/lib/lean"])))
    if p.returncode or json.loads(p.stdout) != [v == values[0] for v in values]:
        raise ValueError(p.stdout + p.stderr)
    print("Published selection and fidelity requirements matched")


def native(file, inputs, outputs, invalid):
    with TemporaryDirectory() as temp:
        d = Path(temp)
        wire = "".join(json.dumps(v) + "\n" for v in inputs + invalid)
        for cmd in codecgen.build(d, file):
            p = subprocess.run(cmd, input=wire, cwd=d, capture_output=True, encoding="utf8", check=True, timeout=30)
            decoded = [json.loads(v) if v != "invalid" else None for v in p.stdout.splitlines()]
            if decoded != outputs + [None] * len(invalid):
                raise ValueError(decoded)
    with TemporaryDirectory() as temp:
        d = Path(temp)
        for cmd in drivers(d, "Parcels", file, echo=True):
            exercise(d, cmd, file, outputs, invalid, inputs=inputs)
    print(f"C# and Rust: {len(inputs)} accepted and {len(invalid)} rejected per independent codec and reference driver")


if __name__ == "__main__":
    source = published(("faithfulEncoding",))["Parcels"]
    file, inputs, outputs, invalid = compare_values(source)
    precedence(source, file)
    obligations(inputs + invalid)
    native(file, inputs, outputs, invalid)
