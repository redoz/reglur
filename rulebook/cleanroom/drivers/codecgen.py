"""Emit bidirectional codecs against the independently generated native data types."""
from itertools import count
import json
from pathlib import Path
import shutil
import subprocess

from declarations import declarations, needs_initializer
from methods import native, spelling, type_name

here = Path(__file__).resolve().parent


def csharp(file, outputs=None, namespace="Sample.Rulebook"):
    variables = count()
    wire = object()  # Internal key, never supplied by a JSON vocabulary.
    if outputs is not None:
        # Dispatch records are private. Their backing fields must not shorten
        # the metadata budget of the driver's public parameter names.
        cases = [{"name": f"Step{i}", wire: action["name"],
                  "fields": [{"name": f"Arg{j}", "type": field["type"], wire: field["name"]}
                             for j, field in enumerate(action["inputs"])]}
                 for i, action in enumerate(file["actions"])]
        file = {**file, "types": {**file["types"], "Call": {"choice": cases}}}

    def key(item):
        return json.dumps(item.get(wire, item["name"]))

    def convert(t, expr, reading):
        ty = native(t, "csharp")
        if isinstance(t, str):
            if reading:
                return {"nat": f"Natural({expr}.GetInt32())", "int": f"{expr}.GetInt32()",
                        "bool": f"{expr}.GetBoolean()", "string": f"Text({expr})"}[t]
            value = f"Natural({expr})" if t == "nat" else expr
            return f"JsonValue.Create({value})!"
        [(kind, inner)] = t.items()
        if kind == "ref":
            return f"Read{inner}({expr})" if reading else f"Write{inner}({expr})"
        if kind == "handle":
            return convert("string", expr, reading)
        var = f"v{next(variables)}"
        if kind == "list":
            call = "ReadList" if reading else "WriteList"
            return f"{call}({expr}, {var} => {convert(inner, var, reading)})"
        if kind == "option":
            if reading:
                return f"({expr}.ValueKind == JsonValueKind.Null ? ({ty})null : {convert(inner, expr, True)})"
            return f"({expr} is {{ }} {var} ? {convert(inner, var, False)} : null)"
        raise ValueError(t)

    def args(fields, node):
        return ", ".join(convert(f["type"], f'{node}.GetProperty({key(f)})', True)
                         for f in fields)

    def record(fields, owner):
        pairs = []
        for field in fields:
            prop = owner + "." + spelling(field["name"], "csharp")
            pairs.append(f'[{key(field)}] = {convert(field["type"], prop, False)}')
        return "new JsonObject { " + ", ".join(pairs) + " }"

    yield "using System; using System.Collections.Generic; using System.Text.Json; using System.Text.Json.Nodes;"
    yield f"namespace {namespace};"
    yield from declarations(file, "csharp")
    yield "internal static partial class Codec {"
    for name, definition in file["types"].items():
        declared = type_name(name, "csharp")
        yield f"private static {declared} Read{name}(JsonElement node) {{"
        if "record" in definition:
            fields = definition["record"]
            values = args(fields, "node")
            if needs_initializer(name, fields):
                prop = spelling(fields[0]["name"], "csharp")
                yield f'Object(node); return new {declared} {{ {prop} = {values} }}; }}'
            else:
                yield f'Object(node); return new {declared}({values}); }}'
            yield f'private static JsonNode Write{name}({declared} value) => {record(fields, "value")};'
            continue
        plain = all(not case["fields"] for case in definition["choice"])
        yield "var (tag, body) = Choice(node); return (tag, body.ValueKind) switch {"
        writers = []
        for case in definition["choice"]:
            tag = key(case)
            member = spelling(case["name"], "csharp")
            if not plain and member == name:
                member += "Case"
            path = f"{declared}.{member}"
            fields = case["fields"]
            kind = "Object" if fields else "Undefined"
            ctor = path if plain else f'new {path}({args(fields, "body")})'
            yield f"({tag}, JsonValueKind.{kind}) => {ctor},"
            output = (f'new JsonObject {{ [{tag}] = {record(fields, "item")} }}'
                      if fields else f"JsonValue.Create({tag})!")
            pattern = path + (" item" if fields else "")
            writers.append(f"{pattern} => {output},")
        yield "_ => throw new JsonException() }; }"
        yield f"private static JsonNode Write{name}({declared} value) => value switch {{"
        yield from writers
        if plain:
            yield "_ => throw new JsonException(),"
        yield "};"
    root = file["returned"]["ref"]
    for label, ty in (outputs or {}).items():
        yield f'internal static JsonNode? Encode{label}({native(ty, "csharp")} value) => {convert(ty, "value", False)};'
    yield f"private static JsonNode RoundTrip(JsonElement node) => Write{root}(Read{root}(node)); }}"


def rust(file, *, module=False):
    def field_name(f):
        return spelling(f["name"], "rust")

    def members(fields, source):
        return ", ".join(f'{field_name(f)}: {source}.field({json.dumps(f["name"], ensure_ascii=False)})?'
                         for f in fields)

    def record(fields, owner):
        entries = [f'({json.dumps(f["name"], ensure_ascii=False)}.into(), {owner}{field_name(f)}.write())'
                   for f in fields]
        return "Json::Object(Fields::from([" + ", ".join(entries) + "]))"

    yield from declarations(file, "rust")
    if module:
        yield "mod wire { use reglur_driver::{Codec, Fields, Json, Result};"
    for name, definition in file["types"].items():
        path = ("super::" if module else "") + type_name(name, "rust")
        yield f'impl Codec for {path} {{'
        yield "fn read(node: &Json) -> Result<Self> {"
        if "record" in definition:
            fields = definition["record"]
            yield 'if !matches!(node, Json::Object(_)) { return Err("expected record"); }'
            yield f'Ok(Self {{ {members(fields, "node")} }}) }}'
            yield f'fn write(&self) -> Json {{ {record(fields, "self.")} }} }}'
            continue
        yield "match node.choice()? {"
        writers = []
        for case in definition["choice"]:
            fields = case["fields"]
            tag = json.dumps(case["name"], ensure_ascii=False)
            path = "Self::" + spelling(case["name"], "rust", variant=True)
            if fields:
                yield f'({tag}, Some(body)) => Ok({path} {{ {members(fields, "body")} }}),'
                pattern = ", ".join(map(field_name, fields))
                value = f'Json::Object(Fields::from([({tag}.into(), {record(fields, "")})]))'
                writers.append(f"{path} {{ {pattern} }} => {value},")
            else:
                yield f"({tag}, None) => Ok({path}),"
                writers.append(f"{path} => Json::String({tag}.into()),")
        yield '_ => Err("invalid case") } }'
        subject = "self" if writers else "*self"
        yield f"fn write(&self) -> Json {{ match {subject} {{"
        yield from writers
        yield "} } }"
    if module:
        yield "}"
    else:
        yield f'type Payload = {native(file["returned"], "rust")};'


def build_csharp(directory, file, *, driver=None, namespace="Sample.Rulebook"):
    (directory / "Data.csproj").write_text("""<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Exe</OutputType>
    <TargetFramework>net11.0</TargetFramework>
    <Nullable>enable</Nullable>
    <TreatWarningsAsErrors>true</TreatWarningsAsErrors>
  </PropertyGroup>
</Project>""")
    def template(name):
        source = (here / name).read_text(encoding="utf8")
        (directory / name).write_text(source.replace("namespace Sample.Rulebook;", f"namespace {namespace};"),
                                      encoding="utf8")
    template("Codec.cs")
    cs, outputs, flags = [], None, []
    if driver:
        cs, outputs = driver
        flags = ["-p:DefineConstants=DRIVER"]
        template("Host.cs")
        shutil.copy(here / "ProbeLog.cs", directory)
        shutil.copy(here / "Run.cs", directory)
    (directory / "Data.cs").write_text("\n".join([*csharp(file, outputs, namespace), *cs]), encoding="utf-8")
    subprocess.run(["dotnet", "build", "--nologo", "-v:q", "-p:NuGetAudit=false", *flags],
                   cwd=directory, check=True, timeout=90)
    return ["dotnet", "bin/Debug/net11.0/Data.dll"]


def runtime_source():
    return "\n".join((here / name).read_text(encoding="utf8") for name in ("codec.rs", "host.rs"))


def runtime(directory):
    (directory / "runtime.rs").write_text(runtime_source(), encoding="utf8")
    lib = directory / "libreglur_driver.rlib"
    subprocess.run(["rustc", "--edition=2021", "--crate-name", "reglur_driver", "--crate-type=rlib",
                    "runtime.rs", "-o", lib], cwd=directory, check=True, timeout=60)
    return lib


def build_rust(directory, source, flags=()):
    (directory / "data.rs").write_text(source, encoding="utf-8")
    subprocess.run(["rustc", "--edition=2021", *flags, "data.rs"], cwd=directory, check=True, timeout=60)
    return [directory / ("data.exe" if (directory / "data.exe").exists() else "data")]


def build(directory, file):
    source = (here / "codec.rs").read_text(encoding="utf-8") + "\n" + "\n".join(rust(file))
    source += "\n" + (here / "roundtrip.rs").read_text(encoding="utf8")
    return [build_csharp(directory, file), build_rust(directory, source)]
