"""Emit bidirectional codecs against the independently generated native data types."""
from itertools import count
import json
from pathlib import Path
import shutil
import subprocess

from declarations import declarations, needs_initializer
from methods import identifier, native, spelling, type_name

here = Path(__file__).resolve().parent


def csharp(file, outputs=None):
    variables = count()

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
        return ", ".join(convert(f["type"], f'{node}.GetProperty({json.dumps(f["name"])})', True)
                         for f in fields)

    def record(fields, owner):
        pairs = []
        for field in fields:
            prop = owner + "." + spelling(field["name"], "csharp")
            pairs.append(f'[{json.dumps(field["name"])}] = {convert(field["type"], prop, False)}')
        return "new JsonObject { " + ", ".join(pairs) + " }"

    yield "using System; using System.Collections.Generic; using System.Text.Json; using System.Text.Json.Nodes;"
    yield "namespace Sample.Rulebook;"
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
            tag = json.dumps(case["name"])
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


def rust(file):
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
    for name, definition in file["types"].items():
        yield f'impl Codec for {type_name(name, "rust")} {{'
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
            path = "Self::" + identifier(spelling(case["name"], "csharp"), "rust")
            if fields:
                yield f'({tag}, Some(body)) => Ok({path} {{ {members(fields, "body")} }}),'
                pattern = ", ".join(map(field_name, fields))
                value = f'Json::Object(Fields::from([({tag}.into(), {record(fields, "")})]))'
                writers.append(f"{path} {{ {pattern} }} => {value},")
            else:
                yield f"({tag}, None) => Ok({path}),"
                writers.append(f"{path} => Json::Text({tag}.into()),")
        yield '_ => Err("invalid case") } }'
        subject = "self" if writers else "*self"
        yield f"fn write(&self) -> Json {{ match {subject} {{"
        yield from writers
        yield "} } }"
    yield f'type Payload = {native(file["returned"], "rust")};'


def build(directory, file, *, driver=None):
    (directory / "Data.csproj").write_text("""<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Exe</OutputType>
    <TargetFramework>net11.0</TargetFramework>
    <Nullable>enable</Nullable>
    <TreatWarningsAsErrors>true</TreatWarningsAsErrors>
  </PropertyGroup>
</Project>""")
    shutil.copy(here / "Codec.cs", directory)
    cs, rs = [], []
    flags, cfg = [], []
    if driver:
        cs, rs, outputs = driver
        flags = ["-p:DefineConstants=DRIVER"]
        cfg = ["--cfg", "driver"]
        shutil.copy(here / "Host.cs", directory)
    (directory / "Data.cs").write_text("\n".join([*csharp(file, outputs if driver else None), *cs]), encoding="utf-8")
    subprocess.run(["dotnet", "build", "--nologo", "-v:q", "-p:NuGetAudit=false", *flags],
                   cwd=directory, check=True, timeout=90)
    source = (here / "codec.rs").read_text(encoding="utf-8") + "\n" + "\n".join([*rust(file), *rs])
    if driver:
        source += "\n" + (here / "host.rs").read_text(encoding="utf-8")
    (directory / "data.rs").write_text(source, encoding="utf-8")
    subprocess.run(["rustc", "--edition=2021", *cfg, "data.rs"], cwd=directory, check=True, timeout=60)
    return [["dotnet", "bin/Debug/net11.0/Data.dll"], [directory / ("data.exe" if (directory / "data.exe").exists() else "data")]]
