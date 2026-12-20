"""First reading of the 293-entry edition: predictions before consulting either compiler."""

expected = {
    "original": True, "value record": True, "value function": False, "value alias": True,
    "value family": False, "entity choice": False, "entity family": False, "missing key": False,
    "calculated key": False, "key alias": True, "domain choice": False, "empty": True,
    "nonlist": False, "not entity": False, "twice": False, "list alias": True,
    "manyToOne": True, "oneToOne": True, "oneToMany": True, "manyToMany": True,
    "unknown": False, "bare": False, "named": True, "wrong names": False, "range": False,
    "implicit": False, "unregistered": False, "not prop": False, "extra": False,
    "short": False, "alias": True, "anonymous": True, "wrong field": False, "nonfield": False,
    "not lifecycle": False, "wrong state": False, "unreachable": False, "outgoing": False,
    "no exit": False, "cycle": True, "no tag": True, "repeated edge": True,
    "repeated terminal": True, "invalid target and names": False, "range and target": False,
    "names and range": False, "bad field and life": False, "domain order": False,
}
