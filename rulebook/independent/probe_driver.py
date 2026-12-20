"""Probe peer for Signal and Turnstile. Record the runner's chosen paths."""
import json
import sys

trace, mode = sys.argv[1:]
log = open(trace, "a", encoding="utf-8")
seen = set()
for line in sys.stdin:
    request = json.loads(line)
    if request == "stop":
        break
    if "hello" in request:
        answer = request
    elif "start" in request:
        level, credit, history = 0, False, []
        run = request["start"]["run"]
        print(json.dumps(request["start"]), file=log, flush=True)
        answer = "started"
    else:
        action = request["perform"]["action"]
        print(json.dumps(action), file=log, flush=True)
        history.append(action)
        if mode == "interrupted" or (mode == "restart" and run.endswith("-x3")):
            break
        notices, views = [], []
        if action in ("tap", "enter", "prepare"):
            result = not credit if action == "tap" else credit and action == "enter"
            if action == "enter" and credit:
                notices = ["open"]
            credit = action != "enter"
            place = f"{action}/{result}"
        else:
            if action == "clear":
                level, result = 0, "reset"
            elif level == 7:
                result = "saturated"
            else:
                level = min(7, level + action["raiseBy"]["amount"])
                result = {"changed": {"high": level >= 4}}
                if level >= 4:
                    notices = [level == 7]
            views = [{"observer": "signal panel", "view": {
                "active": level > 0, "warning": level == 7 if level >= 4 else None,
                "lights": [level >= 2] if level else []}}]
            place = f"level/{level}"
        hits = [place]
        if len(history) == 4:
            hits.append("fourth")
        if mode in ("silent", "fail-silent") or (mode == "fixture" and action != "prepare"):
            hits = []
        if mode in ("fail", "fail-silent") or (mode == "single-failure" and run.endswith("-x2")):
            result = "unexpected"
        reached = [h for h in hits if h not in seen]
        seen.update(reached)
        answer = {"performed": {"returned": result, "announced": notices,
                                "sightings": views, "reached": reached}}
    print(json.dumps(answer), flush=True)
