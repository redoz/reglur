"""A tank gauge whose reported levels can diverge from the model."""
import json
import sys

mode, log = sys.argv[1:]
with open(log, "a", encoding="utf-8") as trace:
    for line in sys.stdin:
        msg = json.loads(line)
        print(line.strip(), file=trace, flush=True)
        if msg == "stop":
            break
        if "hello" in msg:
            answer = msg
        elif "start" in msg:
            scenario = msg["start"]["scenario"]
            level, step, plots = 5, 0, []
            answer = "started"
        else:
            step += 1
            group = "together" in msg
            body = msg["together" if group else "perform"]
            actions = body["actions"] if group else [body["action"]]
            if mode in ("interrupt", "mixed") and scenario in (
                    "Top up twice", "Read after a quick pour", "random 0"):
                break
            returned = []
            notices = []
            for action in actions:
                if "prepare" in action:
                    plots = [action["prepare"]["number"]]
                    returned.append(True)
                    continue
                if "plant" in action:
                    number = action["plant"]["number"]
                    returned.append(number not in plots)
                    if number not in plots:
                        plots.insert(0, number)
                        notices.append("planted")
                    continue
                if "prime" in action:
                    level = action["prime"]["litres"]
                else:
                    level = min(20, level + action["pour"]["litres"])
                    notices.append("filled")
                returned.append(level)
            reading = level
            if mode == "different" and notices:
                returned, notices = [0] * len(actions), ["different"]
                reading = min(20, level + 1)
            if scenario == "Top up twice":
                if mode == "first" and step == 1:
                    reading = 4
                if mode == "previous":
                    reading = 12 if step == 1 else 11
                if mode == "both":
                    reading = 25
            if scenario == "Partly full tank":
                if mode == "setup" and step == 1:
                    returned = [0]
                if mode == "setup-view" and step == 1:
                    reading = 16
                if mode in ("after-setup", "mixed") and step == 2:
                    reading = 16
            if scenario == "Read after a quick pour" and step == 3:
                if mode == "gap":
                    reading = 1
                if mode == "gap-limit":
                    reading = 21
            if group and mode == "group":
                reading = 23
            if group and mode == "short":
                returned.pop()
            if scenario == "random 1" and mode == "generated":
                reading = 21
            view = {"litres": reading} if mode != "bad-view" else {}
            views = [{"observer": "tank gauge", "view": view}]
            if plots:
                if mode == "lost" and step == 2:
                    plots = []
                views = [{"observer": "plot register", "view": {"plots": plots}}] if body["thorough"] else []
            if mode == "duplicate":
                views *= 2
            answer = {"performedTogether" if group else "performed": {
                "returned": returned if group else returned[0],
                "announced": notices, "sightings": views}}
        print(json.dumps(answer), flush=True)
