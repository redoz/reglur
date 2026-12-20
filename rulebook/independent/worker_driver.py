"""One ticket desk or counter per process, with a new world at each start."""
import json
import os
from pathlib import Path
import sys
import time

mode, directory, peers = sys.argv[1:]
root = Path(directory)
pid = str(os.getpid())
log = (root / f"{pid}.jsonl").open("x", encoding="utf-8")
for line in sys.stdin:
    msg = json.loads(line)
    print(json.dumps([time.monotonic(), msg]), file=log, flush=True)
    if msg == "stop":
        break
    if "hello" in msg:
        if mode == "greeting":
            time.sleep(1.2)
        answer = msg
    elif "start" in msg:
        run = msg["start"]["run"]
        index = int(run.split("-")[1])
        tickets = []
        value = 0
        if mode == "overlap":
            # A sequential implementation cannot pass this rendezvous.
            (root / f"{pid}.ready").touch()
            deadline = time.monotonic() + 3
            while len(list(root.glob("*.ready"))) < int(peers):
                if time.monotonic() > deadline:
                    (root / "missed").touch()
                    sys.exit(1)
                time.sleep(0.01)
        if mode == "scenario" and index == 1:
            time.sleep(0.35)
        if mode in ("expired", "run", "grace") and index <= 2:
            time.sleep(1.2)
        if mode == "start-eof" and index == 1:
            break
        answer = "started"
    else:
        if mode == "grace" and index == 1:
            time.sleep(1.1)
        if mode in ("cap", "mixed") and index in (1, 3, 5):
            break
        if mode in ("reset", "reset-fail") and index in (1, 3, 7, 9):
            break
        if mode == "malformed" and index == 1:
            print("not JSON", flush=True)
            continue
        if mode == "stall" and index == 1:
            time.sleep(6)
            (root / "overdue").touch()
        group = "together" in msg
        body = msg["together" if group else "perform"]
        actions = body["actions"] if group else [body["action"]]
        action = actions[0]
        views = []
        if "add" in action or "reset" in action:
            # Complete the second request first. Responses retain request order.
            results = []
            for operation in reversed(actions):
                if "reset" in operation:
                    value = operation["reset"]["value"]
                else:
                    value += operation["add"]["amount"]
                results.insert(0, value)
            answer = results if group else results[0]
            if body["thorough"]:
                views.append({"observer": "count", "view": {"total": value}})
            notices = []
        elif "takeNumber" in action:
            customer = action["takeNumber"]["customer"]
            answer = f"desk-{index}-{len(tickets)+1}"
            tickets.append(answer)
            notices = [customer.split("-")[0]]
        else:
            answer = action["callNumber"]["ticket"]
            if answer not in tickets:
                (root / "leaked").touch()
            notices = ["called"]
        if ((mode in ("mixed", "malformed") and index == 2) or
                (mode == "reset-fail" and index == 5) or
                (mode == "fail" and index in (1, 4))):
            notices = ["wrong"]
        answer = {"performedTogether" if group else "performed":
                  {"returned": answer, "announced": notices, "sightings": views}}
    print(json.dumps(answer), flush=True)
