"""A protocol peer. It knows locker tokens, never the model's handle numbers."""
import json
import re
import sys
import time
from pathlib import Path


def send(value):
    print(json.dumps(value), flush=True)


mode, path = sys.argv[1:]
log = open(path, "a", encoding="utf-8")
run = None
issued = []
for line in sys.stdin:
    request = json.loads(line)
    print(json.dumps([time.monotonic(), request]), file=log, flush=True)
    if request == "stop":
        break
    if "hello" in request:
        greeting = request["hello"]
        assert greeting["protocol"] == 2
        if mode == "late-hello":
            time.sleep(2.4)
        if mode == "stale":
            greeting["fingerprint"] = "stale"
        send({"hello": greeting})
        continue
    if "start" in request:
        run = request["start"]["run"]
        assert re.fullmatch(r"[a-z0-9]{6}-\d{3,}", run)
        issued = []
        if mode == "scenario":
            time.sleep(0.25)
        send("started")
        continue
    group = "together" in request
    body = request["together" if group else "perform"]
    if mode == "always-eof" or (mode == "eof" and run.endswith("-001")):
        break
    if mode == "stall" and run.endswith("-001"):
        time.sleep(8)
        Path(path + ".overdue").touch()
    if mode == "garbage":
        print("not JSON", flush=True)
        continue
    if mode == "grace" and not issued and "openDoor" in body.get("action", {}):
        time.sleep(2.4)
    actions = body["actions"] if group else [body["action"]]
    results = [None] * len(actions)
    notices = []
    for i in reversed(range(len(actions))):
        action = actions[i]
        tag = None
        if action == "firstKey":
            keys = [issued[0]]
        elif action == "issueTag" or "scan" in action:
            keys = [issued[0]]
            tag = issued[0]
            if "scan" in action:
                assert action["scan"]["tag"] == tag
        elif "reserve" in action or "claim" in action:
            if "reserve" in action:
                owner = action["reserve"]["_owner"]
                assert owner == ("Al" if i else "Jo") + "-" + run
            token = "door-" + run.split("-")[-1] + "-" + str(len(issued))
            if mode == "alias" and issued:
                token = issued[0]
            issued.append(token)
            keys = [token] if "reserve" in action else []
            if "reserve" in action or action["claim"]["notify"]:
                notices.append(token)
        else:
            key = action["openDoor"]["key"]
            assert key == (issued[0] if issued else "?locker-99"), key
            keys = issued[:1]
            if issued and mode == "renamed":
                keys = ["replacement"]
        results[i] = {"keys": keys, "tag": tag}
    views = [{"observer": "issued keys", "view": {"keys": issued}}] if body["thorough"] else []
    if mode == "duplicate":
        views *= 2
    if mode == "short":
        results.pop()
    if mode == "bad-notices":
        notices = "unreadable"
    if group and mode in ("unknown", "alias"):
        notices = None
    send({"performedTogether" if group else "performed": {
        "returned": results if group else results[0],
        "announced": notices, "sightings": views}})
