"""First reading of the 380-entry edition. No compiler, vocabulary or search adapters."""
import json


def targets(prefix, values):
    return [prefix + ": " + v for v in values.split()]


replies = targets("handed back", "reserved unavailable retry locked collected expired")
notices = targets("announced", "ready watch released")
shelf = 'pickup "desk": '
waiting = shelf + "waiting is true"
locked = shelf + "locked is true"
possible = replies + notices + [waiting, locked]  # both false values seen at start
reader = 'Zoë "Z"'


def pick(model, seed):
    if model is None:
        return ("reserve", reader)
    state = ((seed + 1) * 11400714819323198485) % 2**64
    state = (state * 6364136223846793005 + 1442695040888963407) % 2**64
    return [("expire",), ("collect", reader, 4821), ("collect", reader, 1000)][(state >> 32) % 3]


def perform(model, action):
    if model is None:
        if action[0] == "reserve":
            return 0, [replies[0], notices[0], waiting]
        return None, [replies[1]]
    if action[0] == "reserve":
        return model, [replies[1], waiting]
    if action[0] == "expire":
        return None, [replies[5], notices[2]]
    if model == 3:
        return 3, [replies[3], waiting, locked]
    if action[2] == 4821:
        return None, [replies[4], notices[2]]
    if model == 2:
        return 3, [replies[3], notices[1], waiting, locked]
    return model + 1, [replies[2], waiting]


def search(models, draws, everything):
    remaining = [t for t in possible if everything or t != replies[1]]
    queue = {None: []}
    found = {}
    visits = 0
    while visits < min(models, len(queue)) and remaining:
        model = list(queue)[visits]
        actions = dict.fromkeys(pick(model, visits * draws + i) for i in range(draws))
        visits += 1
        for action in actions:
            current, path = model, queue[model]
            for repeat in range(60 if visits <= 50 else 1):
                after, hits = perform(current, action)
                path = path + [action]
                if not repeat:
                    queue.setdefault(after, path)
                for hit in hits:
                    if hit in remaining:
                        remaining.remove(hit)
                        found[hit] = path
                if current == after or not remaining:
                    break
                current = after
            if not remaining:
                break
    return visits, found, remaining


def call(action):
    if len(action) == 1:
        return action[0]
    text = json.dumps(action[1], ensure_ascii=False)
    if len(action) == 2:
        return f"reserve {text}"
    return f"collect (patron := {text}) (pin := {action[2]})"


def predict(models, draws, everything):
    visits, found, missing = search(models, draws, everything)
    # Assume one suggestion per target, discovery order, numbered from one.
    lines = [f"Visited {visits} models."]
    for i, (target, path) in enumerate(found.items(), 1):
        lines += ["", f'@[scenario {json.dumps(target)}]', f"def suggestion{i} : Scenario Unit := do"]
        lines += ["  " + call(a) for a in path]
    lines += ["Not reached: " + t for t in missing]
    return "\n".join(lines) + "\n"


budgets = [(0, 3), (1, 3), (2, 1), (2, 7), (8, 2), (8, 9)]

if __name__ == "__main__":
    print(predict(8, 9, False))
