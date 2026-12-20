"""First reading of Recording.latest, diagnostic, oneScript and Concurrency.admissible."""
from itertools import permutations


def record(start, actions):
    for order in permutations(range(len(actions))):
        state = start
        for i in order:
            if actions[i] != "inspect":
                state = actions[i]
        yield order, state


first_reading = {
    "sample": True, "times value": True, "together value": False,
    "inside read": True, "inside expect": True, "inside result": False,
    "fixture": False, "singleton": False, "nested": False, "empty": False,
    "last response": False, "last notices": False, "one order fails": False,
    "different scripts": False, "literal left": True, "boolean": True,
}
