"""Decode and compare callback reports without depending on the Python call stack."""

import json
import re

SPACE = re.compile(r"[ \n\t\r]*")
DECODER = json.JSONDecoder()


def loads(text):
    """Use the ordinary decoder on shallow reports, including its scalar grammar."""
    try:
        return json.loads(text)
    except RecursionError:
        return nested_value(text)


def nested_value(text):
    """Build arrays and objects on an explicit stack. The decoder still reads
    every string, literal and number and diagnoses malformed scalar tokens."""
    pos = SPACE.match(text).end()
    stack = []
    # The outer list receives the one root value, just like an array element.
    container = []
    key = None
    while True:
        ch = text[pos : pos + 1]
        if ch in ("[", "{"):
            child = [] if ch == "[" else {}
            stack.append((container, key))
            container = child
            pos = SPACE.match(text, pos + 1).end()
            end = "]" if ch == "[" else "}"
            if text[pos : pos + 1] == end:
                pos += 1
            else:
                if isinstance(container, dict):
                    key, pos = object_key(text, pos)
                continue
            value = container
            container, key = stack.pop()
        else:
            value, pos = DECODER.raw_decode(text, pos)

        while True:
            if isinstance(container, dict):
                container[key] = value
            else:
                container.append(value)
            pos = SPACE.match(text, pos).end()
            if not stack:
                if pos != len(text):
                    raise json.JSONDecodeError("Extra data", text, pos)
                return value
            ch = text[pos : pos + 1]
            if ch == ",":
                pos = SPACE.match(text, pos + 1).end()
                if isinstance(container, dict):
                    key, pos = object_key(text, pos)
                break
            if ch != ("}" if isinstance(container, dict) else "]"):
                raise json.JSONDecodeError("Expecting delimiter", text, pos)
            pos += 1
            value = container
            container, key = stack.pop()


def object_key(text, pos):
    if text[pos : pos + 1] != '"':
        raise json.JSONDecodeError("Expecting property name", text, pos)
    key, pos = DECODER.raw_decode(text, pos)
    pos = SPACE.match(text, pos).end()
    if text[pos : pos + 1] != ":":
        raise json.JSONDecodeError("Expecting colon", text, pos)
    return key, SPACE.match(text, pos + 1).end()


def equal(left, right):
    """Compare the JSON in two traces, including traces from separate runs."""
    pending = [(left, right)]
    while pending:
        a, b = pending.pop()
        if a is b:
            continue
        if isinstance(a, dict):
            if not isinstance(b, dict) or a.keys() != b.keys():
                return False
            pending.extend((v, b[k]) for k, v in a.items())
        elif isinstance(a, (list, tuple)):
            if type(a) is not type(b) or len(a) != len(b):
                return False
            pending.extend(zip(a, b))
        elif a != b:
            return False
    return True
