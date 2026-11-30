# Reads stdin as raw bytes, prints them as numbers and exits with 3.
from std.sys import exit


def main() raises:
    var data = open("/dev/stdin", "r").read_bytes()
    var s = String("")
    for b in data:
        s += String(Int(b)) + " "
    print(s)
    exit(3)
