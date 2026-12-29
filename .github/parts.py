"""Splits the theorems in comparator.json into two parts, because one job of the workflow would take longer than GitHub allows.

    parts.py PART          writes part.json, the configuration of `lake comparator` for this part
    parts.py --names PART  prints the names for `leanexport`: the theorems of this part and the constants that comparator looks up in every export

PART is K8 (the theorems about K_{8,n}) or others."""
import json
import sys

CONSTANTS = """Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"""

config = json.load(open("comparator.json"))
parts = {"K8": [t for t in config["theorem_names"] if ".K8." in t], "others": [t for t in config["theorem_names"] if ".K8." not in t]}
assert parts["K8"] and parts["others"] and len(parts["K8"]) + len(parts["others"]) == len(config["theorem_names"])
names = parts[sys.argv[-1]]
if sys.argv[1] == "--names":
    print(" ".join(names + CONSTANTS.split()))
else:
    config["theorem_names"] = names
    json.dump(config, open("part.json", "w"), indent=2)
