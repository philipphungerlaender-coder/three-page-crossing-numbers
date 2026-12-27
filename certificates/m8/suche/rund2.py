"""Runden in Stufen (rund.py) und danach ganzzahliger Abstieg (ganz.py), am Ende exakte Pruefung.  Aufruf: rund2.py start.pkl bits ziel.pkl rand sekunden"""
import sys
from rund import *
from ganz import abstieg
if __name__ == "__main__":
    e = pickle.load(open(sys.argv[1], "rb")); rand = float(sys.argv[4]); r = runden(e, int(sys.argv[2]), rand, innen=40, laut=False); pickle.dump(r, open(sys.argv[3], "wb")); print("gerundet, kleinster Schlupf %.5f" % r["mi"], flush=True)
    r = abstieg(r, rand, float(sys.argv[5]), laut=False); print("nach Abstieg %.5f" % r["mi"], flush=True); pickle.dump(r, open(sys.argv[3], "wb"))
