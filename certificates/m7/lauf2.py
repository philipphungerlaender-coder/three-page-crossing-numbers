"""K_{7,n}, Fall 2: erste Naeherung mit dem ADMM-Verfahren aus kern.py. Aufruf: anz sek mu rand takt datei [start]"""
from kern import *
anz, sek, mu, rand, takt = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]); datei = sys.argv[6]
f = Fall(anz=anz); z = Zustand(f, sys.argv[7] if len(sys.argv) > 7 else None); t0 = time.time(); ts = t0
while time.time() - t0 < sek:
    z.schritt(mu, rand)
    if z.it % takt == 0: print("  " + z.zeile(t0), flush=True)
    if time.time() - ts > 400: z.sichern(datei); ts = time.time()
z.sichern(datei)
