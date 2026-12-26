"""Rechte Seite fuer nlp5.py: Beitrag der festen Basis (basis.npy aus basisvek.py) und des Zusatzterms mit kappa (g324.npy aus kappa.py). Aufruf: kappa, z. B. 0.15 ; Ausgabe rhs.npy"""
import sys,numpy as np
np.save('rhs.npy',np.load('basis.npy')+float(sys.argv[1])*np.load('g324.npy')/324)
