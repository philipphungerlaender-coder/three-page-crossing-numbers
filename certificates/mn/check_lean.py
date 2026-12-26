"""Schreibt die Dateien Check0.lean bis Check4.lean (von den Daten unabhaengig). Aufruf: ordner Flag"""
import sys
muster=[(b,c,d) for b in range(3) for c in range(3) for d in range(3) if next((x for x in (b,c,d) if x),1)==1]   # 14 Muster der Seiten von vier festen Kanten
for w in range(5):
    o=["import BookCrossing.Flag.Word","import BookCrossing.Flag.Reduce",f"/-! The inequality for the cyclic order number {w}: one evaluation in the kernel for every choice of the pages of four edges. -/","namespace BookCrossing.Flag","-- one after the other, because every evaluation needs up to 1 GB of memory","set_option Elab.async false"]
    o+=[f"theorem c{w}_{b}{c}{d} : okV (ent (wa {w})) (ent (wb {w})) {b} {c} {d} = true := by decide +kernel" for b,c,d in muster]
    open(f"{sys.argv[1]}/Check{w}.lean","w").write("\n".join(o)+"\nend BookCrossing.Flag\n")
