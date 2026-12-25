# /// script
# requires-python = ">=3.11"
# dependencies = ["sympy"]
# ///
"""Referee (proof1): congruence-level certification of the modified construction for many (k, l)."""
import sys, io, contextlib
sys.path.insert(0, __import__("os").path.dirname(__file__))
import ref1_construct as rc

tot = 0
for L in (5, 6, 8, 12):
    for k in list(range(43, 400, 7)) + [1000, 1500, 2500]:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            b = rc.run(k, L, False)
        if b:
            print(buf.getvalue().strip())
        tot += b
print("total uncertified over sweep:", tot)
