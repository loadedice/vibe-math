"""Regenerate profile.png with Matplotlib using the same tables as check.py."""
from math import log2

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from check import tables

s = 16
v, w = tables(s)
excess = [log2(a) - log2(b) for a, b in zip(w, v)]
fig, ax = plt.subplots(figsize=(9, 3.6), layout="constrained")
ax.axvspan(s, 2*s, color="#ffe9cd")
ax.plot(range(4*s+1), excess[:4*s+1], color="#114666", lw=2.8)
ax.plot(range(s, 2*s+1), excess[s:2*s+1], color="#ad410c", lw=3)
for r, offset in [(s, (0, -21)), (2*s, (0, 10))]:
    ax.scatter(r, excess[r], color="#ad410c", zorder=3)
    ax.annotate(f"{excess[r]:.1f} bits", (r, excess[r]), xytext=offset,
                textcoords="offset points", ha="center", color="#823009")
ax.set(xlim=(0, 4*s), ylim=(38, 97), xlabel="Radius r (bit flips)",
       ylabel="F(r) − log₂ V(r)  (bits)")
ax.set_xticks([0, s, 2*s, 3*s, 4*s], ["0", "16 = s", "32 = 2s", "48", "64"])
ax.set_title("The candidate gains 30.7 bits above log volume between radii 16 and 32",
             loc="left", fontsize=13, weight="bold", color="#114666", pad=12)
ax.spines[["top", "right"]].set_visible(False)
ax.grid(axis="y", alpha=0.2)
fig.savefig("profile.png", dpi=170)
