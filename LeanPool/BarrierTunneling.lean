/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# BarrierTunneling

Original Lean formalization by Joe Bolle with Kai,
released under Apache-2.0 as in the file headers.
Candidate model only. Claims only what Lean proves.

A wave meets a barrier region of `n` lattice sites.
Inside the barrier the amplitude is evanescent: each
site multiplies it by a declared decay factor `q`
with `0 < q < 1`, so the amplitude after `n` sites is
`a0 * q ^ n` and the transmission is `(q ^ n) ^ 2`.
This project proves what follows from that specified
model: the site-by-site profile in closed form,
transmission as the exponential `(q ^ 2) ^ n`,
strict decrease and multiplicativity in thickness,
product bounds for heterogeneous barriers, the
geometric stored-intensity sum with a
thickness-independent bound, a least thickness beating
any positive target with exact thresholds at concrete
decay factors, the resonance exception in a declared
detuning model (exact resonance transmits everything
at every thickness, any positive detuning restores
suppression, and the defeating detuning window
shrinks exponentially), energy flux balance in the
resonant and amplitude models, the
thickness-versus-decay identifiability tradeoff and
its resolution by an incremental ratio, and explicit
falsification criteria.

Overlap fence. BounceInterface proves the
sharp-interface reflection law for one interface
between two media, with coherent stacks and lattice
flux. This project contains no impedance ratio and no
single-interface reflection coefficient; its object is
a finite-thickness region and evanescent suppression
across it, with thickness as the variable.
DefectBoundState concerns a state bound to a defect;
no bound-state energy or defect profile appears here.

Background record: Joseph Bolle, main paper, Zenodo
DOI 10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 Lean source. The decay factor `q` and
the detuning are declared inputs, not derived from a
barrier height, a wave energy, or C19 dynamics; the
C19 lattice foundation is Greg D. Partin's
construction (c19-core), credited distinctly, and
Partin is not a coauthor here. Deriving `q`, the
continuum limit, phase coherence beyond the declared
detuning model, and any measured value remain open.

Entry point: `LeanPool.BarrierTunneling.Imports`.
-/
