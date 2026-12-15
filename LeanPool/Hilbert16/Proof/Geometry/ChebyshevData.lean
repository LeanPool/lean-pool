/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions

/-!
# The explicit Chebyshev host data

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, lines 170–185,
and the orientation convention in §2.2, line 205. DAG node: `G01D_ChebyshevData`.

These definitions give the exact source curves and their common strict sublevel domain.
The upper levels use `Fin (2 * s)` with source index `j = i.val + 1`; the bottom level
is a separate constant. The normalization `M` is the supremum of the sum of the three
absolute values on the closed interval, as in the source.

The formulas are total for natural `s`. The source's hypothesis `2 ≤ s` belongs to
the subsequent height and geometry theorems. No boundedness, rationality, positivity,
root-count or Jordan-domain assertion is required as data in these definitions.
The geometric coordinates here are ordinary pairs of real numbers.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.ChebyshevData

/-- The first-kind polynomial `T_s` from source §2.1, line 170, with integer index. -/
def T (s : ℕ) : Polynomial ℝ :=
  Polynomial.Chebyshev.T ℝ (s : ℤ)

/-- The source's normalized Chebyshev function `f = T_s / 2`, §2.1, line 172. -/
def f (s : ℕ) (x : ℝ) : ℝ :=
  (T s).eval x / 2

/-- The common square `f(x)^2` in the source curves, §2.1, line 178. -/
def q (s : ℕ) (x : ℝ) : ℝ :=
  f s x ^ 2

/-- The bottom level `c₀ = 1/4` from source §2.1, line 172. -/
def bottomLevel : ℝ :=
  1 / 4

/-- The upper level `c_j` for `j = i.val + 1`, source §2.1, line 172.
The index ranges over exactly `1, …, 2s`; it never denotes the bottom level. -/
def level (s : ℕ) (i : Fin (2 * s)) : ℝ :=
  9 / 10 + ((i.val : ℝ) + 1) / (40 * (s : ℝ) + 20)

/-- The source polynomial `R = ∏_{j=1}^{2s} (X - c_j)`, §2.1, line 175. -/
def R (s : ℕ) : Polynomial ℝ :=
  ∏ i : Fin (2 * s), (Polynomial.X - Polynomial.C (level s i))

/-- The formal first derivative of the source polynomial `R`, §2.1, line 177. -/
def R1 (s : ℕ) : Polynomial ℝ :=
  (R s).derivative

/-- The formal second derivative of the source polynomial `R`, §2.1, line 177. -/
def R2 (s : ℕ) : Polynomial ℝ :=
  (R1 s).derivative

/-- The sum `|R(y)| + |R'(y)| + |R''(y)|` in source §2.1, line 177.
Each formal derivative is evaluated at the same real point `y`. -/
def controlIntegrand (s : ℕ) (y : ℝ) : ℝ :=
  |(R s).eval y| + |(R1 s).eval y| + |(R2 s).eval y|

/-- The exact real supremum `M` in source §2.1, line 177.
Its domain includes both endpoints of `[-2, 2]`. Finiteness and the formula for its
rational value are separate conclusions of `G01H_HeightControl`. -/
def M (s : ℕ) : ℝ :=
  sSup (controlIntegrand s '' Set.Icc (-2 : ℝ) 2)

/-- The rational real constant `10⁻⁶` in source §2.1, line 177. -/
def delta : ℝ :=
  1 / 1000000

/-- The exact source coefficient `ε = 10⁻⁶ / (1 + M)`, §2.1, line 177.
This uses `M` itself; positivity and rationality are proved in the height-control node. -/
def epsilon (s : ℕ) : ℝ :=
  delta / (1 + M s)

/-- The source height polynomial evaluated at `y`, §2.1, line 177. -/
def H (s : ℕ) (y : ℝ) : ℝ :=
  y ^ 2 + epsilon s * (R s).eval y

/-- The first defining function `A(x,y) = f(x)^2 + y^2 - 1`, source §2.1, line 179. -/
def A (s : ℕ) (p : ℝ × ℝ) : ℝ :=
  q s p.1 + p.2 ^ 2 - 1

/-- The second defining function `B(x,y) = f(x)^2 + H(y) - 1`, source §2.1, line 179. -/
def B (s : ℕ) (p : ℝ × ℝ) : ℝ :=
  q s p.1 + H s p.2 - 1

/-- The bottom defining function `C(x,y) = c₀ - y`, source §2.1, line 179. -/
def C (p : ℝ × ℝ) : ℝ :=
  bottomLevel - p.2

/-- The source domain `Ω = {A < 0, B < 0, C < 0}`, §2.1, Lemma `lem:geom` (3).
This is the full simultaneous strict sublevel set. -/
def domain (s : ℕ) : Set (ℝ × ℝ) :=
  {p | A s p < 0 ∧ B s p < 0 ∧ C p < 0}

/-- The source boundary `Γ = ∂Ω`, §2.1, Lemma `lem:geom` (3).
The topology is the usual product topology of the real plane. -/
def boundary (s : ℕ) : Set (ℝ × ℝ) :=
  frontier (domain s)

/-- The source positive quarter-turn `J(u,v) = (-v,u)`, §2.2, line 205. -/
def J (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2, p.1)

end Hilbert16.ChebyshevData
