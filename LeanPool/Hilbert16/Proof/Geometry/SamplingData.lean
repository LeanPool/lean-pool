/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevData
public import LeanPool.Hilbert16.Proof.Geometry.PerturbationFamily
public import Mathlib.Topology.Connected.Basic

/-!
# Sampling data on the Chebyshev boundary

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 217–227;
the boundary is the one in §2.1, lines 179–185. DAG node: `G04D_SamplingData`.

The source index of `d s i` is `i.val + 1`, whereas that of `e s i` is `i.val`.
The polynomial coordinates are `0 = x` and `1 = y`, as in the existing perturbation
family. The component polynomials lift the existing Chebyshev host formulas, and `Z`
specializes the existing concentration-polynomial constructor.

The geometric sets use the existing pair coordinates of `ChebyshevData.boundary`.
An open edge is a connected component of the boundary with its vertices removed,
viewed as a subset of the plane. No edge count, finiteness, regularity, sample incidence
or positivity claim is part of these definitions. In particular, an edge sample set
can contain more than one point. Those properties belong to the geometry and sampling
theorems. The definitions are total in `s`; the source geometry requires `2 ≤ s`.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.SamplingData

/-- The source midpoint `d_l`, with `l = i.val + 1`, §2.3, line 219. -/
def d (s : ℕ) (i : Fin s) : ℝ :=
  (ChebyshevData.level s ⟨2 * i.val, by omega⟩ +
    ChebyshevData.level s ⟨2 * i.val + 1, by omega⟩) / 2

/-- The source level `e_l`, with `l = i.val`, §2.3, line 220.
The endpoints are exactly `89/100` and `97/100`; interior indices use `c_{2l},c_{2l+1}`.
At the unused value `s = 0`, the first endpoint branch takes precedence. -/
def e (s : ℕ) (i : Fin (s + 1)) : ℝ :=
  if h0 : i.val = 0 then 89 / 100
  else if hs : i.val = s then 97 / 100
  else (ChebyshevData.level s ⟨2 * i.val - 1, by omega⟩ +
    ChebyshevData.level s ⟨2 * i.val, by omega⟩) / 2

/-- The polynomial `heightProductA(Y) = ∏_{l=1}^s (Y-d_l)`, source §2.3, line 219. -/
def heightProductA (s : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∏ i : Fin s, (MvPolynomial.X 1 - MvPolynomial.C (d s i))

/-- The polynomial `heightProductB(Y) = ∏_{l=0}^s (Y-e_l)`, source §2.3, line 220. -/
def heightProductB (s : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∏ i : Fin (s + 1), (MvPolynomial.X 1 - MvPolynomial.C (e s i))

/-- The bivariate lift of `q(x) = (T_s(x)/2)^2`, source §2.1, lines 172–179.
It uses exactly `ChebyshevData.T`; all coefficients are embedded by `MvPolynomial.C`. -/
def qPolynomial (s : ℕ) : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.C (1 / 2 : ℝ) *
    (ChebyshevData.T s).eval₂ MvPolynomial.C (MvPolynomial.X 0)) ^ 2

/-- The polynomial representing `ChebyshevData.A`, source §2.1, line 179. -/
def APolynomial (s : ℕ) : MvPolynomial (Fin 2) ℝ :=
  qPolynomial s + MvPolynomial.X 1 ^ 2 - 1

/-- The polynomial representing `ChebyshevData.B`, source §2.1, lines 177–179.
Both `epsilon` and `R` are the existing host objects, with no replacement normalization. -/
def BPolynomial (s : ℕ) : MvPolynomial (Fin 2) ℝ :=
  qPolynomial s + (MvPolynomial.X 1 ^ 2 + MvPolynomial.C (ChebyshevData.epsilon s) *
    (ChebyshevData.R s).eval₂ MvPolynomial.C (MvPolynomial.X 1)) - 1

/-- The polynomial representing `ChebyshevData.C = c₀-y`, source §2.1, line 179. -/
def CPolynomial : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C ChebyshevData.bottomLevel - MvPolynomial.X 1

/-- The source concentration polynomial, §2.3, lines 224–227, specialized to the
explicit Chebyshev host and its sampling rows. This reuses the family constructor. -/
def Z (s : ℕ) : MvPolynomial (Fin 2) ℝ :=
  PerturbationFamily.concentrationPolynomial
    (APolynomial s) (BPolynomial s) CPolynomial (heightProductA s) (heightProductB s)

/-- All real intersections of the `A` curve with its sampling rows, §2.3, line 219.
Membership in the boundary is a theorem, not a restriction imposed here. -/
def samplesA (s : ℕ) : Set (ℝ × ℝ) :=
  {p | (∃ i : Fin s, p.2 = d s i) ∧ ChebyshevData.A s p = 0}

/-- All real intersections of the `B` curve with its sampling rows, §2.3, line 220.
In particular, both samples of an edge around an extremum are retained. -/
def samplesB (s : ℕ) : Set (ℝ × ℝ) :=
  {p | (∃ i : Fin (s + 1), p.2 = e s i) ∧ ChebyshevData.B s p = 0}

/-- The single bottom sample `(0,c₀)`, source §2.3, line 221. -/
def samplesC : Set (ℝ × ℝ) :=
  {(0, ChebyshevData.bottomLevel)}

/-- The union of all prescribed samples, source §2.3, lines 219–227. -/
def samples (s : ℕ) : Set (ℝ × ℝ) :=
  samplesA s ∪ samplesB s ∪ samplesC

/-- Boundary vertices: points of the actual `Γ` with at least two active factors.
Source: §2.1, Lemma `lem:geom`, and the edge decomposition in §2.3, line 217.
Intersections outside `Γ`, including auxiliary interpolation nodes, are excluded. -/
def vertices (s : ℕ) : Set (ℝ × ℝ) :=
  {p | p ∈ ChebyshevData.boundary s ∧
    ((ChebyshevData.A s p = 0 ∧ ChebyshevData.B s p = 0) ∨
      (ChebyshevData.A s p = 0 ∧ ChebyshevData.C p = 0) ∨
      (ChebyshevData.B s p = 0 ∧ ChebyshevData.C p = 0))}

/-- The open edges in source §2.3, line 217: the connected components of `Γ \ V`
as subsets of the ambient plane. Indexing by points of `Γ \ V` excludes the empty
component that Mathlib's `connectedComponentIn` assigns to points outside its set. -/
def openEdges (s : ℕ) : Set (Set (ℝ × ℝ)) :=
  Set.range fun p : {p : ℝ × ℝ // p ∈ ChebyshevData.boundary s \ vertices s} ↦
    connectedComponentIn (ChebyshevData.boundary s \ vertices s) p.val

/-- Select the existing host defining function for a component label, §2.3, lines 219–221. -/
def componentValue (s : ℕ) : PerturbationFamily.Component → (ℝ × ℝ) → ℝ
  | .A => ChebyshevData.A s
  | .B => ChebyshevData.B s
  | .C => ChebyshevData.C

/-- An `F` edge is a nonempty open edge contained in `F = 0`, source §2.3, lines 219–221.
This predicate does not assume that an edge has exactly one active component. -/
def IsComponentEdge (s : ℕ) (F : PerturbationFamily.Component) (E : Set (ℝ × ℝ)) : Prop :=
  E ∈ openEdges s ∧ E.Nonempty ∧ E ⊆ {p | componentValue s F p = 0}

/-- The complete sample set `Σ_E` of an edge, source §2.3, lines 219–227.
The formula also makes sense for an arbitrary set `E`; no sample is selected by choice. -/
def edgeSamples (s : ℕ) (E : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  E ∩ samples s

end Hilbert16.SamplingData
