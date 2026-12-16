/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Tactic.DeriveFintype
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Adelic.Defs
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Price

/-!
# Paper 1, thm:S (two-gate sensor principle)

See the final declaration `SensorPrinciple`.

We also prove a different, single-gate variant (Tensor.Sensor) in the
library. The present statement is to include, specifically, the result as
given in the paper (including its constants). Here and below the word
"include" allows strengthening.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo

open OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker

/-! ## Parameters and geometry -/

/-- Logarithm to base two. -/
abbrev lg := Real.logb 2

/-- Numerical parameters of the two-gate sensor principle. -/
structure Levels where
  /-- Base budget exponent. -/
  b : ℝ
  /-- Additional exchange budget exponent. -/
  h : ℝ
  /-- Size constant in the bounds for the sensor. -/
  C : ℝ
  /-- Positive gap used in the rank and geometry estimates. -/
  η : ℝ
  /-- Scale base for the budget bounds. -/
  k : ℝ
  /-- Gain parameter governing the slope and accuracy. -/
  G : ℝ
  /-- Allowance in the size and approximation bounds. -/
  A : ℝ
  /-- Number of auxiliary categories available to each gate. -/
  J : ℕ

namespace Levels
variable (p : Levels)

/-- Polynomial scale used in the gain and accuracy bounds. -/
def P : ℝ := 10^4 * (p.C + p.b + p.h)^2
/-- Slope determined by the gain divided by the logarithm of the scale. -/
def γ : ℝ := p.G / lg p.k
/-- Smallness bound for the accumulated rank corrections. -/
def s : ℝ := (2:ℝ)^(-12 * (p.P+10) * p.G)
/-- Precision multiplier formed from the size allowance and positive gap. -/
def R : ℝ := 10^6 * p.P * p.A / p.η

/-- We allow real scale, b and h. -/
structure Valid : Prop where
  bread : 1 ≤ p.b
  hexchange : 0 ≤ p.h
  dim : 2 ≤ p.C
  gap : 0 < p.η
  gap_le : p.η ≤ 1
  scale : 2 ≤ p.k
  gain : 10^6 * p.P / p.η ≤ p.G
  allowance : 2 ≤ p.A
  cat : 0 < p.J
  slope : p.γ ≤ 1/100

end Levels

/-- Height of the sensor diagram at the given slope. -/
def ht (γ : ℝ) := Real.sqrt (γ + γ^2)

/-- Chord and rail sites for the two gates, and their common hub. -/
inductive Site : Type where
  | chord (i : Bool)
  | rail (i : Bool)
  | hub
  deriving DecidableEq, Fintype

open Site

/-- Planar position of each sensor site at the given slope. -/
def point (γ : ℝ) : Site → Plane
  | chord i => !₂[if i then 1 else 0, 0]
  | rail i => !₂[if i then 1 else 0, ht γ]
  | hub => !₂[1/2, ht γ]

/-- Collections of at least two sites sharing an alphabet. -/
abbrev Label := { I : Finset Site // 2 ≤ I.card }
/-- A site participating in the specified joint label. -/
abbrev Leg (I : Label) := { s // s ∈ I.val }

scoped instance (I : Label) : Nonempty (Leg I) :=
  I.val.nonempty_coe_sort.mpr (Finset.card_pos.mp (lt_of_lt_of_le (by decide) I.property))

/-- Half-perimeter of the label, by shapes (at the stated small positive slope).

* At most three sites: maximum half-perimeter of inscribed triangle
  (allow degenerate, including repeated vertices).
* Four or five: a triangle if missing a chord end, trapezoid if missing
  a rail end, rectangle otherwise.
-/
def perimeter (γ : ℝ) (I : Label) : ℝ :=
  if I.val.card ≤ 3 then
    Finset.univ.sup' Finset.univ_nonempty fun t : Leg I × Leg I × Leg I =>
      perim3 (point γ t.1) (point γ t.2.1) (point γ t.2.2)
  else if ∃ i, chord i ∉ I.val then
    (1 + ht γ + Real.sqrt (1 + (ht γ)^2)) / 2
  else if ∃ i, rail i ∉ I.val then
    (2 + ht γ + γ) / 2
  else
    1 + ht γ

/-! ## Copy format -/

/-- One alphabet per set of sites: this just combines all labels there,
using the product basis. The two gates are indexed by `i : Bool` (`false`
left, `true` right). Out/In on memory refer to outer/inner port. -/
structure Shape (p : Levels) where
  /-- Size bound for the outer gate states. -/
  N : ℝ
  /-- Budget bound for the second size parameter. -/
  M : ℝ
  /-- Alphabet size of every shared label. -/
  alphabet : Label → ℕ
  alphabet_pos : ∀ I, 0 < alphabet I
  /-- Number of outer states for each gate. -/
  state : Bool → ℕ
  /-- Number of common middle states. -/
  middle : ℕ
  /-- Size of the outer memory at each gate. -/
  memOut : Bool → ℕ
  /-- Size of the inner memory at each gate. -/
  memIn : Bool → ℕ

namespace Shape
variable {p : Levels} (s : Shape p)

/-- Bounded index of a symbol in the shared alphabet. -/
abbrev Symbol (I : Label) := Fin (s.alphabet I)
/-- Symbol assignments to all legs of all shared labels. -/
abbrev Entry := ∀ I, Leg I → s.Symbol I
/-- Shared symbols incident to one site. -/
abbrev Local (x : Site) := ∀ I : { I : Label // x ∈ I.val }, s.Symbol I.val

/-- Restrict a full entry to the shared labels incident to the selected site. -/
def atSite (e : s.Entry) (x : Site) : s.Local x := fun I => e I.val ⟨x, I.property⟩

/-- Entry in product of shared labels. -/
def Y (e : s.Entry) : ℂ := ∏ I, if ∀ i j, e I i = e I j then 1 else 0

/-- Sum of the perimeter-weighted logarithmic alphabet sizes. -/
def price : ℝ := ∑ I, perimeter p.γ I * lg (s.alphabet I)
/-- Logarithmic contribution of the size parameters and auxiliary categories. -/
def baseline : ℝ := lg s.N + lg s.M + lg p.J

/-- Conditions relating the copy size and the gate states to the available budgets. -/
structure Valid (m : ℕ) : Prop where
  N_one : 1 ≤ s.N
  M_one : 1 ≤ s.M
  N_le : s.N ≤ (2:ℝ)^(p.A*m)
  M_le : s.M ≤ p.C * p.k^(p.b+p.h)
  size_le : (Fintype.card s.Entry : ℝ) ≤ (2:ℝ)^(p.A*m)
  state_le (i) : s.state i ≤ s.N
  middle_le : s.middle ≤ s.N
  out_le (i) : s.memOut i ≤ s.M
  in_le (i) : s.memIn i ≤ s.M
  target : s.baseline + (p.b+2*p.h)*p.G - 10*lg p.C ≤ s.price

/-- Outer state index for the selected gate. -/
abbrev State (i) := Fin (s.state i)
/-- Common middle state index. -/
abbrev Mid := Fin s.middle
/-- Outer memory index of the selected gate. -/
abbrev Out (i) := Fin (s.memOut i)
/-- Inner memory index of the selected gate. -/
abbrev In (i) := Fin (s.memIn i)

/-- Row index consisting of an outer state and outer memory. -/
abbrev Row (i) := s.State i × s.Out i
/-- Column index consisting of a middle state and inner memory. -/
abbrev Col (i) := s.Mid × s.In i
/-- Choice of the two outer gate states. -/
abbrev StatePair := ∀ i, s.State i
/-- Choice of the outer and inner memories at both gates. -/
abbrev Memory := ∀ i, s.Out i × s.In i
/-- Two outer states together with the two gates' memories. -/
abbrev Seam := s.StatePair × s.Memory
/-- Seam and auxiliary category choices for the two gates. -/
abbrev Route := s.Seam × (Bool → Fin p.J)

/-- Indices available to the stop besides external indices. -/
def Plug : Site → Type
  | chord i => s.State i
  | rail i => s.Out i × Fin p.J
  | hub => ∀ i, s.In i × Fin p.J

/-- Read the data of a route that is visible at the selected sensor site. -/
def plug (r : s.Route) : ∀ x, s.Plug x
  | chord i => r.1.1 i
  | rail i => ((r.1.2 i).1, r.2 i)
  | hub => fun i => ((r.1.2 i).2, r.2 i)

/-- Local factors indexed by each site's assignment and route data. -/
abbrev Stops (R : Type) := ∀ x, s.Local x → s.Plug x → R
/-- Both gates with outer ports as row. -/
abbrev Gates (R : Type) := ∀ i, Matrix (s.Row i) (s.Col i) R

section
variable {R : Type} [CommSemiring R]

/-- Contract the two gate entries over their common middle state. -/
def seam (g : s.Gates R) (z : s.Seam) : R :=
  ∑ k : s.Mid, ∏ i, g i (z.1 i, (z.2 i).1) (k, (z.2 i).2)

/-- Sum the seam contributions weighted by all local site factors. -/
def close (v : s.Seam → R) (t : s.Stops R) (e : s.Entry) : R :=
  ∑ r : s.Route, v r.1 * ∏ x : Site, t x (s.atSite e x) (s.plug r x)

/-- Output obtained by contracting the two gates with the local factors. -/
def output (g : s.Gates R) (t : s.Stops R) : s.Entry → R :=
  s.close (s.seam g) t

end

/-! ## Cell-sum seam test -/

/-- Cell sizes (ignore zero-sized terms). -/
structure Cell where
  /-- Number of possible end-state indices in a cell. -/
  n : ℕ
  /-- Number of possible end-memory indices in a cell. -/
  r : ℕ
  /-- Size of the auxiliary cell index. -/
  D : ℕ
  n_pos : 0 < n
  r_pos : 0 < r
  D_pos : 0 < D

/-- Pair of end-state choices in the cell. -/
abbrev Cell.N (c : Cell) := Bool → Fin c.n
/-- Pair of end-memory choices in the cell. -/
abbrev Cell.U (c : Cell) := Bool → Fin c.r
/-- Cell summation indices including the two end choices and auxiliary index. -/
abbrev Cell.Plan (c : Cell) := (c.N × c.U) × Fin c.D

/-- Factors for filling a cell with values over the selected coefficient type. -/
structure Fill (c : Cell) (R : Type) where
  /-- Cell factor at the selected end and its state and local indices. -/
  atEnd (i) : s.State i → Fin c.n → Fin c.r → R
  /-- Cell factor involving the two end-state indices and the auxiliary index. -/
  atMid : c.N → Fin c.D → R
  /-- Cell factor involving the seam memory and auxiliary cell indices. -/
  atHub : s.Memory → c.U → Fin c.D → R

/-- Evaluate one filled cell by summing over its internal choices. -/
def cell {c : Cell} {R : Type} [CommSemiring R] (f : s.Fill c R) (z : s.Seam) : R :=
  ∑ h : c.Plan, f.atMid h.1.1 h.2 * f.atHub z.2 h.1.2 h.2 *
    ∏ i, f.atEnd i (z.1 i) (h.1.1 i) (h.1.2 i)

/-- Family of test cells obeying the volume, shape, and gap bounds. -/
structure Cells where
  /-- Exponent controlling the number of cells. -/
  ν : ℝ
  /-- Exponent controlling the memory width of each cell. -/
  τ : ℝ
  /-- Number of cells in the family. -/
  num : ℕ
  /-- Cell assigned to each index of the family. -/
  c : Fin num → Cell
  ν_nonneg : 0 ≤ ν
  τ_nonneg : 0 ≤ τ
  gap : ν + 2*τ ≤ p.b + 2*p.h - p.η
  count : num ≤ p.C * p.k^ν
  slant (i) : (c i).r ≤ p.C * p.k^τ
  rise (i) : ht p.γ * lg (c i).D ≤ 1
  volume : ∑ i, ((c i).n : ℝ) * (c i).r ≤ p.C * s.N

/-- Sum the contributions of all the filled cells to the seam. -/
def cells (l : s.Cells) {R : Type} [CommSemiring R] (f : ∀ i, s.Fill (l.c i) R)
    (z : s.Seam) : R :=
  ∑ i, s.cell (f i) z

/-- A pair of gates whose seam can be represented as a valid cell sum. -/
def Terminal {K : Type} [Field K] (g : s.Gates K) : Prop :=
  ∃ l f, s.seam g = s.cells l f

/-! ## Families and height charges -/

/-- Pair of gates with polynomial entries in a common parameter type. -/
structure Family (E : Type) [Field E] where
  /-- Type of parameters appearing in the gate entries. -/
  Param : Type
  [finite : Finite Param]
  /-- Polynomial gate matrices of the family. -/
  gates : s.Gates (MvPolynomial Param E)

attribute [instance] Family.finite

namespace Family
variable {s} {E : Type} [Field E] (F : s.Family E)

/-- Evaluate the parameters and map the coefficients through the supplied ring homomorphism. -/
def specialize {K : Type} [Field K] (σ : E →+* K) (x : F.Param → K) : s.Gates K :=
  fun i => (F.gates i).map (MvPolynomial.eval₂Hom σ x)

/-- Uniform total-degree bound for the polynomial gate entries. -/
def Degree (d : ℕ) : Prop :=
  ∀ i a b, (F.gates i a b).totalDegree ≤ d

/-- Summable height bound on the coefficients over the archimedean and finite places. -/
def Height (m : ℕ) (H : ℝ) : Prop :=
  ∃ h : Option Nat.Primes → ℝ,
    (∀ v, 0 ≤ h v) ∧ Summable h ∧ (∑' v, h v) ≤ H*m ∧
    ∀ (v : Emb E) i a b,
      if v.base = none then
        ∑ t ∈ (F.gates i a b).support, v.abv ((F.gates i a b).coeff t)
          ≤ (2:ℝ)^(h v.base)
      else ∀ t, v.abv ((F.gates i a b).coeff t) ≤ (2:ℝ)^(h v.base)
end Family

/-! ## Good operation and tree of transfers -/

/-- Gauges from a new family to current coordinates. -/
structure Gauge (K : Type) [Field K] where
  /-- Invertible change of basis in the outer state space of each gate. -/
  outer (i) : (Matrix (s.State i) (s.State i) K)ˣ
  /-- Invertible change of basis in the shared middle space. -/
  inner : (Matrix s.Mid s.Mid K)ˣ

/-- Right multiplication factor on the middle space for the selected gate. -/
def right {K : Type} [Field K] (h : s.Gauge K) : Bool → Matrix s.Mid s.Mid K
  | false => h.inner.val
  | true => h.inner.inv.transpose

/-- Apply a gauge change to the outer and middle state spaces of both gates. -/
def gauge {K : Type} [Field K] (h : s.Gauge K) (g : s.Gates K) : s.Gates K :=
  fun i =>
    ((h.outer i).val ⊗ₖ (1 : Matrix (s.Out i) (s.Out i) K)) * g i *
    (s.right h i ⊗ₖ (1 : Matrix (s.In i) (s.In i) K))

/-- Rank cost at most r. -/
def Cost {K : Type} [Field K] (r : ℝ) (g : s.Gates K) : Prop :=
  ∀ i, (g i).rank ≤ r * (s.N * s.M)

/-- A current copy is the new one plus rank correction plus small error. -/
def Close {K : Type} [NormedField K] (r prec : ℝ) (g g' : s.Gates K) : Prop :=
  ∃ c, s.Cost r c ∧ ∀ i a b, ‖g i a b - (g' i a b + c i a b)‖ ≤ (2:ℝ)^(-prec)

variable {E : Type} [Field E]

/-- Good operation (pad a missing summand by a copy with zero stop). -/
def Good (r : ℝ) (F : s.Family E) : Prop :=
  ∃ (σ : E →+* ℂ)
    (x : Bool → F.Param → ℂ)
    (c : Bool → s.Gates ℂ)
    (t : Bool → s.Stops ℂ),
    (∀ i, s.Cost r (c i)) ∧
    4 * ∑ e, ‖s.Y e - (∑ i, s.output (F.specialize σ (x i) + c i) (t i) e)‖ ^ 2
      ≤ ∑ e, ‖s.Y e‖ ^ 2

/-- Continuation after simultaneous test. `pre` is rank charge so far. -/
def Move {K : Type} [NormedField K] (more : ℝ → s.Family E → Prop)
    (j : ℕ) (pre prec : ℝ) (g : Bool → s.Gates K) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ pre + r ≤ p.s ∧ (
    (∀ i, ∃ g', s.Terminal g' ∧ s.Close r prec (g i) g')
    ∨ ∃ (F' : s.Family E) (σ : E →+* K),
        more (pre + r) F' ∧
        ∀ i, ∃ x h,
          s.Close r (prec * j^2) (g i) (s.gauge h (F'.specialize σ x)))

/-- Magnitude bound for the integer parameter samples at size m. -/
def threshold (m : ℕ) : ℝ := (2:ℝ)^((m:ℝ)^((3:ℝ)/4))

variable [NumberField E]

/-- One transfer test stage.

We ask only for simultaneous tests on two ordinary integer parameter
tuples. H and d are even allowed to vary with the test. `j` counts the
bridge, if taken (1-based). -/
def Stage (m degree j : ℕ) (more : ℝ → s.Family E → Prop)
    (pre : ℝ) (F : s.Family E) : Prop :=
  F.Degree degree ∧
  ∀ x : Bool → F.Param → ℤ, (∀ i a, |(x i a : ℝ)| ≤ threshold m) →
    ∃ (H d : ℝ) (free : Finset (Place E)),
      1 ≤ H ∧ F.Height m H ∧
      0 < d ∧
      d ≤ ∑ w ∈ free, w.weight ∧
      ∀ w ∈ free, s.Move more j pre (p.R^20 * (1+H) / d * m)
        (fun i => F.specialize (algebraMap E w.Completion) (fun a => (x i a : ℤ)))

/-- Recursive transfer test of the given depth with a running rank budget. -/
def Tree (m degree : ℕ) : ℕ → ℕ → ℝ → s.Family E → Prop
  | 0 => fun _ _ _ => False
  | depth + 1 => fun j => s.Stage m degree j (Tree m degree depth (j+1))

end Shape

/-- The two-gate sensor principle (paper 1, thm:S), allowing the
strengthenings:

* use just pairs of integer parameter tuples for the transfer test;
* no size conditions called "controlled" are needed;
* places can span different base places and their numbers needn't stay bounded;
* no uniform upper bound for height charges or positive lower bound
  for masses;
* terminal moves allowed at finite places too;
* number field may be arbitrary and vary;
* only lower inequality on target price needed. -/
def SensorPrinciple : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (degree depth : ℕ),
    ∀ᶠ m in Filter.atTop, ∀ (s : Shape p), s.Valid m →
      ∀ (E : Type) [Field E] [NumberField E] (r : ℝ) (F : s.Family E),
        s.Good r F → ¬ s.Tree m degree depth 1 r F

end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
