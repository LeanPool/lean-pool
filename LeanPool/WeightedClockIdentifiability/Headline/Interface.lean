/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Relation

/-! C109 v0.4, Theorem 1. A fixed table of stationary occupations under
symmetric control identifies the full response and the original cycle affinity. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace C109Palomar

noncomputable section

/-- Three anchors followed by the path from port 1 to port 2.
The manuscript cycle length is n + 3. Its orientation uses the chord
from port 1 to port 2 and then follows this path backward. -/
abbrev Control (n : ℕ) := Fin 3 ⊕ Fin (n + 2)

/-- The controlled chord oriented from port 1 to port 2. -/
abbrev chord {n : ℕ} : Control n := .inl 2

/-- The controlled edges along the ordered path from port 1 to port 2. -/
abbrev path {n : ℕ} : Fin (n + 2) → Control n := Sum.inr

/-- The tail of each resolved control in the full vertex labeling. -/
def tail {n N : ℕ} (w : Fin (n + 3) ↪ Fin N) : Control n → Fin (N + 1)
  | .inl i => ![0,0,(w 0).succ] i
  | .inr i => (w i.castSucc).succ

/-- The head of each resolved control in the full vertex labeling. -/
def head {n N : ℕ} (w : Fin (n + 3) ↪ Fin N) : Control n → Fin (N + 1)
  | .inl i => ![(w 0).succ,(w (Fin.last (n + 2))).succ,(w (Fin.last (n + 2))).succ] i
  | .inr i => (w i.succ).succ

/-- Adjacency in the bidirected experiment, independent of stored label orientation. -/
def adjacent {N : ℕ} {E : Type*} (src dst : E → Fin (N + 1))
    (i j : Fin (N + 1)) : Prop :=
  i ≠ j ∧ ∃ e, (src e = i ∧ dst e = j) ∨ (src e = j ∧ dst e = i)

/-- The tracked topology can have arbitrarily many additional vertices
and uncontrolled edges. The labeled controlled edges are resolved. -/
structure Topology (n N : ℕ) (E : Type*) where
  /-- The tail vertex of each stored edge orientation. -/
  src : E → Fin (N + 1)
  /-- The head vertex of each stored edge orientation. -/
  dst : E → Fin (N + 1)
  /-- The cycle vertices embedded among the vertices other than the sensor. -/
  vertex : Fin (n + 3) ↪ Fin N
  /-- The resolved edge label of each controlled channel. -/
  label : Control n ↪ E
  source : ∀ e, src (label e) = tail vertex e
  target : ∀ e, dst (label e) = head vertex e
  connected : ∀ i, Relation.ReflTransGen (adjacent src dst) i 0
  noLoops : ∀ e, src e ≠ dst e
  noParallel : ∀ e k,
    ((src e = src k ∧ dst e = dst k) ∨ (src e = dst k ∧ dst e = src k)) → e = k

/-- A positively weighted stationary experiment uses fixed rates and gain
between all interventions. The gain bound is imposed in the claim. -/
structure Model (n N : ℕ) (E : Type*) where
  /-- The resolved topology for this experiment. -/
  graph : Topology n N E
  /-- Baseline rates along the stored edge orientations. -/
  f : E → ℝ
  /-- Baseline rates opposite the stored edge orientations. -/
  r : E → ℝ
  /-- The common sensor gain across all intervention settings. -/
  gain : ℝ
  hf : ∀ e, 0 < f e
  hr : ∀ e, 0 < r e
  hg : 0 < gain

variable {n N : ℕ} {E : Type*}

/-- The coordinates of the original forward and reverse rate vector. -/
def rates (f r : E → ℝ) : E × Bool → ℝ :=
  fun q ↦ if q.2 then r q.1 else f q.1

/-- Interventions leave all other channels at baseline. -/
def lift (s : Control n ↪ E) (d : Control n → ℝ) : E → ℝ := by
  classical
  exact Function.extend s d 0

/-- The two oriented rates form one column update of the Laplacian. -/
def incidence (src dst : E → Fin (N + 1)) : Matrix (Fin (N + 1)) E ℝ :=
  fun i e ↦ (if i = dst e then 1 else 0) - (if i = src e then 1 else 0)

/-- Signed tail and head rate coefficients for each oriented edge. -/
def rateRows (src dst : E → Fin (N + 1)) (f r : E → ℝ) : Matrix E (Fin (N + 1)) ℝ :=
  fun e i ↦ -f e * (if i = src e then 1 else 0) + r e * (if i = dst e then 1 else 0)

/-- The negative column generator after imposing the chosen symmetric multipliers. -/
def generator [Fintype E] (x : Model n N E) (d : Control n → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  let t := lift x.graph.label d
  incidence x.graph.src x.graph.dst *
    rateRows x.graph.src x.graph.dst (fun e ↦ (1 + t e) * x.f e) (fun e ↦ (1 + t e) * x.r e)

/-- The stationary law solves the finite Laplacian with one normalization row. -/
def stationary (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Fin (N + 1) → ℝ :=
  (L.updateRow 0 (fun _ ↦ 1))⁻¹ *ᵥ Pi.single 0 1

/-- The weighted stationary occupation at the sensor, equation (3). -/
def read [Fintype E] (x : Model n N E) (W : Fin (N + 1) → ℝ) (d : Control n → ℝ) : ℝ :=
  let π := stationary (generator x d)
  x.gain * π 0 / ∑ i, W i * π i

/-- The logarithm of the original oriented cycle rate ratio, equation (2). -/
def affinity (x : Model n N E) : ℝ :=
  Real.log (x.f (x.graph.label chord) * (∏ i, x.r (x.graph.label (path i))) /
    (x.r (x.graph.label chord) * ∏ i, x.f (x.graph.label (path i))))

/-- One representative of each unordered pair of controlled channels. -/
def before (a b : Control n) : Prop :=
  Fintype.equivFin (Control n) a < Fintype.equivFin (Control n) b

/-- An increment on one controlled channel, with every other channel at baseline. -/
def single (e : Control n) (d : ℝ) : Control n → ℝ := fun i ↦ if i = e then d else 0

/-- The same increment on both channels of an unordered pair. -/
def pair (e k : Control n) (d : ℝ) : Control n → ℝ := fun i ↦ if i = e ∨ i = k then d else 0

variable {M : ℕ} {F : Type*} [Fintype E] [Fintype F]

/-- The table has the baseline and multiplier 2 and multiplier 3 readings
on each singleton and unordered pair. Both members of a pair share one multiplier. -/
def SameTable (x : Model n N E) (y : Model n M F)
    (W : Fin (N + 1) → ℝ) (V : Fin (M + 1) → ℝ) : Prop :=
  read x W 0 = read y V 0 ∧
  (∀ i d, d = 1 ∨ d = 2 → read x W (single i d) = read y V (single i d)) ∧
  ∀ i k, before i k → ∀ d, d = 1 ∨ d = 2 →
    read x W (pair i k d) = read y V (pair i k d)

end

end C109Palomar

end
