/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.EILimitDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FreeUl
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Score.Defs

/-! # Trials, assays and their outcomes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Energy Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {α : Type} [MeasurableSpace α]

/-- One fixed chamber trial. `ν` is finite, not necessarily normalized; in the
application it is a label law weighted by middle cohomology rank `R`.
`a,b` will be two close plane tests; no dependence on stages `i` or `k`. -/
structure Trial (v : Dims B) (α : Type) [MeasurableSpace α] where
  /-- The measure on the parameter space `α`. -/
  ν : Measure α
  /-- The form assigned to each parameter. -/
  s : α → Form v
  /-- The first probe of the trial. -/
  p : Probe v
  /-- The second probe of the trial. -/
  q : Probe v
  /-- The real parameter `η` of the trial. -/
  η : ℝ

namespace Trial
variable (T : Trial v α)

/-- The form `p.sq + q.sq` of the trial. -/
def a : Form v := T.p.sq + T.q.sq
/-- The perturbed form `p.sq + (1 + η) • q.sq` of the trial. -/
def b : Form v := T.p.sq + (1 + T.η) • T.q.sq

/-- The integral of the pairing of `X` with the trial's variable. -/
def μ (X : Form v) := ∫ x, X.dot (T.s x) ∂T.ν
/-- The total mass of the trial measure. -/
def rank := T.ν.real Set.univ
/-- The call value: the integral of the positive part of `X.dot s - t`. -/
def call (X : Form v) (t : ℝ) := ∫ x, (X.dot (T.s x) - t)⁺ ∂T.ν

/-- Validity of a trial: finite measure, integrability, positive definite form, small `η` and
square-integrability. -/
structure Valid : Prop where
  finite : IsFiniteMeasure T.ν
  integrable : Integrable T.s T.ν
  pd : T.a.PD
  pos : 0 < T.η
  small : T.η ≤ 1/100
  l2a : MemLp (fun x => (T.a.dot (T.s x))⁺) 2 T.ν
  l2b : MemLp (fun x => (-T.b.dot (T.s x))⁺) 2 T.ν

/-- The central result needed for each trial. The cost comparison is needed
only after deducing full square integrability; phrased conditionally on that.
`E` is the fixed Euler limit before modification (modified have the same Euler). -/
structure Outcome (E : Euler v) : Prop where
  zero (X : Form v) : T.μ X = 0
  l2 : MemLp (fun x => T.a.dot (T.s x)) 2 T.ν
  cost (h : MemLp T.s 2 T.ν) :
    E T.p.sq T.q.sq ≤ ∫ x, (T.p.sq.dot (T.s x)) * (T.q.sq.dot (T.s x))
      - T.p.k T.q * ((T.p.xy T.q).dot (T.s x)) ^ 2 ∂T.ν

/-- Relation estimate at fixed `K`, expressed in the form we need analytically.
For each cut `x` in X (modified limit), `u` corresponds to the kernel `x ⊓ Γ`
and `w` to the cut `x ⊔ proj Γ`. The induced cut `x'` in Y has rank `r` and degree
at least `g+τ`, where `τ` is nonnegative at `a` and at least `μ` at `b`. -/
def Fixed {M : Type*} [RankLat M] (K : ℝ) (D : Deg M (Form v)) : Prop :=
  ∀ x, D.Reg x → ∃ u w, D.Reg u ∧ D.Reg w ∧
    (T.a.dot (D.deg u) ≤ -K * len u) ∧
    (T.a.dot (D.deg w) ≤ -K * (T.rank - len w)) ∧
    let g := D.deg x - D.deg u - D.deg w
    let r := len x - len u + (T.rank - len w)
    (∀ t, T.a.dot g - t * r ≤ T.call T.a t) ∧
    (∀ t, T.b.dot g + T.μ T.b - t * r ≤ T.call T.b t)

/-- Exact identification X ≅ Y when K → ∞, hence scored law. -/
def Large {C : Sheet} [C.Length] [C.Complete]
    (X : C.Ob) (D : Deg C.Cut (Form v)) : Prop :=
  ∃ J : Label X.End α, J.law = T.ν ∧
    ∀ Y : Form v, 0 ≤ Y → J.Scored (D.test Y) (fun x => Y.dot (T.s x))

/-- The cap `k + 1` for index `k`. -/
def K (k : ℕ) : ℝ := k + 1

section sig
variable (u : Ultrafilter ℕ)
variable {L : ℕ → ℕ → Type 1} [∀ i k, RankLat (L i k)]
  (d : ∀ i k, Deg (L i k) (Form v))
  (e : ℕ → Euler v) (E : Euler v)

/-- Access to EI limits along suitable schedules of modifications indexed by `k`.
For constant and large schedules also get specific X-to-Y comparison data. -/
def Lifts : Prop :=
  ∀ k : ℕ → ℕ, Deg.EINet u (fun i => d i (k i)) e E →
    ∃ (C : Sheet) (_ : C.Ab) (_ : C.Length) (_ : C.Complete)
      (X : C.Ob) (D : Deg C.Cut (Form v))
      (c : RankCone u (fun i => L i (k i)) (Set.Iic X.full)),
    let g := D.comap (Subtype.val : Set.Iic X.full → C.Cut)
    (∀ y, D.Reg y → y ≤ X.full) ∧
    (∀ Y : Form v, 0 ≤ Y → (D.test Y).Law) ∧
    Deg.EILimit c (fun i => d i (k i)) g e E ∧
    len X.full = T.rank ∧ g.deg ⊤ = 0 ∧
    (∀ n, k = (fun _ => n) → T.Fixed (K n) g) ∧
    (Tendsto k u atTop → T.Large X D)

variable {M : ℕ → Type 1} [∀ i, RankLat (M i)]
/-- The comparison system: a tight raw family (at `a`), modifications with
tail control there and common Euler, comparison data for limits. -/
structure Assay (raw : ∀ i, Deg (M i) ℝ) : Prop where
  raw_rank (i) : total (M i) = T.rank
  raw_total (i) : (raw i).deg ⊤ = 0
  raw_fin (i) : (raw i).EFin
  raw_net : Deg.ENet u raw
  raw_tight : Deg.ETight u raw
  stage (i k) : (d i k).EI (e i)
  rank (i k) : total (L i k) = T.rank
  total (i k) : (d i k).deg ⊤ = 0
  tail (i k : ℕ) (t : ℝ) (ht : K k < t) :
    ((d i k).test T.a).H t ≤ (raw i).H t ∧
    ((d i k).test T.a).put (-t) ≤ (raw i).put (-t)
  e_lim : Tendsto e u (𝓝 E)
  lifts : T.Lifts u d e E

end sig
end Trial

/-- Task class asserting that every valid trial with an assay has the required outcome. -/
class AssayService : Prop where
  prove {B : Blocks} {v : Dims B} {α : Type} [MeasurableSpace α] [Nonempty α]
    {u : Ultrafilter ℕ} [FreeUl u]
    {T : Trial v α} (h : T.Valid)
    {L : ℕ → ℕ → Type 1} [∀ i k, RankLat (L i k)]
    {d : ∀ i k, Deg (L i k) (Form v)} {e : ℕ → Euler v} {E : Euler v}
    {M : ℕ → Type 1} [∀ i, RankLat (M i)]
    {raw : ∀ i, Deg (M i) ℝ}
    (assay : T.Assay u d e E raw) :
    T.Outcome E

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
