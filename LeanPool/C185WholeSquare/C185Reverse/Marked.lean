/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Reverse.Rows

/-! The exact countable prefix of the common physical redraw. Keep the
shape totals, randomly split their placements, and redraw the omitted
Poisson boundary from the fixed reference. No generating parameter
occurs in the row. -/

@[expose] public section

noncomputable section
open C185Fine C185Poisson C185General C185Interior C185Refill
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
namespace C185Reverse

/-- The subtype of rare marks with a nonzero letter near a boundary. -/
abbrev Fringe (P : Pair) (q : ℕ) := {i : Mark P q // atBoundary P q i}

/-- The reference-material Poisson mean for a boundary mark. -/
def fringeRate (P : Pair) (q : ℕ) (B : ℝ≥0) (i : Fringe P q) : ℝ≥0 :=
  means P q B true i.val

open scoped Classical in
/-- Split a mark-count vector into its boundary and interior coordinates. -/
def markSplit (P : Pair) (q : ℕ) :
    (Mark P q→ℕ) ≃ ((Fringe P q→ℕ) × (Interior P q→ℕ)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Mark P q=>ℕ) (atBoundary P q)).toEquiv

open scoped Classical in
/-- Multiply the reference boundary count law by the interior refill law given the labels. -/
def markRow (P : Pair) (M : submatch P) (q : ℕ) (B : ℝ≥0)
    (n : Labels P → ℕ) (x : Mark P q → ℕ) : ℝ :=
  pois (fringeRate P q B) (markSplit P q x).1 *
    refill P M q n (markSplit P q x).2

theorem product_one {X Y : Type*} {f : X → ℝ} {g : Y → ℝ}
    (hf : HasSum f 1) (hg : HasSum g 1) (h₁ : ∀ x, 0 ≤ f x) (h₂ : ∀ y, 0 ≤ g y) :
    HasSum (fun z : X×Y => f z.1*g z.2) 1 := by
  have h : Summable (fun z : X×Y => f z.1*g z.2) :=
    hf.summable.mul_of_nonneg hg.summable h₁ h₂
  have e : (∑' z : X×Y, f z.1*g z.2)=1 := by
    rw [h.tsum_prod]
    simp_rw [tsum_mul_left,hg.tsum_eq,mul_one,hf.tsum_eq]
  exact e ▸ h.hasSum

theorem mark_rows (P : Pair) (M : submatch P) (q : ℕ) (hq : 25 ≤ q) (B : ℝ≥0) :
    CountRows (markRow P M q B) := by
  classical
  intro n
  have hr := (native_pooled_refill P M q hq B true).1 n
  have h₁ (x : Fringe P q→ℕ) : 0≤pois (fringeRate P q B) x := measureReal_nonneg
  constructor
  · intro x
    exact mul_nonneg (h₁ (markSplit P q x).1) (hr.1 (markSplit P q x).2)
  · let F : ((Fringe P q→ℕ) × (Interior P q→ℕ))→ℝ :=
      fun x=>pois (fringeRate P q B) x.1*refill P M q n x.2
    have hF : HasSum F 1 := product_one (pois_hasSum (fringeRate P q B)) hr.2 h₁ hr.1
    change HasSum (F ∘ markSplit P q) 1
    exact (markSplit P q).hasSum_iff.mpr hF

open scoped Classical in
theorem mark_hybrid_atom (P : Pair) (q : ℕ) (B : ℝ≥0) (v : Bool) (x : Mark P q → ℕ) :
    pois (hybrid P q B v) x =
      pois (fringeRate P q B) (markSplit P q x).1 *
        pois (fun i : Interior P q=> means P q B v i.val) (markSplit P q x).2 := by
  simp only [pois,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  rw [←Fintype.prod_subtype_mul_prod_subtype (atBoundary P q)]
  apply congrArg₂ (fun a b : ℝ => a*b) <;> apply prod_congr rfl <;> intro i _
  · change (poissonMeasure (replaceRate _ _ _ i.val) {x i.val}).toReal =
      (poissonMeasure (means P q B true i.val) {x i.val}).toReal
    simp [replaceRate,i.property]
  · change (poissonMeasure (replaceRate _ _ _ i.val) {x i.val}).toReal =
      (poissonMeasure (means P q B v i.val) {x i.val}).toReal
    simp [replaceRate,i.property]

open scoped Classical in
/-- Exact count law of the single prefix. For the alternative the
boundary is deliberately the reference's, so the output is hybrid. -/
theorem mark_row_action (P : Pair) (M : submatch P) (q : ℕ) (hq : 25 ≤ q)
    (B : ℝ≥0) (v : Bool) :
    runK (pois (pooledRate P q B v)) (markRow P M q B) = pois (hybrid P q B v) := by
  funext x
  let b := pois (fringeRate P q B) (markSplit P q x).1
  let k := (markSplit P q x).2
  change (∑' n, pois (pooledRate P q B v) n*(b*refill P M q n k)) = _
  trans b*runK (pois (pooledRate P q B v)) (refill P M q) k
  · unfold runK
    rw [←tsum_mul_left]
    apply tsum_congr
    intro n
    ring
  · rw [(native_pooled_refill P M q hq B v).2]
    exact (mark_hybrid_atom P q B v x).symm

end C185Reverse
