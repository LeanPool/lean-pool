/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZSOriginLaw

/-! Register-facing rows and their concrete CP7 construction. Pooling is a
joint identity with the entrance proportions; individual mark means need not
be one. -/

@[expose] public section
noncomputable section

namespace A62U12.Bridge
open A62U12.Mark A62U12.Window MeasureTheory Set Real
open scoped ENNReal NNReal
/-- Normalized reference and comparison duration rows, with an error envelope indexed by mark. -/
structure Rows (M : Type*) [Fintype M] [MeasurableSpace M] (a : ℝ) (e : ℝ≥0∞) where
  /-- Reference probability weight assigned to each mark. -/
  r : M→ℝ≥0∞
  /-- First marked duration density in the row comparison. -/
  f : Marked M→ℝ≥0∞
  /-- Second marked duration density in the row comparison. -/
  q : Marked M→ℝ≥0∞
  /-- Nonnegative envelope controlling the difference of the two duration densities. -/
  b : Marked M→ℝ≥0∞
  r1 : ∑ m,r m=1
  mf : Measurable f
  mq : Measurable q
  mb : Measurable b
  f1 : ∀ m,(∫⁻ t,f (m,t) ∂clockVol)=1
  q1 : ∀ m,(∫⁻ t,q (m,t) ∂clockVol)=1
  fb : ∀ z,f z≤ENNReal.ofReal (1/a)
  qb : ∀ z,q z≤ENNReal.ofReal (1/a)
  fq : ∀ z,f z≤q z+b z
  qf : ∀ z,q z≤f z+b z
  poolf : ∀ t, ∑ m,r m*f (m,t)=lift age t
  poolq : ∀ t, ∑ m,r m*q (m,t)=lift age t
  ordinary : ∀ m,(∫⁻ t,b (m,t) ∂clockVol)≤e
  weighted : ∀ m,(∫⁻ t : ℝ≥0,(t:ℝ≥0∞)*b (m,t) ∂clockVol)≤e
variable {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M] [DecidableEq M]
/-- Evaluate the duration density associated with the drawn mark. -/
def decorated (f : M → ℝ → ℝ) (z : Marked M) :=
  lift (f z.1) z.2
omit [DecidableEq M] in
omit [Fintype M] in
theorem decorated_meas [Finite M] {f : M → ℝ → ℝ} (mf : ∀ m, Measurable (f m)) :
    Measurable (decorated f) := by
  classical
  let := Fintype.ofFinite M
  exact
    measurable_from_prod_countable_right
        (fun m => ENNReal.measurable_ofReal.comp ((mf m).comp (by fun_prop)))
omit [MeasurableSingletonClass M] [DecidableEq M] in
omit [MeasurableSpace M] in
theorem pool_cond {p : M → ℝ} {g : ℝ → M → ℝ} (hg : ∀ t, Prob (g t)) (hp : ∀ m, 0 < p m)
    (t : ℝ≥0) : (∑ m, ENNReal.ofReal (p m) * decorated (cond p g) (m, t)) = lift age t := by
  have e (m : M) :
    ENNReal.ofReal (p m) * decorated (cond p g) (m, t) = ENNReal.ofReal (age t * g t m) := by
    unfold decorated lift cond density
    rw [← ENNReal.ofReal_mul (hp m).le]; congr 1; field_simp [(hp m).ne']
  simp_rw [e];
  rw [←
    ENNReal.ofReal_sum_of_nonneg (f := fun m => age t * g t m)
      (fun m _ => mul_nonneg (exp_pos _).le ((hg t).1 m)),
    ← Finset.mul_sum, (hg t).2, mul_one];
  rfl
/-- Build comparable marked-duration rows from the finite sampler’s guarantees. -/
def cp7Rows {B J D g a} (G : Guarantees (M := M) B J D g a) (hg : ∀ t, Prob (g t)) (mg : ∀ m,
    Measurable (fun t => g t m))
    (ha : 0 < a) (hp : ∀ m, a ≤ target g m) :
    Rows M a (ENNReal.ofReal (markAccuracyConstant D*Physical.d J*(1+2/a)/a)) := by
  let p := target g
  let f := cond p g
  let q := cond p (finalRow B J D g)
  have pp m : 0<p m := ha.trans_le (hp m)
  have mf m : Measurable (f m) := cond_meas mg m
  have mq m : Measurable (q m) := cond_meas (corrected_meas B J D g) m
  have fq m t : 0≤f m t := cond_nonneg hg (pp m) t
  have qq m t : 0≤q m t := cond_nonneg G.normalized (pp m) t
  refine ⟨fun m => ENNReal.ofReal (p m), decorated f, decorated q,decorated (fun m => gap (q m)
    (f m)),?_,
    decorated_meas mf,decorated_meas mq,decorated_meas (fun m => continuous_abs.measurable.comp
      ((mq m).sub (mf m))),?_,?_,?_,?_,?_,?_,
    pool_cond hg pp,pool_cond G.normalized pp,fun m => (mark_budgets G hg mg ha hp
      m).1,fun m => (mark_budgets G hg mg ha hp m).2⟩
  · rw [←ENNReal.ofReal_sum_of_nonneg (fun m _ => (pp m).le),show ∑ m,p m=1 from
    (marginal_prob hg mg).2,ENNReal.ofReal_one]
  · intro m;exact cond_mass hg mg m (pp m) rfl
  · intro m;exact cond_mass G.normalized (corrected_meas B J D g) m (pp m) (G.marginal_eq m)
  · intro z;exact ENNReal.ofReal_le_ofReal (cond_bound hg ha (hp z.1) z.2.val_nonneg)
  · intro z;exact ENNReal.ofReal_le_ofReal (cond_bound G.normalized ha (hp z.1) z.2.val_nonneg)
  · rintro ⟨m,t⟩;unfold decorated lift gap;rw [←ENNReal.ofReal_add (qq m t) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal;linarith only [neg_abs_le (q m t-f m t)]
  · rintro ⟨m,t⟩;unfold decorated lift gap;rw [←ENNReal.ofReal_add (fq m t) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal;linarith only [le_abs_self (q m t-f m t)]
end A62U12.Bridge
