/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeMartingaleTruncatedGrid

/-! # Compensated pair products in one truncated cell -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal MeasureTheory

namespace C201.AppendixB.Path

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- An original left-measurable multiplier can be used for a martingale
which vanishes up to that left date, provided all actual products are
integrable. The multiplier may be an unbounded L² left read. -/
theorem native_martingale_left_multiply_after_zero {J : ℝ≥0 → Ω → ℝ} (hJ : Martingale J F P)
    {s : ℝ≥0} (hz : ∀ u ≤ s, J u = 0) (Z : Ω → ℝ) (Zm : StronglyMeasurable[F s] Z)
    (ZJ : ∀ u, Integrable (Z * J u) P) : Martingale (fun u => Z * J u) F P := by
  let W u := Z * J u
  have wzero (u : ℝ≥0) (hu : u ≤ s) : W u = 0 := by simp only [W, hz u hu, mul_zero]
  refine ⟨?_, ?_⟩
  · intro u
    rcases le_total u s with hu | hu
    · change StronglyMeasurable[F u] (W u)
      rw [wzero u hu]
      exact stronglyMeasurable_zero
    · exact (Zm.mono (F.mono hu)).mul (hJ.stronglyMeasurable u)
  · intro u v huv
    change P[W v | F u] =ᵐ[P] W u
    have later (r : ℝ≥0) (sr : s ≤ r) (rv : r ≤ v) : P[W v | F r] =ᵐ[P] W r :=
      (condExp_mul_of_stronglyMeasurable_left (Zm.mono (F.mono sr)) (ZJ v)
            (hJ.integrable v)).trans
        ((EventuallyEq.refl (ae P) Z).mul (hJ.condExp_ae_eq rv))
    rcases le_total s u with su | us
    · exact later u su huv
    · rw [wzero u us]
      rcases le_total v s with vs | sv
      · rw [wzero v vs, condExp_zero]
      · have e : P[W v | F s] =ᵐ[P] 0 :=
          (later s le_rfl sv).trans (EventuallyEq.of_eq (wzero s le_rfl))
        exact
          (condExp_condExp_of_le (F.mono us) (F.le s)).symm.trans
            ((condExp_congr_ae e).trans (by rw [condExp_zero]))

/-- Products of the actual partial increments, compensated by the
correspondingly truncated native bracket, form a martingale as the
current cell runs. -/
theorem native_martingale_truncated_product_compensated {f g B : ℝ≥0 → Ω → ℝ}
    (hf : Martingale f F P) (hg : Martingale g F P) (f2 : ∀ r, MemLp (f r) 2 P)
    (g2 : ∀ r, MemLp (g r) 2 P) (hQ : Martingale (fun t ω => f t ω * g t ω - B t ω) F P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Martingale
      (fun r ω =>
        (f (min r t) ω - f (min r s) ω) * (g (min r t) ω - g (min r s) ω) -
          (B (min r t) ω - B (min r s) ω))
      F P := by
  let df (r : ℝ≥0) := f (min r t) - f (min r s)
  let dg (r : ℝ≥0) := g (min r t) - g (min r s)
  let Q (r : ℝ≥0) (ω : Ω) := f r ω * g r ω - B r ω
  let dQ (r : ℝ≥0) := Q (min r t) - Q (min r s)
  have mf : Martingale df F P :=
    (native_martingale_deterministic_stop hf t).sub
      (native_martingale_deterministic_stop hf s)
  have mg : Martingale dg F P :=
    (native_martingale_deterministic_stop hg t).sub
      (native_martingale_deterministic_stop hg s)
  have mq : Martingale dQ F P :=
    (native_martingale_deterministic_stop hQ t).sub
      (native_martingale_deterministic_stop hQ s)
  have cf : Martingale (fun r => f s * dg r) F P := by
    refine
      native_martingale_left_multiply_after_zero mg (fun r hr => ?_) (f s)
        (hf.stronglyMeasurable s) (fun r => (f2 s).integrable_mul ((g2 _).sub (g2 _)))
    simp [dg, min_eq_left hr, min_eq_left (hr.trans hst)]
  have cg : Martingale (fun r => g s * df r) F P := by
    refine
      native_martingale_left_multiply_after_zero mf (fun r hr => ?_) (g s)
        (hg.stronglyMeasurable s) (fun r => (g2 s).integrable_mul ((f2 _).sub (f2 _)))
    simp [df, min_eq_left hr, min_eq_left (hr.trans hst)]
  have eq :
    (fun r ω => df r ω * dg r ω - (B (min r t) ω - B (min r s) ω)) =
      dQ - (fun r => f s * dg r) - (fun r => g s * df r) := by
    funext r ω
    rcases le_total r s with hr | hr
    · simp only [df, dg, dQ, min_eq_left hr, min_eq_left (hr.trans hst), Pi.sub_apply,
        sub_self, Pi.zero_apply, mul_zero]
    · simp only [df, dg, dQ, Q, min_eq_right hr, Pi.sub_apply, Pi.mul_apply]
      ring
  change Martingale (fun r ω => df r ω * dg r ω - (B (min r t) ω - B (min r s) ω)) F P
  rw [eq]
  exact (mq.sub cf).sub cg

end C201.AppendixB.Path
