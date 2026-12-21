/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeAngularLimit

/-! # Native Angular Grid -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

namespace Circle
variable {d : ℕ} {p : State d} {D : Fields p} {s : NativeCurrentSign} {X : Field Ω (Fin d)}

/-- Sums the left-grid drift contributions to one angular coordinate. -/
def dr (X : Field Ω (Fin d)) (D : Fields p) (s : NativeCurrentSign) (i : Fin d) (r : Bool)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :=
  ∑ a, leftArea T T (fun t ω => row X p r i t ω a) (B X D s a) n ω
/-- Integrates the angular row against the signed drift evaluated along the path. -/
def drLim (X : Field Ω (Fin d)) (D : Fields p) (s : NativeCurrentSign) (i : Fin d) (r : Bool)
    (T : ℝ≥0) (ω : Ω) :=
  ∑ a, area ((fun t ω => row X p r i t ω a) * B X D s a) T ω

omit [IsFiniteMeasure P] in
theorem Periodic.limitDr (u : Periodic F P X D s) (i : Fin d) (r : Bool) (T : ℝ≥0) (ω : Ω) :
    Tendsto (fun n => dr X D s i r T n ω) atTop (𝓝 (drLim X D s i r T ω)) := by
  obtain ⟨K, hk, b, _⟩ := bounds D s
  apply tendsto_finsetSum
  intro a _
  simpa only [min_self] using
    leftArea_tendsto T T (fun t ω => row X p r i t ω a) (B X D s a) ω ((u.reg r i).cont ω a)
      ((drift_cont D s a).comp (u.cont ω)) hk (fun t => b a _)

omit [IsFiniteMeasure P] in
theorem Periodic.limitAng (u : Periodic F P X D s) (i : Fin d) (T : ℝ≥0) (ω : Ω) :
    drLim X D s i false T ω = area (driftPath X (D.drift s) i) T ω := by
  have it (a : Dir d) (_ : a ∈ Finset.univ) :
    IntervalIntegrable (fun r : ℝ => row X p false i r.toNNReal ω a * B X D s a r.toNNReal ω)
      volume 0 (T : ℝ) :=
    ((((u.reg false i).cont ω a).mul ((drift_cont D s a).comp (u.cont ω))).comp
          continuous_real_toNNReal).intervalIntegrable
      _ _
  simp only [drLim, area, Pi.mul_apply]
  rw [← intervalIntegral.integral_finsetSum it]
  exact congrArg (fun g : Proc Ω => area g T ω) (row_drift X D s i)

theorem grid_angle (X : Field Ω (Fin d)) (D : Fields p) (s : NativeCurrentSign) (i : Fin d)
    (r : Bool) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    angleSum T (fun t => z p i (X t ω)) r n =
      w p i * (Real.sqrt 2 * grid T (row X p r i) (N X D s) n T ω + dr X D s i r T n ω) := by
  rw [grid, native_martingale_truncated_grid_terminal]
  unfold dr leftArea
  simp only [part, min_eq_right (native_martingale_uniform_date_le _ _ _)]
  rw [Finset.sum_comm]
  let t := date T n
  change
    _ =
      w p i *
        (Real.sqrt 2 *
            (∑ k ∈ range (n + 1),
              ∑ a, row X p r i (t k) ω a * (N X D s a (t (k + 1)) ω - N X D s a (t k) ω)) +
          _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have a : 0 < Real.sqrt 2 := by positivity
  have b := wp D i
  have e := row_chord p i (X (t k) ω) (X (t (k + 1)) ω) r
  refine Eq.trans ((mul_div_cancel₀ _ b.ne').symm) ?_
  rw [← e]
  congr 1
  apply sum_congr rfl
  intro j _
  change row X p r i (t k) ω j * (Y X p j (t (k + 1)) ω - Y X p j (t k) ω) = _
  simp only [N, U, Pi.sub_apply, date, t]
  field_simp
  ring

omit [IsFiniteMeasure P] in
theorem grid_ae {H : Field Ω ι} [Fintype ι] {L : ι → Proc Ω} {I : Proc Ω}
    (u : AllRows F P H L I) (T : ℝ≥0) :
    TendstoInMeasure P (fun n => grid T H L n T) atTop (I T) := by
  have e : TendstoInMeasure P (fun n => grid T H L n T) atTop (cut T I T) :=
    (tendstoInMeasure_of_tendsto_Lp ((u T).approx T)).congr
      (fun n => ((u T).gs n T).coeFn_toLp) ((u T).sq T).coeFn_toLp
  simpa only [cut, min_self] using e

theorem Periodic.read (u : Periodic F P X D s) (i : Fin d) {I : Proc Ω}
    (h : AllRows F P (row X p false i) (N X D s) I) (T : ℝ≥0) :
    I T =ᵐ[P] noise X (D.drift s) i T := by
  obtain ⟨L, j⟩ := allRows_exists u.vector (u.reg true i)
  obtain ⟨φ, hφ, e⟩ := (grid_ae h T).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, g⟩ := ((grid_ae j T).comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [e, g] with ω h₁ h₂
  have b := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have q := (u.limitDr i false T ω).comp b
  rw [u.limitAng] at q
  have k :=
    angle_recover (f := fun t => z p i (X t ω))
      (continuous_const.mul ((continuous_apply i).comp (u.cont ω))) T b (a :=
      w p i * (Real.sqrt 2 * I T ω + area (driftPath X (D.drift s) i) T ω)) (b :=
      w p i * (Real.sqrt 2 * L T ω + drLim X D s i true T ω))
      (by
        simp_rw [grid_angle X D s]
        exact (((h₁.comp hψ.tendsto_atTop).const_mul _).add q).const_mul _)
      (by
        simp_rw [grid_angle X D s]
        exact ((h₂.const_mul _).add ((u.limitDr i true T ω).comp b)).const_mul _)
  unfold z at k
  rw [← mul_sub] at k
  have a := mul_left_cancel₀ (wp D i).ne' k
  unfold noise
  rw [eq_div_iff (show Real.sqrt 2 ≠ 0 by positivity)]
  linarith
end Circle
end Bridge
end C201.AppendixB.Path
