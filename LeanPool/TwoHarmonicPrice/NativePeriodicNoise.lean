/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel
public import LeanPool.TwoHarmonicPrice.NativePeriodicProducts

/-! # Native Periodic Noise -/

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

/-- Evaluates a sine or cosine coordinate test along the lifted process. -/
def Y (X : Field Ω (Fin d)) (p : State d) (a : Dir d) : Proc Ω := fun t ω => y p a (X t ω)
/-- Evaluates the signed generator drift of a coordinate test along the process. -/
def B (X : Field Ω (Fin d)) (D : Fields p) (s : NativeCurrentSign) (a : Dir d) : Proc Ω :=
  fun t ω => drift D s a (X t ω)
/-- Evaluates the coordinate-test mobility matrix along the lifted process. -/
def A (X : Field Ω (Fin d)) (D : Fields p) : Cov Ω (Dir d) := fun t ω =>
  Matrix.of fun a b => tensor D a b (X t ω)
/-- Subtracts the integrated signed drift from a coordinate-test process. -/
def U (X : Field Ω (Fin d)) (D : Fields p) (s : NativeCurrentSign) (a : Dir d) :=
  Y X p a - area (B X D s a)
/-- Centers the drift-compensated test at time zero and divides by the square root of two. -/
def N (X : Field Ω (Fin d)) (D : Fields p) (s : NativeCurrentSign) (a : Dir d) : Proc Ω :=
  fun t ω => (U X D s a t ω - U X D s a 0 ω) / Real.sqrt 2

omit [IsFiniteMeasure P] in
theorem Periodic.linear (u : Periodic F P X D s) (i : Dir d) : Martingale (U X D s i) F P := by
  have h := u.dynkin _ (py p i) (per D i)
  simp_rw [gen_y D] at h
  exact h

theorem Periodic.bracket (u : Periodic F P X D s) (i j : Dir d) :
    Cross F P (U X D s i) (U X D s j) (fun t ω => 2 * area (entry (A X D) i j) t ω) := by
  have c (k : Dir d) (ω : Ω) : Continuous (fun t => Y X p k t ω) :=
    (py p k).continuous.comp (u.cont ω)
  have b (k : Dir d) (ω : Ω) : Continuous (fun t => B X D s k t ω) :=
    (drift_cont D s k).comp (u.cont ω)
  have a (ω : Ω) : Continuous (fun t => entry (A X D) i j t ω) :=
    (tensor_cont D i j).comp (u.cont ω)
  have e (k : Dir d) (t : ℝ≥0) : StronglyMeasurable[F t] (B X D s k t) :=
    ((drift_cont D s k).measurable.comp (u.ad t)).stronglyMeasurable
  obtain ⟨K, hk, bd, _⟩ := bounds D s
  refine
    drift_bracket (c i) (c j) (b i) (b j) a (e i) (e j) hk (fun t ω => bd i _)
      (fun t ω => bd j _) (u.linear i) (u.linear j) ?_
  have h := u.dynkin _ ((py p i).mul (py p j)) (fun x m => by simp only [per D])
  simp only [gen_pair D] at h
  exact h

omit [IsFiniteMeasure P] in
theorem Periodic.meas (u : Periodic F P X D s) (i j : Dir d) :
    Measurable (fun z : ℝ≥0 × Ω => A X D z.1 z.2 i j) :=
  (tensor_cont D i j).measurable.comp
    (measurable_uncurry_of_continuous_of_measurable u.cont
      (fun t => (u.ad t).mono (F.le t) le_rfl))

theorem Periodic.raw_sq (u : Periodic F P X D s) (i : Dir d) (t : ℝ≥0) :
    MemLp (U X D s i t) 2 P := by
  obtain ⟨K, _, _, bd⟩ := bounds D s
  refine
    native_martingale_memLp_two_of_square_compensator (u.linear i) (B := fun t ω =>
      2 * area (entry (A X D) i i) t ω) ?_ ?_ t
  · simpa only [pow_two, Cross] using u.bracket i i
  · intro r
    exact
      (native_martingale_compensator_integrable (P := P) (a := A X D) u.meas K
            (fun t ω j k => bd j k (X t ω)) i i r).const_mul
        2

theorem Periodic.vector (u : Periodic F P X D s) : VectorMG F P (N X D s) (A X D) := by
  obtain ⟨K, hk, _, bd⟩ := bounds D s
  have c (i : Dir d) (ω : Ω) : Continuous (fun t => B X D s i t ω) :=
    (drift_cont D s i).comp (u.cont ω)
  have e (i : Dir d) (t : ℝ≥0) (ω : Ω) :
    N X D s i t ω = (U X D s i t ω - U X D s i 0 ω) / Real.sqrt 2 := rfl
  refine
    ⟨?_, ?_, ?_, ?_, u.meas, ⟨K, hk, fun t ω i j => bd _ _ _⟩, fun ω i j =>
      (tensor_cont D i j).comp (u.cont ω)⟩
  · intro i
    have m := (u.linear i).sub (native_martingale_deterministic_stop (u.linear i) 0)
    convert m.smul (Real.sqrt 2)⁻¹ using 1
    funext t ω
    rw [e]
    simp [div_eq_mul_inv, mul_comm]
  · exact
      ae_of_all _ fun ω i =>
        ((((py p i).continuous.comp (u.cont ω)).sub (area_cont (c i ω))).sub
              continuous_const).div_const
          _
  · intro i
    exact ae_of_all _ fun ω => by simp [e]
  · intro i j
    apply mg_of_cuts
    intro T
    have a :=
      native_martingale_truncated_product_compensated (u.linear i) (u.linear j) (u.raw_sq i)
        (u.raw_sq j) (u.bracket i j) (show (0 : ℝ≥0) ≤ T from bot_le)
    convert a.smul (2 : ℝ)⁻¹ using 1
    funext t ω
    simp only [cut, e, Pi.smul_apply, smul_eq_mul, _root_.min_zero, area_zero, Pi.zero_apply]
    rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring

end Circle
end Bridge
end C201.AppendixB.Path
