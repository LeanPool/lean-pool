/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeGeneratorFields

/-! No stochastic driver is supplied by the generator model. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

variable {d : ℕ} {p : State d}

/-- Reads one coordinate of the lifted process as a scalar process. -/
def evalCoord (X : Field Ω (Fin d)) (i : Fin d) : Proc Ω := fun t ω => X t ω i

/-- An adapted continuous lift satisfying the signed Dynkin equations. -/
structure Solves (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : Field Ω (Fin d)) (D : Fields p)
    (s : NativeCurrentSign) : Prop where
  ad : ∀ t, Measurable[F t] (X t)
  cont : ∀ ω, Continuous (fun t => X t ω)
  dynkin : LiftDynkin F P X D.ρ D.M D.v s

variable {X : Field Ω (Fin d)} {D : Fields p} {s : NativeCurrentSign}

/-- Subtracts the integrated drift from one lifted coordinate process. -/
def raw (X : Field Ω (Fin d)) (b : State d → State d) (i : Fin d) :=
  evalCoord X i - area (driftPath X b i)

/-- Evaluates the mobility matrix along the lifted path as its covariance density. -/
def covAt (X : Field Ω (Fin d)) (D : Fields p) : Cov Ω (Fin d) := fun t ω => D.M (X t ω)

omit [IsFiniteMeasure P] in
theorem Solves.linear (u : Solves F P X D s) (i : Fin d) :
    Martingale (raw X (D.drift s) i) F P := by
  have h := u.dynkin _ (test_linear i)
  simp only [gen_linear D.v s D.rp D.rc D.mc] at h
  exact h

theorem Solves.bracket (u : Solves F P X D s) (i j : Fin d) :
    Cross F P (raw X (D.drift s) i) (raw X (D.drift s) j)
      (fun t ω => 2 * area (entry (covAt X D) i j) t ω) := by
  have c (k : Fin d) (ω : Ω) : Continuous (fun t => evalCoord X k t ω) :=
    (continuous_apply k).comp (u.cont ω)
  have b (k : Fin d) (ω : Ω) : Continuous (fun t => driftPath X (D.drift s) k t ω) :=
    (D.drift_smooth s k).continuous.comp (u.cont ω)
  have a (ω : Ω) : Continuous (fun t => entry (covAt X D) i j t ω) :=
    (D.mc i j).continuous.comp (u.cont ω)
  have e (k : Fin d) (t : ℝ≥0) : StronglyMeasurable[F t] (driftPath X (D.drift s) k t) :=
    ((D.drift_smooth s k).continuous.measurable.comp (u.ad t)).stronglyMeasurable
  obtain ⟨K, hk, bd, _⟩ := D.bounded s
  refine
    drift_bracket (c i) (c j) (b i) (b j) a (e i) (e j) hk (fun t ω => bd _ i)
      (fun t ω => bd _ j) (u.linear i) (u.linear j) ?_
  have h := u.dynkin _ (test_quad i j)
  simp only [gen_quad D.v s D.rp D.rc D.mc D.mp] at h
  exact h

omit [IsFiniteMeasure P] in
theorem Solves.meas (u : Solves F P X D s) (i j : Fin d) :
    Measurable (fun z : ℝ≥0 × Ω => covAt X D z.1 z.2 i j) :=
  (D.mc i j).continuous.measurable.comp
    (measurable_uncurry_of_continuous_of_measurable u.cont
      (fun t => (u.ad t).mono (F.le t) le_rfl))

theorem Solves.raw_sq (u : Solves F P X D s) (i : Fin d) (t : ℝ≥0) :
    MemLp (raw X (D.drift s) i t) 2 P := by
  obtain ⟨K, _, _, bd⟩ := D.bounded s
  refine
    native_martingale_memLp_two_of_square_compensator (u.linear i) (B := fun t ω =>
      2 * area (entry (covAt X D) i i) t ω) ?_ ?_ t
  · simpa only [pow_two, Cross] using u.bracket i i
  · intro r
    exact
      (native_martingale_compensator_integrable (P := P) (a := covAt X D) u.meas K
            (fun t ω j k => bd (X t ω) j k) i i r).const_mul
        2

theorem Solves.vector (u : Solves F P X D s) :
    VectorMG F P (noise X (D.drift s)) (covAt X D) := by
  obtain ⟨K, hk, _, bd⟩ := D.bounded s
  have c (i : Fin d) (ω : Ω) : Continuous (fun t => driftPath X (D.drift s) i t ω) :=
    (D.drift_smooth s i).continuous.comp (u.cont ω)
  have e (i : Fin d) (t : ℝ≥0) (ω : Ω) :
    noise X (D.drift s) i t ω =
      (raw X (D.drift s) i t ω - raw X (D.drift s) i 0 ω) / Real.sqrt 2 :=
    by simp only [noise, raw, Pi.sub_apply, evalCoord, area_zero, Pi.zero_apply]; ring
  refine
    ⟨?_, ?_, ?_, ?_, u.meas, ⟨K, hk, fun t ω i j => bd _ _ _⟩, fun ω i j =>
      (D.mc i j).continuous.comp (u.cont ω)⟩
  · intro i
    have m := (u.linear i).sub (native_martingale_deterministic_stop (u.linear i) 0)
    convert m.smul (Real.sqrt 2)⁻¹ using 1
    funext t ω
    rw [e]
    simp [div_eq_mul_inv, mul_comm]
  · exact
      ae_of_all _ fun ω i =>
        ((((continuous_apply i).comp (u.cont ω)).sub continuous_const).sub
              (area_cont (c i ω))).div_const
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

theorem Solves.whiten (u : Solves F P X D s) (L : D.Factor) :
    ∃ W : Fin d → Proc Ω,
      VectorMG F P W (eye Ω (Fin d)) ∧
        ∀ i, AllRows F P (matRow (along X L.S) i) W (noise X (D.drift s) i) := by
  obtain ⟨C, _, _, hc, _, bs, _⟩ :=
    native_periodic_lift_euler_coefficients p D.pp (D.drift s) L.S (D.drift_smooth s) L.sc
      (fun x z => by
        funext i; rw [Fields.drift, nativeLiftSignedDrift, D.beta_per, D.vper]
        rfl)
      L.sp
  obtain ⟨K, hk, bd⟩ := L.bd
  obtain ⟨W, w, _, r⟩ :=
    whiten_reconstruct u.vector (along X L.S) (along X (fun x => (L.S x)⁻¹))
      (along_regular u.ad u.cont (fun i j => (L.sc i j).continuous) hc bs)
      (along_regular u.ad u.cont (fun i j => (L.dc i j).continuous) hk bd)
      (fun t ω => (L.eq _).symm) (fun t ω => L.inv _)
  exact ⟨W, w, r⟩

end Bridge
end C201.AppendixB.Path
