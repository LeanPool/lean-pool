/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularHardSoftAction
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10FixedLawBinomialTransform

/-! The finite-R count-side bridge, conditional only on the native existing
law's defining factorial integrals. It is not a construction of a point
process, nor an identification with a second count measure. -/
public section
noncomputable section
open Set Filter MeasureTheory C182Fredholm C182TriadOp
open scoped ENNReal Pointwise Topology
namespace C181Broader

theorem eq10SameCount_saturation {d : ℕ} (hd : 0 < d)
    {M L R : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    {F A : Set (PhysicalSpace d)} (hF : MeasurableSet F) (hH : MeasurableSet (R • A))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict (R •
      A))]
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L)
    (ρ : Measure ℕ)
    (law : ∀ n : ℕ, Integrable (fun k : ℕ => (k.choose n : ℝ)) ρ ∧
      (∫ k : ℕ, (k.choose n : ℝ) ∂ρ) =
        coefficient (volume.restrict (R • A)) (eq10AngularCountKernel F) n) :
    let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict (R • A))
    let beta := volume.real A * volume.real F / (2 * Real.pi)^d
    (∀ z ∈ Icc (0 : ℝ) 1, (∫ k : ℕ, z^k ∂ρ) = eq10AngularSeries F (R • A) z ∧
      0 < (∫ k : ℕ, z^k ∂ρ) ∧ IsPhysicalWindowAction G z (-Real.log (∫ k : ℕ, z^k ∂ρ))) ∧
    0 < ρ.real {0} ∧
    ∀ u : ℝ, eq10EscapeRate M L ≤ u →
      let soft := ∫ k : ℕ, (Real.exp (-u * R))^k ∂ρ
      0 ≤ (-Real.log (ρ.real {0}) + Real.log soft) / R^(d + 1) ∧
      (-Real.log (ρ.real {0}) + Real.log soft) / R^(d + 1) ≤ beta / R := by
  classical
  let Z := eq10AngularSeries F (R • A)
  let c n := coefficient (volume.restrict (R • A)) (eq10AngularCountKernel F) n
  have corr := eq10Angular_series_saturation hd hM hL hR hF hH hP hA
  obtain ⟨J, v, _⟩ := exists_hilbertBasis ℂ (H2 (volume.restrict (eq10CycleBand F)))
  obtain ⟨S, _, _, sseries⟩ := eq10Angular_true_fredholm_series F v
  have read (z : ℝ) : (∫ k : ℕ, z^k ∂ρ) = Z z := by
    let a := z-1
    have c0 n : 0 ≤ c n := by
      change 0 ≤ coefficient _ _ n
      rw [← (law n).2]
      exact integral_nonneg fun k => Nat.cast_nonneg (k.choose n)
    have abs := (sseries (volume.restrict (R • A)) ‖a‖).1
    have hs : Summable (fun n : ℕ => ‖a‖^n * ∫ k : ℕ, (k.choose n : ℝ) ∂ρ) := by
      apply abs.congr
      intro n
      change ‖‖a‖^n * c n‖ = ‖a‖^n * _
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (c0 n)), (law n).2]
    have h := (eq10FixedLaw_binomial_pgf ρ a (fun n => (law n).1) hs).tsum_eq
    have sub : 1 + a=z := by dsimp [a];ring
    rw [sub] at h
    exact h.symm.trans (tsum_congr fun n => congrArg (a^n * ·) (law n).2)
  have zident : (∫ k : ℕ, (0 : ℝ)^k ∂ρ) = ρ.real {0} := by
    have h : (fun k : ℕ => (0 : ℝ)^k) = ({0} : Set ℕ).indicator (fun _ => (1 : ℝ)) := by
      funext k;by_cases hk : k=0
      · subst k;simp
      · simp [hk, zero_pow hk]
    rw [h, integral_indicator_const (μ := ρ) (1 : ℝ) (measurableSet_singleton
      (0 : ℕ)), smul_eq_mul, mul_one]
  have atom : ρ.real {0} = Z 0 := zident.symm.trans (read 0)
  refine ⟨?_, atom ▸ (corr.1 0 ⟨le_rfl, zero_le_one⟩).1, ?_⟩
  · intro z hz
    exact ⟨read z, read z ▸ (corr.1 z hz)⟩
  · intro u hu
    dsimp only
    rw [read _, atom]
    exact corr.2 u hu

end C181Broader
