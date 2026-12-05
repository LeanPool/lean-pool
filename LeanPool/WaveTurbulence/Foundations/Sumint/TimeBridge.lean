/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module
public import LeanPool.WaveTurbulence.Foundations.Fourier.Norm00VRestriction
public import LeanPool.WaveTurbulence.Frozen.Defs.XNorm
public import LeanPool.WaveTurbulence.Frozen.Defs.XNorm00Restr
/-! Exact time and order-zero norm bridges against the unchanged snapshot 3. -/
public section
namespace WaveTurbulence.NormBridgeScratch
open MeasureTheory Set
open scoped ENNReal

theorem timeFT_eq_timeFourier {r : ℕ} {V : Type*}
    (F : (Fin r → ℝ) → V → ℂ) (ξ : Fin r → ℝ) (v : V) :
    timeFT F ξ v = Fourier.timeFourier (fun t => F t v) ξ := by
  unfold timeFT Fourier.timeFourier VectorFourier.fourierIntegral
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  have he : Fourier.timePairing r t ξ = ∑ i, ξ i * t i := by
    change (∑ i, t i * ξ i) = _
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [he]
  have hx : -(↑(2 * Real.pi * ∑ i, ξ i * t i) : ℂ) * Complex.I =
      ↑(2 * Real.pi * -(∑ i, ξ i * t i)) * Complex.I := by push_cast; ring
  rw [hx, mul_comm]

theorem timeBracket_eq_max {r : ℕ} (ξ : Fin r → ℝ) :
    Fourier.timeBracket ξ = (⨆ i, Real.sqrt (1 + ξ i ^ 2)) ⊔ 1 := by
  cases Nat.eq_zero_or_pos r with
  | inl hr =>
    subst r
    have hz : (⨆ i : Fin 0, Real.sqrt (1 + ξ i ^ 2)) = (0 : ℝ) := by
      simp only [iSup, Set.range_eq_empty, Real.sSup_empty]
    rw [hz, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]
    apply le_antisymm
    · exact Fourier.timeBracket_le le_rfl (fun i => Fin.elim0 i)
    · exact Fourier.one_le_timeBracket ξ
  | inr hr =>
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hb : BddAbove (range (fun i => Real.sqrt (1 + ξ i ^ 2))) := (finite_range _).bddAbove
    apply le_antisymm
    · exact Fourier.timeBracket_le (le_max_right _ _) (fun i =>
      (le_ciSup hb i).trans (le_max_left _ _))
    · exact max_le (ciSup_le (fun i => Fourier.bracket_le_timeBracket ξ i))
        (Fourier.one_le_timeBracket ξ)

theorem maxBracketPow_eq_timeWeight {r : ℕ} (θ : ℝ) (ξ : Fin r → ℝ) :
    maxBracketPow θ ξ = Fourier.timeWeight θ ξ := by
  unfold maxBracketPow Fourier.timeWeight
  rw [timeBracket_eq_max]

theorem XNorm00_eq_mixedFourierNorm00 {r : ℕ} {V : Type*} (θ : ℝ)
    (F : (Fin r → ℝ) → V → ℂ) : XNorm00 θ F = Fourier.mixedFourierNorm00 θ F := by
  unfold XNorm00 Fourier.mixedFourierNorm00
  split_ifs
  · simp only [Fourier.mixedFourierEnvelope00, timeFT_eq_timeFourier, maxBracketPow_eq_timeWeight]
  · rfl

theorem XNorm00_unit_eq_timeFourierNorm {r : ℕ} (θ : ℝ) (F : (Fin r → ℝ) → ℂ) :
    XNorm00 θ (fun t (_ : Unit) => F t) = Fourier.timeFourierNorm θ F := by
  rw [XNorm00_eq_mixedFourierNorm00, Fourier.mixedFourierNorm00_unit]

theorem XNorm00Restr_eq_mixedRestrictionNorm00 {r : ℕ} {V : Type*} (θ : ℝ)
    (B : Set (Fin r → ℝ)) (K : Set V) (F : (Fin r → ℝ) → V → ℂ) :
    XNorm00Restr θ B K F = Fourier.mixedRestrictionNorm00 θ B K (fun t v => F t v) := by
  rw [Fourier.mixedRestrictionNorm00_eq_agreement]
  unfold XNorm00Restr
  simp only [XNorm00_eq_mixedFourierNorm00]
theorem iterPartial_zero {d : ℕ} (F : Mom d → ℂ) : iterPartial (0 : Fin d → ℕ) F = F := by
  unfold iterPartial
  generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons j l ih => simpa only [List.foldr_cons, Pi.zero_apply, Function.iterate_zero, id_eq]
    using ih

theorem sum_le_zero_iff {d : ℕ} (ρ : Fin d → ℕ) : (∑ j, ρ j ≤ 0) ↔ ρ = 0 := by
  simp only [Nat.le_zero, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_const]
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

theorem XNorm_zero_eq_XNorm00 {r d : ℕ} (θ : ℝ) (F : (Fin r → ℝ) → Mom d → ℂ) :
    XNorm θ 0 0 F = XNorm00 θ F := by
  unfold XNorm XNorm00
  split_ifs with h₁ h₂ h₂
  · simp only [sum_le_zero_iff, pow_zero, one_mul, iSup_iSup_eq_left, iterPartial_zero, ofReal_norm]
  · exact (h₂ h₁.1).elim
  · exact (h₁ ⟨h₂, Or.inl rfl⟩).elim
  · rfl

end WaveTurbulence.NormBridgeScratch
