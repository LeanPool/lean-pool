/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCompactHaar

/-! # Uniqueness of character series via Haar coefficients -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactHaarUnique
open MeasureTheory UnitAddTorus FourierCompactApproximation FourierCompactHaar
open scoped BigOperators
variable {G Γ : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [AddCommGroup Γ]

omit [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem absolute_character_series_uniform (χ : Γ →+ (G →+ UnitAddCircle))
    (hc : ∀ γ, Continuous (χ γ))
    (f : C(G, ℂ)) (c : Γ → ℂ)
    (hs : Summable (fun γ => ‖c γ‖))
    (hf : ∀ x, f x = ∑' γ, c γ * charMap χ hc γ x) :
    HasSum (fun γ=>c γ • charMap χ hc γ) f := by
  let pol : Γ→C(G,ℂ) := fun γ=>c γ • charMap χ hc γ
  have hsum : Summable pol := Summable.of_norm (by
    unfold pol
    simpa only [norm_smul,charMap_norm χ hc,mul_one] using hs)
  have he : ∑'γ,pol γ=f := by
    ext x
    have hx := (ContinuousMap.evalCLM ℂ x).hasSum hsum.hasSum
    have hh := hx.tsum_eq
    simp only [ContinuousMap.evalCLM_apply] at hh
    rw [←hh,hf]
    rfl
  rw [←he]
  exact hsum.hasSum

/-- Any actual absolute character representation has the actual Haar
coefficients, even without a separating-character hypothesis. This proves
uniqueness and norm identification on the represented subalgebra. -/
theorem actual_series_eq_haar (χ : Γ →+ (G →+ UnitAddCircle)) (hc : ∀ γ, Continuous (χ γ))
    (hi : Function.Injective χ) (f : C(G, ℂ)) (c : Γ → ℂ)
    (hs : Summable (fun γ => ‖c γ‖))
    (hf : ∀ x, f x = ∑' γ, c γ * charMap χ hc γ x) :
    ∀ γ,haarCoeff χ hc f γ=c γ := by
  classical
  let T : C(G,ℂ)→L[ℂ] Lp ℂ 2 compactHaar := ContinuousMap.toLp 2 compactHaar ℂ
  have hsum := T.hasSum (absolute_character_series_uniform χ hc f c hs hf)
  intro γ
  let L := innerSL ℂ (charLp χ hc γ)
  have h := L.hasSum hsum
  have he (δ : Γ) : L (T (c δ • charMap χ hc δ))=if γ=δ then c γ else 0 := by
    rw [map_smul,map_smul]
    change c δ*inner ℂ (charLp χ hc γ) (charLp χ hc δ)=_
    rw [(orthonormal_iff_ite.mp (orthonormal_charMap χ hc hi)) γ δ]
    by_cases hh:γ=δ
    · simp [hh]
    · simp [hh]
  have h' : HasSum (fun δ=>if γ=δ then c γ else 0) (L (T f)) := h.congr_fun (fun δ=>(he δ).symm)
  have hts := h'.tsum_eq
  rw [tsum_eq_single γ] at hts
  · have hx : (if γ=γ then c γ else 0)=c γ := by simp
    rw [hx] at hts
    rw [hts]
    unfold L T charLp
    rw [innerSL_apply_apply,ContinuousMap.inner_toLp]
    unfold haarCoeff
    simp only [mul_comm]
  · intro δ hδ
    simp [Ne.symm hδ]

theorem actual_series_norm_eq_haar (χ : Γ →+ (G →+ UnitAddCircle)) (hc : ∀ γ, Continuous (χ γ))
    (hi : Function.Injective χ) (f : C(G, ℂ)) (c : Γ → ℂ)
    (hs : Summable (fun γ => ‖c γ‖))
    (hf : ∀ x, f x = ∑' γ, c γ * charMap χ hc γ x) :
    Summable (fun γ=>‖haarCoeff χ hc f γ‖) ∧
      (∑'γ,‖haarCoeff χ hc f γ‖)=(∑'γ,‖c γ‖) := by
  simp only [actual_series_eq_haar χ hc hi f c hs hf]
  exact ⟨hs,True.intro⟩

end FourierCompactHaarUnique

end
end FourierBank
