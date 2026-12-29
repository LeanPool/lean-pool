/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCompactFullTolerance
public import LeanPool.BeurlingHelson.FourierCompactHaar
public import LeanPool.BeurlingHelson.FourierCompactExactPowers
public import LeanPool.BeurlingHelson.FourierNativeCharacterSeparation

/-! # Robust Haar-measure bounds for powers on compact groups -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactHaarRobust
open scoped ENNReal
open FourierCompactExactPowers FourierCompactActualPowers FourierCompactHaar FourierNativeCompact
    FourierCompactFullTolerance FourierNearUnitMain FourierDiagonalInduction FourierHitCover
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalAddGroup G] [PreconnectedSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Literal Haar-coefficient nearunit theorem for the full continuous dual.
The only remaining general compact-group algebraic premise is point separation;
the series representation follows from actual Haar Fourier completeness. -/
theorem native_haar_full_tolerance_phase
    (hsep : ∀ x y:G,x≠y→∃ γ:Characters G,γ x≠γ y)
    (f:C(G,ℂ))
    (hs:Summable (fun γ=>‖haarCoeff forget forget_continuous f γ‖))
    (M:ℝ) (hM:1≤M) (hMass:(∑' γ,‖haarCoeff forget forget_continuous f γ‖)≤M)
    (hne:∀ x,|‖f x‖-1|≤tolerance M) :
    ∃ (P:C(G,ℝ)) (k:Characters G),
      (∀ x,f x/(‖f x‖:ℂ)=phaseExp (P x)*(AddCircle.toCircle (k x):ℂ)) ∧
      ∀ x y,Real.log (2+|P x-P y|)≤realLineConstant*M^8*(Real.log (2*M))^2 :=
  native_compact_full_tolerance_phase f _ hs
    (haar_series_pointwise forget forget_continuous forget_inj hsep f hs) M hM hMass hne

/-- Infinite Fourier algebra norm is handled literally as infinity, rather
than as a divergent real tsum (which Lean would otherwise define as zero). -/
theorem native_haar_extended_every_power
    (hsep : ∀ x y:G,x≠y→∃ γ:Characters G,γ x≠γ y)
    (f:C(G,ℂ)) (hu:∀ x,‖f x‖=1)
    (hna:¬∃ (a:Circle) (ψ:Multiplicative G→*Circle),∀ x,asCircle f hu x=a*ψ x) :
    ∃ D>0,∀ n:ℤ, Real.exp 1≤Real.log (2+|(n:ℝ)| *D) →
      ENNReal.ofReal
          (Real.log (2+|(n:ℝ)| *D)/(4*realLineConstant*(Real.log (Real.log (2+|(n:ℝ)| *D)))^2))
      ≤(∑' γ,ENNReal.ofReal ‖haarCoeff forget forget_continuous (compactIntPower f hu n) γ‖)^8 := by
  obtain ⟨D,hD,H⟩:=native_compact_exact_every_haar_power hsep f hu hna
  refine ⟨D,hD,?_⟩
  intro n hlarge
  let a : Characters G→ℝ := fun γ=>‖haarCoeff forget forget_continuous (compactIntPower f hu n) γ‖
  have ha (γ:Characters G) : 0≤a γ:=norm_nonneg _
  by_cases hb : (∑' γ,ENNReal.ofReal (a γ))=⊤
  · change _≤(∑' γ,ENNReal.ofReal (a γ))^8
    rw [hb,ENNReal.top_pow (by norm_num)]
    exact le_top
  · have hs : Summable a := by
      have h' : Summable (fun γ=>(a γ).toNNReal) :=
        ENNReal.tsum_coe_ne_top_iff_summable.mp hb
      have h'' := NNReal.summable_coe.mpr h'
      have heq : (fun γ=>((a γ).toNNReal:ℝ))=a :=
          funext (fun γ=>by simp [Real.toNNReal_of_nonneg (ha γ)])
      rw [heq] at h''
      exact h''
    have h := ENNReal.ofReal_le_ofReal (H n hs hlarge)
    rw [ENNReal.ofReal_pow (tsum_nonneg ha),ENNReal.ofReal_tsum_of_nonneg ha hs] at h
    exact h

variable [T2Space G]

/-- Unconditional native compact robust phase law at full calibrated
tolerance, with actual normalized Haar coefficients. -/
theorem compact_haar_robust
    (f : C(G, ℂ))
    (hs : Summable (fun γ => ‖haarCoeff forget forget_continuous f γ‖))
    (M : ℝ) (hM : 1 ≤ M) (hMass : (∑' γ, ‖haarCoeff forget forget_continuous f γ‖) ≤ M)
    (hne : ∀ x, |‖f x‖ - 1| ≤ tolerance M) :
    ∃ (P:C(G,ℝ)) (k:Characters G),
      (∀ x,f x/(‖f x‖:ℂ)=phaseExp (P x)*(AddCircle.toCircle (k x):ℂ)) ∧
      ∀ x y,Real.log (2+|P x-P y|)≤realLineConstant*M^8*(Real.log (2*M))^2 :=
  native_haar_full_tolerance_phase
      FourierNativeCharacterSeparation.native_character_separates_points f hs M hM hMass hne

/-- Unconditional signed every-power native compact Haar law, with norm
infinity for non-absolutely-summable powers (literal extended tsum). -/
theorem compact_haar_every_power
    (f : C(G, ℂ)) (hu : ∀ x, ‖f x‖ = 1)
    (hna : ¬∃ (a:Circle) (ψ:Multiplicative G→*Circle),∀ x,asCircle f hu x=a*ψ x) :
    ∃ D>0,∀ n:ℤ, Real.exp 1≤Real.log (2+|(n:ℝ)| *D) →
      ENNReal.ofReal
          (Real.log (2+|(n:ℝ)| *D)/(4*realLineConstant*(Real.log (Real.log (2+|(n:ℝ)| *D)))^2))
      ≤(∑' γ,ENNReal.ofReal ‖haarCoeff forget forget_continuous (compactIntPower f hu n) γ‖)^8 :=
  native_haar_extended_every_power
      FourierNativeCharacterSeparation.native_character_separates_points f hu hna

end FourierCompactHaarRobust

end
end FourierBank
