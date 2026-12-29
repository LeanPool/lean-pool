/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCompactUncountable
public import LeanPool.BeurlingHelson.FourierCompactQualitativeTransfer
public import LeanPool.BeurlingHelson.FourierCompactSeries
public import LeanPool.BeurlingHelson.FourierNativeCompact

/-! # Phase decomposition at full tolerance on compact groups -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactFullTolerance
open FourierCompactQualitativeTransfer FourierCompactApproximation FourierCompactSeries
    FourierCompactUncountable
open FourierCompactPhaseTransfer FourierNearUnitMain FourierDiagonalInduction FourierHitCover
    UnitAddTorus
variable {G Γ : Type*} [AddCommGroup G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalAddGroup G] [PreconnectedSpace G] [AddCommGroup Γ]

omit [IsTopologicalAddGroup G] in
/-- Finite polynomial phase decomposition needs only coarse 1/4 closeness.
The tiny quantitative near-unit tolerance is not spent on truncation. -/
theorem finite_poly_qualitative (χf : Γ →+ (G →+ UnitAddCircle)) (hi : Function.Injective χf)
    (hc : ∀ γ, Continuous (χf γ)) (f : C(G, ℂ)) (hu : ∀ x, ‖f x‖ = 1)
    (S : Finset Γ) (c : Γ → ℂ) (hclose : ∀ x, ‖f x - ∑ γ ∈ S, c γ * charMap χf hc γ x‖ ≤ 1 / 4) :
    ∃ (P:C(G,ℝ)) (γ:Γ),∀ x,f x=phaseExp (P x)*charMap χf hc γ x := by
  let : Module.IsTorsionFree ℤ Γ := connected_character_torsion_free χf hi hc
  obtain ⟨r,a,T,C,hev,_,hEq⟩:=finite_polynomial_factor χf hi hc S c
  let ev : C(G,UnitAddTorus (Fin r)):=⟨fun x j=>χf (a j) x,continuous_pi (fun j=>hc (a j))⟩
  let p : C(UnitAddTorus (Fin r),ℂ):=∑ k∈T,C k • mFourier k
  have hclose' (x:G):‖f x-p (ev x)‖≤1/4 := by
    unfold p
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    change ‖f x-∑ k∈T,C k*mFourier k (fun j=>χf (a j) x)‖≤1/4
    rw [←hEq]
    exact hclose x
  obtain ⟨P,k,hP⟩:=close_torus_phase_decomposition r ev hev f hu p hclose'
  refine ⟨P,∑ j,k j • a j,?_⟩
  intro x
  rw [hP]
  congr 1
  rw [FourierCharacterRelations.mFourier_sum_eval]
  change (AddCircle.toCircle (∑ j,k j • χf (a j) x):ℂ)=
    (AddCircle.toCircle (χf (∑ j,k j • a j) x):ℂ)
  congr 2
  let evx:Γ→+UnitAddCircle:={toFun:=fun γ=>χf γ x,map_zero':=by simp,map_add':=by simp}
  change (∑ j,k j • evx (a j))=evx (∑ j,k j • a j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]

/-- Full calibrated tolerance M (no factor-two loss), actual arbitrary
character group and no point-separation premise. Truncation is used only
qualitatively; apply the continuous-measure bound to the original series. -/
theorem compact_full_tolerance_phase (χf : Γ →+ (G →+ UnitAddCircle)) (hi : Function.Injective χf)
    (hc : ∀ γ, Continuous (χf γ)) (f : C(G, ℂ)) (c : Γ → ℂ)
    (hs : Summable (fun γ => ‖c γ‖)) (he : ∀ x, f x = ∑' γ, c γ * charMap χf hc γ x)
    (M : ℝ) (hM : 1 ≤ M) (hMass : (∑' γ, ‖c γ‖) ≤ M)
    (hne : ∀ x, |‖f x‖ - 1| ≤ tolerance M) :
    ∃ (P:C(G,ℝ)) (k:Γ),
      (∀ x,f x/(‖f x‖:ℂ)=phaseExp (P x)*charMap χf hc k x) ∧
      ∀ x y,Real.log (2+|P x-P y|)≤realLineConstant*M^8*(Real.log (2*M))^2 := by
  have ht := tolerance_small M hM
  have hn (x:G) : (‖f x‖:ℂ)≠0 := by
    have H:=(abs_le.mp (hne x)).1
    have hp : 0<‖f x‖ := by linarith
    exact_mod_cast hp.ne'
  let g : C(G,ℂ):=⟨fun x=>f x/(‖f x‖:ℂ),f.continuous.div
      (Complex.continuous_ofReal.comp f.continuous.norm) hn⟩
  have hgu (x:G):‖g x‖=1:=by
    change ‖f x/(‖f x‖:ℂ)‖=1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact div_self (by exact_mod_cast hn x)
  have hgf (x:G):‖g x-f x‖≤tolerance M:=by
    have hEq:f x=(‖f x‖:ℂ)*g x:=by
      change _= _*(f x/(‖f x‖:ℂ))
      field_simp [hn x]
    calc
      ‖g x-f x‖=‖(1-(‖f x‖:ℂ))*g x‖:=by rw [sub_mul,one_mul,←hEq]
      _=|1-‖f x‖|:=by rw [norm_mul,hgu,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs]
      _≤tolerance M:=by rw [abs_sub_comm];exact hne x
  obtain ⟨S,_,hS⟩:=compact_series_uniform_truncation χf hc f c hs he (1/8) (by norm_num)
  have hclose (x:G):‖g x-∑ γ∈S,c γ*charMap χf hc γ x‖≤1/4:=by
    have h := norm_add_le (g x-f x) (f x-∑ γ∈S,c γ*charMap χf hc γ x)
    have heq : g x-f x+(f x-∑ γ∈S,c γ*charMap χf hc γ x)=g x-∑ γ∈S,c γ*charMap χf hc γ x := by ring
    rw [heq] at h
    linarith [hgf x,hS x]
  obtain ⟨P,k,hP⟩:=finite_poly_qualitative χf hi hc g hgu S c hclose
  refine ⟨P,k,hP,?_⟩
  exact compact_phase_oscillation_all_characters χf hi hc c hs f he M hM hMass hne P k hP

/-- Actual full continuous dual, at the literal real-line tolerance. -/
theorem native_compact_full_tolerance_phase (f : C(G, ℂ))
    (c : FourierNativeCompact.Characters G → ℂ) (hs : Summable (fun γ => ‖c γ‖))
    (he : ∀ x, f x = ∑' γ, c γ * (AddCircle.toCircle (γ x) : ℂ))
    (M : ℝ) (hM : 1 ≤ M) (hMass : (∑' γ, ‖c γ‖) ≤ M)
    (hne : ∀ x, |‖f x‖ - 1| ≤ tolerance M) :
    ∃ (P:C(G,ℝ)) (k:FourierNativeCompact.Characters G),
      (∀ x,f x/(‖f x‖:ℂ)=phaseExp (P x)*(AddCircle.toCircle (k x):ℂ)) ∧
      ∀ x y,Real.log (2+|P x-P y|)≤realLineConstant*M^8*(Real.log (2*M))^2 :=
  compact_full_tolerance_phase FourierNativeCompact.forget FourierNativeCompact.forget_inj
    FourierNativeCompact.forget_continuous f c hs he M hM hMass hne

end FourierCompactFullTolerance

end
end FourierBank
