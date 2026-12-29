/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCompactExactPowers
public import LeanPool.BeurlingHelson.FourierCompactNativeHaar
public import LeanPool.BeurlingHelson.FourierCompactActualQualitative
public import LeanPool.BeurlingHelson.FourierCompactFullTolerance
public import LeanPool.BeurlingHelson.FourierNativeCharacterSeparation
public import LeanPool.BeurlingHelson.FourierPrintedRate
public import LeanPool.BeurlingHelson.FourierCompactPhaseUnique

/-! # Every-power phase corollary on compact groups -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactCor12
open FourierCompactExactPowers FourierCompactNativeHaar FourierCompactPhaseUnique
open FourierCompactActualPowers FourierCompactHaar FourierCompactApproximation
open FourierCompactActualQualitative FourierCompactFullTolerance FourierNativeCharacterSeparation
    FourierCompactSeries FourierCompactPowerScale FourierM8Exponent FourierPrintedRate
open FourierNearUnitMain FourierDiagonalInduction FourierHitCover
open scoped ENNReal
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [PreconnectedSpace G]

/-- The carrier is unique, and the continuous real phase is unique modulo
one constant integral multiple of 2π, on any compact connected group. -/
theorem native_character_phase_unique
    (P Q : C(G, ℝ)) (k l : FourierNativeCompact.Characters G)
    (h : ∀ x, phaseExp (P x) * (AddCircle.toCircle (k x) : ℂ) =
      phaseExp (Q x) * (AddCircle.toCircle (l x) : ℂ)) :
    k=l ∧ ∃ m:ℤ,∀ x,P x-Q x=(m:ℝ)*(2*Real.pi) := by
  let : PreconnectedSpace (Multiplicative G):=inferInstanceAs (PreconnectedSpace G)
  let PM : C(Multiplicative G,ℝ):=⟨fun x=>P (Multiplicative.toAdd x),P.continuous⟩
  let QM : C(Multiplicative G,ℝ):=⟨fun x=>Q (Multiplicative.toAdd x),Q.continuous⟩
  let km:=asCircleChar FourierNativeCompact.forget k
  let lm:=asCircleChar FourierNativeCompact.forget l
  have hM (x : Multiplicative G) : Circle.exp (PM x)*km x=Circle.exp (QM x)*lm x:=by
    apply Subtype.ext
    exact h (Multiplicative.toAdd x)
  have hconst (x : G) : P x-Q x=P 0-Q 0 :=
    character_phase_difference_constant PM QM km lm hM (Multiplicative.ofAdd x)
  have h0 := hM (1:Multiplicative G)
  rw [map_one km,map_one lm,mul_one,mul_one] at h0
  have hzero : Circle.exp (P 0-Q 0)=1 := by
    rw [Circle.exp_sub]
    change Circle.exp (PM 1)/Circle.exp (QM 1)=1
    rw [h0,div_self']
  obtain ⟨m,hm⟩:=Circle.exp_eq_one.mp hzero
  have hmod (x:G) : P x-Q x=(m:ℝ)*(2*Real.pi):=(hconst x).trans hm
  refine ⟨?_,m,hmod⟩
  apply ContinuousAddMonoidHom.ext
  intro x
  have he : Circle.exp (P x)=Circle.exp (Q x) := by
    apply div_eq_one.mp
    rw [←Circle.exp_sub,hconst x,hzero]
  have hchar := hM (Multiplicative.ofAdd x)
  change Circle.exp (P x)*AddCircle.toCircle (k x)=Circle.exp (Q x)*AddCircle.toCircle (l x)
      at hchar
  rw [he] at hchar
  exact AddCircle.injective_toCircle (T:=1) one_ne_zero (mul_left_cancel hchar)

variable [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Actual native Haar near-unit compact corollary, with existence, exact
oscillation, and uniqueness. Full-dual separation is proved internally. -/
theorem native_compact_haar_nearunit
    (f : C(G, ℂ))
    (hs : Summable
        (fun γ => ‖haarCoeff FourierNativeCompact.forget FourierNativeCompact.forget_continuous f
            γ‖))
    (M : ℝ) (hM : 1 ≤ M)
    (hMass : (∑' γ, ‖haarCoeff FourierNativeCompact.forget FourierNativeCompact.forget_continuous f
        γ‖) ≤ M)
    (hne : ∀ x, |‖f x‖ - 1| ≤ tolerance M) :
    ∃ (P : C(G,ℝ)) (k : FourierNativeCompact.Characters G),
      (∀ x,f x/(‖f x‖:ℂ)=phaseExp (P x)*(AddCircle.toCircle (k x):ℂ)) ∧
      (∀ x y,Real.log (2+|P x-P y|)≤realLineConstant*M^8*(Real.log (2*M))^2) ∧
      ∀ (Q : C(G,ℝ)) (l : FourierNativeCompact.Characters G),
        (∀ x,f x/(‖f x‖:ℂ)=phaseExp (Q x)*(AddCircle.toCircle (l x):ℂ)) →
        k=l ∧ ∃ m:ℤ,∀ x,P x-Q x=(m:ℝ)*(2*Real.pi) := by
  have hsep (x y:G) (hxy:x≠y) := native_character_separates_points x y hxy
  let c:=haarCoeff FourierNativeCompact.forget FourierNativeCompact.forget_continuous f
  have hseries (x : G) : f x=∑' γ,c γ*(AddCircle.toCircle (γ x):ℂ) :=
    haar_series_pointwise FourierNativeCompact.forget FourierNativeCompact.forget_continuous
      FourierNativeCompact.forget_inj hsep f hs x
  obtain ⟨P,k,hP,hosc⟩:=native_compact_full_tolerance_phase f c hs hseries M hM hMass hne
  exact ⟨P,k,hP,hosc,fun Q l hQ=>native_character_phase_unique P Q k l
      (fun x=>(hP x).symm.trans (hQ x))⟩

/-- Literal Corollary 12, with d the achieved oscillation of the real
phase (not merely some positive phase difference), unique carrier and
phase modulo a single integral turn, and actual full Haar Fourier norms
for every signed power. -/
theorem native_compact_cor12_every_power (f : C(G, ℂ)) (hu : ∀ x, ‖f x‖ = 1)
    (hna : ¬∃ (a : ℂ) (k : FourierNativeCompact.Characters G),‖a‖=1 ∧
      ∀ x,f x=a*(AddCircle.toCircle (k x):ℂ)) :
    ∃ (P : C(G,ℝ)) (k : FourierNativeCompact.Characters G) (d : ℝ),
      (∀ x,f x=phaseExp (P x)*(AddCircle.toCircle (k x):ℂ)) ∧
      0<d ∧ (∀ x y,|P x-P y|≤d) ∧ (∃ x y,|P x-P y|=d) ∧
      (∀ (Q : C(G,ℝ)) (l : FourierNativeCompact.Characters G),
        (∀ x,f x=phaseExp (Q x)*(AddCircle.toCircle (l x):ℂ)) →
        k=l ∧ ∃ m:ℤ,∀ x,P x-Q x=(m:ℝ)*(2*Real.pi)) ∧
      ∀ n : ℤ,Real.exp (Real.exp 1)≤|(n:ℝ)| * d→
        ENNReal.ofReal (((4*realLineConstant)⁻¹)^(1/8:ℝ) *
          (Real.log (|(n:ℝ)| * d)/(Real.log (Real.log (3+|(n:ℝ)| * d)))^2)^(1/8:ℝ))≤
        ∑' γ,ENNReal.ofReal ‖haarCoeff FourierNativeCompact.forget
            FourierNativeCompact.forget_continuous
          (compactIntPower f hu n) γ‖ := by
  classical
  let : Module.IsTorsionFree ℤ (FourierNativeCompact.Characters G):=FourierNativeCompact.torsionFree
  let : PreconnectedSpace (Multiplicative G):=inferInstanceAs (PreconnectedSpace G)
  have hsep (x y:G) (hxy:x≠y) := native_character_separates_points x y hxy
  obtain ⟨P,k,hP⟩:=compact_character_phase_decomposition FourierNativeCompact.forget
    FourierNativeCompact.forget_inj FourierNativeCompact.forget_continuous hsep f hu
  obtain ⟨x,_,hx⟩:=isCompact_univ.exists_isMaxOn Set.univ_nonempty P.continuous.continuousOn
  obtain ⟨y,_,hy⟩:=isCompact_univ.exists_isMinOn Set.univ_nonempty P.continuous.continuousOn
  have hmax (z:G):P z≤P x:=hx (Set.mem_univ z)
  have hmin (z:G):P y≤P z:=hy (Set.mem_univ z)
  let d:=P x-P y
  have hd : 0<d:=by
    by_contra! h
    apply hna
    refine ⟨phaseExp (P x),k,?_,?_⟩
    · unfold phaseExp
      rw [Complex.norm_exp_ofReal_mul_I]
    · intro z
      have he : P z=P x:=by linarith [hmax z,hmin z,hmax y,hmin x]
      rw [hP,he]
      rfl
  have hosc (u v:G):|P u-P v|≤d:=abs_le.mpr
      ⟨by linarith [hmin u,hmax v],by linarith [hmax u,hmin v]⟩
  have hdxy : |P x-P y|=d:=abs_of_pos hd
  refine ⟨P,k,d,hP,hd,hosc,⟨x,y,hdxy⟩,?_,?_⟩
  · intro Q l hQ
    exact native_character_phase_unique P Q k l (fun z=>(hP z).symm.trans (hQ z))
  · intro n hn
    let g:=compactIntPower f hu n
    let c:=haarCoeff FourierNativeCompact.forget FourierNativeCompact.forget_continuous g
    let M:=∑'γ,‖c γ‖
    let X:=|(n:ℝ)| *d
    by_cases hs : Summable (fun γ=>‖c γ‖)
    · have hseries (z:G):g z=∑' γ,c γ*charMap FourierNativeCompact.forget
          FourierNativeCompact.forget_continuous γ z:=
        haar_series_pointwise FourierNativeCompact.forget FourierNativeCompact.forget_continuous
            FourierNativeCompact.forget_inj hsep g hs z
      have hMu : 1≤M := compact_series_mass_ge_one FourierNativeCompact.forget
          FourierNativeCompact.forget_continuous
        g (compactIntPower_norm f hu n) c hs hseries
      have hnear (z:G):|‖g z‖-1|≤tolerance M:=by
        change |‖compactIntPower f hu n z‖-1|≤tolerance M
        rw [compactIntPower_norm,sub_self,abs_zero]
        exact (tolerance_pos M).le
      obtain ⟨Q,l,hQ,hB⟩:=native_compact_full_tolerance_phase g c hs hseries M hMu le_rfl hnear
      let F:=asCircle f hu
      let PM : C(Multiplicative G,ℝ):=⟨fun z=>P (Multiplicative.toAdd z),P.continuous⟩
      let QM : C(Multiplicative G,ℝ):=⟨fun z=>Q (Multiplicative.toAdd z),Q.continuous⟩
      have hPM (z:Multiplicative G):F z=Circle.exp (PM z)*asCircleChar FourierNativeCompact.forget
          k z:=by
        apply Subtype.ext
        exact hP (Multiplicative.toAdd z)
      have hQM (z:Multiplicative G):F z^n=Circle.exp (QM z)*asCircleChar
          FourierNativeCompact.forget l z:=by
        apply Subtype.ext
        rw [Circle.coe_zpow]
        have H:=hQ (Multiplicative.toAdd z)
        change g (Multiplicative.toAdd z)/(‖compactIntPower f hu n (Multiplicative.toAdd z)‖:ℂ)=_
            at H
        rw [compactIntPower_norm,Complex.ofReal_one,div_one] at H
        exact H
      have hscale:=integer_phase_pair_scale F PM QM (asCircleChar FourierNativeCompact.forget k)
        (asCircleChar FourierNativeCompact.forget l) n hPM hQM (Multiplicative.ofAdd x)
            (Multiplicative.ofAdd y)
      change |Q x-Q y|=|(n:ℝ)| *|P x-P y| at hscale
      have H:=hB x y
      rw [hscale,hdxy] at H
      have hl : Real.exp 1≤Real.log (2+X):=by
        have h:=Real.log_le_log (Real.exp_pos _) (show Real.exp (Real.exp 1)≤2+X by linarith)
        simpa only [Real.log_exp] using h
      have H' :=invert_m8 M realLineConstant (Real.log (2+X)) hMu realLineConstant_ge_one hl H
      have Hrate:=printed_rate_scalar X M realLineConstant hn (by linarith) realLineConstant_ge_one
          H'
      change ENNReal.ofReal _≤∑'γ,ENNReal.ofReal ‖c γ‖
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>norm_nonneg _) hs]
      exact ENNReal.ofReal_le_ofReal Hrate
    · have htop : (∑'γ,ENNReal.ofReal ‖c γ‖)=⊤ := by
        let a : FourierNativeCompact.Characters G→NNReal:=fun γ=>‖c γ‖₊
        have h : ¬Summable (fun γ=>(a γ:ℝ)):=by simpa only [a,coe_nnNorm] using hs
        have hh := ENNReal.tsum_coe_eq_top_iff_not_summable_coe.mpr h
        simpa only [a,ofReal_norm,eNorm_eq_nnNorm] using hh
      change ENNReal.ofReal _≤∑'γ,ENNReal.ofReal ‖c γ‖
      rw [htop]
      exact le_top

end FourierCompactCor12

end
end FourierBank
