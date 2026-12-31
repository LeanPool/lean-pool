/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCompactActualPowers
public import LeanPool.BeurlingHelson.FourierCompactHaar
public import LeanPool.BeurlingHelson.FourierPrintedRate
public import LeanPool.BeurlingHelson.FourierCompactPhaseTransfer
public import Mathlib.Topology.Algebra.Group.CompactOpen

/-! # Power rate for continuous characters and Haar measure -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactNativeHaar
open FourierCompactApproximation FourierCompactActualPowers FourierCompactHaar
open FourierDiagonalInduction FourierPrintedRate
open scoped ENNReal
variable {G Γ : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [PreconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup Γ] [Module.IsTorsionFree ℤ Γ]

/-- Actual normalized Haar coefficients, extended Wiener norm, every signed
integer, exact displayed scalar eighth-root rate. The character family
is explicit and assumed to separate points; no Fourier expansion premise. -/
theorem compact_haar_every_integer_printed_rate
    (χ : Γ →+ (G →+ UnitAddCircle)) (hi : Function.Injective χ)
    (hc : ∀ γ, Continuous (χ γ))
    (hsep : ∀ x y : G,x≠y→∃ γ,χ γ x≠χ γ y)
    (f : C(G,ℂ)) (hu : ∀ x,‖f x‖=1)
    (hna : ¬∃ (a : ℂ) (γ : Γ),‖a‖=1 ∧ ∀ x,f x=a*charMap χ hc γ x) :
    ∃ D>0,∀ n : ℤ,Real.exp (Real.exp 1)≤|(n:ℝ)| * D→
      ENNReal.ofReal (((4*realLineConstant)⁻¹)^(1/8:ℝ) *
        (Real.log (|(n:ℝ)| * D)/(Real.log (Real.log (3+|(n:ℝ)| * D)))^2)^(1/8:ℝ))≤
      ∑' γ,ENNReal.ofReal ‖haarCoeff χ hc (compactIntPower f hu n) γ‖ := by
  classical
  let c : ℤ→Γ→ℂ := fun n=>haarCoeff χ hc (compactIntPower f hu n)
  let admissible : ℤ→Prop := fun n=>Summable (fun γ=>‖c n γ‖)
  have he (n : ℤ) (hn : admissible n) (x : G) :
      compactIntPower f hu n x=∑' γ,c n γ*charMap χ hc γ x :=
    haar_series_pointwise χ hc hi hsep (compactIntPower f hu n) hn x
  obtain ⟨D,hD,H⟩ := compact_actual_every_integer_series χ hi hc hsep f hu hna c admissible
    (fun _ h=>h) he
  refine ⟨D,hD,?_⟩
  intro n hn
  let x := |(n:ℝ)| *D
  have hexp4 : 4<Real.exp (Real.exp 1) := by
    have h:=Real.exp_lt_exp.mpr Real.exp_one_gt_two
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add] at h
    nlinarith [Real.exp_one_gt_two,Real.exp_pos 1]
  have hPi : Real.pi≤x:=Real.pi_lt_four.le.trans (hexp4.le.trans hn)
  have hl : Real.exp 1≤Real.log (2+x) := by
    have h:=Real.log_le_log (Real.exp_pos _) (show Real.exp (Real.exp 1)≤2+x by linarith)
    simpa only [Real.log_exp] using h
  by_cases hs : admissible n
  · let M:=∑'γ,‖c n γ‖
    have hM : 0≤M:=tsum_nonneg (fun _=>norm_nonneg _)
    have Hn:=H n hs hPi hl
    have hrate:=printed_rate_scalar x M realLineConstant hn hM realLineConstant_ge_one Hn
    change ENNReal.ofReal _≤∑'γ,ENNReal.ofReal ‖c n γ‖
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>norm_nonneg _) hs]
    exact ENNReal.ofReal_le_ofReal hrate
  · have htop : (∑'γ,ENNReal.ofReal ‖c n γ‖)=⊤ := by
      let a : Γ→NNReal:=fun γ=>‖c n γ‖₊
      have h : ¬Summable (fun γ=>(a γ:ℝ)) := by simpa only [a,coe_nnNorm,admissible] using hs
      have hh := ENNReal.tsum_coe_eq_top_iff_not_summable_coe.mpr h
      simpa only [a,ofReal_norm,eNorm_eq_nnNorm] using hh
    change ENNReal.ofReal _≤∑'γ,ENNReal.ofReal ‖c n γ‖
    rw [htop]
    exact le_top

omit [IsTopologicalAddGroup G] [CompactSpace G] [PreconnectedSpace G] [MeasurableSpace G]
    [BorelSpace G] in
/-- The homomorphism forgetting the continuity of a continuous character. -/
def nativeCharacters : (G→ₜ+UnitAddCircle)→+(G→+UnitAddCircle) where
  toFun := ContinuousAddMonoidHom.toAddMonoidHom
  map_zero':=rfl
  map_add' _ _:=rfl

omit [IsTopologicalAddGroup G] [CompactSpace G] [PreconnectedSpace G] [MeasurableSpace G]
    [BorelSpace G] in
theorem nativeCharacters_continuous (γ : G →ₜ+ UnitAddCircle) :
    Continuous (nativeCharacters (G:=G) γ) := γ.continuous_toFun

/-- Full actual continuous additive character family, with torsion-freeness
derived from connectedness. The remaining separating-dual hypothesis is
the classical compact abelian character separation property. -/
theorem native_compact_haar_every_integer_printed_rate
    (hsep : ∀ x y : G,x≠y→∃ γ:G→ₜ+UnitAddCircle,γ x≠γ y)
    (f : C(G,ℂ)) (hu : ∀ x,‖f x‖=1)
    (hna : ¬∃ (a : ℂ) (γ : G→ₜ+UnitAddCircle),‖a‖=1 ∧
       ∀ x,f x=a*((AddCircle.toCircle (γ x):Circle):ℂ)) :
    ∃ D>0,∀ n : ℤ,Real.exp (Real.exp 1)≤|(n:ℝ)| * D→
      ENNReal.ofReal (((4*realLineConstant)⁻¹)^(1/8:ℝ) *
        (Real.log (|(n:ℝ)| * D)/(Real.log (Real.log (3+|(n:ℝ)| * D)))^2)^(1/8:ℝ))≤
      ∑' γ:G→ₜ+UnitAddCircle,ENNReal.ofReal
        ‖haarCoeff (nativeCharacters (G:=G)) nativeCharacters_continuous (compactIntPower f hu n)
            γ‖ := by
  have hi : Function.Injective (nativeCharacters (G:=G)) :=
    ContinuousAddMonoidHom.toAddMonoidHom_injective
  let : Module.IsTorsionFree ℤ (G→ₜ+UnitAddCircle) :=
    FourierCompactPhaseTransfer.connected_character_torsion_free _ hi nativeCharacters_continuous
  exact compact_haar_every_integer_printed_rate _ hi nativeCharacters_continuous hsep f hu hna

end FourierCompactNativeHaar

end
end FourierBank
