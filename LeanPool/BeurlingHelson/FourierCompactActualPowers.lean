/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCompactActualQualitative
public import LeanPool.BeurlingHelson.FourierCompactSeries
public import LeanPool.BeurlingHelson.FourierCompactPowerScale

/-! # Integer powers of unimodular functions on compact groups -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactActualPowers
open FourierCompactApproximation FourierCompactActualQualitative FourierCompactSeries
open FourierCompactPowerScale FourierDiagonalInduction FourierHitCover FourierM8Exponent
open scoped BigOperators ENNReal
variable {G Γ : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [PreconnectedSpace G] [AddCommGroup Γ] [Module.IsTorsionFree ℤ Γ]

omit [IsTopologicalAddGroup G] [CompactSpace G] [PreconnectedSpace G] [Module.IsTorsionFree ℤ Γ] in
/-- The pointwise integer power `f^n` of a unimodular continuous function, as a continuous map. -/
def compactIntPower (f : C(G, ℂ)) (hu : ∀ x, ‖f x‖ = 1) (n : ℤ) : C(G,ℂ):=
  ⟨fun x=>f x^n, f.continuous.zpow₀ n (fun x=>Or.inl (by
    intro h
    have H:=hu x
    simp [h] at H))⟩

omit [AddCommGroup G] [IsTopologicalAddGroup G] [CompactSpace G] [PreconnectedSpace G]
    [Module.IsTorsionFree ℤ Γ] in
theorem compactIntPower_norm (f : C(G, ℂ)) (hu : ∀ x, ‖f x‖ = 1) (n : ℤ) (x : G) :
    ‖compactIntPower f hu n x‖=1 := by
  change ‖f x^n‖=1
  rw [norm_zpow,hu,one_zpow]

omit [IsTopologicalAddGroup G] [CompactSpace G] [PreconnectedSpace G] [Module.IsTorsionFree ℤ Γ] in
/-- The character `χ γ` viewed as a multiplicative homomorphism from `Multiplicative G` to `Circle`.
-/
def asCircleChar (χ : Γ →+ (G →+ UnitAddCircle)) (γ : Γ) : Multiplicative G→*Circle where
  toFun x:=AddCircle.toCircle (χ γ (Multiplicative.toAdd x))
  map_one':=by simp
  map_mul' x y:=by
    change AddCircle.toCircle (χ γ (Multiplicative.toAdd x+Multiplicative.toAdd y))=_
    rw [map_add,AddCircle.toCircle_add]

theorem compact_actual_every_integer_series (χ : Γ →+ (G →+ UnitAddCircle))
    (hi : Function.Injective χ)
    (hc : ∀ γ, Continuous (χ γ))
    (hsep : ∀ x y : G,x≠y→∃ γ,χ γ x≠χ γ y)
    (f : C(G,ℂ)) (hu : ∀ x,‖f x‖=1)
    (hna : ¬∃ (a : ℂ) (γ : Γ),‖a‖=1 ∧ ∀ x,f x=a*charMap χ hc γ x)
    (c : ℤ→Γ→ℂ)
    (admissible : ℤ→Prop)
    (hs : ∀ n,admissible n→Summable (fun γ=>‖c n γ‖))
    (he : ∀ n,admissible n→∀ x,compactIntPower f hu n x=∑' γ,c n γ*charMap χ hc γ x) :
    ∃ D>0,∀ n : ℤ,admissible n→
      Real.pi≤|(n:ℝ)| *D→Real.exp 1≤Real.log (2+|(n:ℝ)| *D)→
      Real.log (2+|(n:ℝ)| *D)/(4*realLineConstant*(Real.log (Real.log (2+|(n:ℝ)| *D)))^2)
      ≤(∑' γ,‖c n γ‖)^8 := by
  obtain ⟨P,γ,hP⟩:=compact_character_phase_decomposition χ hi hc hsep f hu
  have hnon : ∃ x y,P x≠P y := by
    by_contra! h
    apply hna
    refine ⟨phaseExp (P 0),γ,?_,?_⟩
    · unfold phaseExp
      rw [Complex.norm_exp_ofReal_mul_I]
    · intro x
      rw [hP,h x 0]
  obtain ⟨x,y,hxy⟩:=hnon
  refine ⟨|P x-P y|/2,by positivity [abs_pos.mpr (sub_ne_zero.mpr hxy)],?_⟩
  intro n ha hLargePi hLarge
  obtain ⟨Q,ζ,hQ,hB⟩:=compact_actual_series_phase_transfer χ hi hc (compactIntPower f hu n)
    (compactIntPower_norm f hu n) (c n) (hs n ha) (he n ha)
  let : PreconnectedSpace (Multiplicative G):=inferInstanceAs (PreconnectedSpace G)
  let FM : Multiplicative G→Circle :=
      fun z=>⟨f (Multiplicative.toAdd z),(mem_sphere_zero_iff_norm).2 (hu _)⟩
  let PM : C(Multiplicative G,ℝ):=⟨fun z=>P (Multiplicative.toAdd z),P.continuous⟩
  let QM : C(Multiplicative G,ℝ):=⟨fun z=>Q (Multiplicative.toAdd z),Q.continuous⟩
  have hPM (z : Multiplicative G) : FM z=Circle.exp (PM z)*asCircleChar χ γ z := by
    apply Subtype.ext
    exact hP (Multiplicative.toAdd z)
  have hQM (z : Multiplicative G) : FM z^n=Circle.exp (QM z)*asCircleChar χ ζ z := by
    apply Subtype.ext
    rw [Circle.coe_zpow]
    exact hQ (Multiplicative.toAdd z)
  have hScale := integer_phase_pair_scale FM PM QM (asCircleChar χ γ) (asCircleChar χ ζ) n hPM hQM
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
  change |Q x-Q y|=|(n:ℝ)| *|P x-P y| at hScale
  have hBound:=hB x y
  rw [hScale] at hBound
  have hp : 2+|(n:ℝ)| *(|P x-P y|/2)≤
      Real.exp (realLineConstant*(∑'γ,‖c n γ‖)^8*(Real.log (2*(∑'γ,‖c n γ‖)))^2) := by linarith
  have hlog := (Real.log_le_iff_le_exp (by positivity : 0<2+|(n:ℝ)| *(|P x-P y|/2))).mpr hp
  exact invert_m8 _ _ _ (compact_series_mass_ge_one χ hc (compactIntPower f hu n)
    (compactIntPower_norm f hu n) (c n) (hs n ha) (he n ha)) realLineConstant_ge_one hLarge hlog

end FourierCompactActualPowers

end
end FourierBank
