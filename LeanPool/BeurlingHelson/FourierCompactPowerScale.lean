/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCompactPhaseUnique
public import LeanPool.BeurlingHelson.FourierDiagonalInduction

/-! # Scaling of phase bounds under integer powers -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactPowerScale
open FourierHitCover FourierCompactPhaseUnique FourierDiagonalInduction FourierM8Exponent
open scoped ENNReal
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [PreconnectedSpace G]

theorem integer_phase_pair_scale (f : G → Circle) (P Q : C(G, ℝ)) (χ ψ : G →* Circle) (n : ℤ)
    (hP : ∀ x, f x = Circle.exp (P x) * χ x)
    (hQ : ∀ x, f x ^ n = Circle.exp (Q x) * ψ x) :
    ∀ x y,|Q x-Q y|=|(n:ℝ)| *|P x-P y| := by
  let R : C(G,ℝ) := ⟨fun x=>(n:ℝ)*P x, continuous_const.mul P.continuous⟩
  have h (x : G) : Circle.exp (R x)*(χ^n) x=Circle.exp (Q x)*ψ x := by
    change Circle.exp ((n:ℝ)*P x)*(χ^n) x=_
    rw [MonoidHom.zpow_apply,←zsmul_eq_mul,Circle.exp_zsmul,←mul_zpow,←hP,hQ]
  have hh := character_phase_difference_constant R Q (χ^n) ψ h
  intro x y
  have hx := hh x
  have hy := hh y
  change (n:ℝ)*P x-Q x=(n:ℝ)*P 1-Q 1 at hx
  change (n:ℝ)*P y-Q y=(n:ℝ)*P 1-Q 1 at hy
  have he : Q x-Q y=(n:ℝ)*(P x-P y) := by linarith
  rw [he,abs_mul]

/-- Pointwise M8 inversion with the finite-approximation phase correction
π explicitly retained in the large-defect logarithm. The fixed D is from
one actual real-phase pair of the original noncharacter, independent of n. -/
theorem integer_power_bound_from_decompositions
    (f : G → Circle) (P : C(G, ℝ)) (χ : G →* Circle)
    (hP : ∀ x, f x = Circle.exp (P x) * χ x)
    (hnc : ¬∃ (a : Circle) (ψ : G→*Circle),∀ x,f x=a*ψ x)
    (M : ℤ → ℝ) (admissible : ℤ → Prop)
    (hM : ∀ n, admissible n → 1 ≤ M n)
    (hBound : ∀ n, admissible n → ∃ (Q : C(G, ℝ)) (ψ : G →* Circle),
      (∀ x, f x ^ n = Circle.exp (Q x) * ψ x) ∧
      ∀ x y, |Q x - Q y| ≤ Real.exp (realLineConstant * (M n) ^ 8 * (Real.log (2 * M n)) ^ 2) - 2 +
          Real.pi) :
    ∃ D>0,∀ n : ℤ,admissible n→
      0<2+|(n:ℝ)| *D-Real.pi→Real.exp 1≤Real.log (2+|(n:ℝ)| *D-Real.pi) →
      Real.log (2+|(n:ℝ)| *D-Real.pi)/
      (4*realLineConstant*(Real.log (Real.log (2+|(n:ℝ)| *D-Real.pi)))^2)≤(M n)^8 := by
  have hn : ∃ x y,P x≠P y := by
    by_contra! h
    apply hnc
    exact ⟨Circle.exp (P 1),χ,fun x=>by rw [hP,h x 1]⟩
  obtain ⟨x,y,hxy⟩:=hn
  refine ⟨|P x-P y|,abs_pos.mpr (sub_ne_zero.mpr hxy),?_⟩
  intro n ha hpos hLarge
  obtain ⟨Q,ψ,hQ,hB⟩:=hBound n ha
  have hh := hB x y
  rw [integer_phase_pair_scale f P Q χ ψ n hP hQ x y] at hh
  have hp : 2+|(n:ℝ)| *|P x-P y|-Real.pi≤Real.exp
      (realLineConstant*(M n)^8*(Real.log (2*M n))^2) := by linarith
  have hlog := (Real.log_le_iff_le_exp hpos).mpr hp
  exact invert_m8 _ _ _ (hM n ha) realLineConstant_ge_one hLarge hlog

theorem integer_power_bound_large_from_decompositions
    (f : G → Circle) (P : C(G, ℝ)) (χ : G →* Circle)
    (hP : ∀ x, f x = Circle.exp (P x) * χ x)
    (hnc : ¬∃ (a : Circle) (ψ : G→*Circle),∀ x,f x=a*ψ x)
    (M : ℤ → ℝ) (admissible : ℤ → Prop)
    (hM : ∀ n, admissible n → 1 ≤ M n)
    (hBound : ∀ n, admissible n → ∃ (Q : C(G, ℝ)) (ψ : G →* Circle),
      (∀ x, f x ^ n = Circle.exp (Q x) * ψ x) ∧
      ∀ x y, |Q x - Q y| ≤ Real.exp (realLineConstant * (M n) ^ 8 * (Real.log (2 * M n)) ^ 2) - 2 +
          Real.pi) :
    ∃ D>0,∀ n : ℤ,admissible n→
      Real.pi≤|(n:ℝ)| *D→Real.exp 1≤Real.log (2+|(n:ℝ)| *D) →
      Real.log (2+|(n:ℝ)| *D)/
      (4*realLineConstant*(Real.log (Real.log (2+|(n:ℝ)| *D)))^2)≤(M n)^8 := by
  have hn : ∃ x y,P x≠P y := by
    by_contra! h
    apply hnc
    exact ⟨Circle.exp (P 1),χ,fun x=>by rw [hP,h x 1]⟩
  obtain ⟨x,y,hxy⟩:=hn
  refine ⟨|P x-P y|/2,by positivity [abs_pos.mpr (sub_ne_zero.mpr hxy)],?_⟩
  intro n ha hLargePi hLarge
  obtain ⟨Q,ψ,hQ,hB⟩:=hBound n ha
  have hh := hB x y
  rw [integer_phase_pair_scale f P Q χ ψ n hP hQ x y] at hh
  have hp : 2+|(n:ℝ)| *(|P x-P y|/2)≤Real.exp (realLineConstant*(M n)^8*(Real.log (2*M n))^2) := by
      linarith
  have hlog := (Real.log_le_iff_le_exp (by positivity : 0<2+|(n:ℝ)| *(|P x-P y|/2))).mpr hp
  exact invert_m8 _ _ _ (hM n ha) realLineConstant_ge_one hLarge hlog

end FourierCompactPowerScale

end
end FourierBank
