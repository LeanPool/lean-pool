/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCompactPowerScale

/-! # Extracting roots from integer powers of circle maps -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactPowerRoot
open FourierHitCover FourierCompactPhaseUnique FourierCompactPowerScale FourierDiagonalInduction
    FourierM8Exponent
open scoped ENNReal
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [PreconnectedSpace G]

/- If one nonzero signed power of a continuous circle-valued function on
a connected group has a real phase/character decomposition, then the
original function has one as well. This is obtained by the actual circle
power covering, not any assumed character separation theorem. -/
omit [CompactSpace G] in
theorem extract_character_phase_root (f : C(G, Circle)) (n : ℤ) (hn : n ≠ 0)
    (Q : C(G, ℝ)) (χ : G →* Circle)
    (hQ : ∀ x, (f x) ^ n = Circle.exp (Q x) * χ x) :
    ∃ (P : C(G,ℝ)) (ψ : G→*Circle),∀ x,f x=Circle.exp (P x)*ψ x := by
  let : NeZero n := ⟨hn⟩
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
  let g : C(G,Circle) := ⟨fun x=>f x*Circle.exp (-(Q x/(n:ℝ))),
    f.continuous.mul (Circle.exp.continuous.comp (Q.continuous.div_const _).neg)⟩
  have hg (x : G) : (g x)^n=χ x := by
    change (f x*Circle.exp (-(Q x/(n:ℝ))))^n=_
    rw [mul_zpow,hQ,←Circle.exp_zsmul]
    have he : n • (-(Q x/(n:ℝ)))= -Q x := by rw [zsmul_eq_mul];field_simp
    rw [he]
    have hi : Circle.exp (-Q x)=(Circle.exp (Q x))⁻¹ := Circle.exp_neg _
    rw [hi, mul_assoc,mul_comm (χ x),←mul_assoc,mul_inv_cancel,one_mul]
  let u : C(G,Circle) := ⟨fun x=>g x/g 1,g.continuous.div' continuous_const⟩
  have hu (x : G) : (u x)^n=χ x := by
    change (g x/g 1)^n=_
    rw [div_zpow,hg,hg,map_one,div_one]
  have hu1 : u 1=1 := by simp [u]
  have hum (x y : G) : u (x*y)=u x*u y := by
    let R : G→Circle := fun t=>u (x*t)/(u x*u t)
    have hR : Continuous R := by unfold R;fun_prop
    have he (t : G) : (R t)^n=1 := by
      unfold R
      rw [div_zpow,mul_zpow,hu,hu,hu,map_mul]
      simp
    have hC := (Circle.isQuotientCoveringMap_zpow n).isCoveringMap.const_of_comp hR
      (fun a b=>by rw [he,he]) y 1
    have hR1 : R 1=1 := by simp [R,hu1]
    rw [hR1] at hC
    exact div_eq_one.mp hC
  let ψ : G→*Circle := { toFun:=u, map_one':=hu1, map_mul':=hum }
  let P : C(G,ℝ) := ⟨fun x=>Q x/(n:ℝ)+(g 1:ℂ).arg,
    (Q.continuous.div_const _).add continuous_const⟩
  refine ⟨P,ψ,?_⟩
  intro x
  change f x=Circle.exp (Q x/(n:ℝ)+(g 1:ℂ).arg)*(g x/g 1)
  rw [Circle.exp_add,Circle.exp_arg,mul_mul_div_cancel]
  change f x=Circle.exp (Q x/(n:ℝ))*(f x*Circle.exp (-(Q x/(n:ℝ))))
  rw [Circle.exp_neg,mul_comm (f x),←mul_assoc,mul_inv_cancel,one_mul]

/-- A genuine hsep-free every-power assembly. The only supplied data are
the per-power bounded decompositions for those powers admitting actual
character series; if none are admitted nonzero, the conclusion is vacuous
at all nonzero powers as desired for an extended infinite norm. -/
theorem compact_every_admitted_power_no_separation
    (f : C(G, Circle))
    (hnc : ¬∃ (a : Circle) (ψ : G→*Circle),∀ x,f x=a*ψ x)
    (M : ℤ → ℝ) (admissible : ℤ → Prop)
    (hM : ∀ n, admissible n → 1 ≤ M n)
    (hBound : ∀ n, admissible n → ∃ (Q : C(G, ℝ)) (ψ : G →* Circle),
      (∀ x, f x ^ n = Circle.exp (Q x) * ψ x) ∧
      ∀ x y, |Q x - Q y| ≤ Real.exp (realLineConstant * (M n) ^ 8 * (Real.log (2 * M n)) ^ 2) - 2 +
          Real.pi) :
    ∃ D>0,∀ n : ℤ,admissible n→
      Real.pi≤|(n:ℝ)| * D→Real.exp 1≤Real.log (2+|(n:ℝ)| * D) →
      Real.log (2+|(n:ℝ)| * D)/(4*realLineConstant*(Real.log (Real.log (2+|(n:ℝ)| * D)))^2)≤(M
          n)^8 := by
  classical
  by_cases h : ∃ n : ℤ, n≠0 ∧ admissible n
  · obtain ⟨n,hn,ha⟩:=h
    obtain ⟨Q,χ,hQ,_⟩:=hBound n ha
    obtain ⟨P,ψ,hP⟩:=extract_character_phase_root f n hn Q χ hQ
    exact integer_power_bound_large_from_decompositions f P ψ hP hnc M admissible hM hBound
  · refine ⟨1,by norm_num,?_⟩
    intro n ha hPi _
    have hn : n=0 := by by_contra hn;exact h ⟨n,hn,ha⟩
    simp [hn] at hPi
    linarith [Real.pi_pos]

end FourierCompactPowerRoot

end
end FourierBank
