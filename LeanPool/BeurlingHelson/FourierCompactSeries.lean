/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCompactApproximation
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Absolutely convergent character series on compact groups -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactSeries
open FourierCompactApproximation FourierNearUnitMain FourierDiagonalInduction FourierHitCover
open scoped BigOperators
open Filter Metric
variable {G Γ : Type*} [AddCommGroup G] [TopologicalSpace G] [CompactSpace G]
  [AddCommGroup Γ]

omit [CompactSpace G] in
theorem character_norm (χ : Γ →+ (G →+ UnitAddCircle)) (hc : ∀ γ, Continuous (χ γ))
    (γ : Γ) (x : G) : ‖charMap χ hc γ x‖=1:=Circle.norm_coe _

omit [CompactSpace G] in
theorem compact_series_mass_ge_one (χ : Γ →+ (G →+ UnitAddCircle)) (hc : ∀ γ, Continuous (χ γ))
    (f : C(G, ℂ)) (hu : ∀ x, ‖f x‖ = 1)
    (c : Γ → ℂ) (hs : Summable (fun γ => ‖c γ‖))
    (he : ∀ x, f x = ∑' γ, c γ * charMap χ hc γ x) :
    1≤∑' γ,‖c γ‖ := by
  have hn (γ : Γ) : ‖c γ*charMap χ hc γ 0‖=‖c γ‖:=by rw [norm_mul,character_norm,mul_one]
  have H:=norm_tsum_le_tsum_norm (show Summable (fun γ=>‖c γ*charMap χ hc γ 0‖) by
      simpa only [hn] using hs)
  rw [←he 0,hu] at H
  simpa only [hn] using H

omit [CompactSpace G] in
theorem compact_series_uniform_truncation (χ : Γ →+ (G →+ UnitAddCircle))
    (hc : ∀ γ, Continuous (χ γ))
    (f : C(G, ℂ)) (c : Γ → ℂ) (hs : Summable (fun γ => ‖c γ‖))
    (he : ∀ x, f x = ∑' γ, c γ * charMap χ hc γ x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset Γ,(∑ γ∈S,‖c γ‖)≤∑'γ,‖c γ‖ ∧
      ∀ x,‖f x-∑γ∈S,c γ*charMap χ hc γ x‖<ε := by
  have hb (γ : Γ) (x : G) (_ : x∈Set.univ) : ‖c γ*charMap χ hc γ x‖≤‖c γ‖:=by
    rw [norm_mul,character_norm,mul_one]
  have H:=tendstoUniformlyOn_tsum (s:=Set.univ) hs hb
  obtain ⟨S,hS⟩ := (tendstoUniformlyOn_iff.mp H ε hε).exists
  refine ⟨S,hs.sum_le_tsum S (fun _ _=>norm_nonneg _),?_⟩
  intro x
  rw [he,←dist_eq_norm]
  exact hS x (Set.mem_univ _)

variable [Module.IsTorsionFree ℤ Γ]

theorem compact_actual_series_phase_transfer (χ : Γ →+ (G →+ UnitAddCircle))
    (hi : Function.Injective χ)
    (hc : ∀ γ, Continuous (χ γ)) (f : C(G, ℂ)) (hu : ∀ x, ‖f x‖ = 1)
    (c : Γ → ℂ) (hs : Summable (fun γ => ‖c γ‖))
    (he : ∀ x, f x = ∑' γ, c γ * charMap χ hc γ x) :
    ∃ (P : C(G,ℝ)) (γ : Γ), (∀ x,f x=phaseExp (P x)*charMap χ hc γ x) ∧
      ∀ x y,|P x-P y|≤Real.exp (realLineConstant*(∑'γ,‖c γ‖)^8*
        (Real.log (2*(∑'γ,‖c γ‖)))^2)-2+Real.pi := by
  let M:=∑'γ,‖c γ‖
  have hM : 1≤M:=compact_series_mass_ge_one χ hc f hu c hs he
  obtain ⟨S,hMass,hclose⟩:=compact_series_uniform_truncation χ hc f c hs he (tolerance M)
      (tolerance_pos M)
  exact compact_finite_polynomial_phase_transfer χ hi hc f hu S c M hM hMass (fun x=>(hclose x).le)

end FourierCompactSeries

end
end FourierBank
