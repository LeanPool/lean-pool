/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Connectors
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Scales
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08
import Mathlib.Tactic.Linarith

/-! The short ordinary crossing used to refill the removed piece in the original sample. -/

public section

namespace FPPCurvature

open MeasureTheory CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal

/-- At the radius of the shell test, two cuts of bounded scaled height and near-equal transverse
coordinate can be joined at a cost that decays with their separation. -/
theorem restore_crossing_of_shellZ_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ Z M : ℝ, 0 ≤ Z → 0 ≤ M →
    ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ r : ℝ,
      ((k : ℝ) ^ 19) ≤ r → r ≤ 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) →
      ∀ (i₀ y₀ : ℤ) (ω : Config 1),
      let L := k ^ 19
      let o := cutSite L i₀ y₀
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) L
        (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam i₀ r ω ≤ ENNReal.ofReal Z →
      ∀ (a b y w : ℤ), i₀ - ⌊r / L⌋₊ ≤ a → a < b → b ≤ i₀ + ⌊r / L⌋₊ →
        let l := ((b : ℝ) - a) * L
        let x := cutSite L a y
        let z := cutSite L b w
        l ≤ r → |lineOffset t 0 (z - x)| ≤ 1 →
        |scaledY μ t o r x| ≤ M → |scaledY μ t o r z| ≤ M →
        ∃ q : (latticeGraph 1).Walk x z, IsLayeredWalk L a b q ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω q ≤
            B * (l / r) ^ (1 / 20 : ℝ) * scaleR μ r t := by
  intro c₁ uStar hc₁ huStar hu
  obtain ⟨ε₀, hε₀, hj⟩ := joinedTests_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ huStar hu
    (1 / 100) (1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε' Cε hCε
  obtain ⟨lam₀, hlam₀, hj⟩ := hj ε hε hε' Cε hCε
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlam hlam' Z M hZ hM
  obtain ⟨c₂, C, _, hC, kj, hj⟩ := hj lam hlam hlam'
  obtain ⟨c, hc, hg⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  obtain ⟨K, hK, hup⟩ := compact_scaleR_upper (D := 2) hc
  obtain ⟨p₀, p₁, _, Ck, _, hp₀, hp₁, _, hCk, _, hp⟩ :=
    profileE_profileK_bounds_of_useful F hU P hP μ hμ
  obtain ⟨B, hB, hcross⟩ :=
    restore_short_crossing_of_tests Z M C (1 / 100) K Ck p₁ hZ hM hC
      (by norm_num) (by norm_num) hK hCk (zero_le_one.trans (hp₀.le.trans hp₁))
  obtain ⟨ku, hku⟩ := exists_nat_ge (2 / uStar)
  obtain ⟨kw, hkw⟩ := exists_nat_ge ((1 / c) ^ (4 : ℝ))
  refine ⟨B, hB, max kj (max 2 (max ku kw)), ?_⟩
  intro k hk t ht r hr hN i₀ y₀ ω L o hshell a b y w ha hab hb l x z hl hdisp hx hz
  have hk₂ : 2 ≤ k := by omega
  have hkL : k ≤ L := by
    change k ≤ k ^ 19
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 1 ≤ 19)
  have hL₂ := hk₂.trans hkL
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hrL : (L : ℝ) ≤ r := by simpa only [L, Nat.cast_pow] using hr
  have hr₁ := hL₁.trans hrL
  have hQ : 0 < scaleR μ r t :=
    (mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr₁) _)).trans_le
      (hg t ht r r hr₁ le_rfl).2.2
  have hLl : (L : ℝ) ≤ l := by
    apply le_mul_of_one_le_left (by positivity)
    have hb' : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    linarith only [hb']
  have hl₁ := hL₁.trans hLl
  have hku' : (ku : ℝ) ≤ l := (by exact_mod_cast (show ku ≤ L by omega) : (ku : ℝ) ≤ L).trans hLl
  have hkw' : (kw : ℝ) ≤ l := (by exact_mod_cast (show kw ≤ L by omega) : (kw : ℝ) ≤ L).trans hLl
  have hspeed : 1 ≤ uStar / 2 * l := by
    have hu' := (div_le_iff₀ huStar).mp (hku.trans hku')
    nlinarith only [hu']
  have hW : 1 ≤ scaleW μ l t := by
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (1 / c) ^ (4 : ℝ))
      (hkw.trans hkw') (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / c)] at hpow
    norm_num at hpow
    have hq : 1 ≤ scaleR μ l t := by
      have hh := mul_le_mul_of_nonneg_left hpow hc.le
      rw [mul_inv_cancel₀ hc.ne'] at hh
      exact hh.trans (hg t ht l l hl₁ le_rfl).2.2
    exact one_le_pow₀ hq
  have hscale := hup (fun s => scaleR μ s t) r hr₁ hQ
    (fun p q hp hpq => ⟨(hg t ht p q hp hpq).1, (hg t ht p q hp hpq).2.1⟩)
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  have htest := hj k (by omega) t ht' i₀ y₀ ω r Z hr hN hZ hshell r hr hN
  exact hcross μ t L hL₂ r (zero_lt_one.trans_le hr₁) hQ hscale
    (fun s hs u => ((hp t ht' s hs).2 u).2) i₀ y₀ c₂ (uStar / 2) (1 / 20)
    (by norm_num) (by norm_num) ω (by simpa only [L, Nat.cast_pow] using htest) a b y w ha hab hb hl
    hW hspeed hdisp hx hz

end FPPCurvature
