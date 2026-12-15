/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187SimpleTopBranch
public import LeanPool.C187.C187GroundBranchTaylor

/-! Choosing the normalized simple top eigenbranch on a neighborhood of zero. -/

@[expose] public section

open Filter Asymptotics
open scoped InnerProductSpace Topology

namespace C187

/-- An isolated top mode and a quadratic resolvent expansion give a two-sided,
normalized simple branch with a quadratic Hilbert-space remainder. -/
theorem exists_quadraticSimpleTopBranch {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    (R : ℝ → H →L[ℝ] H) (D : H →L[ℝ] H)
    (hR : HasQuadraticExpansion R (R 0) D)
    (hpos : ∀ᶠ g : ℝ in 𝓝 0, IsCompactOperator (R g) ∧ (R g).IsSymmetric ∧
      ∀ x : H, 0 ≤ ⟪R g x, x⟫_ℝ)
    (hSym : (R 0).IsSymmetric) {u : H} (hu : ‖u‖ = 1)
    (hEig : R 0 u = ‖R 0‖ • u) {b : ℝ} (hb : 0 ≤ b) (hgap : b < ‖R 0‖)
    (hComp : ∀ x : H, ⟪u, x⟫_ℝ = 0 → ‖R 0 x‖ ≤ b * ‖x‖) :
    ∃ (ψ : ℝ → H) (ψ₁ : H), HasQuadraticExpansion ψ u ψ₁ ∧
      ∀ᶠ g : ℝ in 𝓝 0, ‖ψ g‖ = 1 ∧ 0 < ⟪u, ψ g⟫_ℝ ∧
        R g (ψ g) = ‖R g‖ • ψ g ∧
        (∀ y : H, R g y = ‖R g‖ • y → ∃ t : ℝ, y = t • ψ g) := by
  classical
  have hRed := PassB.SimpleTop.exists_reduced_inverse (R := R 0) hu hb hgap hComp
  obtain ⟨G, hG⟩ := hRed
  let ψ₁ := G (PassB.SimpleTop.transverse u (D u))
  have hR' : (fun g ↦ R g - R 0 - g • D) =O[𝓝 0] (fun g ↦ g ^ 2) := hR
  obtain ⟨K, hK⟩ := hR'.bound
  let L := |K| + ‖D‖
  have hL : 0 ≤ L := add_nonneg (abs_nonneg _) (norm_nonneg _)
  let gap := ‖R 0‖ - b
  have hgpos : 0 < gap := sub_pos.mpr hgap
  let radius := min 1 (gap / (2 * (L + 1)))
  have hRadius : 0 < radius := by dsimp [radius]; positivity
  have hSmall : ∀ᶠ g : ℝ in 𝓝 0, |g| < radius :=
    Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) hRadius) (by
      intro g hg
      change |g| < radius
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hg)
  let c := 2 * L / gap
  let C := c ^ 2 + ‖G‖ * (3 * L * c + |K|)
  let good (g : ℝ) (x : H) : Prop :=
    ‖x‖ = 1 ∧ 0 < ⟪u, x⟫_ℝ ∧ R g x = ‖R g‖ • x ∧
      (∀ y : H, R g y = ‖R g‖ • y → ∃ t : ℝ, y = t • x) ∧
      ‖x - u - g • ψ₁‖ ≤ C * g ^ 2
  have hExists : ∀ᶠ g : ℝ in 𝓝 0, ∃ x, good g x := by
    filter_upwards [hpos, hK, hSmall] with g hPositive hErr hSmall'
    have hg' : |g| < 1 ∧ |g| < gap / (2 * (L + 1)) := lt_min_iff.mp hSmall'
    let F := R g - R 0
    have hId : R 0 + F = R g := by dsimp [F]; abel
    have hErr' : ‖F - g • D‖ ≤ |K| * g ^ 2 := by
      change ‖F - g • D‖ ≤ K * ‖g ^ 2‖ at hErr
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg g)] at hErr
      exact hErr.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg g))
    have hF : ‖F‖ ≤ L * |g| := by
      calc
        _ = ‖F - g • D + g • D‖ := by rw [sub_add_cancel]
        _ ≤ ‖F - g • D‖ + ‖g • D‖ := norm_add_le _ _
        _ ≤ |K| * g ^ 2 + |g| * ‖D‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          linarith only [hErr']
        _ ≤ L * |g| := by
          have hgSq : g ^ 2 ≤ |g| := by
            rw [← sq_abs g, pow_two]
            exact mul_le_of_le_one_right (abs_nonneg g) hg'.1.le
          have hK' := mul_le_mul_of_nonneg_left hgSq (abs_nonneg K)
          dsimp [L]
          nlinarith only [hK']
    have hFsmall : 2 * ‖F‖ < gap := by
      have hNearby := (lt_div_iff₀ (show 0 < 2 * (L + 1) by positivity)).mp hg'.2
      nlinarith only [hNearby, hF, abs_nonneg g]
    obtain ⟨hc, hs, hp⟩ := hPositive
    rw [← hId] at hc hs hp
    obtain ⟨x, hx, ho, he, hsimple, herr⟩ :=
      PassB.SimpleTop.exists_top_quadratic hu hSym hEig hb hgap hComp hG hF hL
        hFsmall hErr' hc hs hp
    rw [hId] at he hsimple
    exact ⟨x, hx, ho, he, hsimple, herr⟩
  let ψ (g : ℝ) : H := if h : ∃ x, good g x then Classical.choose h else u
  have hGood : ∀ᶠ g in 𝓝 0, good g (ψ g) := hExists.mono fun g hg ↦ by
    dsimp [ψ]
    rw [dite_eq_left hg]
    exact Classical.choose_spec hg
  refine ⟨ψ, ψ₁, ?_, hGood.mono (fun g hg ↦ ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1⟩)⟩
  unfold HasQuadraticExpansion
  refine IsBigO.of_bound C (hGood.mono fun g hg ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg g)]
  exact hg.2.2.2.2

end C187
