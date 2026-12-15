/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutVisits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! Comparisons of canonical cut portions of a near-minimizer with a free terminal height. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- A free-terminal comparison with walks also compares with the real cut minimum at every height.
-/
theorem whole_le_cutReduced_add {μ : PtNorm 1} {t S : ℝ} {ω : Config 1}
    {L : ℕ} {a b x y : ℤ} {π : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b y)}
    (hslack : ∀ (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b w)),
      IsLayeredWalk L a b p → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω p + S)
    {w : ℤ} {D : ℝ} (hD : cutReduced μ t L ω a b x w = (D : EReal)) :
    reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ D + S := by
  by_contra! h
  let δ := (reducedCost μ t (deriv (slopeCost μ) t) ω π - (D + S)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨p, hp, hp'⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hD hδ
  have hh := hslack w p hp
  dsimp [δ] at hp'
  linarith only [hp', hh, h]

/-- Comparison with the rounded central chord. -/
theorem whole_central_competitor {μ : PtNorm 1} {t h c u ε T z S Q : ℝ} {ω : Config 1}
    {L : ℕ} {a b x y : ℤ} {π : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b y)}
    (hL : 2 ≤ L) (hab : a < b) (hu : 1 / 2 ≤ u * ((b - a) * L))
    (htest : IntervalTests μ t h L a b c u ε T z ω)
    (hslack : ∀ (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b w)),
      IsLayeredWalk L a b p → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω p + S)
    (hbound : ∀ w : ℤ, |lineOffset t 0 (cutSite L b w - cutSite L a x)| ≤ 1 / 2 →
      (1 + ε) * profileK μ t ((b - a) * L) (lineOffset t 0 (cutSite L b w - cutSite L a x)) +
        testError μ t h T z ((b - a) * L) ((b - a) * L) (cutSite L a x) (cutSite L b w) ≤ Q) :
    reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ Q + S := by
  let w := round ((x : ℝ) + t * ((b - a) * L))
  have he : lineOffset t 0 (cutSite L b w - cutSite L a x) =
      (w : ℝ) - ((x : ℝ) + t * ((b - a) * L)) := by
    simp only [lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_zero]
    ring
  have hw : |lineOffset t 0 (cutSite L b w - cutSite L a x)| ≤ 1 / 2 := by
    rw [he, abs_sub_comm]
    exact abs_sub_round _
  have hup := htest.2.2 a b le_rfl hab le_rfl x w (hw.trans hu)
  have hD := compact_cutReduced_eq_real hL hab μ t ω x w
  rw [hD, EReal.coe_le_coe_iff] at hup
  exact (whole_le_cutReduced_add hslack hD).trans (add_le_add_left (hup.trans (hbound _ hw)) S)

/-- A cut interval which cannot be doubled to either side occupies more than a third of the
total length. The normalized bound follows by induction from the terminal and doubling bounds. -/
theorem whole_cut_doubling_bound {a b m : ℤ} {X : ℤ → ℤ → ℝ} {ρ E H : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hterminal : ∀ i j : ℤ, a ≤ i → i < j → j ≤ b → m ≤ j - i → b - a < 3 * (j - i) → X i j ≤ H)
    (hright : ∀ i j : ℤ, a ≤ i → i < j → j + (j - i) ≤ b → m ≤ j - i →
      X i j ≤ ρ * X i (j + (j - i)) + E)
    (hleft : ∀ i j : ℤ, a ≤ i - (j - i) → i < j → j ≤ b → m ≤ j - i →
      X i j ≤ ρ * X (i - (j - i)) j + E) :
    ∀ i j : ℤ, a ≤ i → i < j → j ≤ b → m ≤ j - i → X i j ≤ max H (E / (1 - ρ)) := by
  let M := max H (E / (1 - ρ))
  have hfix : ρ * M + E ≤ M := by
    have hh := (div_le_iff₀ (sub_pos.mpr hρ')).mp (le_max_right H (E / (1 - ρ)))
    change E ≤ M * (1 - ρ) at hh
    linarith only [hh]
  intro i j hi hij hj hm
  let d := (b - a - (j - i)).toNat
  have hd : (b - a - (j - i)).toNat ≤ d := le_rfl
  change X i j ≤ M
  clear_value d
  induction d using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    by_cases hr : j + (j - i) ≤ b
    · have hlt : (b - a - ((j + (j - i)) - i)).toNat < d := by omega
      exact (hright _ _ hi hij hr hm).trans
        ((add_le_add_left (mul_le_mul_of_nonneg_left
          (ih _ hlt i _ hi (by omega) hr (by omega) le_rfl) hρ) E).trans hfix)
    by_cases hl : a ≤ i - (j - i)
    · have hlt : (b - a - (j - (i - (j - i)))).toNat < d := by omega
      exact (hleft _ _ hl hij hj hm).trans
        ((add_le_add_left (mul_le_mul_of_nonneg_left
          (ih _ hlt _ j hl (by omega) hj (by omega) le_rfl) hρ) E).trans hfix)
    exact (hterminal i j hi hij hj hm (by omega)).trans (le_max_left _ _)

/-- The normalized terminal bound is obtained from the full-width estimate and comparability
of the two widths. -/
theorem whole_cut_terminal {W Wfull K H u v : ℝ} (hW : 0 < W) (hH : 0 ≤ H)
    (hK : Wfull ≤ K * W) (hu : |u| ≤ H * Wfull) (hv : |v| ≤ H * Wfull) :
    |v - u| / W ≤ 2 * H * K := by
  apply (div_le_iff₀ hW).mpr
  calc
    |v - u| ≤ 2 * (H * Wfull) := (abs_sub ..).trans (by linarith only [hu, hv])
    _ ≤ 2 * (H * (K * W)) := by gcongr
    _ = _ := by ring

end FPPCurvature
