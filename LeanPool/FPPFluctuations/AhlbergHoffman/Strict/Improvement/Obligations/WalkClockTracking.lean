/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WalkClockTrackingAux

/-!
# The nominal clock of a walk with bounded backward displacement tracks the nominal line

Source: Part V, Section 9.5 ("Parametrize a chosen path by `v ∈ [0, 1]` ... put `m_*(v) = max_{0 ≤ z
≤ v} ξ₁(π_m(z))`. Between the two
chosen indices `t, u'` give it the nominal parameter `t + (u' - t - s)(m_*(v) - m_*(0))/(m_*(1) -
m_*(0)) + s v`. The net advance is `u' - t + O(r)`,
positive with a fixed margin. The running maximum differs from the current abscissa by `O_b(s)`; its
endpoint values are `t + O(r), u' + O_b(s)`.
Therefore this parameter increases strictly from `t` to `u'` and differs from `ξ₁` by `O_b(s)`.
Physical position is `ξ₁ A + ξ₂ B`, so tracking error is
at most `C_tr s` in the prescribed norm."). Generic and deterministic: for ANY lattice walk `w`
(with at least one edge) and levels `t < u` with
`4B + s ≤ u - t`, if its points satisfy `|ξ₂| ≤ B`, its backward displacements are at most `B`
(`ξ₁(y₁) ≤ ξ₁(y₂) + B` for `y₁ ≤ y₂`) and its end abscissae are
within `B` of `t` and `u`, then `walkClock g n t u w` is continuous and strictly increasing on `[0,
len]` from `t` to `u` and
`‖frame(position/n - clock • A)‖ ≤ 6 B + 2 s` ("`C_tr s`" with `C_tr = 6 C_b + 2` for `B = C_b s`).
Proof: `M(y) = max_{z ≤ y} ξ₁` satisfies `ξ₁(y) ≤ M(y) ≤ ξ₁(y) + B` and `M(len) - M(0) ∈ [u - t -
2B, u - t + 3B]`, hence positive; the clock is
`t + (u - t - s) r(y) + s y/len` with `r = (M(y) - M(0))/(M(len) - M(0)) ∈ [0, 1]` nondecreasing and
continuous (`M` is the running maximum of a continuous
function), so `|clock - M| ≤ 4 B + 2 s`; `|ξ₁ - clock| ≤ 5B + 2s`; and `frame(ξ₁' A + ξ₂ B) = (ξ₁' +
s ξ₂, s ξ₁' + ξ₂)`, sup norm at most `|ξ₁'| + |ξ₂|` for `s < 1`.
Used by `blockRoadA` with `B = C_b s` from `primaryBlockWalk_geometry`, `offerBlockWalk_geometry`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The nominal clock of a walk with bounded backward displacement is a strictly increasing
continuous parametrization from `t` to `u`
tracking the nominal line within `6 B + 2 s` (Part V, Section 9.5). -/
theorem walkClock_tracking (g : RoadGeometry f) (n : ℕ+) (t u B : ℝ) (w : AnyWalk)
    (hB : 0 ≤ B) (hΔ : 4 * B + (g.s : ℝ) ≤ u - t) (hlen : 1 ≤ w.length)
    (hY : ∀ y ∈ Icc (0 : ℝ) (w.length : ℝ), |abCoord g ((1 / (n : ℝ)) • w.pos y) 1| ≤ B)
    (hback : ∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ (w.length : ℝ) → abCoord g ((1 / (n : ℝ)) • w.pos
    y₁) 0 ≤ abCoord g ((1 / (n : ℝ)) • w.pos y₂) 0 + B)
    (h0 : |abCoord g ((1 / (n : ℝ)) • w.pos 0) 0 - t| ≤ B) (h1 : |abCoord g ((1 / (n : ℝ)) • w.pos
    (w.length : ℝ)) 0 - u| ≤ B) :
    ContinuousOn (walkClock g n t u w) (Icc (0 : ℝ) (w.length : ℝ)) ∧
      StrictMonoOn (walkClock g n t u w) (Icc (0 : ℝ) (w.length : ℝ)) ∧
      walkClock g n t u w 0 = t ∧ walkClock g n t u w (w.length : ℝ) = u ∧
      ∀ y ∈ Icc (0 : ℝ) (w.length : ℝ),
        ‖g.frame ((1 / (n : ℝ)) • w.pos y - walkClock g n t u w y • directionA g)‖ ≤ 6 * B + 2 *
        (g.s : ℝ) := by
  have hL : (0 : ℝ) < w.length := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hlen)
  have hs : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have hback' : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (w.length : ℝ) →
      WalkClockTrackingAux.abscissa g n w x ≤ WalkClockTrackingAux.abscissa g n w y + B := by
    intro x y hx hxy hy
    rw [WalkClockTrackingAux.abscissa_eq g n w hx,
      WalkClockTrackingAux.abscissa_eq g n w (hx.trans hxy)]
    exact hback x y hx hxy hy
  have h0' : |WalkClockTrackingAux.abscissa g n w 0 - t| ≤ B := by
    rwa [WalkClockTrackingAux.abscissa_eq g n w le_rfl]
  have h1' : |WalkClockTrackingAux.abscissa g n w (w.length : ℝ) - u| ≤ B := by
    rwa [WalkClockTrackingAux.abscissa_eq g n w hL.le]
  have hc := WalkClockTrackingAux.clock_properties
    (WalkClockTrackingAux.abscissa_continuous g n w) hL hs hB hΔ hback' h0' h1'
  have heq : WalkClockTrackingAux.clock (WalkClockTrackingAux.abscissa g n w)
      (w.length : ℝ) t u (g.s : ℝ) = walkClock g n t u w := by
    funext y
    exact WalkClockTrackingAux.clock_eq_walkClock g n w t u y
  rw [heq] at hc
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_⟩
  intro y hy
  have hx := hc.2.2.2.2 y hy
  rw [WalkClockTrackingAux.abscissa_eq g n w hy.1] at hx
  have ht := WalkClockTrackingAux.frame_tracking g ((1 / (n : ℝ)) • w.pos y)
    (walkClock g n t u w y) (3 * B + (g.s : ℝ)) B hx (hY y hy)
  exact ht.trans (by linarith only [hB, hs])

end AhlbergHoffman.Strict.Improvement
