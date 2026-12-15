/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Root.Window
public import LeanPool.FPPFluctuations.Curvature.Profile.Root.Minimizers
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Chord
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Geometry
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Size
import LeanPool.FPPFluctuations.Curvature.Profile.Root.WindowError
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! In the near-slope regime, an ordered pair of visits with a slope drop would
produce a cheaper initial segment. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal

theorem profileRoot_near_contradiction (μ : PtNorm 1) (t : ℝ)
    (N : ℕ) {j : ℤ} (ω : Config 1)
    (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)) (hπ : IsProfileRootMinimizer μ t N ω π)
    (hbot : ⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω)
    {i k : ℕ} (hik : i ≤ k) (hkN : (π.getVert k).1 ≤ N)
    (r l L w W : ℝ)
    (hl : l = (π.getVert i).1) (hL : L = (π.getVert k).1)
    (hw : w = lineOffset t 0 (π.getVert i)) (hW : W = lineOffset t 0 (π.getVert k))
    (hr : 2 ≤ r) (hrl : r ≤ l) (hrl' : l ≤ 2 * r)
    (hLL : 2 * l ≤ L) (hLL' : L ≤ 4 * l) {b a u ε C θ k₀ c₁ c₀ J : ℝ}
    (hb : 1 ≤ b) (_ha : 0 ≤ a) (ha' : a ≤ 1) (_hu : 0 < u) (hε : 0 ≤ ε) (hC : 0 < C)
    (hbw : b * scaleW μ l t < |w|) (hbw' : |w| ≤ 2 * b * scaleW μ l t)
    (hbW : |W| ≤ a * (b * scaleU μ l t) * L) (hsmall : b * scaleU μ l t ≤ u)
    (hscale : ∀ r' s' : ℝ, 1 ≤ r' → r' ≤ s' →
      scaleR μ s' t ≤ Real.sqrt (s' / r') * scaleR μ r' t)
    (hK : ∀ l' y : ℝ, l ≤ l' → l' ≤ 4 * l → |y / l'| ≤ 6 * (b * scaleU μ l t) →
      profileK μ t l' y ≤ J * profileE μ t l b)
    (hE : c₀ * b ^ k₀ * scaleR μ l t ≤ profileE μ t l b) (hE₀ : 0 < profileE μ t l b)
    (hcoef : ε * (3 * J) + 3 * (c₁ / 10) < c₁) (hc₁ : 0 ≤ c₁)
    (hgap : ∀ a₁ a₂ : ℝ, (1 - a) * (b * scaleU μ l t) ≤ |a₁ - a₂| →
      |a₁ - t| ≤ 6 * (b * scaleU μ l t) → |a₂ - t| ≤ 6 * (b * scaleU μ l t) →
        c₁ * profileE μ t l b ≤ l * slopeCost μ a₁ + (L - l) * slopeCost μ a₂ -
          L * slopeCost μ ((l * a₁ + (L - l) * a₂) / L))
    (herr : 2 * C * (b ^ θ + Real.log (2 + 20 * b)) ^ C ≤ c₁ / 10 * c₀ * b ^ k₀)
    (Z₁ Z₂ : Config 1 → ℝ)
    (h₁ : ProfileRootWindowGood μ t r u ε C Z₁ ω) (h₁₀ : 1 ≤ Z₁ ω) (h₁' : Z₁ ω ≤ b ^ θ)
    (h₂ : ProfileRootWindowGood μ t (2 * r) u ε C Z₂ ω) (h₂₀ : 1 ≤ Z₂ ω) (h₂' : Z₂ ω ≤ b ^ θ) :
    False := by
  let R := b * scaleU μ l t
  let E := profileE μ t l b
  let o := vtx 0 0
  let x := π.getVert i
  let y := π.getVert k
  let X := profileK μ t l w
  let Y := profileK μ t (L - l) (W - w)
  let Z := profileK μ t L W
  have hl₀ : 0 < l := by linarith
  have hL₀ : 0 < L := by linarith
  have hR : 0 < R := mul_pos (zero_lt_one.trans_le hb) (scaleU_pos μ hl₀ t)
  have hRW : R * l = b * scaleW μ l t := by
    simp only [R, scaleU, scaleW, mul_assoc, div_mul_cancel₀ _ hl₀.ne']
  have hbW' : |W| ≤ R * L := hbW.trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hR.le ha') hL₀.le)
  obtain ⟨hsep, hfirst, hsecond⟩ := profileRoot_chord_slopes hl₀ hLL hLL' ha' hR.le
    (hRW ▸ hbw) (show |w| ≤ 2 * R * l by rw [mul_assoc, hRW]; simpa only [mul_assoc] using hbw') hbW
  rw [add_sub_cancel_left] at hfirst hsecond
  have hlast : |W / L| ≤ 6 * R := by
    rw [abs_div, abs_of_pos hL₀, div_le_iff₀ hL₀]
    linarith only [hbW', mul_nonneg hR.le hL₀.le]
  have hgap' := hgap (t + w / l) (t + (W - w) / (L - l)) hsep
    (by simpa only [add_sub_cancel_left] using hfirst)
    (by simpa only [add_sub_cancel_left] using hsecond)
  rw [← profileRoot_profileK_gap μ t hl₀ (by linarith) w W] at hgap'
  have hKsum : X + Y + Z ≤ 3 * J * E := by
    have hX := hK l w le_rfl (by linarith) hfirst
    have hY := hK (L - l) (W - w) (by linarith) (by linarith) hsecond
    have hZ := hK L W (by linarith) hLL' hlast
    change X ≤ J * E at hX
    change Y ≤ J * E at hY
    change Z ≤ J * E at hZ
    linarith only [hX, hY, hZ]
  have ho : o.1 = 0 := rfl
  have hox : ((x.1 - o.1 : ℤ) : ℝ) = l := by rw [ho, sub_zero, hl]
  have hxy : ((y.1 - x.1 : ℤ) : ℝ) = L - l := by rw [Int.cast_sub, hl, hL]
  have hoy : ((y.1 - o.1 : ℤ) : ℝ) = L := by rw [ho, sub_zero, hL]
  have how : lineOffset t 0 (x - o) = w := by
    rw [← lineOffset_sub t 0 o x, hw, show lineOffset t 0 o = 0 from profileRoot_offset_origin t,
      sub_zero]
  have hxyw : lineOffset t 0 (y - x) = W - w := by rw [← lineOffset_sub t 0 x y, hW, hw]
  have hoW : lineOffset t 0 (y - o) = W := by
    rw [← lineOffset_sub t 0 o y, hW, show lineOffset t 0 o = 0 from profileRoot_offset_origin t,
      sub_zero]
  have hWsize : |W| ≤ 4 * b * scaleW μ l t := by
    calc
      _ ≤ R * L := hbW'
      _ ≤ R * (4 * l) := mul_le_mul_of_nonneg_left hLL' hR.le
      _ = _ := by rw [← mul_assoc, mul_comm R 4, mul_assoc, hRW]; ring
  have hXpos : 0 ≤ x.1 := by exact_mod_cast (show (0 : ℝ) ≤ x.1 by rw [← hl]; linarith)
  have herr₀ (x' y' : Vertex 1) (hx : 0 ≤ x'.1) (hx' : (x'.1 : ℝ) ≤ 2 * r)
      (hd₁ : r ≤ ((y'.1 - x'.1 : ℤ) : ℝ)) (hd₂ : ((y'.1 - x'.1 : ℤ) : ℝ) ≤ 8 * r)
      (hs : |lineOffset t 0 x'| + |lineOffset t 0 y'| ≤ 6 * b * scaleW μ l t) :
      let d := ((y'.1 - x'.1 : ℤ) : ℝ)
      let off := lineOffset t 0 (y' - x')
      let K' := profileK μ t d off
      let p := deriv (slopeCost μ) t
      (1 - ε) * K' - c₁ / 10 * E ≤ (passageTime ω x' y' : ℝ) - tangentLine μ t p (y' - x') ∧
        (|off| ≤ u * d → (stripTime x'.1 y'.1 ω x' y').toReal - tangentLine μ t p (y' - x') ≤
          (1 + ε) * K' + c₁ / 10 * E) := by
    obtain ⟨v, Z', hv, hgood, hy', hd', hd''⟩ :=
      profileRoot_window_select μ t r u ε C (by linarith) Z₁ Z₂ ω h₁ h₂ x' y' hx hx' hd₁ hd₂
    have hv' : v = r ∨ v = 2 * r := hv.imp And.left And.left
    obtain ⟨hsW, hsR⟩ := profileRoot_window_scale_comparison μ t hscale
      (by linarith) hrl hrl' hv'
    have hv₀ : 0 < v := by rcases hv' with rfl | rfl <;> linarith
    have hvZ : 1 ≤ Z' ω ∧ Z' ω ≤ b ^ θ := by
      rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨h₁₀, h₁'⟩
      · exact ⟨h₂₀, h₂'⟩
    have hbnd := profileRoot_windowError_le μ t hv₀ hC hb hvZ.1 hvZ.2 hsW hsR herr x' y' hs
    have hbnd' : profileRootWindowError μ t v C (Z' ω) x' y' ≤ c₁ / 10 * E := by
      refine hbnd.trans ?_
      calc
        _ = c₁ / 10 * (c₀ * b ^ k₀ * scaleR μ l t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hE (by linarith)
    obtain ⟨hlo, hhi⟩ := hgood x' y' hx hy' hd' hd''
    exact ⟨(sub_le_sub_left hbnd' _).trans hlo,
      fun hh => (hhi hh).trans (add_le_add_right hbnd' _)⟩
  have h₀ : lineOffset t 0 o = 0 := profileRoot_offset_origin t
  have hox' := herr₀ o x (by rw [ho]) (by rw [ho, Int.cast_zero]; linarith)
    (by rw [hox]; exact hrl) (by rw [hox]; linarith)
    (by rw [h₀, abs_zero, zero_add, ← hw]; nlinarith only [hbw', scaleW_pos μ hl₀ t, hb])
  have hxy' := herr₀ x y hXpos (by rw [← hl]; exact hrl')
    (by rw [hxy]; linarith) (by rw [hxy]; linarith)
    (by rw [← hw, ← hW]; linarith only [hbw', hWsize])
  have hoy' := herr₀ o y (by rw [ho]) (by rw [ho, Int.cast_zero]; linarith)
    (by rw [hoy]; linarith) (by rw [hoy]; linarith)
    (by rw [h₀, abs_zero, zero_add, ← hW]; nlinarith only [hWsize, scaleW_pos μ hl₀ t, hb])
  dsimp only at hox' hxy' hoy'
  rw [hox, how] at hox'
  rw [hxy, hxyw] at hxy'
  rw [hoy, hoW] at hoy'
  have hs : |W| ≤ u * L := hbW'.trans (mul_le_mul_of_nonneg_right hsmall hL₀.le)
  have htwo := profileRoot_twoPieces_le μ t N ω π hπ hbot hik hkN
  have hy₂ : 2 ≤ y.1 := by exact_mod_cast (show (2 : ℝ) ≤ y.1 by rw [← hL]; linarith)
  have hcost := profileRoot_cost_gap_le μ t ω x y hy₂ htwo hox'.1 hxy'.1 (hoy'.2 hs)
  have hupp := mul_le_mul_of_nonneg_left hKsum hε
  have hstrict := mul_lt_mul_of_pos_right hcoef hE₀
  change c₁ * E ≤ X + Y - Z at hgap'
  change X + Y - Z ≤ ε * (X + Y + Z) + c₁ / 10 * E + c₁ / 10 * E + c₁ / 10 * E at hcost
  nlinarith only [hgap', hcost, hupp, hstrict]

end FPPCurvature
