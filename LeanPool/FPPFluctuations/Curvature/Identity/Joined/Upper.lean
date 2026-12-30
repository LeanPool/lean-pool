/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Local
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Chord
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Costs
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! The upper joined test along a rounded chord (pl:3640–3641). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The rounded chord supplies a competitor whose price is the sum of the local
errors, the chord price, and one bounded rounding cost per shell. -/
theorem joined_cut_upper (μ : PtNorm 1) (t h : ℝ) {K L : ℕ} (hL : 1 ≤ L)
    {c₁ uStar ε p lam r Z c s : ℝ} (hu : 0 < uStar) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hround : 1 ≤ uStar / 2 * L) (hWs : (1 / 4 : ℝ) ≤ scaleW μ s t)
    (hLs : (L : ℝ) ≤ s)
    (hg : ∀ u v : ℝ, 1 ≤ u → u ≤ v →
      c * (v / u) ^ (1 / 10 : ℝ) * scaleR μ u t ≤ scaleR μ v t ∧
        scaleR μ v t ≤ Real.sqrt (v / u) * scaleR μ u t ∧
        c * v ^ (1 / 4 : ℝ) ≤ scaleR μ v t)
    (i₀ a b y w : ℤ) (hab : a < b) (ha : -(2 : ℤ) ^ K ≤ a) (hb : b ≤ (2 : ℤ) ^ K)
    (ha' : -(⌊s / L⌋₊ : ℤ) ≤ a) (hb' : b ≤ (⌊s / L⌋₊ : ℤ)) (ω : Config 1)
    (hTests : ∀ I ∈ shellIntervals K,
      IntervalTests μ t h L (i₀ + I.1) (i₀ + I.2) c₁ uStar ε p
        (Z * chiRatio ((I.2 - I.1) * L) r ^ lam) ω) :
    let l := ((b : ℝ) - a) * L
    let x := cutSite L (i₀ + a) y
    let v := cutSite L (i₀ + b) w
    |lineOffset t 0 (v - x)| ≤ uStar / 2 * l →
    ∃ (u v' : (ℤ × ℤ) → Vertex 1),
      (∀ I ∈ joinedShellPieces K a b,
        profileH μ t h (joinedPieceLength L a b I) (u I) (v' I) ≤
          2 * (profileH μ t h s x v + 4) * (s / joinedPieceLength L a b I)) ∧
      cutReduced μ t L ω (i₀ + a) (i₀ + b) y w ≤
        ((((1 + ε) * profileK μ t l (lineOffset t 0 (v - x)) +
          (4 * μ.val (pt2 0 1)) * (joinedShellPieces K a b).card +
          (∑ I ∈ joinedShellPieces K a b,
            joinedPieceError μ t h L p lam Z r a b I (u I) (v' I))) : ℝ) : EReal) := by
  dsimp only
  intro hw
  let l := ((b : ℝ) - a) * L
  let x := cutSite L (i₀ + a) y
  let v := cutSite L (i₀ + b) w
  let W := lineOffset t 0 (v - x)
  let V := μ.val (pt2 0 1)
  let S := joinedShellPieces K a b
  let B := joinedPieceLength L a b
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₀ : (0 : ℝ) < L := by linarith
  have hm : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast hab)
  have hl : 0 < l := mul_pos hm hL₀
  have hs := hL₀.trans_le hLs
  have hV : 0 ≤ V := apply_nonneg _ _
  obtain ⟨z, hza, hzb, hoff, hinc⟩ := joined_round_chord L i₀ a b y w hab t h
  let u (I : ℤ × ℤ) := cutSite L (i₀ + max a I.1) (z (max a I.1))
  let v' (I : ℤ × ℤ) := cutSite L (i₀ + min b I.2) (z (min b I.2))
  let E (I : ℤ × ℤ) := joinedPieceError μ t h L p lam Z r a b I (u I) (v' I)
  have hbL (I : ℤ × ℤ) (hi : I ∈ S) : (L : ℝ) ≤ B I := joinedPieceLength_ge hi
  refine ⟨u, v', ?_, ?_⟩
  · intro I hi
    have hB := hL₀.trans_le (hbL I hi)
    obtain ⟨hI, he⟩ := joinedShellPieces_mem.mp hi
    have h₁ := ha'.trans_lt ((le_max_left ..).trans_lt (he.trans_le (min_le_right ..)))
    have h₂ := ((le_max_right ..).trans_lt (he.trans_le (min_le_left ..))).trans_le hb'
    have hbs : B I ≤ s :=
      (joinedPieceLength_le I).2.trans (joined_shell_length_le_radius hLs hI h₁ h₂)
    have hbound := joined_piece_profile_bound μ t h (x := x) (y := v) (u := u I) (v := v' I)
      hB hbs (show (0 : ℝ) ≤ 1 by norm_num) (scaleW_pos μ hB t) (scaleW_pos μ hs t)
      (joined_scaleW_le μ t hB hbs (hg (B I) s (hL₁.trans (hbL I hi)) hbs).2.1)
    simp only [mul_one] at hbound
    apply hbound
    have hu' := hoff (max a I.1) (le_max_left ..) (he.le.trans (min_le_left ..))
    have hv' := hoff (min b I.2) ((le_max_left ..).trans he.le) (min_le_left ..)
    change |lineOffset t h (u I)| ≤ |lineOffset t h x| + |lineOffset t h v| + 1 / 2 at hu'
    change |lineOffset t h (v' I)| ≤ |lineOffset t h x| + |lineOffset t h v| + 1 / 2 at hv'
    linarith only [hu', hv', hWs]
  · have hlocal (I : ℤ × ℤ) (hi : I ∈ S) :
        cutReduced μ t L ω (i₀ + max a I.1) (i₀ + min b I.2)
          (z (max a I.1)) (z (min b I.2)) ≤
          (((1 + ε) * ((B I / l) * profileK μ t l W) + 4 * V + E I : ℝ) : EReal) := by
      let i := max a I.1
      let j := min b I.2
      let Wi := lineOffset t 0 (v' I - u I)
      let Wc := (B I / l) * W
      have hB := hL₀.trans_le (hbL I hi)
      have hfrac : ((j : ℝ) - i) / ((b : ℝ) - a) = B I / l := by
        dsimp [B, l, joinedPieceLength, i, j]
        push_cast
        field_simp [hm.ne', hL₀.ne']
      have hδ : |Wi - Wc| ≤ 1 := by
        simpa only [hfrac] using hinc i j
      have hWi : |Wi| ≤ uStar * B I := by
        have hWc : |Wc| ≤ uStar / 2 * B I := by
          unfold Wc
          rw [abs_mul, abs_of_nonneg (div_nonneg hB.le hl.le)]
          calc
            _ ≤ (B I / l) * (uStar / 2 * l) :=
              mul_le_mul_of_nonneg_left hw (div_nonneg hB.le hl.le)
            _ = _ := by field_simp
        have hh := mul_le_mul_of_nonneg_left (hbL I hi) (by linarith : 0 ≤ uStar / 2)
        have hWi := abs_sub_le Wi Wc 0
        simp only [sub_zero] at hWi
        linarith only [hWi, hδ, hWc, hround, hh]
      have hK : profileK μ t (B I) Wc = (B I / l) * profileK μ t l W := by
        unfold profileK Wc
        rw [show (B I / l * W) / B I = W / l by field_simp]
        field_simp
      have hroundK := joined_profileK_round μ t hB Wc (Wi - Wc)
      rw [show Wc + (Wi - Wc) = Wi by ring, hK] at hroundK
      have hroundK' := (le_abs_self _).trans (hroundK.trans
        (mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ 2 * V)))
      have hp := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hroundK')
        (show 0 ≤ 1 + ε by linarith)
      have hV' := mul_le_mul_of_nonneg_right (show 1 + ε ≤ 2 by linarith) (show 0 ≤ 2 * V by
      positivity)
      obtain ⟨hI, hij⟩ := joinedShellPieces_mem.mp hi
      have hlocal := (hTests I hI).2.2 (i₀ + i) (i₀ + j)
        (add_le_add_right (le_max_right a I.1) i₀) (add_lt_add_right hij i₀)
        (add_le_add_right (min_le_right b I.2) i₀) (z i) (z j)
      rw [joined_piece_length_eq, joined_shell_lag_eq] at hlocal
      refine (hlocal hWi).trans (EReal.coe_le_coe_iff.mpr ?_)
      change (1 + ε) * profileK μ t (B I) Wi + E I ≤ _
      nlinarith only [hp, hV']
    have hh := joined_cutReduced_le_sum hL i₀ a b hab ha hb μ t ω z _ hlocal
    rw [hza, hzb] at hh
    refine hh.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hlen : ∑ I ∈ S, B I = l := joined_sum_piece_length hab.le ha hb
    change (∑ I ∈ S, ((1 + ε) * (B I / l * profileK μ t l W) + 4 * V + E I)) ≤ _
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.sum_div, hlen, div_self hl.ne', one_mul, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm (S.card : ℝ)]

end FPPCurvature
