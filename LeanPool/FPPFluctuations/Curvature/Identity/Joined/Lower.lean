/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Local
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Costs
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! The two lower tests before the common error term is absorbed. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The linear estimates control the total transverse variation. On a cut-to-cut
walk, convexity also gives the lower profile estimate. -/
theorem joined_walk_lower (μ : PtNorm 1) (t h : ℝ) {K L : ℕ} (hL : 1 ≤ L)
    {c₁ uStar ε p lam r Z c s l : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) (hε : ε ≤ 1)
    (hp : 0 ≤ p) (hr : 0 < r) (hZ : 0 ≤ Z)
    (hLs : (L : ℝ) ≤ s) (hLl : (L : ℝ) ≤ l) (hls : l ≤ 2 * s)
    (hg : ∀ u v : ℝ, 1 ≤ u → u ≤ v →
      c * (v / u) ^ (1 / 10 : ℝ) * scaleR μ u t ≤ scaleR μ v t ∧
        scaleR μ v t ≤ Real.sqrt (v / u) * scaleR μ u t ∧
        c * v ^ (1 / 4 : ℝ) ≤ scaleR μ v t)
    (i₀ a b : ℤ) (hab : a ≤ b) (ha : -(2 : ℤ) ^ K ≤ a) (hb : b ≤ (2 : ℤ) ^ K)
    (ha' : -(⌊s / L⌋₊ : ℤ) ≤ a) (hb' : b ≤ (⌊s / L⌋₊ : ℤ))
    (hwindow : ((b : ℝ) - a) * L ≤ 3 * l) (ω : Config 1)
    (hTests : ∀ I ∈ shellIntervals K,
      IntervalTests μ t h L (i₀ + I.1) (i₀ + I.2) c₁ uStar ε p
        (Z * chiRatio ((I.2 - I.1) * L) r ^ lam) ω)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L (i₀ + a) (i₀ + b) π) :
    let lin := c₁ / (max c⁻¹ (Real.sqrt 3) * (3 : ℝ) ^ (1 / 10 : ℝ))
    ∃ (T : ℝ) (u v : (ℤ × ℤ) → Vertex 1), 0 ≤ T ∧
      (∀ I ∈ joinedShellPieces K a b,
        profileH μ t h (joinedPieceLength L a b I) (u I) (v I) ≤
          2 * (profileH μ t h s x y + 4 * T) * (s / joinedPieceLength L a b I)) ∧
      (let E := ∑ I ∈ joinedShellPieces K a b, joinedPieceError μ t h L p lam Z r a b I (u I) (v I)
       let A := reducedCost μ t (deriv (slopeCost μ) t) ω π
       |lineOffset t 0 (y - x)| ≤ T * scaleW μ l t ∧
       lin * T * scaleR μ l t - E ≤ A ∧
       (x.1 = (i₀ + a) * (L : ℤ) → y.1 = (i₀ + b) * (L : ℤ) →
         l = ((b : ℝ) - a) * L → (1 - ε) * profileK μ t l (lineOffset t 0 (y - x)) - E ≤ A)) := by
  dsimp only
  let G := max c⁻¹ (Real.sqrt 3) * (3 : ℝ) ^ (1 / 10 : ℝ)
  let lin := c₁ / G
  let S := joinedShellPieces K a b
  let B := joinedPieceLength L a b
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₀ : (0 : ℝ) < L := by linarith
  have hl := hL₀.trans_le hLl
  have hs := hL₀.trans_le hLs
  have hG : 0 < G :=
    mul_pos ((inv_pos.mpr hc).trans_le (le_max_left ..)) (by positivity)
  have hlin : 0 < lin := div_pos hc₁ hG
  have hQ (v : ℝ) (hv : (L : ℝ) ≤ v) : 0 < scaleR μ v t :=
    (mul_pos hc (Real.rpow_pos_of_pos (hL₀.trans_le hv) _)).trans_le
      (hg v v (hL₁.trans hv) le_rfl).2.2
  have hW : scaleW μ l t ≤ 2 * scaleW μ s t := by
    rcases le_total l s with h | h
    · have hmono : scaleR μ l t ≤ scaleR μ s t :=
        (FPPLattice.scaleR_mono μ hl h t)
      have hh := pow_le_pow_left₀ (hQ l hLl).le hmono 2
      exact hh.trans (by unfold scaleW; nlinarith only [sq_nonneg (scaleR μ s t)])
    · have hh := joined_scaleW_le μ t hs h (hg s l (hL₁.trans hLs) h).2.1
      exact hh.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr hls)
        (scaleW_pos μ hs t).le)
  obtain ⟨parts, hparts, hcuts, hdisp, hcost, hvar⟩ :=
    joined_walk_pieces hL i₀ a b hab ha hb μ t h ω π hπ
  let Tsum := ∑ I ∈ S, |(parts I).offset t|
  let T := Tsum / scaleW μ l t
  let E (I : ℤ × ℤ) := joinedPieceError μ t h L p lam Z r a b I (parts I).start (parts I).finish
  have hTsum : 0 ≤ Tsum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hTl : T * scaleW μ l t = Tsum := div_mul_cancel₀ _ (scaleW_pos μ hl t).ne'
  have hT : 0 ≤ T := div_nonneg hTsum (scaleW_pos μ hl t).le
  have hbL (I : ℤ × ℤ) (hi : I ∈ S) : (L : ℝ) ≤ B I := joinedPieceLength_ge hi
  have hbl (I : ℤ × ℤ) : B I ≤ 3 * l := (joinedPieceLength_le I).1.trans hwindow
  have hbs (I : ℤ × ℤ) (hi : I ∈ S) : B I ≤ s := by
    obtain ⟨hI, he⟩ := joinedShellPieces_mem.mp hi
    have h₁ := ha'.trans_lt ((le_max_left ..).trans_lt (he.trans_le (min_le_right ..)))
    have h₂ := ((le_max_right ..).trans_lt (he.trans_le (min_le_left ..))).trans_le hb'
    exact (joinedPieceLength_le I).2.trans (joined_shell_length_le_radius hLs hI h₁ h₂)
  refine ⟨T, fun I => (parts I).start, fun I => (parts I).finish, hT, ?_, ?_, ?_, ?_⟩
  · intro I hi
    have hB := hL₀.trans_le (hbL I hi)
    apply joined_piece_profile_bound μ t h hB (hbs I hi) hT (scaleW_pos μ hB t)
      (scaleW_pos μ hs t) (joined_scaleW_le μ t hB (hbs I hi)
        (hg (B I) s (hL₁.trans (hbL I hi)) (hbs I hi)).2.1)
    obtain ⟨hu, hv⟩ := hvar I hi
    have hsum : Tsum ≤ 2 * T * scaleW μ s t := by
      rw [← hTl]
      simpa only [mul_assoc, mul_comm 2 T] using mul_le_mul_of_nonneg_left hW hT
    have h₁ := (abs_sub_le (lineOffset t h (parts I).start) (lineOffset t h x) 0).trans
      (add_le_add_left hu _)
    have h₂ := (abs_sub_le (lineOffset t h (parts I).finish) (lineOffset t h x) 0).trans
      (add_le_add_left hv _)
    simp only [sub_zero] at h₁ h₂
    linarith only [h₁, h₂, hsum, abs_nonneg (lineOffset t h y)]
  · rw [← hdisp, hTl]
    exact Finset.abs_sum_le_sum_abs _ _
  · have hloc (I : ℤ × ℤ) (hi : I ∈ S) :
        lin * |(parts I).offset t| / scaleR μ l t - E I ≤ (parts I).cost μ t ω := by
      have hh := joined_piece_linear μ t h hL i₀ a b c₁ uStar ε p lam r Z hZ hp hr ω hi
        (hTests I (joinedShellPieces_mem.mp hi).1) (parts I) (hparts I hi)
      have hG₁ := joined_scale_bound hc hg (hL₁.trans hLl) (hL₁.trans (hbL I hi)) (hbl I)
      have hG₂ : scaleR μ (B I) t ≤ G * scaleR μ l t := by
        apply hG₁.trans
        apply mul_le_mul_of_nonneg_right _ (hQ l hLl).le
        apply mul_le_mul_of_nonneg_left _ ((inv_pos.mpr hc).le.trans (le_max_left ..))
        exact Real.rpow_le_rpow (div_nonneg (hL₀.le.trans (hbL I hi)) hl.le)
          ((div_le_iff₀ hl).mpr (hbl I)) (by norm_num)
      apply le_trans _ hh
      apply sub_le_sub_right
      rw [show lin * |(parts I).offset t| / scaleR μ l t =
        c₁ * |(parts I).offset t| / (G * scaleR μ l t) by dsimp [lin]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (hQ (B I) (hbL I hi)) hG₂
    have hh := Finset.sum_le_sum hloc
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hh
    change lin * Tsum / scaleR μ l t - (∑ I ∈ S, E I) ≤ _ at hh
    rw [hcost, ← hTl] at hh
    have hq := (hQ l hLl).ne'
    rw [show lin * (T * scaleW μ l t) / scaleR μ l t =
      lin * T * scaleR μ l t by unfold scaleW; field_simp] at hh
    exact hh
  · intro hx hy hlag
    have hlen : ∑ I ∈ S, B I = l := (joined_sum_piece_length hab ha hb).trans hlag.symm
    have hK := joined_profileK_sum_le S μ t B (fun I => (parts I).offset t) l hl
      (fun I hi => hL₀.trans_le (hbL I hi)) hlen
    rw [hdisp] at hK
    have hloc (I : ℤ × ℤ) (hi : I ∈ S) :
        (1 - ε) * profileK μ t (B I) ((parts I).offset t) - E I ≤ (parts I).cost μ t ω := by
      let i := i₀ + max a I.1
      let j := i₀ + min b I.2
      have hloc := (hTests I (joinedShellPieces_mem.mp hi).1).2.1 i j
        (add_le_add_right (le_max_right a I.1) i₀)
        (add_lt_add_right (joinedShellPieces_mem.mp hi).2 i₀)
        (add_le_add_right (min_le_right b I.2) i₀) ((parts I).start.2 0) ((parts I).finish.2 0)
      rw [joined_piece_length_eq, joined_shell_lag_eq] at hloc
      obtain ⟨hu, hv⟩ := hcuts hx hy I hi
      have hπ' := hparts I hi
      have hcomp (u v : Vertex 1) (Y W : ℤ)
          (hu' : cutSite L i Y = u) (hv' : cutSite L j W = v)
          (p' : (latticeGraph 1).Walk u v) (hp' : IsLayeredWalk L i j p') :
          cutReduced μ t L ω i j Y W ≤ (reducedCost μ t (deriv (slopeCost μ) t) ω p' : EReal) := by
        subst u
        subst v
        exact joined_cutReduced_le_walk μ t L ω p' hp'
      have hu' := joined_eq_cutSite hu
      have hv' := joined_eq_cutSite hv
      have hpiece := hloc.trans (hcomp _ _ _ _ hu'.symm hv'.symm (parts I).walk hπ')
      rw [← hu', ← hv'] at hpiece
      exact EReal.coe_le_coe_iff.mp hpiece
    have hh := Finset.sum_le_sum hloc
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcost] at hh
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hK (sub_nonneg.mpr hε)) _).trans hh

end FPPCurvature
