/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.CutBounds
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.CutIteration
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Local
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutVisits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Small slopes and normalized displacement bounds at the canonical cut sites. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The angular gap and the full-scale absolute cost bound force small slopes on all cut portions.
-/
theorem whole_cut_small_slope
    {μ : PtNorm 1} {t h c u v ε T z B E g : ℝ} {ω : Config 1}
    {L : ℕ} {a b x y : ℤ} (hL : 2 ≤ L) (hab : a < b) (hε : ε < 1)
    (hc : 0 < c) (hB : 0 ≤ B) (hE : 0 ≤ E) (hg : 0 < g)
    (htest : IntervalTests μ t h L a b c u ε T z ω)
    (π : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b y))
    (hπ : IsLayeredWalk L a b π)
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * scaleR μ ((b - a) * L) t)
    (herr : ∀ l : ℝ, (L : ℝ) ≤ l → l ≤ (b - a) * L → ∀ p ∈ π.support, ∀ q ∈ π.support,
      testError μ t h T z ((b - a) * L) l p q ≤ E * scaleR μ l t)
    (hgap : ∀ l w : ℝ, 0 < l → v * l ≤ |w| → g * l ≤ profileK μ t l w)
    (hsmall : (B + 3 * E) * scaleR μ ((b - a) * L) t < (1 - ε) * g * L) :
    ∀ i j : ℤ, a ≤ i → i < j → j ≤ b →
      |lineOffset t 0 (cutSite L j (walkCutHeight L j π) - cutSite L i (walkCutHeight L i π))| ≤
        v * ((j - i) * L) := by
  intro i j hai hij hjb
  let l := ((j : ℝ) - i) * L
  let R := ((b : ℝ) - a) * L
  let V := fun i : ℤ => cutSite L i (walkCutHeight L i π)
  let d := lineOffset t 0 (V j - V i)
  have hL₁ : 1 ≤ L := by omega
  have hL₀ : (0 : ℝ) < L := by positivity
  have hl : (L : ℝ) ≤ l := by
    apply le_mul_of_one_le_left hL₀.le
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show 1 + i ≤ j by omega))
  have hl₀ := hL₀.trans_le hl
  have hlR : l ≤ R := by
    apply mul_le_mul_of_nonneg_right _ hL₀.le
    have hi : (a : ℝ) ≤ i := by exact_mod_cast hai
    have hj : (j : ℝ) ≤ b := by exact_mod_cast hjb
    linarith only [hi, hj]
  have hQ := scaleR_mono μ hl₀ hlR t
  have h₁ := compact_walkCutHeight_mem_support hL₁ hai (hij.le.trans hjb) π hπ
  have h₂ := compact_walkCutHeight_mem_support hL₁ (hai.trans hij.le) hjb π hπ
  have hshape := htest.2.1 i j hai hij hjb (walkCutHeight L i π) (walkCutHeight L j π)
  have hreal := compact_cutReduced_eq_real hL hij μ t ω (walkCutHeight L i π) (walkCutHeight L j π)
  rw [hreal, EReal.coe_le_coe_iff] at hshape
  obtain ⟨p, q, r, hπeq, _, hq, _⟩ := compact_two_cut_split hL₁ hai hij.le hjb π hπ
  have hqlo := compact_cutReduced_le_walk μ t ω q hq
  rw [hreal, EReal.coe_le_coe_iff] at hqlo
  have habs := (whole_enclosed_estimates hL₁ (le_refl a) hab (le_refl b) hc hB hE htest π hπ
    (herr R (hl.trans hlR) le_rfl) hcost p.length (p.length + q.length)
    (Nat.le_add_right ..)).2
  have he := congrArg (fun q' => segmentReduced μ t ω q' p.length (p.length + q.length)) hπeq
  rw [he, whole_middle_reducedCost_eq] at habs
  have hupper := hqlo.trans ((le_abs_self _).trans habs)
  by_contra! hlarge
  have hgap' := mul_le_mul_of_nonneg_left (hgap l d hl₀ hlarge.le) (sub_nonneg.mpr hε.le)
  have hscale := mul_le_mul_of_nonneg_left hl (mul_nonneg (sub_nonneg.mpr hε.le) hg.le)
  have he := (herr l hl hlR _ h₁ _ h₂).trans (mul_le_mul_of_nonneg_left hQ hE)
  change |d| > v * l at hlarge
  change (1 - ε) * profileK μ t l d - testError μ t h T z R l (V i) (V j) ≤ _ at hshape
  linarith only [hshape, hupper, hgap', hscale, he, hsmall]

/-- The contraction and the full-scale height estimate bound every canonical displacement
above the slack scale. -/
theorem whole_canonical_displacements
    {μ : PtNorm 1} {t h c u v ε T z S E B H ρ C l₀ : ℝ} {ω : Config 1}
    {L : ℕ} {a b x y m : ℤ} (hL : 2 ≤ L) (hab : a < b) (hl₀ : l₀ ≤ L)
    (hS : 0 ≤ S) (hE : 0 ≤ E) (hH : 0 ≤ H) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hC : 0 ≤ C)
    (htest : IntervalTests μ t h L a b c u ε T z ω)
    (π : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b y))
    (hπ : IsLayeredWalk L a b π)
    (hslack : ∀ (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b w)),
      IsLayeredWalk L a b p → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω p + S)
    (hheight : ∀ p ∈ π.support, |lineOffset t h p| ≤ H * scaleW μ ((b - a) * L) t)
    (herr : ∀ l : ℝ, (L : ℝ) ≤ l → ∀ p ∈ π.support, ∀ q ∈ π.support,
      testError μ t h T z ((b - a) * L) l p q ≤ E * scaleR μ l t)
    (hslope : ∀ i j : ℤ, a ≤ i → i < j → j ≤ b →
      |lineOffset t 0 (cutSite L j (walkCutHeight L j π) - cutSite L i (walkCutHeight L i π))| ≤
        min u v * ((j - i) * L))
    (hSQ : ∀ i j : ℤ, m ≤ j - i → S ≤ B * scaleR μ ((j - i) * L) t)
    (hiterate : ∀ l : ℝ, l₀ ≤ l → ∀ w₁ w₂ A₁ A₂ E₁ E₂ E₃ d : ℝ,
      0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → 0 ≤ d → |w₁| ≤ v * l → |w₂| ≤ v * l →
      (1 - ε) * profileK μ t l w₁ - E₁ ≤ A₁ →
      (1 - ε) * profileK μ t l w₂ - E₂ ≤ A₂ →
      A₁ + A₂ ≤ (1 + ε) * profileK μ t (2 * l) (w₁ + w₂) + E₃ + d →
      |w₁| / scaleW μ l t ≤ ρ * (|w₁ + w₂| / scaleW μ (2 * l) t) +
        C * (1 + (d + E₁ + E₂ + E₃) / scaleR μ l t)) :
    ∀ i j : ℤ, a ≤ i → i < j → j ≤ b → m ≤ j - i →
      |lineOffset t 0 (cutSite L j (walkCutHeight L j π) - cutSite L i (walkCutHeight L i π))| /
        scaleW μ ((j - i) * L) t ≤ max (6 * H) (C * (1 + B + 4 * E) / (1 - ρ)) := by
  let V := fun i : ℤ => cutSite L i (walkCutHeight L i π)
  let X := fun i j : ℤ => |lineOffset t 0 (V j - V i)| / scaleW μ ((j - i) * L) t
  let R := ((b : ℝ) - a) * L
  have hL₁ : 1 ≤ L := by omega
  have hL₀ : (0 : ℝ) < L := by positivity
  have hlen (i j : ℤ) (hij : i < j) : (L : ℝ) ≤ (j - i) * L := by
    apply le_mul_of_one_le_left hL₀.le
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show 1 + i ≤ j by omega))
  change ∀ i j, a ≤ i → i < j → j ≤ b → m ≤ j - i → X i j ≤ _
  apply whole_cut_doubling_bound hρ hρ'
  · intro i j hai hij hjb _hmin hterm
    let l := ((j : ℝ) - i) * L
    have hl := hL₀.trans_le (hlen i j hij)
    have hlR : l ≤ R := by
      apply mul_le_mul_of_nonneg_right _ hL₀.le
      have hi : (a : ℝ) ≤ i := by exact_mod_cast hai
      have hj : (j : ℝ) ≤ b := by exact_mod_cast hjb
      linarith only [hi, hj]
    have hRl : R ≤ 3 * l := by
      dsimp only [R, l]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hterm.le) hL₀.le
    have hW := pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ (hl.trans_le hlR) t).1.le
      (scaleR_le_sqrt_mul μ hl hlR t) 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hl.trans_le hlR).le hl.le)] at hW
    have hW' : scaleW μ R t ≤ 3 * scaleW μ l t :=
      hW.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mpr hRl) (sq_nonneg _))
    have hi := hheight _ (compact_walkCutHeight_mem_support hL₁ hai (hij.le.trans hjb) π hπ)
    have hj := hheight _ (compact_walkCutHeight_mem_support hL₁ (hai.trans hij.le) hjb π hπ)
    have hh := whole_cut_terminal (scaleW_pos μ hl t) hH hW' hi hj
    rw [lineOffset_sub] at hh
    exact hh.trans_eq (by ring)
  · intro i j hai hij hjb hm
    let k := j + (j - i)
    let l := ((j : ℝ) - i) * L
    have hjk : j < k := by dsimp [k]; omega
    have heq : j - i = k - j := by dsimp [k]; omega
    have heq₁ : ((k : ℝ) - j) * L = l := by
      dsimp [l]
      have hh : (j : ℝ) - i = k - j := by exact_mod_cast heq
      rw [hh]
    have heq₂ : ((k : ℝ) - i) * L = 2 * l := by
      have hh : (j : ℝ) - i = k - j := by exact_mod_cast heq
      dsimp [l]
      rw [show (k : ℝ) - i = (j - i) + (j - i) by linarith only [hh], add_mul, two_mul]
    have hq : 0 < l := hL₀.trans_le (hlen i j hij)
    have hs (r : ℝ) (hr : 0 ≤ r) : min u v * r ≤ v * r :=
      mul_le_mul_of_nonneg_right (min_le_right ..) hr
    have hqup : scaleR μ (2 * l) t ≤ 2 * scaleR μ l t := by
      have hh := scaleR_le_sqrt_mul μ hq (by linarith only [hq] : l ≤ 2 * l) t
      rw [mul_div_cancel_right₀ _ hq.ne'] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num))
        (FPPLattice.Provider.scaleR_spec μ hq t).1.le)
    have hh := whole_cut_half_estimate hL hab hS hE (show (0 : ℝ) ≤ 2 by norm_num) hC htest
      π hπ hslack hai hij hjk hjb heq (fun r hr p q hp hq => herr r hr p hp q hq) hqup (hSQ i j hm)
      (hiterate l (hl₀.trans (hlen i j hij)))
      ((hslope i j hai hij (hjk.le.trans hjb)).trans (hs l hq.le))
      (by have h := hslope j k (hai.trans hij.le) hjk hjb; rw [heq₁] at h; exact h.trans (hs l
      hq.le))
      (by
        have h := hslope i k hai (hij.trans hjk) hjb
        rw [heq₂] at h
        exact h.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)))
    dsimp only at hh
    have hstep := (le_max_left _ _).trans hh
    change X i j ≤ _
    have hb : X i k = |lineOffset t 0 (V k - V i)| / scaleW μ (2 * l) t := by dsimp [X]; rw [heq₂]
    rw [hb]
    norm_num only at hstep ⊢
    exact hstep
  · intro i j hai hij hjb hm
    let k := i - (j - i)
    let l := ((i : ℝ) - k) * L
    have hki : k < i := by dsimp [k]; omega
    have heq : i - k = j - i := by dsimp [k]; omega
    have heq₁ : ((j : ℝ) - i) * L = l := by
      dsimp [l]
      have hh : (i : ℝ) - k = j - i := by exact_mod_cast heq
      rw [hh]
    have heq₂ : ((j : ℝ) - k) * L = 2 * l := by
      have hh : (i : ℝ) - k = j - i := by exact_mod_cast heq
      dsimp [l]
      rw [show (j : ℝ) - k = (i - k) + (i - k) by linarith only [hh], add_mul, two_mul]
    have hq : 0 < l := hL₀.trans_le (hlen k i hki)
    have hs (r : ℝ) (hr : 0 ≤ r) : min u v * r ≤ v * r :=
      mul_le_mul_of_nonneg_right (min_le_right ..) hr
    have hqup : scaleR μ (2 * l) t ≤ 2 * scaleR μ l t := by
      have hh := scaleR_le_sqrt_mul μ hq (by linarith only [hq] : l ≤ 2 * l) t
      rw [mul_div_cancel_right₀ _ hq.ne'] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num))
        (FPPLattice.Provider.scaleR_spec μ hq t).1.le)
    have hh := whole_cut_half_estimate hL hab hS hE (show (0 : ℝ) ≤ 2 by norm_num) hC htest
      π hπ hslack hai hki hij hjb heq (fun r hr p q hp hq => herr r hr p hp q hq) hqup (hSQ k i (by
      omega))
      (hiterate l (hl₀.trans (hlen k i hki)))
      ((hslope k i hai hki (hij.le.trans hjb)).trans (hs l hq.le))
      (by have h := hslope i j (hai.trans hki.le) hij hjb; rw [heq₁] at h; exact h.trans (hs l
      hq.le))
      (by
        have h := hslope k j hai (hki.trans hij) hjb
        rw [heq₂] at h
        exact h.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)))
    dsimp only at hh
    have hstep := (le_max_right _ _).trans hh
    change X i j ≤ _
    have hb : X k j = |lineOffset t 0 (V j - V k)| / scaleW μ (2 * l) t := by dsimp [X]; rw [heq₂]
    rw [hb]
    dsimp only [X]
    rw [heq₁]
    norm_num only at hstep ⊢
    exact hstep

end FPPCurvature
