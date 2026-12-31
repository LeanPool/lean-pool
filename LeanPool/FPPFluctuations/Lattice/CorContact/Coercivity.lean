/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.CurvatureVariance.Paper.Proofs.Localization.RadiusCore

/-! Coercivity for signed terminal offers and a bound on the support of near-minimizing routes. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem cor_contact_inStrip_left {k N : ℤ} (hN : 0 ≤ N) (i : ℤ) :
    corInStrip k 0 N (corVtx k 0 i) := by
  simp only [corInStrip, corColumn_corVtx, le_refl, true_and, hN]

theorem cor_contact_inStrip_right {k N : ℤ} (hN : 0 ≤ N) (j : ℤ) :
    corInStrip k 0 N (corVtx k N j) := by
  simp only [corInStrip, corColumn_corVtx, le_refl, and_true, hN]

private theorem cor_contact_free_le (k N : ℤ) (ω : Config 1) (p x : Vertex 1) :
    (passageTime ω p x : ℝ≥0∞) ≤ corTime k 0 N ω p x := by
  exact le_iInf₂ fun γ _ => ENNReal.coe_le_coe.mpr (passageTime_le_walkCost ω γ)

theorem cor_contact_exit_le_walkCost (k N : ℤ) (ω : Config 1) (f : ℤ → ℝ)
    {p : Vertex 1} {j : ℤ} (γ : (latticeGraph 1).Walk p (corVtx k N j))
    (hγ : corWalkIn (corStripEdges k 0 N) γ) :
    corExit k N f ω p ≤ (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
  refine (iInf_le _ j : corExit k N f ω p ≤ _).trans ?_
  rw [EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real]
  exact add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (corTimeIn_le_walkCost ω hγ)) _

private theorem cor_contact_terminal_lower {k : ℤ} (hk : |k| ≤ 1) (μ : PtNorm 1)
    {κ ε B Y : ℝ} (hε : 0 ≤ ε) {N : ℤ} {ω : Config 1} {p : Vertex 1}
    (hp : corInStrip k 0 N p)
    (hω : ∀ x : Vertex 1, μ.val (point x - point p) - ε * ‖point x - point p‖ - B * Y ≤
      (passageTime ω p x : ℝ))
    {f : ℤ → ℝ} (hf : ∀ j t : ℤ, |f j - f t| ≤ (corVertical μ k - κ) * |(j : ℝ) - t|)
    (j : ℤ) :
    (κ - 2 * ε) * |(j : ℝ) - p.2 0| - (μ.val (pt2 1 0) + ε) * N - B * Y + f (p.2 0) ≤
      (passageTime ω p (corVtx k N j) : ℝ) + f j := by
  let n := (N : ℝ) - (corColumn k p : ℝ)
  let d := (j : ℝ) - (p.2 0 : ℝ)
  have he : point (corVtx k N j) - point p =
      n • pt2 1 0 + d • point (corVtx k 0 1) := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change ((N - k * j : ℤ) : ℝ) - (p.1 : ℝ) =
        n * 1 + d * (((0 - k * 1 : ℤ) : ℝ))
      simp only [n, d, corColumn, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_zero,
        Int.cast_one]
      ring
    · apply PiLp.ext
      intro t
      rw [Subsingleton.elim t 0]
      change (j : ℝ) - p.2 0 = n * 0 + d * ((1 : ℤ) : ℝ)
      simp only [d, Int.cast_one, mul_zero, mul_one, zero_add]
  have hn : 0 ≤ n := sub_nonneg.mpr (by exact_mod_cast hp.2)
  have hnN : n ≤ N := sub_le_self _ (by exact_mod_cast hp.1)
  have hm := map_add_le_add μ.val (point (corVtx k N j) - point p) (-(n • pt2 1 0))
  rw [show point (corVtx k N j) - point p + -(n • pt2 1 0) =
    d • point (corVtx k 0 1) by rw [he]; abel,
    map_neg_eq_map, map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hn] at hm
  have hv : ‖point (corVtx k 0 1)‖ ≤ 2 := by
    have heq : point (corVtx k 0 1) = pt2 (-(k : ℝ)) 1 := by
      apply WithLp.ofLp_injective
      apply Prod.ext
      · change ((0 - k * 1 : ℤ) : ℝ) = -(k : ℝ)
        simp only [mul_one, zero_sub, Int.cast_neg]
      · apply PiLp.ext
        intro t
        change ((1 : ℤ) : ℝ) = 1
        exact Int.cast_one
    rw [heq, apGeom_pt2_norm]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    have hk' : |(k : ℝ)| ≤ 1 := by exact_mod_cast hk
    have hs := sq_abs (k : ℝ)
    nlinarith only [hk', abs_nonneg (k : ℝ), hs]
  have hr : ‖point (corVtx k N j) - point p‖ ≤ n + 2 * |d| := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn,
      apGeom_pt2_norm]
    norm_num
    simpa only [mul_comm (|d|) 2] using mul_le_mul_of_nonneg_left hv (abs_nonneg d)
  have hfl := neg_le_abs (f j - f (p.2 0))
  have hfd := hf j (p.2 0)
  have hεr := mul_le_mul_of_nonneg_left hr hε
  have hμn := mul_le_mul_of_nonneg_left hnN
    (add_nonneg (apply_nonneg μ.val (pt2 1 0)) hε)
  change |d| * corVertical μ k ≤ _ at hm
  change |f j - f (p.2 0)| ≤ (corVertical μ k - κ) * |d| at hfd
  dsimp only [d] at hm hfd hεr
  nlinarith only [hm, hω (corVtx k N j), hfl, hfd, hεr, hμn]

theorem cor_exists_exit_eq {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (ω : Config 1)
    (f : ℤ → ℝ) (p : Vertex 1) (hp : corInStrip k 0 N p)
    {q : ℝ} (hq : 0 < q) (L : ℝ)
    (hl : ∀ j : ℤ, q * |(j : ℝ) - (p.2 0)| - L ≤
      (corTime k 0 N ω p (corVtx k N j)).toReal + f j)
    (hg : ∀ j : ℤ, ∃ γ : (latticeGraph 1).Walk p (corVtx k N j),
      corWalkIn (corStripEdges k 0 N) γ ∧ γ.IsPath ∧ (walkCost ω γ : ℝ≥0∞) = corTime k 0 N ω p
        (corVtx k N j)) :
    ∃ j : ℤ, ∃ γ : (latticeGraph 1).Walk p (corVtx k N j),
      corWalkIn (corStripEdges k 0 N) γ ∧ γ.IsPath ∧
        corExit k N f ω p = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
  classical
  let g (j : ℤ) := (corTime k 0 N ω p (corVtx k N j)).toReal + f j
  let R : ℕ := ⌈(g (p.2 0) + L) / q⌉₊
  let J := Finset.Icc ((p.2 0) - (R : ℤ)) ((p.2 0) + (R : ℤ))
  have hmem : (p.2 0) ∈ J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨j, hj, hmin⟩ := J.exists_min_image g ⟨_, hmem⟩
  have hall (t : ℤ) : g j ≤ g t := by
    by_cases hk : t ∈ J
    · exact hmin t hk
    · have hdist : (R : ℝ) ≤ |(t : ℝ) - (p.2 0)| := by
        have hdist' : (R : ℤ) ≤ |t - (p.2 0)| := by
          by_contra! h
          apply hk
          have hh := abs_lt.mp h
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact_mod_cast hdist'
      have hR : (g (p.2 0) + L) / q ≤ (R : ℝ) := Nat.le_ceil _
      have hmul := (div_le_iff₀ hq).mp (hR.trans hdist)
      exact (hmin _ hmem).trans (by linarith only [hmul, hl t])
  have hreal (t : ℤ) : (((corTime k 0 N ω p (corVtx k N t) : ℝ≥0∞) : EReal) + (f t : EReal)) =
      (g t : EReal) := by
    change _ = (((corTime k 0 N ω p (corVtx k N t)).toReal + f t : ℝ) : EReal)
    rw [EReal.coe_add, EReal.coe_ennreal_toReal
      (corTime_lt_top hk (by simpa using hN) ω hp (cor_contact_inStrip_right (by omega) t)).ne]
  have hval : corExit k N f ω p = (g j : EReal) := by
    refine le_antisymm ((iInf_le _ j).trans (hreal j).le) (le_iInf fun t => ?_)
    rw [hreal]
    exact EReal.coe_le_coe_iff.mpr (hall t)
  obtain ⟨γ, hs, hpγ, heq⟩ := hg j
  refine ⟨j, γ, hs, hpγ, ?_⟩
  simpa only [g, ← heq, ENNReal.coe_toReal] using hval

theorem cor_exists_route_bound {k : ℤ} (hk : |k| ≤ 1) (μ : PtNorm 1) {κ ε B l H : ℝ} (hε : 0 ≤ ε)
    (hκ : 2 * ε < κ) (hl : ε < l) (hB : 0 < B) (hH : 0 < H)
    (hlo : ∀ z, l * ‖z‖ ≤ μ.val z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℤ}, 2 ≤ N → ∀ {p : Vertex 1}, corInStrip k 0 N p →
      ∀ {ω : Config 1} {Y : ℝ}, 1 ≤ Y →
      (∀ x : Vertex 1, μ.val (point x - point p) - ε * ‖point x - point p‖ - B * Y ≤
        (passageTime ω p x : ℝ)) →
      (∀ j : ℤ, ∃ γ : (latticeGraph 1).Walk p (corVtx k N j),
        corWalkIn (corStripEdges k 0 N) γ ∧ γ.IsPath ∧ (walkCost ω γ : ℝ≥0∞) = corTime k 0 N ω p
          (corVtx k N j)) →
      (∀ f : ℤ → ℝ, (∀ j t : ℤ, |f j - f t| ≤ (corVertical μ k - κ) * |(j : ℝ) - t|) →
        corExit k N f ω p ≤ ((H * N + Y + f (p.2 0) : ℝ) : EReal) →
        (∃ j : ℤ, ∃ γ : (latticeGraph 1).Walk p (corVtx k N j), corWalkIn (corStripEdges k 0 N) γ ∧
          γ.IsPath ∧
          corExit k N f ω p = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal)) ∧
        (∃ V : ℝ, corExit k N f ω p = (V : EReal) ∧ |V - f (p.2 0)| ≤ C * (N + Y)) ∧
        ∀ h : ℝ, 1 ≤ h → ∀ j : ℤ, ∀ γ : (latticeGraph 1).Walk p (corVtx k N j),
          corWalkIn (corStripEdges k 0 N) γ →
          (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) ≤ corExit k N f ω p + (h : EReal) →
            (walkCost ω γ : ℝ) ≤ C * (N + h + Y) ∧
              ∀ z ∈ γ.support, ‖point z - point p‖ ≤ C * (N + h + Y)) := by
  let q := κ - 2 * ε
  let M := μ.val (pt2 1 0) + ε
  let A := (H + M + B + 2) / q
  let D := H + 2 + |corVertical μ k - κ| * A
  let C := (H + M + B + 1) + D + (D + B) / (l - ε)
  have hq : 0 < q := sub_pos.mpr hκ
  have hM : 0 ≤ M := add_nonneg (apply_nonneg _ _) hε
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hl' : 0 < l - ε := sub_pos.mpr hl
  have hC₁ : H + M + B + 1 ≤ C := by dsimp [C]; linarith [show 0 ≤ (D + B) / (l - ε) by positivity]
  have hC₂ : D ≤ C := by dsimp [C]; linarith [show 0 ≤ (D + B) / (l - ε) by positivity]
  have hC₃ : (D + B) / (l - ε) ≤ C := by dsimp [C]; linarith
  refine ⟨C, hD.trans_le hC₂, ?_⟩
  intro N hN p hp ω Y hY hω hg f hf hupper
  have hN₀ : 0 ≤ (N : ℝ) := by exact_mod_cast (show 0 ≤ N by omega)
  have hY₀ : 0 ≤ Y := by linarith
  have hlow (j : ℤ) : q * |(j : ℝ) - (p.2 0)| - M * N - B * Y + f (p.2 0) ≤
      (passageTime ω p (corVtx k N j) : ℝ) + f j := cor_contact_terminal_lower hk μ hε hp hω hf j
  have hlowStrip (j : ℤ) : q * |(j : ℝ) - (p.2 0)| - (M * N + B * Y - f (p.2 0)) ≤
      (corTime k 0 N ω p (corVtx k N j)).toReal + f j := by
    have h := ENNReal.toReal_mono
      (corTime_lt_top hk (by simpa using hN) ω hp (cor_contact_inStrip_right (by omega) j)).ne
      (cor_contact_free_le k N ω p (corVtx k N j))
    rw [ENNReal.coe_toReal] at h
    linarith only [hlow j, h]
  obtain ⟨j₀, γ₀, hs₀, hp₀, hV⟩ := cor_exists_exit_eq hk hN ω f p hp hq _ hlowStrip hg
  let V := (walkCost ω γ₀ : ℝ) + f j₀
  change corExit k N f ω p = (V : EReal) at hV
  rw [hV, EReal.coe_le_coe_iff] at hupper
  refine ⟨⟨j₀, γ₀, hs₀, hp₀, hV⟩, ⟨V, hV, ?_⟩, ?_⟩
  · have hfree : (passageTime ω p (corVtx k N j₀) : ℝ) ≤ walkCost ω γ₀ := by
      exact_mod_cast passageTime_le_walkCost ω γ₀
    have hloV : -(M * N + B * Y) ≤ V - f (p.2 0) := by
      dsimp [V]
      linarith only [hlow j₀, hfree, mul_nonneg hq.le (abs_nonneg ((j₀ : ℝ) - (p.2 0)))]
    have hNC : M * N + B * Y ≤ (H + M + B + 1) * (N + Y) := by
      nlinarith only [mul_nonneg hM hY₀, mul_nonneg hB.le hN₀,
        mul_nonneg hH.le (add_nonneg hN₀ hY₀), add_nonneg hN₀ hY₀]
    have hUC : H * N + Y ≤ (H + M + B + 1) * (N + Y) := by
      nlinarith only [mul_nonneg hH.le hY₀, mul_nonneg hM (add_nonneg hN₀ hY₀),
        mul_nonneg hB.le (add_nonneg hN₀ hY₀), hN₀]
    have h := mul_le_mul_of_nonneg_right hC₁ (add_nonneg hN₀ hY₀)
    rw [abs_le]
    constructor <;> linarith only [hupper, hNC, hUC, h, hloV]
  · intro h hh j γ _ hγ
    rw [hV, ← EReal.coe_add, EReal.coe_le_coe_iff] at hγ
    let S := (N : ℝ) + h + Y
    have hS : 0 ≤ S := by dsimp [S]; linarith
    have hNS : (N : ℝ) ≤ S := by dsimp [S]; linarith
    have hYS : Y ≤ S := by dsimp [S]; linarith
    have hhS : h ≤ S := by dsimp [S]; linarith
    have hfree : (passageTime ω p (corVtx k N j) : ℝ) ≤ walkCost ω γ := by
      exact_mod_cast passageTime_le_walkCost ω γ
    have hdist : |(j : ℝ) - (p.2 0)| ≤ A * S := by
      rw [show A * S = ((H + M + B + 2) * S) / q by dsimp [A]; ring]
      apply (le_div_iff₀ hq).mpr
      nlinarith only [hlow j, hfree, hγ, hupper,
        mul_le_mul_of_nonneg_left hNS (add_nonneg hH.le hM),
        mul_le_mul_of_nonneg_left hYS (by positivity : 0 ≤ B + 1), hhS]
    have hf' : f (p.2 0) - f j ≤ |corVertical μ k - κ| * (A * S) := by
      calc
        _ ≤ |f j - f (p.2 0)| := by rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ _ := (hf j (p.2 0)).trans
          (mul_le_mul (le_abs_self _) hdist (abs_nonneg _) (abs_nonneg _))
    have hcost : (walkCost ω γ : ℝ) ≤ D * S := by
      dsimp [D]
      nlinarith only [hγ, hupper, hf', mul_le_mul_of_nonneg_left hNS hH.le, hYS, hhS]
    refine ⟨hcost.trans (mul_le_mul_of_nonneg_right hC₂ hS), ?_⟩
    intro z hz
    have hz' := CurvatureVariance.Paper.Localization.Radius.passageTime_add_le_walkCost ω γ hz
    change (passageTime ω p z : ℝ) + (passageTime ω z (corVtx k N j) : ℝ) ≤ walkCost ω γ at hz'
    have hdist' : ‖point z - point p‖ ≤ ((D + B) / (l - ε)) * S := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl']
      nlinarith only [hω z, hlo (point z - point p), hz', hcost,
        NNReal.coe_nonneg (passageTime ω z (corVtx k N j)), mul_le_mul_of_nonneg_left hYS hB.le]
    exact hdist'.trans (mul_le_mul_of_nonneg_right hC₃ hS)


end FPPLattice
