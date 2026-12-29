/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Crude.Minima
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.PtNorm
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.CurvatureVariance.Paper.Proofs.Localization.RadiusCore

/-! Deterministic coercivity and route budgets from ambient lower tests. -/

public section

open scoped ENNReal NNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem crude_point_sub (x y : Vertex 1) :
    point y - point x = pt2 ((y.1 : ℝ) - x.1) ((vtxY y : ℝ) - vtxY x) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl

theorem crude_terminal_lower (μ : PtNorm 1) {κ ε B Y : ℝ} (hε : 0 ≤ ε)
    {N : ℤ} {ω : Config 1} {p : Vertex 1} (hp : InStrip 0 N p)
    (hω : ∀ x : Vertex 1, μ.val (point x - point p) - ε * ‖point x - point p‖ - B * Y ≤
      (passageTime ω p x : ℝ))
    {f : ℤ → ℝ} (hf : ∀ j k : ℤ, |f j - f k| ≤
      (μ.val (pt2 0 1) - κ) * |(j : ℝ) - k|) (j : ℤ) :
    (κ - ε) * |(j : ℝ) - vtxY p| - (μ.val (pt2 1 0) + ε) * N - B * Y + f (vtxY p) ≤
      (passageTime ω p (vtx N j) : ℝ) + f j := by
  let n := (N : ℝ) - (p.1 : ℝ)
  have he : point (vtx N j) - point p = pt2 n ((j : ℝ) - vtxY p) := crude_point_sub _ _
  have hn : 0 ≤ n := sub_nonneg.mpr (by exact_mod_cast hp.2)
  have hnN : n ≤ N := sub_le_self _ (by exact_mod_cast hp.1)
  let d := (j : ℝ) - vtxY p
  have hd : pt2 n d = n • pt2 1 0 + d • pt2 0 1 := by
    rw [apGeom_pt2_smul, apGeom_pt2_smul, mul_one, mul_zero, mul_zero, mul_one]
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change n = n + 0
      rw [add_zero]
    · apply PiLp.ext
      intro k
      change d = 0 + d
      rw [zero_add]
  have hm : μ.val (pt2 0 1) * |d| - μ.val (pt2 1 0) * n ≤ μ.val (pt2 n d) := by
    have hh := map_add_le_add μ.val (pt2 n d) (-(n • pt2 1 0))
    rw [show pt2 n d + -(n • pt2 1 0) = d • pt2 0 1 by rw [hd]; abel,
      map_neg_eq_map, map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hn] at hh
    linarith only [hh]
  have hr : ‖pt2 n d‖ ≤ n + |d| := by
    rw [hd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn,
      apGeom_pt2_norm, apGeom_pt2_norm]
    norm_num
  dsimp only [d] at hm hr
  have hc := hω (vtx N j)
  rw [he] at hc
  have hfl := neg_le_abs (f j - f (vtxY p))
  change -(f j - f (vtxY p)) ≤ _ at hfl
  have hfd := hf j (vtxY p)
  have hεr := mul_le_mul_of_nonneg_left hr hε
  have hμn := mul_le_mul_of_nonneg_left hnN
    (add_nonneg (apply_nonneg μ.val (pt2 1 0)) hε)
  linarith only [hm, hc, hfl, hfd, hεr, hμn]

theorem crude_exists_route_bound (μ : PtNorm 1) {κ ε B l H : ℝ} (hε : 0 ≤ ε)
    (hκ : ε < κ) (hl : ε < l) (hB : 0 < B) (hH : 0 < H)
    (hlo : ∀ z, l * ‖z‖ ≤ μ.val z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℤ}, 2 ≤ N → ∀ {p : Vertex 1}, InStrip 0 N p →
      ∀ {ω : Config 1} {Y : ℝ}, 1 ≤ Y →
      (∀ x : Vertex 1, μ.val (point x - point p) - ε * ‖point x - point p‖ - B * Y ≤
        (passageTime ω p x : ℝ)) →
      (∀ j : ℤ, ∃ γ : (latticeGraph 1).Walk p (vtx N j),
        IsStripWalk 0 N γ ∧ γ.IsPath ∧ (walkCost ω γ : ℝ≥0∞) = stripTime 0 N ω p (vtx N j)) →
      (∀ f : ℤ → ℝ, (∀ j k : ℤ, |f j - f k| ≤ (μ.val (pt2 0 1) - κ) * |(j : ℝ) - k|) →
        termCost N ω f p ≤ ((H * N + Y + f (vtxY p) : ℝ) : EReal) →
        (∃ j : ℤ, ∃ γ : (latticeGraph 1).Walk p (vtx N j), IsStripWalk 0 N γ ∧ γ.IsPath ∧
          termCost N ω f p = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal)) ∧
        (∃ V : ℝ, termCost N ω f p = (V : EReal) ∧ |V - f (vtxY p)| ≤ C * (N + Y)) ∧
        ∀ h : ℝ, 1 ≤ h → ∀ j : ℤ, ∀ γ : (latticeGraph 1).Walk p (vtx N j),
          IsStripWalk 0 N γ →
          (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) ≤ termCost N ω f p + (h : EReal) →
            (walkCost ω γ : ℝ) ≤ C * (N + h + Y) ∧
              ∀ z ∈ γ.support, ‖point z - point p‖ ≤ C * (N + h + Y)) := by
  let q := κ - ε
  let M := μ.val (pt2 1 0) + ε
  let A := (H + M + B + 2) / q
  let D := H + 2 + |μ.val (pt2 0 1) - κ| * A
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
  have hlow (j : ℤ) : q * |(j : ℝ) - vtxY p| - M * N - B * Y + f (vtxY p) ≤
      (passageTime ω p (vtx N j) : ℝ) + f j := crude_terminal_lower μ hε hp hω hf j
  have hlowStrip (j : ℤ) : q * |(j : ℝ) - vtxY p| - (M * N + B * Y - f (vtxY p)) ≤
      (stripTime 0 N ω p (vtx N j)).toReal + f j := by
    have h := ENNReal.toReal_mono
      (stripTime_lt_top (by simpa using hN) ω hp (crude_inStrip_vtx_right (by omega) j)).ne
      (passageTime_le_stripTime 0 N ω p (vtx N j))
    rw [ENNReal.coe_toReal] at h
    linarith only [hlow j, h]
  obtain ⟨j₀, γ₀, hs₀, hp₀, hV⟩ := crude_exists_termCost_eq hN ω f p hp hq _ hlowStrip hg
  let V := (walkCost ω γ₀ : ℝ) + f j₀
  change termCost N ω f p = (V : EReal) at hV
  rw [hV, EReal.coe_le_coe_iff] at hupper
  refine ⟨⟨j₀, γ₀, hs₀, hp₀, hV⟩, ⟨V, hV, ?_⟩, ?_⟩
  · have hfree : (passageTime ω p (vtx N j₀) : ℝ) ≤ walkCost ω γ₀ := by
      exact_mod_cast passageTime_le_walkCost ω γ₀
    have hloV : -(M * N + B * Y) ≤ V - f (vtxY p) := by
      dsimp [V]
      linarith only [hlow j₀, hfree, mul_nonneg hq.le (abs_nonneg ((j₀ : ℝ) - vtxY p))]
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
    have hfree : (passageTime ω p (vtx N j) : ℝ) ≤ walkCost ω γ := by
      exact_mod_cast passageTime_le_walkCost ω γ
    have hdist : |(j : ℝ) - vtxY p| ≤ A * S := by
      rw [show A * S = ((H + M + B + 2) * S) / q by dsimp [A]; ring]
      apply (le_div_iff₀ hq).mpr
      nlinarith only [hlow j, hfree, hγ, hupper,
        mul_le_mul_of_nonneg_left hNS (add_nonneg hH.le hM),
        mul_le_mul_of_nonneg_left hYS (by positivity : 0 ≤ B + 1), hhS]
    have hf' : f (vtxY p) - f j ≤ |μ.val (pt2 0 1) - κ| * (A * S) := by
      calc
        _ ≤ |f j - f (vtxY p)| := by rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ _ := (hf j (vtxY p)).trans
          (mul_le_mul (le_abs_self _) hdist (abs_nonneg _) (abs_nonneg _))
    have hcost : (walkCost ω γ : ℝ) ≤ D * S := by
      dsimp [D]
      nlinarith only [hγ, hupper, hf', mul_le_mul_of_nonneg_left hNS hH.le, hYS, hhS]
    refine ⟨hcost.trans (mul_le_mul_of_nonneg_right hC₂ hS), ?_⟩
    intro z hz
    have hz' := CurvatureVariance.Paper.Localization.Radius.passageTime_add_le_walkCost ω γ hz
    change (passageTime ω p z : ℝ) + (passageTime ω z (vtx N j) : ℝ) ≤ walkCost ω γ at hz'
    have hdist' : ‖point z - point p‖ ≤ ((D + B) / (l - ε)) * S := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl']
      nlinarith only [hω z, hlo (point z - point p), hz', hcost,
        NNReal.coe_nonneg (passageTime ω z (vtx N j)), mul_le_mul_of_nonneg_left hYS hB.le]
    exact hdist'.trans (mul_le_mul_of_nonneg_right hC₃ hS)

end FPPLattice
