/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFarIncrementTail
import Mathlib.Tactic

/-! # Brownian bulk continuity -/

@[expose] public section

open scoped BigOperators NNReal

namespace PathLaws.DL

private theorem endpoint_mem {k : ℕ} (xy : TimeInterval) (γ : jumpSimplex k xy)
    (i : Fin (k + 2)) :
    xy.val.1 ≤ Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val i ∧
      Simplex.withEndpoints k xy.val.1 xy.val.2 γ.val i ≤ xy.val.2 := by
  refine Fin.cases ⟨le_rfl, xy.property⟩ (fun j => ?_) i
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last] using
      (show xy.val.1 ≤ xy.val.2 ∧ xy.val.2 ≤ xy.val.2 from ⟨xy.property, le_rfl⟩)
  · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using
      (show xy.val.1 ≤ γ.val j ∧ γ.val j ≤ xy.val.2 from
        ⟨γ.property.1.1 j, γ.property.1.2 j⟩)

/-- Row oscillations bound the finite bulk last-passage value on a short interval
(DOV §2.1, `E:lp-gaps-cont`). -/
theorem shortExitBulkValue_le_row_oscillation (n : ℕ+) (s h : ℝ≥0)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) (a : ℝ)
    (ha : ∀ i : Fin (n.val + 1), ∀ u v : ℝ≥0,
      s ≤ u → u ≤ s + h → s ≤ v → v ≤ s + h → g i u - g i v ≤ a) :
    shortExitBulkValue n 0 h zero_le (fun i => brownianIncrementPath s (g i)) ≤
      (n.val : ℝ) * a := by
  let f := shortExitBulkProfiles n (fun i => brownianIncrementPath s (g i))
  -- Attainment reduces the bulk value to one finite weak simplex tuple.
  obtain ⟨γ, hγ, _⟩ := lastPassage_attained_ordinary f (shortExitInterval 0 h zero_le)
  change lastPassage f (shortExitInterval 0 h zero_le) ≤ _
  rw [← hγ]
  unfold pathLength
  calc
    _ ≤ ∑ _j : Fin (n.val - 1 + 1), a := by
      apply Finset.sum_le_sum
      intro j _
      let x := Simplex.withEndpoints (n.val - 1) 0 (h : ℝ) γ.val j.succ
      let y := Simplex.withEndpoints (n.val - 1) 0 (h : ℝ) γ.val j.castSucc
      have hx := endpoint_mem (shortExitInterval 0 h zero_le) γ j.succ
      have hy := endpoint_mem (shortExitInterval 0 h zero_le) γ j.castSucc
      change 0 ≤ x ∧ x ≤ (h : ℝ) at hx
      change 0 ≤ y ∧ y ≤ (h : ℝ) at hy
      have hx' : Real.toNNReal x ≤ h := by exact Real.toNNReal_le_iff_le_coe.mpr hx.2
      have hy' : Real.toNNReal y ≤ h := by exact Real.toNNReal_le_iff_le_coe.mpr hy.2
      have hsx : s + x.toNNReal ≤ s + h := add_le_add_right hx' s
      have hsy : s + y.toNNReal ≤ s + h := add_le_add_right hy' s
      have hb := ha ⟨j.val + 1, by have := n.pos; omega⟩ (s + x.toNNReal) (s + y.toNNReal)
        (le_add_of_nonneg_right zero_le) hsx (le_add_of_nonneg_right zero_le) hsy
      have hfx := shortExitBulkProfiles_apply n (fun i => brownianIncrementPath s (g i)) j
        (Real.toNNReal x)
      have hfy := shortExitBulkProfiles_apply n (fun i => brownianIncrementPath s (g i)) j
        (Real.toNNReal y)
      rw [Real.coe_toNNReal x hx.1] at hfx
      rw [Real.coe_toNNReal y hy.1] at hfy
      change f j x - f j y ≤ a
      rw [show f j x = _ from hfx, show f j y = _ from hfy]
      simp only [brownianIncrementPath, ContinuousMap.coe_mk] at hb ⊢
      linarith only [hb]
    _ = (n.val : ℝ) * a := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn : n.val - 1 + 1 = n.val := Nat.sub_add_cancel n.pos
      rw [hn]

/-- The bulk endpoint varies continuously for continuous rows, including at
zero duration (Brownian tail route Step 6; DOV §2.1). -/
theorem continuous_shortExitBulkValue (n : ℕ+)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    Continuous (fun T : ℝ≥0 => shortExitBulkValue n 0 T zero_le g) := by
  rw [continuous_iff_continuousAt]
  intro T
  rw [Metric.continuousAt_iff]
  intro ε hε
  let a : ℝ := ε / (4 * (n.val + 1 : ℝ))
  have hn : 0 < (n.val + 1 : ℝ) := by positivity
  have ha : 0 < a := div_pos hε (by positivity)
  -- Continuity of the finite family gives one common neighborhood.
  have hc : Continuous (fun u : ℝ≥0 => fun i => g i u) :=
    continuous_pi fun i => (g i).continuous
  obtain ⟨δ, hδ, hδbound⟩ := (Metric.continuousAt_iff.mp hc.continuousAt) a ha
  refine ⟨δ, hδ, ?_⟩
  intro U hU
  have hrow (u : ℝ≥0) (hu : dist u T < δ) (i : Fin (n.val + 1)) :
      |g i u - g i T| < a := by
    have hp := hδbound hu
    have hi := (dist_pi_lt_iff ha).mp hp i
    simpa only [Real.dist_eq] using hi
  have hinterval (s h : ℝ≥0) (hs : dist s T < δ) (he : dist (s + h) T < δ)
      (u : ℝ≥0) (hu : s ≤ u) (hu' : u ≤ s + h) : dist u T < δ := by
    simp only [NNReal.dist_eq] at hs he ⊢
    apply abs_lt.mpr
    have hs' := abs_lt.mp hs
    have he' := abs_lt.mp he
    have hu₁ : (s : ℝ) ≤ u := hu
    have hu₂ : (u : ℝ) ≤ (s + h : ℝ≥0) := hu'
    constructor <;> linarith only [hs'.1, he'.2, hu₁, hu₂]
  -- Bound both signs of an increment by the row oscillations.
  have hinc (s h : ℝ≥0) (hs : dist s T < δ) (he : dist (s + h) T < δ) :
      |shortExitBulkValue n 0 (s + h) zero_le g -
        shortExitBulkValue n 0 s zero_le g| < ε := by
    have hosc : ∀ i : Fin (n.val + 1), ∀ u v : ℝ≥0,
        s ≤ u → u ≤ s + h → s ≤ v → v ≤ s + h → g i u - g i v ≤ 2 * a := by
      intro i u v hu hu' hv hv'
      have hu'' := abs_lt.mp (hrow u (hinterval s h hs he u hu hu') i)
      have hv'' := abs_lt.mp (hrow v (hinterval s h hs he v hv hv') i)
      linarith only [hu''.2, hv''.1]
    have hb := shortExitBulkValue_le_row_oscillation n s h g (2 * a) hosc
    have hinc' := shortExitBulkValue_increment_bounds n s h g
    have hl := hrow s hs (Fin.last n.val)
    have hr := hrow (s + h) he (Fin.last n.val)
    have hl' := abs_lt.mp hl
    have hr' := abs_lt.mp hr
    have hna : (n.val : ℝ) * (2 * a) < ε := by
      have heq : 4 * (n.val + 1 : ℝ) * a = ε := by
        dsimp [a]
        field_simp
      have hn0 : 0 ≤ (n.val : ℝ) := by positivity
      nlinarith only [heq, ha, hn0]
    have htwo : 2 * a < ε := by
      have heq : 4 * (n.val + 1 : ℝ) * a = ε := by
        dsimp [a]
        field_simp
      have hn0 : 0 ≤ (n.val : ℝ) := by positivity
      nlinarith only [heq, ha, hn0]
    apply abs_lt.mpr
    constructor
    · change -(ε) < _
      have hlow := hinc'.1
      change g (Fin.last n.val) (s + h) - g (Fin.last n.val) s ≤ _ at hlow
      linarith only [hlow, hl'.2, hr'.1, htwo]
    · exact lt_of_le_of_lt (hinc'.2.trans hb) hna
  -- Order the two endpoints; the same argument covers zero duration.
  by_cases hUT : U ≤ T
  · have heq : U + (T - U) = T := add_tsub_cancel_of_le hUT
    have hz : dist (U + (T - U)) T < δ := by simpa only [heq, dist_self] using hδ
    have hh := hinc U (T - U) hU hz
    rw [heq, abs_sub_comm] at hh
    simpa only [Real.dist_eq] using hh
  · have hTU : T ≤ U := le_of_not_ge hUT
    have heq : T + (U - T) = U := add_tsub_cancel_of_le hTU
    have hz : dist T T < δ := by simpa only [dist_self] using hδ
    have hh := hinc T (U - T) hz (by simpa only [heq] using hU)
    rw [heq] at hh
    simpa only [Real.dist_eq] using hh

/-- The bulk endpoint is continuous in logarithmic time (Brownian tail route
Step 6). -/
theorem continuous_shortExitBulkValue_log (n : ℕ+)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    Continuous (fun t : ℝ => shortExitBulkValue n 0
      (Real.toNNReal (Real.exp t)) zero_le g) := by
  exact (continuous_shortExitBulkValue n g).comp (continuous_real_toNNReal.comp Real.continuous_exp)

end PathLaws.DL

end
