/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Geodesics.Regular
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The geodesic of a composed field with parabolic shape

Deterministic part of Dauvergne–Ortmann–Virág (arXiv:1812.00309v7), Theorem 1.7 and Lemma 13.2,
for a field `K` with `IsComposedParabolic K` and a fixed pair `(x, s)`, `(y, t)`.

* `isMidpoint_unique`: uniqueness of midpoints at rational times gives it at every time. If
  `z₁, z₂` are midpoints at `r`, the unique midpoint `v` at a rational `r' > r` is a midpoint
  between each `(zᵢ, r)` and `(y, t)`, so `(zᵢ - v)² ≤ B (r' - r)`; let `r' ↓ r`.
* `exists_geodesic`: the midpoints form the graph of a path, continuous on `[s, t]` (it is
  Hölder-`1/2` there, `(π r - π r')² ≤ B |r - r'|`) and with the right endpoints.
* `exists_gap`: off an open set containing the graph, the defect of the two-step sum is bounded
  below by a positive constant, uniformly over all of `ℝ × (s, t)`.

DOV obtain geodesics from the ordering of leftmost and rightmost ones; the parabolic shape bound
replaces that argument here.
-/

public section

open Set Filter
open scoped Topology

namespace KPZIdentification.Geodesics

open KPZDirectedLandscape

variable {K : Field} {s t x y : ℝ}

/-- Midpoints of a fixed pair are within `√(B (r' - r))` of each other along compositions. -/
private theorem exists_sq_sub_midpoint_le (hK : IsComposedParabolic K) (hst : s < t) (x y : ℝ) :
    ∃ B M : ℝ, 0 ≤ B ∧ |x| ≤ M ∧ |y| ≤ M ∧ (x - y) ^ 2 ≤ B * (t - s) ∧
      (∀ (r : ℝ) (hsr : s < r) (hrt : r < t) (z : ℝ),
        fieldAt K s t hst x y ≤ fieldAt K s r hsr x z + fieldAt K r t hrt z y + 1 →
          |z| ≤ M ∧ (x - z) ^ 2 ≤ B * (r - s) ∧ (z - y) ^ 2 ≤ B * (t - r)) ∧
      ∀ (r r' : ℝ) (hsr : s < r) (hrr' : r < r') (hr't : r' < t) (z v : ℝ),
        IsMidpoint K hsr (hrr'.trans hr't) x y z → IsMidpoint K (hsr.trans hrr') hr't x y v →
        IsMidpoint K hrr' hr't z y v → IsMidpoint K hsr hrr' x v z →
          (z - v) ^ 2 ≤ B * (r' - r) := by
  obtain ⟨M, hxM, hyM, hM⟩ := exists_abs_le_of_le_add_one hK hst x y
  have hL : 0 < (t - s) / 2 := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg x).trans hxM
  obtain ⟨B, hB, hnear⟩ := exists_sq_sub_le hK (max |s| |t|) M hL
  have hT : ∀ r, s < r → r < t → |r| ≤ max |s| |t| := fun r h h' =>
    abs_le_max_abs_abs h.le h'.le
  refine ⟨B, M, le_trans (by positivity) hB, hxM, hyM, ?_, fun r hsr hrt z hz => ?_, ?_⟩
  · have h1 : 4 * M ^ 2 ≤ B * ((t - s) / 2) := (div_le_iff₀ hL).1 hB
    have h2 : |x - y| ≤ 2 * M := (abs_sub x y).trans (by linarith)
    have h3 : (x - y) ^ 2 ≤ 4 * M ^ 2 := by
      rw [← sq_abs (x - y)]
      nlinarith [abs_nonneg (x - y)]
    nlinarith [mul_nonneg ((by positivity : (0 : ℝ) ≤ 4 * M ^ 2 / ((t - s) / 2)).trans hB) hL.le]
  · exact ⟨hM r hsr hrt z hz, hnear s r t hsr hrt (le_max_left _ _) (le_max_right _ _)
      (by linarith) x y z hxM hyM (hM r hsr hrt z hz) hz⟩
  · intro r r' hsr hrr' hr't z v hz hv hzv hvz
    have hzM := hM r hsr (hrr'.trans hr't) z (by unfold IsMidpoint at hz; linarith)
    have hvM := hM r' (hsr.trans hrr') hr't v (by unfold IsMidpoint at hv; linarith)
    have hrT := hT r hsr (hrr'.trans hr't)
    have hr'T := hT r' (hsr.trans hrr') hr't
    rcases le_total ((t - s) / 2) (t - r) with h | h
    · exact (hnear r r' t hrr' hr't hrT (le_max_right _ _) h z y v hzM hyM hvM
        (by unfold IsMidpoint at hzv; linarith)).1
    · exact (hnear s r r' hsr hrr' (le_max_left _ _) hr'T (by linarith) x v z hxM hvM hzM
        (by unfold IsMidpoint at hvz; linarith)).2

/-- **Uniqueness at every time.** If midpoints of the pair are unique at each rational time, they
are unique at each time. -/
theorem isMidpoint_unique (hK : IsComposedParabolic K) (hst : s < t)
    (huniq : ∀ (q : ℚ) (hsq : s < q) (hqt : (q : ℝ) < t) (z₁ z₂ : ℝ),
      IsMidpoint K hsq hqt x y z₁ → IsMidpoint K hsq hqt x y z₂ → z₁ = z₂)
    {r : ℝ} (hsr : s < r) (hrt : r < t) {z₁ z₂ : ℝ} (h₁ : IsMidpoint K hsr hrt x y z₁)
    (h₂ : IsMidpoint K hsr hrt x y z₂) : z₁ = z₂ := by
  obtain ⟨B, M, hB, -, -, -, -, hnear⟩ := exists_sq_sub_midpoint_le hK hst x y
  -- Both points are close to the unique midpoint at a slightly later rational time.
  have key : ∀ δ : ℝ, 0 < δ → (z₁ - z₂) ^ 2 ≤ 4 * B * δ := by
    intro δ hδ
    obtain ⟨q, hrq, hq⟩ := exists_rat_btwn (lt_min hrt (lt_add_of_pos_right r hδ))
    have hqt : (q : ℝ) < t := hq.trans_le (min_le_left _ _)
    have hqδ : (q : ℝ) < r + δ := hq.trans_le (min_le_right _ _)
    obtain ⟨v₁, hv₁⟩ := hK.exists_midpoint hrq hqt z₁ y
    obtain ⟨v₂, hv₂⟩ := hK.exists_midpoint hrq hqt z₂ y
    have c₁ := h₁.trans_right hK hv₁
    have c₂ := h₂.trans_right hK hv₂
    obtain rfl : v₁ = v₂ := huniq q _ hqt _ _ c₁.1 c₂.1
    have e₁ := hnear r q hsr hrq hqt z₁ v₁ h₁ c₁.1 hv₁ c₁.2
    have e₂ := hnear r q hsr hrq hqt z₂ v₁ h₂ c₂.1 hv₂ c₂.2
    have e₃ : B * (q - r) ≤ B * δ := mul_le_mul_of_nonneg_left (by linarith) hB
    nlinarith [sq_nonneg ((z₁ - v₁) + (z₂ - v₁))]
  have h0 : (z₁ - z₂) ^ 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine (key (ε / (4 * B + 1)) (by positivity)).trans ?_
    rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0 (sq_nonneg _)))

/-- A path with Hölder-`1/2` increments on `[s, t]` is continuous there. -/
private theorem continuousOn_of_sq_sub_le {π : ℝ → ℝ} {B : ℝ}
    (h : ∀ r ∈ Icc s t, ∀ r' ∈ Icc s t, r < r' → (π r - π r') ^ 2 ≤ B * (r' - r)) :
    ContinuousOn π (Icc s t) := by
  have h' : ∀ r ∈ Icc s t, ∀ r' ∈ Icc s t, (π r' - π r) ^ 2 ≤ B * |r' - r| := by
    intro r hr r' hr'
    rcases lt_trichotomy r r' with hlt | rfl | hlt
    · rw [abs_of_pos (sub_pos.2 hlt), ← neg_sq, neg_sub]
      exact h r hr r' hr' hlt
    · simp
    · rw [abs_of_neg (sub_neg.2 hlt), neg_sub]
      exact h r' hr' r hr hlt
  intro r hr
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun r' => Real.sqrt (B * |r' - r|)) (𝓝[Icc s t] r) (𝓝 0) := by
    have hc : Continuous fun r' : ℝ => Real.sqrt (B * |r' - r|) := by fun_prop
    simpa using (hc.tendsto r).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with r' hr'
  rw [Real.dist_eq]
  exact Real.abs_le_sqrt (h' r hr r' hr')

/-- **The geodesic.** With midpoints unique at rational times, the midpoints at all intermediate
times are the graph of a path, continuous on `[s, t]`, from `(x, s)` to `(y, t)`. -/
theorem exists_geodesic (hK : IsComposedParabolic K) (hst : s < t) (x y : ℝ)
    (huniq : ∀ (q : ℚ) (hsq : s < q) (hqt : (q : ℝ) < t) (z₁ z₂ : ℝ),
      IsMidpoint K hsq hqt x y z₁ → IsMidpoint K hsq hqt x y z₂ → z₁ = z₂) :
    ∃ π : ℝ → ℝ, ContinuousOn π (Icc s t) ∧ π s = x ∧ π t = y ∧
      ∀ (r : ℝ) (hsr : s < r) (hrt : r < t) (z : ℝ), IsMidpoint K hsr hrt x y z ↔ z = π r := by
  classical
  choose m hm using fun (r : ℝ) (h : s < r ∧ r < t) => hK.exists_midpoint h.1 h.2 x y
  let π : ℝ → ℝ := fun r => if h : s < r ∧ r < t then m r h else if r ≤ s then x else y
  have hπ : ∀ (r : ℝ) (hsr : s < r) (hrt : r < t), IsMidpoint K hsr hrt x y (π r) := by
    intro r hsr hrt
    have e : π r = m r ⟨hsr, hrt⟩ := dite_eq_left ⟨hsr, hrt⟩
    rw [e]
    exact hm r ⟨hsr, hrt⟩
  have hs : π s = x := by simp [π]
  have ht : π t = y := by simp [π, hst]
  have hun : ∀ (r : ℝ) (hsr : s < r) (hrt : r < t) (z : ℝ),
      IsMidpoint K hsr hrt x y z ↔ z = π r := by
    refine fun r hsr hrt z => ⟨fun h => ?_, fun h => h ▸ hπ r hsr hrt⟩
    exact isMidpoint_unique hK hst huniq hsr hrt h (hπ r hsr hrt)
  refine ⟨π, ?_, hs, ht, hun⟩
  obtain ⟨B, M, hB, -, -, hxy, hend, hnear⟩ := exists_sq_sub_midpoint_le hK hst x y
  have hend' : ∀ (r : ℝ) (hsr : s < r) (hrt : r < t),
      (x - π r) ^ 2 ≤ B * (r - s) ∧ (π r - y) ^ 2 ≤ B * (t - r) := fun r hsr hrt =>
    (hend r hsr hrt (π r) (by have := hπ r hsr hrt; unfold IsMidpoint at this; linarith)).2
  refine continuousOn_of_sq_sub_le (B := B) fun r hr r' hr' hlt => ?_
  rcases hr.1.eq_or_lt with rfl | hsr <;> rcases hr'.2.eq_or_lt with rfl | hr't
  · rwa [hs, ht]
  · rw [hs]
    exact (hend' r' hlt hr't).1
  · rw [ht]
    exact (hend' r hsr hlt).2
  · -- The midpoint at `r'` between `(π r, r)` and `(y, t)` is `π r'`.
    obtain ⟨v, hv⟩ := hK.exists_midpoint hlt hr't (π r) y
    have c := (hπ r hsr (hlt.trans hr't)).trans_right hK hv
    obtain rfl := (hun r' _ hr't v).1 c.1
    exact hnear r r' hsr hlt hr't _ _ (hπ r hsr _) (hπ r' _ hr't) hv c.2

/-- The two-step sum is continuous in the intermediate space-time point. -/
private theorem tendsto_twoStep {hst : s < t} {r : ℝ} (hsr : s < r) (hrt : r < t) (z : ℝ)
    {u : ℕ → ℝ} {w : ℕ → ℝ} (hsw : ∀ n, s < w n) (hwt : ∀ n, w n < t)
    (hu : Tendsto u atTop (𝓝 z)) (hw : Tendsto w atTop (𝓝 r)) :
    Tendsto (fun n => fieldAt K s t hst x y -
        (fieldAt K s (w n) (hsw n) x (u n) + fieldAt K (w n) t (hwt n) (u n) y)) atTop
      (𝓝 (fieldAt K s t hst x y - (fieldAt K s r hsr x z + fieldAt K r t hrt z y))) := by
  have h1 : Tendsto (fun n => (⟨(x, s, u n, w n), hsw n⟩ : R4up)) atTop
      (𝓝 ⟨(x, s, z, r), hsr⟩) :=
    tendsto_subtype_rng.2
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hu.prodMk_nhds hw)))
  have h2 : Tendsto (fun n => (⟨(u n, w n, y, t), hwt n⟩ : R4up)) atTop
      (𝓝 ⟨(z, r, y, t), hrt⟩) :=
    tendsto_subtype_rng.2
      (hu.prodMk_nhds (hw.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)))
  exact tendsto_const_nhds.sub (((K.continuous.tendsto _).comp h1).add
    ((K.continuous.tendsto _).comp h2))

/-- **Uniform gap.** Let the midpoints be the graph of `π`, with `π s = x` and `π t = y`. Off any
open set `U` of space-time containing the graph over `[s, t]`, the defect
`K(x, s; y, t) - K(x, s; z, r) - K(z, r; y, t)` is at least some `δ > 0`, for all `z` and all
`r ∈ (s, t)`. -/
theorem exists_gap (hK : IsComposedParabolic K) (hst : s < t) {π : ℝ → ℝ} (hs : π s = x)
    (ht : π t = y)
    (hπ : ∀ (r : ℝ) (hsr : s < r) (hrt : r < t) (z : ℝ),
      IsMidpoint K hsr hrt x y z ↔ z = π r)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hgraph : ∀ r ∈ Icc s t, (π r, r) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℝ) (hsr : s < r) (hrt : r < t) (z : ℝ), (z, r) ∉ U →
      δ ≤ fieldAt K s t hst x y - fieldAt K s r hsr x z - fieldAt K r t hrt z y := by
  by_contra hcon
  push Not at hcon
  choose w hsw hwt u huU hlt using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨B, M, hB, -, -, -, hend, -⟩ := exists_sq_sub_midpoint_le hK hst x y
  have hone : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hb := fun n => hend (w n) (hsw n) (hwt n) (u n) (by linarith [hlt n, hone n])
  -- Extract a limit of the bad points; it lies outside the open set `U`.
  have hcpt : IsCompact (Icc (-M) M ×ˢ Icc s t) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨z, r⟩, hzr, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := fun n => (u n, w n))
    fun n => ⟨abs_le.1 (hb n).1, (hsw n).le, (hwt n).le⟩
  have hu : Tendsto (fun n => u (φ n)) atTop (𝓝 z) := (continuous_fst.tendsto _).comp hlim
  have hw : Tendsto (fun n => w (φ n)) atTop (𝓝 r) := (continuous_snd.tendsto _).comp hlim
  have hout : (z, r) ∉ U :=
    hU.isClosed_compl.mem_of_tendsto hlim (Eventually.of_forall fun n => huU (φ n))
  apply hout
  have hr : r ∈ Icc s t := hzr.2
  suffices hz : z = π r by rw [hz]; exact hgraph r hr
  rcases hr.1.eq_or_lt with rfl | hsr
  · -- At the initial time the shape bound forces `z = x`.
    have h1 : Tendsto (fun n => (x - u (φ n)) ^ 2) atTop (𝓝 ((x - z) ^ 2)) :=
      (tendsto_const_nhds.sub hu).pow 2
    have h2 : Tendsto (fun n => B * (w (φ n) - s)) atTop (𝓝 (B * (s - s))) :=
      tendsto_const_nhds.mul (hw.sub tendsto_const_nhds)
    have h3 := le_of_tendsto_of_tendsto' h1 h2 fun n => (hb (φ n)).2.1
    rw [hs]
    nlinarith
  rcases hr.2.eq_or_lt with rfl | hrt
  · have h1 : Tendsto (fun n => (u (φ n) - y) ^ 2) atTop (𝓝 ((z - y) ^ 2)) :=
      (hu.sub tendsto_const_nhds).pow 2
    have h2 : Tendsto (fun n => B * (r - w (φ n))) atTop (𝓝 (B * (r - r))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hw)
    have h3 := le_of_tendsto_of_tendsto' h1 h2 fun n => (hb (φ n)).2.2
    rw [ht]
    nlinarith
  · refine (hπ r hsr hrt z).1 ?_
    have h1 := tendsto_twoStep (K := K) (x := x) (y := y) (hst := hst) hsr hrt z
      (fun n => hsw (φ n)) (fun n => hwt (φ n)) hu hw
    have h2 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have h3 := le_of_tendsto_of_tendsto' h1 h2 fun n => by linarith [hlt (φ n)]
    have h4 := hK.add_le hsr hrt x y z
    unfold IsMidpoint
    linarith

end KPZIdentification.Geodesics

end
