/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Fan.GaussBonnet.PolyCutHelpers
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Convex Component

Copyright (c) 2026 Kepler Conjecture Lean 4 Formalization.
Master Lemma: every connected component of `yfan 0 V E` for a fully surrounded
fan is convex (`isConvex_component_yfan`).
-/

@[expose] public section


namespace Kepler.Text.Fan.GaussBonnet

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set
open scoped Topology BigOperators

/-! ## Section 3: The Master Lemma (`Convex ℝ U` for every connected component of `yfan`) -/

/-- Any two points in an open preconnected set in `V3` can be joined by a polygonal chain in `U`. -/
theorem polygonal_connected_of_isOpen {U : Set V3} (hopen : IsOpen U) (hconn : IsPreconnected U)
    {a b : V3} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ (m : ℕ) (p : ℕ → V3), p 0 = a ∧ p m = b ∧
      ∀ i < m, segment ℝ (p i) (p (i + 1)) ⊆ U := by
  classical
  let R : Set V3 := {x ∈ U | ∃ (m : ℕ) (p : ℕ → V3), p 0 = a ∧ p m = x ∧
    ∀ i < m, segment ℝ (p i) (p (i + 1)) ⊆ U}
  have haR : a ∈ R := ⟨ha, 0, fun _ => a, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  have hR_open : IsOpen R := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxU, m, p, hp0, rfl, hseg⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (p m) hxU
    refine ⟨ε, hε, fun y hy => ⟨hball hy, m + 1, fun k => if k ≤ m then p k else y,
      by simp [hp0], by simp [show ¬(m + 1 ≤ m) by omega], fun i hi => ?_⟩⟩
    by_cases him : i < m
    · simp only [show i ≤ m by omega, show i + 1 ≤ m by omega, ↓reduceIte]
      exact hseg i him
    · have him_eq : i = m := by omega
      simp only [him_eq, le_rfl, show ¬(m + 1 ≤ m) by omega, ↓reduceIte]
      exact ((convex_ball (p m) ε).segment_subset (Metric.mem_ball_self hε) hy).trans hball
  have hNR_open : IsOpen (U \ R) := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxU, hxNR⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hxU
    refine ⟨ε, hε, fun y hy => ⟨hball hy, fun ⟨_, m, p, hp0, hpm, hseg⟩ => hxNR ?_⟩⟩
    refine ⟨hxU, m + 1, fun k => if k ≤ m then p k else x, by simp [hp0],
      by simp [show ¬(m + 1 ≤ m) by omega], fun i hi => ?_⟩
    by_cases him : i < m
    · simp only [show i ≤ m by omega, show i + 1 ≤ m by omega, ↓reduceIte]
      exact hseg i him
    · have him_eq : i = m := by omega
      simp only [him_eq, le_rfl, show ¬(m + 1 ≤ m) by omega, ↓reduceIte, hpm]
      exact ((convex_ball x ε).segment_subset hy (Metric.mem_ball_self hε)).trans hball
  by_contra hnot
  have hsub : U ⊆ R ∪ (U \ R) := fun x hx =>
    if h : x ∈ R then Or.inl h else Or.inr ⟨hx, h⟩
  obtain ⟨z, _, hzR, _, hzNR⟩ :=
    hconn R (U \ R) hR_open hNR_open hsub ⟨a, ha, haR⟩ ⟨b, hb, hb, fun h => hnot h.2⟩
  exact hzNR hzR

/-- Compact tube lemma on `[0, 1]`: if `F s t ∈ U` (open) for all `t ∈ [0, 1]`,
then `F r t ∈ U` for all `r` in a neighborhood of `s` and all `t ∈ [0, 1]`. -/
theorem tube_Icc_of_isOpen {U : Set V3} (hopen : IsOpen U) {F : ℝ → ℝ → V3}
    (hcont : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) {s : ℝ}
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, F s t ∈ U) :
    ∃ δ > 0, ∀ r : ℝ, |r - s| < δ → ∀ t ∈ Set.Icc (0 : ℝ) 1, F r t ∈ U := by
  have hsub : ({s} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ {p : ℝ × ℝ | F p.1 p.2 ∈ U} := by
    rintro ⟨r, t⟩ ⟨rfl, ht⟩
    exact hs t ht
  obtain ⟨V, _, hVopen, _, hsV, hIV, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hopen.preimage hcont) hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVopen s (hsV rfl)
  refine ⟨δ, hδ, fun r hr t ht =>
    hVW (⟨hball (by simpa [Real.dist_eq] using hr), hIV ht⟩ : (r, t) ∈ V ×ˢ _)⟩

private lemma mem_segment_unit_iff (a b y : V3) :
    y ∈ segment ℝ a b ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b = y := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨t, ⟨ht, by linarith⟩, by rw [show s = 1 - t by linarith]⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩

private lemma segment_subset_of_tube {U : Set V3} (hopen : IsOpen U)
    (a c e : V3) (hac : segment ℝ a c ⊆ U) :
    ∃ δ > 0, ∀ r : ℝ, |r| < δ → segment ℝ a (c + r • e) ⊆ U := by
  have hF : Continuous (fun p : ℝ × ℝ => (1 - p.2) • a + p.2 • (c + p.1 • e)) := by fun_prop
  obtain ⟨δ, hδ, htube⟩ := tube_Icc_of_isOpen hopen (F := fun r t => (1 - t) • a + t • (c + r • e))
    hF (s := 0) fun t ht => by
    simpa using hac ((mem_segment_unit_iff a c _).mpr ⟨t, ht, rfl⟩)
  refine ⟨δ, hδ, fun r hr y hy => ?_⟩
  obtain ⟨t, ht, rfl⟩ := (mem_segment_unit_iff a (c + r • e) y).mp hy
  exact htube r (by simpa using hr) t ht

private lemma segment_subset_of_tube_left {U : Set V3} (hopen : IsOpen U)
    (c b e : V3) (hcb : segment ℝ c b ⊆ U) :
    ∃ δ > 0, ∀ r : ℝ, |r| < δ → segment ℝ (c + r • e) b ⊆ U := by
  have hF : Continuous (fun p : ℝ × ℝ => (1 - p.2) • (c + p.1 • e) + p.2 • b) := by fun_prop
  obtain ⟨δ, hδ, htube⟩ := tube_Icc_of_isOpen hopen (F := fun r t => (1 - t) • (c + r • e) + t • b)
    hF (s := 0) fun t ht => by
    simpa using hcb ((mem_segment_unit_iff c b _).mpr ⟨t, ht, rfl⟩)
  refine ⟨δ, hδ, fun r hr y hy => ?_⟩
  obtain ⟨t, ht, rfl⟩ := (mem_segment_unit_iff (c + r • e) b y).mp hy
  exact htube r (by simpa using hr) t ht

private lemma crossV_eq_zero_of_ne_zero {a b : V3} (ha : a ≠ 0) (hab : crossV a b = 0) :
    ∃ lam : ℝ, b = lam • a := by
  have hcol : Collinear3 0 a b := by
    by_contra h
    exact (crossV_ne_zero_iff_not_collinear3.mpr h) hab
  obtain ⟨lam, hlam⟩ := (collinear3_iff_smul ha).mp hcol
  exact ⟨lam, by simpa using hlam⟩

private lemma crossV_eq_of_on3 {e1 e2 e3 : V3}
    (h11 : dotV e1 e1 = 1) (h22 : dotV e2 e2 = 1) (h33 : dotV e3 e3 = 1)
    (h12 : dotV e1 e2 = 0) (h13 : dotV e1 e3 = 0) (h23 : dotV e2 e3 = 0)
    (hcr : crossV e1 e3 = -e2) :
    Orthonormal3 e1 e2 e3 := by
  have h31 : dotV e3 e1 = 0 := by rw [dotV_comm]; exact h13
  have hcross_e1e2 : crossV e1 e2 = e3 := by
    rw [show e2 = -crossV e1 e3 from by rw [hcr, neg_neg]]
    have h1 : crossV e1 (-crossV e1 e3) = -crossV e1 (crossV e1 e3) := by
      rw [show -crossV e1 e3 = (-1 : ℝ) • crossV e1 e3 by simp, crossV_smul_right]; simp
    rw [h1, crossV_anticomm e1 (crossV e1 e3), crossV_crossV_left, h11, h31, zero_smul, one_smul]
    simp
  refine ⟨by rw [dotV_eq_dotProduct]; exact h11,
    by rw [dotV_eq_dotProduct]; exact h22,
    by rw [dotV_eq_dotProduct]; exact h33,
    by rw [dotV_eq_dotProduct]; exact h12,
    by rw [dotV_eq_dotProduct]; exact h13,
    by rw [dotV_eq_dotProduct]; exact h23,
    by rw [← crossV_eq_crossProduct, dotV_eq_dotProduct, hcross_e1e2, h33]; norm_num⟩

private lemma unit_expand_3 {e1 e2 e3 : V3} (hon : Orthonormal3 e1 e2 e3) (v : V3) :
    v = dotV e1 v • e1 + dotV e2 v • e2 + dotV e3 v • e3 := by
  have h := on3_expand hon v
  simpa only [dotV_eq_dotProduct, dotV_comm v] using h

private lemma wedge_arc_empty_side {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {a c b : V3} (hnc : dotV (crossV a b) c ≠ 0) {sstar : ℝ} (hs_pos : 0 < sstar)
    (hseg_lt : ∀ r ∈ Set.Ico (0 : ℝ) sstar, segment ℝ a ((1 - r) • c + r • b) ⊆ U) :
    let xstar := (1 - sstar) • c + sstar • b
    let σ : ℝ := if 0 < dotV (crossV a b) c then 1 else -1
    let n : V3 := σ • crossV a xstar
    n ≠ 0 ∧ ∀ t0 ∈ Set.Ioo (0 : ℝ) 1,
      ∃ W : Set V3, IsOpen W ∧ ((1 - t0) • a + t0 • xstar) ∈ W ∧
        ∀ y ∈ W, 0 < dotV n y → y ∈ yfan 0 V E := by
  intro xstar σ n
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, rfl⟩ := hU
    exact connectedComponentIn_subset (yfan 0 V E) b0
  have hdot_axc : dotV (crossV a xstar) c = sstar * dotV (crossV a b) c := by
    simp only [xstar, crossV_add_right, crossV_smul_right, dotV_add_left, dotV_smul_left,
      crossV_dot_self_right, mul_zero, zero_add]
  have hD_pos : 0 < dotV n c := by
    simp only [n, dotV_smul_left, hdot_axc]
    by_cases hpos : 0 < dotV (crossV a b) c
    · simp only [σ, hpos, ↓reduceIte, one_mul]; exact mul_pos hs_pos hpos
    · simp only [σ, hpos, ↓reduceIte]
      have hneg : dotV (crossV a b) c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hnc
      linarith only [mul_neg_of_pos_of_neg hs_pos hneg]
  have hn_ne : n ≠ 0 := fun h => hD_pos.ne' (by rw [h, dotV_zero_left])
  refine ⟨hn_ne, fun t0 ht0 => ?_⟩
  let μ1 : V3 → ℝ := fun y => σ * dotV (crossV xstar c) y
  let μ2 : V3 → ℝ := fun y => σ * dotV (crossV c a) y
  let μ3 : V3 → ℝ := fun y => dotV n y
  let D : ℝ := dotV n c
  have hdecomp : ∀ y : V3, D • y = μ1 y • a + μ2 y • xstar + μ3 y • c := fun y => by
    have hmul := congrArg (σ • ·) (cramer_3d a xstar c y)
    simp only [smul_add, smul_smul] at hmul
    simpa only [D, n, μ1, μ2, μ3, dotV_smul_left] using hmul
  have hμ1_val : μ1 ((1 - t0) • a + t0 • xstar) = (1 - t0) * D := by
    simp only [μ1, dotV_add_right, dotV_smul_right, crossV_dot_self_left, mul_zero,
      add_zero, D, n, dotV_smul_left, crossV_dot_cycle xstar c a, crossV_dot_cycle c a xstar]
    ring
  have hμ2_val : μ2 ((1 - t0) • a + t0 • xstar) = t0 * D := by
    simp only [μ2, dotV_add_right, dotV_smul_right, crossV_dot_self_right, mul_zero,
      zero_add, D, n, dotV_smul_left, crossV_dot_cycle c a xstar]
    ring
  have hW_open : IsOpen {y : V3 | 0 < μ1 y ∧ 0 < μ2 y} :=
    (isOpen_lt continuous_const (continuous_const.mul (dotV_continuous_right _))).inter
      (isOpen_lt continuous_const (continuous_const.mul (dotV_continuous_right _)))
  refine ⟨{y : V3 | 0 < μ1 y ∧ 0 < μ2 y}, hW_open,
    ⟨by rw [hμ1_val]; exact mul_pos (sub_pos.mpr ht0.2) hD_pos,
     by rw [hμ2_val]; exact mul_pos ht0.1 hD_pos⟩,
    fun y ⟨h1, h2⟩ h3 => ?_⟩
  let S23 := μ2 y + μ3 y
  let S123 := μ1 y + S23
  have hS23 : 0 < S23 := add_pos h2 h3
  have hS123 : 0 < S123 := add_pos h1 hS23
  let r : ℝ := sstar * (μ2 y / S23)
  have hr_pos : 0 < r := mul_pos hs_pos (div_pos h2 hS23)
  have hr_lt : r < sstar := by
    have hlt1 : μ2 y / S23 < 1 := (div_lt_one hS23).mpr (by linarith only [h3])
    exact mul_lt_of_lt_one_right hs_pos hlt1
  let t : ℝ := S23 / S123
  have ht_pos : 0 < t := div_pos hS23 hS123
  have ht_lt : t < 1 := (div_lt_one hS123).mpr (by linarith)
  let lam : ℝ := S123 / D
  have hlam : 0 < lam := div_pos hS123 hD_pos
  have hxr : S23 • ((1 - r) • c + r • b) = μ2 y • xstar + μ3 y • c := by
    have hS23_ne : μ2 y + μ3 y ≠ 0 := hS23.ne'
    have hx_eq : (1 - r) • c + r • b = (μ2 y / S23) • xstar + (μ3 y / S23) • c := by
      have hc : 1 - r = (μ2 y / S23) * (1 - sstar) + μ3 y / S23 := by
        simp only [r, S23]; field_simp [hS23_ne]; ring
      have hb : r = (μ2 y / S23) * sstar := by simp only [r]; ring
      rw [hc, hb]; simp only [xstar]; module
    rw [hx_eq, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ hS23.ne', mul_div_cancel₀ _ hS23.ne']
  have hy_eq : y = lam • ((1 - t) • a + t • ((1 - r) • c + r • b)) := by
    have hDy : D • y = S123 • ((1 - t) • a + t • ((1 - r) • c + r • b)) := by
      rw [smul_add, smul_smul, smul_smul,
        show S123 * (1 - t) = μ1 y by simp only [t, S123]; field_simp; ring,
        show S123 * t = S23 by simp only [t]; field_simp, hxr, ← add_assoc]
      exact hdecomp y
    have hinv := congrArg (D⁻¹ • ·) hDy
    rw [smul_smul, smul_smul, inv_mul_cancel₀ (show D ≠ 0 from hD_pos.ne'), one_smul] at hinv
    exact hinv.trans (by simp only [lam, div_eq_inv_mul])
  have hpt_U : (1 - t) • a + t • ((1 - r) • c + r • b) ∈ U :=
    hseg_lt r ⟨hr_pos.le, hr_lt⟩ ((mem_segment_unit_iff _ _ _).mpr ⟨t, ⟨ht_pos.le, ht_lt.le⟩, rfl⟩)
  exact hU_sub (hy_eq ▸ smul_mem_component_yfan hfan hU hpt_U hlam)

/-- Case A of the Master Lemma (Triangle Sweep): if `[a, c] ⊆ U`, `[c, b] ⊆ U`,
and `(a × b) · c ≠ 0`, then `[a, b] ⊆ U`. -/
theorem segment_subset_of_noncoplanar_wedge {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {a c b : V3} (ha : a ∈ U) (hac : segment ℝ a c ⊆ U) (hcb : segment ℝ c b ⊆ U)
    (hnc : dotV (crossV a b) c ≠ 0) :
    segment ℝ a b ⊆ U := by
  have hU_open : IsOpen U := isOpen_component_yfan hfan hU
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, rfl⟩ := hU
    exact connectedComponentIn_subset (yfan 0 V E) b0
  let x : ℝ → V3 := fun r => (1 - r) • c + r • b
  have hx_mem : ∀ r ∈ Set.Icc (0 : ℝ) 1, x r ∈ U := fun r hr =>
    hcb ⟨1 - r, r, by linarith [hr.2], hr.1, by ring, rfl⟩
  let T : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | ∀ r ∈ Set.Icc (0 : ℝ) s, segment ℝ a (x r) ⊆ U}
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, fun r hr => by
    rw [le_antisymm hr.2 hr.1]; simpa [x] using hac⟩
  have hT_ne : T.Nonempty := ⟨0, h0T⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ hs => hs.1.2⟩
  let sstar := sSup T
  have hs_le : sstar ≤ 1 := csSup_le hT_ne fun _ hs => hs.1.2
  have hs_ge : 0 ≤ sstar := le_csSup hT_bdd h0T
  have hF_cont : Continuous (fun p : ℝ × ℝ => (1 - p.2) • a + p.2 • x p.1) := by fun_prop
  have hs_pos : 0 < sstar := by
    obtain ⟨δ, hδ, htube⟩ := tube_Icc_of_isOpen hU_open (F := fun r t => (1 - t) • a + t • x r)
      hF_cont (s := 0) fun t ht =>
      hac ((mem_segment_unit_iff a c ((1 - t) • a + t • x 0)).mpr ⟨t, ht, by simp [x]⟩)
    let s1 := min (δ / 2) 1
    have hs1_pos : 0 < s1 := lt_min (half_pos hδ) zero_lt_one
    have hs1_T : s1 ∈ T := ⟨⟨hs1_pos.le, min_le_right _ _⟩, fun r hr y hy => by
      obtain ⟨t, ht, rfl⟩ := (mem_segment_unit_iff a (x r) y).mp hy
      have hdist : |r - 0| < δ := by
        rw [sub_zero, abs_of_nonneg hr.1]
        exact lt_of_le_of_lt hr.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
      exact htube r hdist t ht⟩
    exact lt_of_lt_of_le hs1_pos (le_csSup hT_bdd hs1_T)
  have hseg_lt : ∀ r ∈ Set.Ico (0 : ℝ) sstar, segment ℝ a (x r) ⊆ U := fun r hr =>
    let ⟨_, hs'T, hrs'⟩ := exists_lt_of_lt_csSup hT_ne hr.2
    hs'T.2 r ⟨hr.1, hrs'.le⟩
  have hseg_star : segment ℝ a (x sstar) ⊆ U := by
    obtain ⟨hn_ne, hγ_empty⟩ := wedge_arc_empty_side hfan hU hnc hs_pos hseg_lt
    let σ : ℝ := if 0 < dotV (crossV a b) c then 1 else -1
    let n : V3 := σ • crossV a (x sstar)
    let γ : ℝ → V3 := fun t => (1 - t) • a + t • x sstar
    have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by fun_prop
    have hγ_plane : ∀ t ∈ Set.Icc (0 : ℝ) 1, dotV n (γ t) = 0 := fun t _ => by
      simp only [n, γ, dotV_smul_left, dotV_add_right, dotV_smul_right,
        crossV_dot_self_left, crossV_dot_self_right]; ring
    have hγ_ne0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0 := fun t ht h0 => by
      have hcross_ne : crossV a (x sstar) ≠ 0 := fun h =>
        hn_ne (by dsimp only [x] at h; rw [h, smul_zero])
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [γ, sub_zero, one_smul, zero_smul, add_zero] at h0
        exact hcross_ne (by rw [h0]; ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1,
          crossV_apply2])
      · have hca := congrArg (crossV a) h0
        simp only [γ, crossV_add_right, crossV_smul_right, crossV_self, smul_zero, zero_add] at hca
        have hzero : crossV a 0 = 0 := by
          ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]
        rw [hzero] at hca
        exact hcross_ne ((smul_eq_zero.mp hca).resolve_left ht_pos.ne')
    have hγ_yfan := no_xfan_on_arc_with_empty_side hfan hcard h80 hn_ne hγ_cont hγ_plane
      hγ_ne0 (hU_sub (by simpa [γ] using ha))
      (hU_sub (by simpa [γ] using hx_mem sstar ⟨hs_ge, hs_le⟩)) hγ_empty
    have hseg_yfan : segment ℝ a (x sstar) ⊆ yfan 0 V E := fun _ hy => by
      obtain ⟨t, ht, hty⟩ := (mem_segment_unit_iff a (x sstar) _).mp hy
      rw [← hty]; exact hγ_yfan t ht
    obtain ⟨b0, _, hUb0⟩ := hU
    rw [← hUb0] at ha ⊢
    rw [connectedComponentIn_eq ha]
    exact (convex_segment a (x sstar)).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ a (x sstar)) hseg_yfan
  have hs_eq1 : sstar = 1 := by
    by_contra hne1
    have hs_lt1 : sstar < 1 := lt_of_le_of_ne hs_le hne1
    obtain ⟨δ, hδ, htube⟩ := tube_Icc_of_isOpen hU_open (F := fun r t => (1 - t) • a + t • x r)
      hF_cont (s := sstar) fun t ht =>
      hseg_star ((mem_segment_unit_iff a (x sstar) ((1 - t) • a + t • x sstar)).mpr ⟨t, ht, rfl⟩)
    let s2 := min (sstar + δ / 2) 1
    have hs2_gt : sstar < s2 := lt_min (by linarith) hs_lt1
    have hs2_T : s2 ∈ T := ⟨⟨hs_ge.trans hs2_gt.le, min_le_right _ _⟩, fun r hr => by
      by_cases hr_lt : r < sstar
      · exact hseg_lt r ⟨hr.1, hr_lt⟩
      · intro y hy
        obtain ⟨t, ht, rfl⟩ := (mem_segment_unit_iff a (x r) y).mp hy
        have hdist : |r - sstar| < δ := by
          rw [abs_of_nonneg (by linarith)]
          linarith [hr.2, min_le_left (sstar + δ / 2) 1, hδ]
        exact htube r hdist t ht⟩
    linarith [le_csSup hT_bdd hs2_T]
  simpa [x, hs_eq1] using hseg_star

private lemma semicircle_init_mem {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {a c : V3} (ha : a ∈ U) (hneg : -a ∈ U) (ha_norm : 0 < ‖a‖) (hcp_norm : 0 < ‖c - dotV c ((‖a‖)⁻¹
      • a) • ((‖a‖)⁻¹ • a)‖)
    (hac : segment ℝ a c ⊆ U) (hcna : segment ℝ c (-a) ⊆ U) :
    let e3 : V3 := (‖a‖)⁻¹ • a
    let αc : ℝ := dotV c e3
    let cperp : V3 := c - αc • e3
    let e1 : V3 := (‖cperp‖)⁻¹ • cperp
    ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • e1 ∈ U := by
  intro e3 αc cperp e1 t ht
  have hcp_ne : ‖cperp‖ ≠ 0 := hcp_norm.ne'
  have ha_expand : a = ‖a‖ • e3 := by
    dsimp only [e3]; rw [smul_smul, mul_inv_cancel₀ ha_norm.ne', one_smul]
  have hc_expand : c = αc • e3 + ‖cperp‖ • e1 := by
    conv_rhs => rhs; dsimp only [e1]; rw [smul_smul, mul_inv_cancel₀ hcp_ne, one_smul]
    dsimp only [cperp]; abel
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa [e3] using smul_mem_component_yfan hfan hU ha (inv_pos.mpr ha_norm)
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · simpa [e3, show (-1 : ℝ) • ((‖a‖)⁻¹ • a) = (‖a‖)⁻¹ • (-a) by simp] using
      smul_mem_component_yfan hfan hU hneg (inv_pos.mpr ha_norm)
  have hsin_pos : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht_pos) (mul_lt_of_lt_one_right Real.pi_pos
      ht_lt)
  let k2 : ℝ := Real.sin (Real.pi * t) / ‖cperp‖
  have hk2 : 0 < k2 := div_pos hsin_pos hcp_norm
  let rem : ℝ := Real.cos (Real.pi * t) - k2 * αc
  by_cases hrem : 0 ≤ rem
  · let k1 : ℝ := rem / ‖a‖
    have hk1 : 0 ≤ k1 := div_nonneg hrem ha_norm.le
    have hsum : 0 < k1 + k2 := by linarith
    have hpt : (k1 / (k1 + k2)) • a + (k2 / (k1 + k2)) • c ∈ U :=
      hac ⟨k1 / (k1 + k2), k2 / (k1 + k2), div_nonneg hk1 hsum.le, div_nonneg hk2.le hsum.le,
        by field_simp, rfl⟩
    have hsc : Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • e1 =
        (k1 + k2) • ((k1 / (k1 + k2)) • a + (k2 / (k1 + k2)) • c) := by
      have h1 : k1 * ‖a‖ + k2 * αc = Real.cos (Real.pi * t) := by
        simp only [k1, rem]
        field_simp
        ring
      have h2 : k2 * ‖cperp‖ = Real.sin (Real.pi * t) := by
        simp only [k2]; exact div_mul_cancel₀ _ hcp_ne
      rw [smul_add]
      conv_rhs => rw [smul_smul, smul_smul, mul_div_cancel₀ _ hsum.ne', mul_div_cancel₀ _ hsum.ne']
      rw [ha_expand, hc_expand, ← h1, ← h2]; module
    exact hsc ▸ smul_mem_component_yfan hfan hU hpt hsum
  · push Not at hrem
    let k1 : ℝ := (-rem) / ‖a‖
    have hk1 : 0 < k1 := div_pos (by linarith) ha_norm
    have hsum : 0 < k2 + k1 := add_pos hk2 hk1
    have hpt : (k2 / (k2 + k1)) • c + (k1 / (k2 + k1)) • (-a) ∈ U :=
      hcna ⟨k2 / (k2 + k1), k1 / (k2 + k1), div_nonneg hk2.le hsum.le, div_nonneg hk1.le hsum.le,
        by field_simp, rfl⟩
    have hsc : Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • e1 =
        (k2 + k1) • ((k2 / (k2 + k1)) • c + (k1 / (k2 + k1)) • (-a)) := by
      have h1 : k2 * αc - k1 * ‖a‖ = Real.cos (Real.pi * t) := by
        simp only [k1, rem]
        field_simp
        ring
      have h2 : k2 * ‖cperp‖ = Real.sin (Real.pi * t) := by
        simp only [k2]; exact div_mul_cancel₀ _ hcp_ne
      rw [smul_add]
      conv_rhs => rw [smul_smul, smul_smul, mul_div_cancel₀ _ hsum.ne', mul_div_cancel₀ _ hsum.ne']
      rw [ha_expand, hc_expand, ← h1, ← h2]; module
    exact hsc ▸ smul_mem_component_yfan hfan hU hpt hsum

private lemma semicircle_empty_side {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {e1 e2 e3 : V3} (hon : Orthonormal3 e1 e2 e3)
    {θstar : ℝ} (hθ_pos : 0 < θstar)
    (hΓ_lt : ∀ φ ∈ Set.Ico (0 : ℝ) θstar, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Real.cos (Real.pi * t) • e3 +
        Real.sin (Real.pi * t) • (Real.cos φ • e1 + Real.sin φ • e2)) ∈ U) :
    let uθ : V3 := Real.cos θstar • e1 + Real.sin θstar • e2
    let n : V3 := Real.sin θstar • e1 - Real.cos θstar • e2
    ∀ t0 ∈ Set.Ioo (0 : ℝ) 1, ∃ W : Set V3, IsOpen W ∧
      (Real.cos (Real.pi * t0) • e3 + Real.sin (Real.pi * t0) • uθ) ∈ W ∧
      ∀ y ∈ W, 0 < dotV n y → y ∈ yfan 0 V E := by
  intro uθ n t0 ht0
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, rfl⟩ := hU
    exact connectedComponentIn_subset (yfan 0 V E) b0
  have de1 : dotV e1 e1 = 1 := by rw [← dotV_eq_dotProduct]; exact hon.1
  have de2 : dotV e2 e2 = 1 := by rw [← dotV_eq_dotProduct]; exact hon.2.1
  have de12 : dotV e1 e2 = 0 := by rw [← dotV_eq_dotProduct]; exact hon.2.2.2.1
  have de13 : dotV e1 e3 = 0 := by rw [← dotV_eq_dotProduct]; exact hon.2.2.2.2.1
  have de23 : dotV e2 e3 = 0 := by rw [← dotV_eq_dotProduct]; exact hon.2.2.2.2.2.1
  have de21 : dotV e2 e1 = 0 := by rw [dotV_comm]; exact de12
  have hduθ : dotV uθ uθ = 1 := by
    simp only [uθ, dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right, de1, de2, de12,
      de21]
    linear_combination Real.sin_sq_add_cos_sq θstar
  have hduθ3 : dotV uθ e3 = 0 := by simp only [uθ, dotV_add_left, dotV_smul_left, de13, de23]; ring
  have hdn3 : dotV n e3 = 0 := by simp only [n, dotV_sub_left, dotV_smul_left, de13, de23]; ring
  have hdnuθ : dotV n uθ = 0 := by
    simp only [n, uθ, dotV_sub_left, dotV_add_right, dotV_smul_left, dotV_smul_right, de1, de2,
      de12, de21]
    ring
  let κ : ℝ := Real.tan (min (θstar / 2) (Real.pi / 4))
  have hα_pos : 0 < min (θstar / 2) (Real.pi / 4) := lt_min (half_pos hθ_pos) (by positivity)
  have hα_lt : min (θstar / 2) (Real.pi / 4) < Real.pi / 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hκ_pos : 0 < κ := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  let W : Set V3 := {y : V3 | 0 < dotV uθ y ∧ dotV n y < dotV uθ y * κ}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const (dotV_continuous_right uθ)).inter
      (isOpen_lt (dotV_continuous_right n) ((dotV_continuous_right uθ).mul continuous_const))
  have hsin0 : 0 < Real.sin (Real.pi * t0) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0.1) (mul_lt_of_lt_one_right Real.pi_pos
      ht0.2)
  have hduθ_γ : dotV uθ (Real.cos (Real.pi * t0) • e3 + Real.sin (Real.pi * t0) • uθ) =
      Real.sin (Real.pi * t0) := by
    rw [dotV_add_right, dotV_smul_right, dotV_smul_right, hduθ3, hduθ]; ring
  have hdn_γ : dotV n (Real.cos (Real.pi * t0) • e3 + Real.sin (Real.pi * t0) • uθ) = 0 := by
    rw [dotV_add_right, dotV_smul_right, dotV_smul_right, hdn3, hdnuθ]; ring
  refine ⟨W, hW_open, ⟨by rw [hduθ_γ]; exact hsin0,
    by rw [hdn_γ, hduθ_γ]; exact mul_pos hsin0 hκ_pos⟩, fun y ⟨hβ_pos, hγ_lt⟩ hγ_pos => ?_⟩
  let α := dotV e3 y
  let β := dotV uθ y
  let g := dotV n y
  have hy_expand : y = α • e3 + β • uθ + g • n := by
    have h123 := unit_expand_3 hon y
    have hβ_eq : β = Real.cos θstar * dotV e1 y + Real.sin θstar * dotV e2 y := by
      simp only [β, uθ, dotV_add_left, dotV_smul_left]
    have hg_eq : g = Real.sin θstar * dotV e1 y - Real.cos θstar * dotV e2 y := by
      simp only [g, n, dotV_sub_left, dotV_smul_left]
    have hcs := Real.sin_sq_add_cos_sq θstar
    have hcomb : (Real.cos θstar * dotV e1 y + Real.sin θstar * dotV e2 y) * Real.cos θstar +
        (Real.sin θstar * dotV e1 y - Real.cos θstar * dotV e2 y) * Real.sin θstar = dotV e1 y := by
      calc _ = (Real.sin θstar ^ 2 + Real.cos θstar ^ 2) * dotV e1 y := by ring
        _ = dotV e1 y := by rw [hcs, one_mul]
    have hcomb2 : (Real.cos θstar * dotV e1 y + Real.sin θstar * dotV e2 y) * Real.sin θstar -
        (Real.sin θstar * dotV e1 y - Real.cos θstar * dotV e2 y) * Real.cos θstar = dotV e2 y := by
      calc _ = (Real.sin θstar ^ 2 + Real.cos θstar ^ 2) * dotV e2 y := by ring
        _ = dotV e2 y := by rw [hcs, one_mul]
    conv_lhs => rw [h123, ← hcomb, ← hcomb2]
    simp only [uθ, n, hβ_eq, hg_eq, α]; module
  let ψ : ℝ := Real.arctan (g / β)
  have hψ_pos : 0 < ψ := Real.arctan_pos.mpr (div_pos hγ_pos hβ_pos)
  have hψ_lt : ψ < θstar := by
    have hdiv : g / β < κ := (div_lt_iff₀ hβ_pos).mpr (by simpa [mul_comm] using hγ_lt)
    have hlt1 : ψ < min (θstar / 2) (Real.pi / 4) := by
      rw [← Real.arctan_tan (by linarith) hα_lt]
      exact Real.arctan_strictMono hdiv
    exact lt_of_lt_of_le hlt1 (le_trans (min_le_left _ _) (by linarith))
  let φ : ℝ := θstar - ψ
  have hφ_mem : φ ∈ Set.Ico (0 : ℝ) θstar := ⟨by linarith, by linarith⟩
  let ρ : ℝ := Real.sqrt (β ^ 2 + g ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  let r : ℝ := Real.sqrt (α ^ 2 + ρ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = α ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_sq : ρ ^ 2 = β ^ 2 + g ^ 2 := Real.sq_sqrt (by positivity)
  have hα_bd : |α / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
    have : |α| ^ 2 ≤ r ^ 2 := by rw [sq_abs, hr_sq]; linarith only [sq_nonneg ρ]
    exact (sq_le_sq₀ (abs_nonneg α) hr_pos.le).mp this
  let t : ℝ := Real.arccos (α / r) / Real.pi
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le, (div_le_one Real.pi_pos).mpr
      (Real.arccos_le_pi _)⟩
  have hcos_t : Real.cos (Real.pi * t) = α / r := by
    rw [show Real.pi * t = Real.arccos (α / r) by simp only [t]; field_simp]
    exact Real.cos_arccos (neg_le_of_abs_le hα_bd) (le_of_abs_le hα_bd)
  have hsin_t : Real.sin (Real.pi * t) = ρ / r := by
    rw [show Real.pi * t = Real.arccos (α / r) by simp only [t]; field_simp, Real.sin_arccos,
      show 1 - (α / r) ^ 2 = (ρ / r) ^ 2 by field_simp; linarith only [hr_sq],
      Real.sqrt_sq (div_pos hρ_pos hr_pos).le]
  have h1gβ : 1 + (g / β) ^ 2 = (ρ / β) ^ 2 := by
    rw [div_pow, div_pow, one_add_div (pow_ne_zero 2 hβ_pos.ne'), hρ_sq]
  have hcos_ψ : Real.cos ψ = β / ρ := by
    rw [Real.cos_arctan, h1gβ, Real.sqrt_sq (div_pos hρ_pos hβ_pos).le]
    dsimp only [β]; field_simp
  have hsin_ψ : Real.sin ψ = g / ρ := by
    rw [Real.sin_arctan, h1gβ, Real.sqrt_sq (div_pos hρ_pos hβ_pos).le]
    dsimp only [β, g]; field_simp
  have hrot : Real.cos φ • e1 + Real.sin φ • e2 = (β / ρ) • uθ + (g / ρ) • n := by
    simp only [φ, Real.cos_sub, Real.sin_sub, hcos_ψ, hsin_ψ, uθ, n]; module
  have hy_Γ : y = r • (Real.cos (Real.pi * t) • e3 +
      Real.sin (Real.pi * t) • (Real.cos φ • e1 + Real.sin φ • e2)) := by
    rw [hy_expand, hcos_t, hsin_t, hrot]
    conv_rhs =>
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hr_pos.ne', mul_div_cancel₀ _
        hr_pos.ne',
        smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hρ_pos.ne', mul_div_cancel₀ _ hρ_pos.ne']
    abel
  exact hU_sub (hy_Γ ▸ smul_mem_component_yfan hfan hU (hΓ_lt φ hφ_mem t ht_mem) hr_pos)

private theorem semicircleSweep_covers_unitSphere {e1 e2 e3 vhat : V3}
    (hon : Orthonormal3 e1 e2 e3) (hvhat_norm1 : dotV vhat vhat = 1)
    (de1 : dotV e1 e1 = 1) (de2 : dotV e2 e2 = 1) (de3 : dotV e3 e3 = 1)
    (de12 : dotV e1 e2 = 0) (de13 : dotV e1 e3 = 0) (de23 : dotV e2 e3 = 0) :
    ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∃ t ∈ Set.Icc (0 : ℝ) 1,
      vhat = Real.cos (Real.pi * t) • e3 +
        Real.sin (Real.pi * t) • (Real.cos φ • e1 + Real.sin φ • e2) := by
  let Γ : ℝ → ℝ → V3 := fun φ t =>
    Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • (Real.cos φ • e1 + Real.sin φ • e2)
  have de31 : dotV e3 e1 = 0 := by rw [dotV_comm]; exact de13
  have hvhat_exp := unit_expand_3 hon vhat
  let c1 := dotV e1 vhat
  let c2 := dotV e2 vhat
  let c3 := dotV e3 vhat
  have hsum_sq : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1 := by
    have h := hvhat_norm1
    conv_lhs at h => rw [hvhat_exp]
    simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      de1, de2, de3, de12, dotV_comm e2 e1, de13, de31, de23, dotV_comm e3 e2] at h
    linear_combination h
  have hc3_bd : |c3| ≤ 1 := by
    have hc3sq : c3 ^ 2 ≤ 1 ^ 2 := by linarith only [hsum_sq, sq_nonneg c1, sq_nonneg c2]
    simpa [abs_one] using (sq_le_sq.mp hc3sq)
  let t : ℝ := Real.arccos c3 / Real.pi
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le, (div_le_one Real.pi_pos).mpr
      (Real.arccos_le_pi _)⟩
  have hcos_t : Real.cos (Real.pi * t) = c3 := by
    rw [show Real.pi * t = Real.arccos c3 by simp only [t]; field_simp]
    exact Real.cos_arccos (neg_le_of_abs_le hc3_bd) (le_of_abs_le hc3_bd)
  have hsin_t : Real.sin (Real.pi * t) = Real.sqrt (c1 ^ 2 + c2 ^ 2) := by
    rw [show Real.pi * t = Real.arccos c3 by simp only [t]; field_simp, Real.sin_arccos]
    congr 1; linarith
  by_cases hρ0 : c1 ^ 2 + c2 ^ 2 = 0
  · have hc1 : c1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [hρ0, sq_nonneg c2])
    (sq_nonneg c1))
    have hc2 : c2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [hρ0, sq_nonneg c1])
      (sq_nonneg c2))
    have hvhat_eq : vhat = Γ 0 t := by
      change vhat = c1 • e1 + c2 • e2 + c3 • e3 at hvhat_exp
      rw [hvhat_exp, hc1, hc2, zero_smul, zero_smul, add_zero, zero_add]
      simp only [Γ, hcos_t, hsin_t, hρ0, Real.sqrt_zero, zero_smul, add_zero]
    exact ⟨0, ⟨le_rfl, (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).le⟩,
      t, ht_mem, hvhat_eq⟩
  · have hρ_pos : 0 < Real.sqrt (c1 ^ 2 + c2 ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hρ0))
    let z : ℂ := ⟨c1, c2⟩
    have hz_ne : z ≠ 0 := fun h => hρ0 (by
      have h1 : c1 = 0 := congrArg Complex.re h
      have h2 : c2 = 0 := congrArg Complex.im h
      simp [h1, h2])
    let φ0 : ℝ := Complex.arg z
    let φ : ℝ := if 0 ≤ φ0 then φ0 else φ0 + 2 * Real.pi
    have hφ_mem : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hlb := Complex.neg_pi_lt_arg z
      have hub := Complex.arg_le_pi z
      by_cases h0 : 0 ≤ φ0
      · simp only [φ, h0, ↓reduceIte]; exact ⟨h0, by linarith [Real.pi_pos]⟩
      · simp only [φ, h0, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
    have hnorm_z : ‖z‖ = Real.sqrt (c1 ^ 2 + c2 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
    have hcos_φ : Real.cos φ = c1 / Real.sqrt (c1 ^ 2 + c2 ^ 2) := by
      have h := Complex.cos_arg hz_ne
      rw [hnorm_z] at h
      by_cases h0 : 0 ≤ φ0
      · simp only [φ, h0, ↓reduceIte]; exact h
      · simp only [φ, h0, ↓reduceIte, Real.cos_add_two_pi]; exact h
    have hsin_φ : Real.sin φ = c2 / Real.sqrt (c1 ^ 2 + c2 ^ 2) := by
      have h := Complex.sin_arg z
      rw [hnorm_z] at h
      by_cases h0 : 0 ≤ φ0
      · simp only [φ, h0, ↓reduceIte]; exact h
      · simp only [φ, h0, ↓reduceIte, Real.sin_add_two_pi]; exact h
    have hvhat_eq : vhat = Γ φ t := by
      rw [hvhat_exp]
      simp only [Γ, hcos_t, hsin_t, hcos_φ, hsin_φ, smul_add, smul_smul,
        mul_div_cancel₀ _ hρ_pos.ne']
      abel
    exact ⟨φ, hφ_mem, t, ht_mem, hvhat_eq⟩

/-- Subcase B3 of the Master Lemma (Semicircle Sweep): a connected component `U` of `yfan`
cannot contain a point `a` and its antipode `-a` joined via a non-collinear midpoint `c`. -/
theorem not_neg_mem_of_two_segments {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {a c : V3} (ha : a ∈ U) (hneg : -a ∈ U)
    (hac : segment ℝ a c ⊆ U) (hcna : segment ℝ c (-a) ⊆ U)
    (hnc : ¬ Collinear3 0 a c) : False := by
  have hU_open : IsOpen U := isOpen_component_yfan hfan hU
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, rfl⟩ := hU
    exact connectedComponentIn_subset (yfan 0 V E) b0
  have ha0 : a ≠ 0 := ne_zero_of_mem_yfan hfan hcard (hU_sub ha)
  have ha_norm : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  let e3 : V3 := (‖a‖)⁻¹ • a
  have de3 : dotV e3 e3 = 1 := by
    rw [dotV_smul_left, dotV_smul_right, dotV_self_eq_norm_sq]; field_simp
  let αc : ℝ := dotV c e3
  let cperp : V3 := c - αc • e3
  have hcperp0 : cperp ≠ 0 := fun h0 => by
    apply hnc
    rw [collinear3_iff_smul ha0]
    refine ⟨αc * (‖a‖)⁻¹, ?_⟩
    simp only [sub_zero, sub_eq_zero.mp h0, e3, smul_smul]
  have hcp_norm : 0 < ‖cperp‖ := norm_pos_iff.mpr hcperp0
  let e1 : V3 := (‖cperp‖)⁻¹ • cperp
  let e2 : V3 := crossV e3 e1
  have de1 : dotV e1 e1 = 1 := by
    rw [dotV_smul_left, dotV_smul_right, dotV_self_eq_norm_sq]; field_simp
  have de13 : dotV e1 e3 = 0 := by
    simp only [e1, cperp, dotV_smul_left, dotV_sub_left, de3, αc]; ring
  have de31 : dotV e3 e1 = 0 := by rw [dotV_comm]; exact de13
  have de2 : dotV e2 e2 = 1 := by
    simp only [e2, crossV_dot_lagrange, de3, de1, de31, de13]; ring
  have de12 : dotV e1 e2 = 0 := by
    simp only [e2, dotV_comm e1 (crossV e3 e1), crossV_dot_self_right]
  have de23 : dotV e2 e3 = 0 := by simp only [e2, crossV_dot_self_left]
  have hon : Orthonormal3 e1 e2 e3 :=
    crossV_eq_of_on3 de1 de2 de3 de12 de13 de23 (by rw [crossV_anticomm e1 e3])
  let Γ : ℝ → ℝ → V3 := fun θ t =>
    Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • (Real.cos θ • e1 + Real.sin θ • e2)
  have hΓ_cont : Continuous (fun p : ℝ × ℝ => Γ p.1 p.2) := by fun_prop
  have hΓ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ 0 t ∈ U := fun t ht => by
    simpa [Γ] using semicircle_init_mem hfan hU ha hneg ha_norm hcp_norm hac hcna t ht
  let Θ : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
    ∀ φ ∈ Set.Icc (0 : ℝ) θ, ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ φ t ∈ U}
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h0Θ : (0 : ℝ) ∈ Θ := ⟨⟨le_rfl, h2pi_pos.le⟩, fun φ hφ t ht => by
    rw [le_antisymm hφ.2 hφ.1]; exact hΓ0 t ht⟩
  have hΘ_ne : Θ.Nonempty := ⟨0, h0Θ⟩
  have hΘ_bdd : BddAbove Θ := ⟨2 * Real.pi, fun _ h => h.1.2⟩
  let θstar := sSup Θ
  have hθ_le : θstar ≤ 2 * Real.pi := csSup_le hΘ_ne fun _ h => h.1.2
  have hθ_ge : 0 ≤ θstar := le_csSup hΘ_bdd h0Θ
  have hθ_pos : 0 < θstar := by
    obtain ⟨δ, hδ, htube⟩ := tube_Icc_of_isOpen hU_open hΓ_cont (s := 0) hΓ0
    let θ1 := min (δ / 2) (2 * Real.pi)
    have hθ1_pos : 0 < θ1 := lt_min (half_pos hδ) h2pi_pos
    have hθ1_Θ : θ1 ∈ Θ := ⟨⟨hθ1_pos.le, min_le_right _ _⟩, fun φ hφ t ht =>
      htube φ (by
        rw [sub_zero, abs_of_nonneg hφ.1]
        exact lt_of_le_of_lt hφ.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))) t ht⟩
    exact lt_of_lt_of_le hθ1_pos (le_csSup hΘ_bdd hθ1_Θ)
  have hΓ_lt : ∀ φ ∈ Set.Ico (0 : ℝ) θstar, ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ φ t ∈ U :=
    fun φ hφ t ht =>
      let ⟨_, hθ'Θ, hφθ'⟩ := exists_lt_of_lt_csSup hΘ_ne hφ.2
      hθ'Θ.2 φ ⟨hφ.1, hφθ'.le⟩ t ht
  have hΓ_star : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ θstar t ∈ U := by
    let uθ : V3 := Real.cos θstar • e1 + Real.sin θstar • e2
    let n : V3 := Real.sin θstar • e1 - Real.cos θstar • e2
    have hduθ : dotV uθ uθ = 1 := by
      simp only [uθ, dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
        de1, de2, de12, dotV_comm e2 e1]
      linear_combination Real.sin_sq_add_cos_sq θstar
    have hdn : dotV n n = 1 := by
      simp only [n, dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
        de1, de2, de12, dotV_comm e2 e1]
      linear_combination Real.sin_sq_add_cos_sq θstar
    have hdn_ne : n ≠ 0 := fun h => by rw [h, dotV_zero_left] at hdn; norm_num at hdn
    have hduθ3 : dotV uθ e3 = 0 := by
      simp only [uθ, dotV_add_left, dotV_smul_left, de13, de23]
      ring
    have hdn3 : dotV n e3 = 0 := by simp only [n, dotV_sub_left, dotV_smul_left, de13, de23]; ring
    have hdnuθ : dotV n uθ = 0 := by
      simp only [n, uθ, dotV_sub_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
        de1, de2, de12, dotV_comm e2 e1]; ring
    have hγ_cont : ContinuousOn (Γ θstar) (Set.Icc 0 1) := by fun_prop
    have hγ_plane : ∀ t ∈ Set.Icc (0 : ℝ) 1, dotV n (Γ θstar t) = 0 := fun t _ => by
      have h : dotV n (Γ θstar t) = Real.cos (Real.pi * t) * dotV n e3 +
          Real.sin (Real.pi * t) * dotV n uθ := by
        change dotV n (Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • uθ) = _
        rw [dotV_add_right, dotV_smul_right (b := e3), dotV_smul_right (b := uθ)]
      rw [h, hdn3, hdnuθ]; ring
    have hγ_ne0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ θstar t ≠ 0 := fun t _ h0 => by
      have hd : dotV (Γ θstar t) (Γ θstar t) = 1 := by
        have hd_eq : dotV (Γ θstar t) (Γ θstar t) =
            (Real.cos (Real.pi * t)) ^ 2 * dotV e3 e3 +
            2 * Real.cos (Real.pi * t) * Real.sin (Real.pi * t) * dotV uθ e3 +
            (Real.sin (Real.pi * t)) ^ 2 * dotV uθ uθ := by
          change dotV (Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • uθ)
            (Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • uθ) = _
          rw [dotV_add_left, dotV_add_right, dotV_add_right,
            dotV_smul_left (a := e3), dotV_smul_right (b := e3),
            dotV_smul_left (a := e3), dotV_smul_right (b := uθ),
            dotV_smul_left (a := uθ), dotV_smul_right (b := e3),
            dotV_smul_left (a := uθ), dotV_smul_right (b := uθ), dotV_comm e3 uθ]
          ring
        rw [hd_eq, de3, hduθ, hduθ3]
        linear_combination Real.sin_sq_add_cos_sq (Real.pi * t)
      rw [h0, dotV_zero_left] at hd; norm_num at hd
    have hγ0_mem : Γ θstar 0 ∈ yfan 0 V E :=
      hU_sub (by simpa [Γ, e3] using smul_mem_component_yfan hfan hU ha (inv_pos.mpr ha_norm))
    have hγ1_mem : Γ θstar 1 ∈ yfan 0 V E :=
      hU_sub (by
        simpa [Γ, e3, show (-1 : ℝ) • ((‖a‖)⁻¹ • a) = (‖a‖)⁻¹ • (-a) by simp] using
          smul_mem_component_yfan hfan hU hneg (inv_pos.mpr ha_norm))
    have hγ_empty := semicircle_empty_side hfan hU hon hθ_pos hΓ_lt
    have hγ_yfan := no_xfan_on_arc_with_empty_side hfan hcard h80 hdn_ne hγ_cont hγ_plane
      hγ_ne0 hγ0_mem hγ1_mem hγ_empty
    have h0U_mem : Γ θstar 0 ∈ U := by
      simpa [Γ, e3] using smul_mem_component_yfan hfan hU ha (inv_pos.mpr ha_norm)
    obtain ⟨b0, _, hUb0⟩ := hU
    rw [← hUb0] at h0U_mem ⊢
    rw [connectedComponentIn_eq h0U_mem]
    intro t ht
    exact ((convex_Icc (0 : ℝ) 1).isPreconnected.image _ hγ_cont).subset_connectedComponentIn
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hγ_yfan s hs)
      ⟨t, ht, rfl⟩
  have hθ_eq : θstar = 2 * Real.pi := by
    by_contra hne
    have hlt : θstar < 2 * Real.pi := lt_of_le_of_ne hθ_le hne
    obtain ⟨δ, hδ, htube⟩ := tube_Icc_of_isOpen hU_open hΓ_cont (s := θstar) hΓ_star
    let θ2 := min (θstar + δ / 2) (2 * Real.pi)
    have hθ2_gt : θstar < θ2 := lt_min (by linarith) hlt
    have hθ2_Θ : θ2 ∈ Θ := ⟨⟨hθ_ge.trans hθ2_gt.le, min_le_right _ _⟩, fun φ hφ t ht =>
      if hφ_lt : φ < θstar then hΓ_lt φ ⟨hφ.1, hφ_lt⟩ t ht
      else htube φ (by
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hφ_lt))]
        have hupper : θ2 ≤ θstar + δ / 2 := min_le_left _ _
        linarith only [hφ.2, hupper, hδ]) t ht⟩
    linarith [le_csSup hΘ_bdd hθ2_Θ]
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hfan.2.2.1.2
  have hv0 : v ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv)
  have hfin_v : (setOfEdge v V E).Finite := remark_finite_fan1 v V E hfan.2.2.1.1
  obtain ⟨w, hw⟩ := (Set.ncard_pos hfin_v).mp (by have := hcard v hv; omega)
  have he : {v, w} ∈ E := (properties_of_setOfEdge_fan 0 V E v w hfan).mpr hw
  have hv_xfan : v ∈ xfan 0 V E :=
    ⟨{v, w}, he, (mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 _ he)).mpr ⟨1, 0, zero_le_one, le_rfl, by
      simp⟩⟩
  let vhat : V3 := (‖v‖)⁻¹ • v
  have hvhat_xfan : vhat ∈ xfan 0 V E :=
    smul_mem_xfan hfan hv_xfan (inv_pos.mpr (norm_pos_iff.mpr hv0)).le
  have hvhat_norm1 : dotV vhat vhat = 1 := by
    rw [dotV_smul_left, dotV_smul_right, dotV_self_eq_norm_sq]
    have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    field_simp
  obtain ⟨φ, hφ_mem, t, ht_mem, hvhat_eq⟩ :=
    semicircleSweep_covers_unitSphere hon hvhat_norm1 de1 de2 de3 de12 de13 de23
  have hΓ_mem : Γ φ t ∈ U := by
    rcases eq_or_lt_of_le hφ_mem.2 with hφ_eq | hlt
    · rw [hφ_eq, ← hθ_eq]
      exact hΓ_star t ht_mem
    · exact hΓ_lt φ ⟨hφ_mem.1, hθ_eq.symm ▸ hlt⟩ t ht_mem
  exact (hU_sub (hvhat_eq ▸ hΓ_mem)).2 hvhat_xfan

/-- Two-segment shortcut lemma: if `[a, c] ⊆ U` and `[c, b] ⊆ U` in a component `U` of `yfan`,
then `[a, b] ⊆ U` (covers all four cases: non-coplanar, coplanar non-collinear, ray, antipodal). -/
theorem segment_subset_of_two_segments {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {a c b : V3} (ha : a ∈ U) (_hc : c ∈ U) (hb : b ∈ U)
    (hac : segment ℝ a c ⊆ U) (hcb : segment ℝ c b ⊆ U) :
    segment ℝ a b ⊆ U := by
  have hU_open : IsOpen U := isOpen_component_yfan hfan hU
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, rfl⟩ := hU
    exact connectedComponentIn_subset (yfan 0 V E) b0
  by_cases hnc : dotV (crossV a b) c ≠ 0
  · exact segment_subset_of_noncoplanar_wedge hfan hcard h80 hU ha hac hcb hnc
  push Not at hnc
  by_cases hab_cross : crossV a b ≠ 0
  · obtain ⟨δ1, hδ1, ht1⟩ := segment_subset_of_tube hU_open a c (crossV a b) hac
    obtain ⟨δ2, hδ2, ht2⟩ := segment_subset_of_tube_left hU_open c b (crossV a b) hcb
    let ε : ℝ := min (δ1 / 2) (δ2 / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ1) (half_pos hδ2)
    let c' : V3 := c + ε • crossV a b
    have hnc' : dotV (crossV a b) c' ≠ 0 := by
      simp only [c', dotV_add_right, dotV_smul_right, hnc, zero_add]
      exact (mul_pos hε_pos (dotV_self_pos hab_cross)).ne'
    exact segment_subset_of_noncoplanar_wedge hfan hcard h80 hU ha
      (ht1 ε (by rw [abs_of_pos hε_pos]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ1)))
      (ht2 ε (by rw [abs_of_pos hε_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self
        hδ2)))
      hnc'
  · push Not at hab_cross
    have ha0 : a ≠ 0 := ne_zero_of_mem_yfan hfan hcard (hU_sub ha)
    have hb0 : b ≠ 0 := ne_zero_of_mem_yfan hfan hcard (hU_sub hb)
    obtain ⟨lam, hlam_eq⟩ := crossV_eq_zero_of_ne_zero ha0 hab_cross
    have hlam_ne : lam ≠ 0 := fun h => hb0 (by simp [hlam_eq, h])
    rcases lt_or_gt_of_ne hlam_ne with hlam_neg | hlam_pos
    · have hneg_a : -a ∈ U := by
        have h : -a = (-lam)⁻¹ • b := by
          rw [hlam_eq, smul_smul, show (-lam)⁻¹ * lam = -1 by field_simp, neg_one_smul]
        exact h ▸ smul_mem_component_yfan hfan hU hb (inv_pos.mpr (neg_pos.mpr hlam_neg))
      have hcna : segment ℝ c (-a) ⊆ U := by
        rintro y ⟨s, t, hs, ht, hst, rfl⟩
        have hpos_den : 0 < s + t * (-lam)⁻¹ := by
          have hinv : 0 < (-lam)⁻¹ := inv_pos.mpr (neg_pos.mpr hlam_neg)
          rcases eq_or_lt_of_le ht with rfl | ht_pos
          · linarith only [hst]
          · exact add_pos_of_nonneg_of_pos hs (mul_pos ht_pos hinv)
        have hpt : (s / (s + t * (-lam)⁻¹)) • c + ((t * (-lam)⁻¹) / (s + t * (-lam)⁻¹)) • b ∈ U :=
          hcb ⟨s / (s + t * (-lam)⁻¹), (t * (-lam)⁻¹) / (s + t * (-lam)⁻¹),
            div_nonneg hs hpos_den.le,
            div_nonneg (mul_nonneg ht (inv_pos.mpr (neg_pos.mpr hlam_neg)).le) hpos_den.le,
            by rw [← add_div, div_self hpos_den.ne'], rfl⟩
        have hy_eq : s • c + t • (-a) =
            (s + t * (-lam)⁻¹) • ((s / (s + t * (-lam)⁻¹)) • c +
              ((t * (-lam)⁻¹) / (s + t * (-lam)⁻¹)) • b) := by
          rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ hpos_den.ne', mul_div_cancel₀ _ hpos_den.ne', hlam_eq, smul_smul,
            show t * (-lam)⁻¹ * lam = -t by field_simp, smul_neg, neg_smul]
        exact hy_eq ▸ smul_mem_component_yfan hfan hU hpt hpos_den
      by_cases hca : ¬ Collinear3 0 a c
      · exact absurd (not_neg_mem_of_two_segments hfan hcard h80 hU ha hneg_a hac hcna hca) id
      · push Not at hca
        obtain ⟨e1, _, e3, hon, halign⟩ := exists_on3_eq_smul (a - 0) (by simpa using ha0)
        have he1_nc : ¬ Collinear3 0 a e1 := fun hcol1 => by
          obtain ⟨k, hk⟩ := (collinear3_iff_smul ha0).mp hcol1
          simp only [sub_zero] at hk halign
          have h13 : dotV e1 e3 = 0 := by rw [← dotV_eq_dotProduct]; exact hon.2.2.2.2.1
          have h11 : dotV e1 e1 = 1 := by rw [← dotV_eq_dotProduct]; exact hon.1
          have hd := congrArg (dotV e1) hk
          rw [h11, halign, smul_smul, dotV_smul_right, h13, mul_zero] at hd
          norm_num at hd
        obtain ⟨δ1, hδ1, ht1⟩ := segment_subset_of_tube hU_open a c e1 hac
        obtain ⟨δ2, hδ2, ht2⟩ := segment_subset_of_tube_left hU_open c (-a) e1 hcna
        let ε : ℝ := min (δ1 / 2) (δ2 / 2)
        have hε_pos : 0 < ε := lt_min (half_pos hδ1) (half_pos hδ2)
        let c' : V3 := c + ε • e1
        have hca' : ¬ Collinear3 0 a c' := fun hcol' => by
          obtain ⟨k1, hk1⟩ := (collinear3_iff_smul ha0).mp hca
          obtain ⟨k2, hk2⟩ := (collinear3_iff_smul ha0).mp hcol'
          simp only [sub_zero, c'] at hk1 hk2
          apply he1_nc
          rw [collinear3_iff_smul ha0]
          refine ⟨(k2 - k1) / ε, ?_⟩
          simp only [sub_zero]
          have hdiff : ε • e1 = (k2 - k1) • a := by
            calc ε • e1 = (c + ε • e1) - c := by abel
              _ = k2 • a - k1 • a := by rw [hk2, hk1]
              _ = (k2 - k1) • a := by module
          have hinv := congrArg (ε⁻¹ • ·) hdiff
          simp only [smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul] at hinv
          exact hinv.trans (by rw [div_eq_inv_mul])
        exact absurd (not_neg_mem_of_two_segments hfan hcard h80 hU ha hneg_a
          (ht1 ε (by rw [abs_of_pos hε_pos]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self
            hδ1)))
          (ht2 ε (by rw [abs_of_pos hε_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self
            hδ2)))
          hca') id
    · rintro y ⟨s, t, hs, ht, hst, rfl⟩
      rw [hlam_eq, smul_smul, ← add_smul]
      have hpos : 0 < s + t * lam := by
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · linarith only [hst]
        · exact add_pos_of_nonneg_of_pos hs (mul_pos ht_pos hlam_pos)
      exact smul_mem_component_yfan hfan hU ha hpos

/-- **THE MASTER LEMMA (B5 Core Breakthrough)**:
For any fully-surrounded fan `(V, E)`, every connected component `U` of `yfan 0 V E` is CONVEX!
Proved directly via polygonal path shortening + triangle sweep + semicircle sweep —
ZERO Jordan Curve Theorem, ZERO `Planarity*`, ZERO `Conforming*`, ZERO `FANADD`! -/
theorem isConvex_component_yfan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E) :
    Convex ℝ U := by
  rw [convex_iff_segment_subset]
  intro a ha b hb
  obtain ⟨m, p, hp0, hpm, hseg⟩ := polygonal_connected_of_isOpen (isOpen_component_yfan hfan hU)
    (by obtain ⟨b0, _, rfl⟩ := hU; exact isPreconnected_connectedComponentIn) ha hb
  have hind : ∀ k ≤ m, segment ℝ (p 0) (p k) ⊆ U := by
    intro k
    induction k with
    | zero => intro _; rw [segment_same, Set.singleton_subset_iff, hp0]; exact ha
    | succ k ih =>
      intro hk
      have h0k := ih (Nat.le_of_succ_le hk)
      have hks := hseg k hk
      exact segment_subset_of_two_segments hfan hcard h80 hU (hp0 ▸ ha)
        (h0k (right_mem_segment ℝ (p 0) (p k))) (hks (right_mem_segment ℝ (p k) (p (k + 1)))) h0k
          hks
  rw [← hp0, ← hpm]
  exact hind m le_rfl

/-- Immediate corollary: no connected component `U` of `yfan 0 V E` contains antipodal points. -/
theorem not_neg_mem_component_yfan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E) {a : V3} (ha : a ∈ U) : -a ∉ U := by
  intro hneg
  have h0U : (0 : V3) ∈ U := by
    have h := (isConvex_component_yfan hfan hcard h80 hU) ha hneg
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_neg] using h
  obtain ⟨b0, _, rfl⟩ := hU
  exact ne_zero_of_mem_yfan hfan hcard (connectedComponentIn_subset (yfan 0 V E) b0 h0U) rfl

end Kepler.Text.Fan.GaussBonnet
