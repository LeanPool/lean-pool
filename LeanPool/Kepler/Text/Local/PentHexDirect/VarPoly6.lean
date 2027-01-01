/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.Poly6Base
public import LeanPool.Kepler.Text.Local.PentHexDirect.VarPoly5

/-!
# Var Poly6

Kepler.Text.Local.PentHexDirect.VarPoly6

  Complete Variational Reduction on `Poly6 d_min` (`Fin 6 → V3`):
  1. Move 1 (`norm_eq_two_of_both_edges_gt_two6`): radial scaling `v k ↦ (1 - t) • v k`.
  2. Move 2 (`flat_vertex_edges_eq_or_gt6`): great-circle slide of a flat vertex (`poly6Angle v k =
  π`).
  3. Move 3 (`rodrigues_shrink_edge_eq_two6`): 1-vertex Rodrigues rotation `rodrigues (v (k+5)) θ (v
  k)`.
  4. Master Dichotomy (`poly6_lexMin_dichotomy`).

  Zero `sorry`, zero `native_decide`, zero `LocalAuto*` imports.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open scoped BigOperators
open Kepler.Geom Kepler.Text


/-! ## 1. Finite Arithmetic, Update Helpers & Angle Lemma on `Fin 6` -/

private lemma fin6_ne_add (i : Fin 6) {d : Fin 6} (hd : d ≠ 0) : i ≠ i + d := fun h => hd
  (add_left_cancel (h.symm.trans (add_zero i).symm))
private lemma f6_succ_ne (i k : Fin 6) (h5 : i ≠ k + 5) : i + 1 ≠ k := fun h => h5 (by rw [← h,
  f6_15])
private lemma f6_cyc_adj1 (k p q : Fin 6) (h : IsCyclic6 k p q) : (k + 1 = p ∨ k + 1 = q) ∨
  IsCyclic6 (k + 1) p q := by revert h; unfold IsCyclic6; fin_cases k <;> fin_cases p <;> fin_cases
  q <;> decide
private lemma f6_cyc_adj5 (k p q : Fin 6) (h : IsCyclic6 k p q) : (k + 5 = p ∨ k + 5 = q) ∨
  IsCyclic6 (k + 5) p q := by revert h; unfold IsCyclic6; fin_cases k <;> fin_cases p <;> fin_cases
  q <;> decide
private lemma f6_cyc_k_split (k p q : Fin 6) (h : IsCyclic6 k p q) :
    (p = k + 1 ∧ q = k + 5) ∨ (q = k + 5 ∧ (p = k + 2 ∨ p = k + 3 ∨ p = k + 4)) ∨
    (p = k + 1 ∧ (q = k + 2 ∨ q = k + 3 ∨ q = k + 4)) ∨ ((p = k + 2 ∧ q = k + 3) ∨ (p = k + 2 ∧ q =
      k + 4) ∨ (p = k + 3 ∧ q = k + 4)) := by
  revert h; unfold IsCyclic6; fin_cases k <;> fin_cases p <;> fin_cases q <;> decide

/-- If `v ∈ Poly6 d_min` and `tau6 v < 0.72`, at least one vertex has `poly6Angle v k < π`. -/
lemma exists_angle_lt_pi6 {d_min : ℝ} (_hd : 2 ≤ d_min) {v : Fin 6 → V3}
    (hv : v ∈ Poly6 d_min) (htau : tau6 v < 0.72) :
    ∃ k : Fin 6, poly6Angle v k < Real.pi := by
  by_contra hall; push Not at hall
  have hpi_all : ∀ i : Fin 6, poly6Angle v i = Real.pi := fun i => le_antisymm (hv.2.2.2.2.2 i)
    (hall i)
  have hsum : 6 * Real.pi ≤ ∑ i : Fin 6, rhoV ‖v i‖ * poly6Angle v i := by
    calc (6 : ℝ) * Real.pi = ∑ _i : Fin 6, Real.pi := by simp
      _ ≤ ∑ i : Fin 6, rhoV ‖v i‖ * poly6Angle v i := Finset.sum_le_sum fun i _ => by
          rw [hpi_all i]; nlinarith [rhoV_ge_one (hv.1 i).1, Real.pi_pos]
  unfold tau6 at htau; have hpi := Real.pi_gt_three; have hsol := sol0V_bounds.2; linarith

private lemma update_det3_nonneg6 {v : Fin 6 → V3} (hv_det : ∀ a b c : Fin 6, IsCyclic6 a b c → 0 ≤
  det3 (v a) (v b) (v c))
    (k : Fin 6) (x : V3) (hx_det : ∀ p q : Fin 6, IsCyclic6 k p q → 0 ≤ det3 x (v p) (v q)) (a b c :
      Fin 6) (hcyc : IsCyclic6 a b c) :
    0 ≤ det3 (Function.update v k x a) (Function.update v k x b) (Function.update v k x c) := by
  have hd := f6_cyc_ne a b c hcyc
  rcases (by omega : a = k ∨ b = k ∨ c = k ∨ (a ≠ k ∧ b ≠ k ∧ c ≠ k)) with rfl | rfl | rfl | ⟨ha,
    hb, hc⟩
  · simp only [Function.update_self, Function.update_of_ne hd.1.symm, Function.update_of_ne hd.2.2];
    exact hx_det b c hcyc
  · simp only [Function.update_self, Function.update_of_ne hd.1, Function.update_of_ne hd.2.1.symm];
    rw [det3_cyclic]; exact hx_det c a (f6_cyc_rot _ _ _ hcyc)
  · simp only [Function.update_self, Function.update_of_ne hd.2.2.symm, Function.update_of_ne
    hd.2.1]; rw [det3_cyclic, det3_cyclic]; exact hx_det a b (f6_cyc_rot _ _ _ (f6_cyc_rot _ _ _
    hcyc))
  · simp only [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc]; exact
    hv_det a b c hcyc

private lemma poly6_update_mem {d_min : ℝ} (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min) (k : Fin 6) (x : V3)
    (hnorm_x : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2.52) (hedge_k : 2 ≤ dist x (v (k + 1)) ∧ dist x (v (k + 1)) ≤ 2.52)
    (hedge_5 : 2 ≤ dist (v (k + 5)) x ∧ dist (v (k + 5)) x ≤ 2.52)
    (hdiag2_x : ∀ i : Fin 6, 3.01 < dist (Function.update v k x i) (Function.update v k x (i + 2)))
    (hdiag3_x : ∀ i : Fin 6, 3.01 < dist (Function.update v k x i) (Function.update v k x (i + 3)))
    (hdet_x : ∀ p q : Fin 6, IsCyclic6 k p q → 0 ≤ det3 x (v p) (v q))
    (hang_x : ∀ i : Fin 6, poly6Angle (Function.update v k x) i < 2 * Real.pi) : Function.update v k
      x ∈ Poly6 d_min := by
  let w := Function.update v k x
  have hnorm' : ∀ i : Fin 6, 2 ≤ ‖w i‖ ∧ ‖w i‖ ≤ 2.52 := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [w] using hnorm_x
    · simp only [w, Function.update_of_ne hi]; exact hv.1 i
  have hedge' : ∀ i : Fin 6, 2 ≤ dist (w i) (w (i + 1)) ∧ dist (w i) (w (i + 1)) ≤ 2.52 := fun i =>
    by
    by_cases hi1 : i = k
    · subst hi1; simpa [w, Function.update_of_ne (fin6_ne_add i (by decide : (1 : Fin 6) ≠ 0)).symm]
      using hedge_k
    · by_cases hi5 : i = k + 5
      · subst hi5; simpa [w, f6_51, Function.update_of_ne (fin6_ne_add k (by decide : (5 : Fin 6) ≠
        0)).symm] using hedge_5
      · simp only [w, Function.update_of_ne hi1, Function.update_of_ne (f6_succ_ne i k hi5)]; exact
        hv.2.1 i
  have hdiag2' : ∀ i : Fin 6, d_min ≤ dist (w i) (w (i + 2)) := fun i => le_trans hd_hi (hdiag2_x
    i).le
  have hdet' := update_det3_nonneg6 hv.2.2.2.2.1 k x hdet_x
  refine ⟨hnorm', hedge', hdiag2', fun i => le_trans hd_hi (hdiag3_x i).le, hdet', fun i => ?_⟩
  obtain ⟨h1, h2, h4, h5⟩ := cross3_pos_step12_6 hd_lo hnorm' hedge' hdiag2' i
  exact angle_sum3_le_pi_of_lt_two_pi (by linarith [(hnorm' i).1]) h1 h2 h4 h5
    (hdet' _ _ _ (isCyclic6_shift i 1 2 (by decide))) (hdet' _ _ _ (isCyclic6_shift i 2 4 (by
      decide)))
    (hdet' _ _ _ (isCyclic6_shift i 4 5 (by decide))) (hdet' _ _ _ (isCyclic6_shift i 1 5 (by
      decide))) (hang_x i)

private lemma eventually_gt_cont6 {f : ℝ → ℝ} {c : ℝ} (hc : Continuous f) (h0 : c < f 0) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), c < f t := (hc.continuousAt.eventually (lt_mem_nhds
      h0)).filter_mono nhdsWithin_le_nhds
private lemma eventually_lt_cont6 {f : ℝ → ℝ} {c : ℝ} (hc : Continuous f) (h0 : f 0 < c) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f t < c := (hc.continuousAt.eventually (gt_mem_nhds
      h0)).filter_mono nhdsWithin_le_nhds

private lemma eventually_update_diag_ang6 {d_min : ℝ} (hd_lo : 2 ≤ d_min) {v : Fin 6 → V3} (hv : v ∈
  Poly6 d_min)
    (hdiag2 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2))) (hdiag3 : ∀ i : Fin 6, 3.01 < dist (v i)
      (v (i + 3)))
    {v' : ℝ → Fin 6 → V3} (hv'_cont : Continuous v') (hv'0 : v' 0 = v) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∀ i : Fin 6, 3.01 < dist (v' t i) (v' t (i + 2))) ∧ (∀ i : Fin 6, 3.01 < dist (v' t i) (v' t
        (i + 3))) ∧ (∀ i : Fin 6, poly6Angle (v' t) i < 2 * Real.pi) :=
  have ev_d : ∀ off : Fin 6, (∀ i, 3.01 < dist (v i) (v (i + off))) → ∀ᶠ t in nhdsWithin (0 : ℝ)
    (Set.Ioi 0), ∀ i : Fin 6, 3.01 < dist (v' t i) (v' t (i + off)) :=
    fun off h => Filter.eventually_all.mpr fun i => eventually_gt_cont6 (((continuous_apply i).comp
      hv'_cont).dist ((continuous_apply (i + off)).comp hv'_cont)) (by rw [hv'0]; exact h i)
  (ev_d 2 hdiag2).and ((ev_d 3 hdiag3).and (Filter.eventually_all.mpr fun i =>
    ((hv'0 ▸ continuousAt_poly6Angle hd_lo hv i).comp (hv'_cont.continuousAt (x := (0 : ℝ)))
      |>.eventually
      (gt_mem_nhds (by
        change poly6Angle (v' 0) i < 2 * Real.pi
        rw [hv'0]
        linarith [hv.2.2.2.2.2 i, Real.pi_pos]))).filter_mono nhdsWithin_le_nhds))

/-! ## 2. Move 1 — Radial Scaling (`norm_eq_two_of_both_edges_gt_two6`) -/

/-- **Move 1 (`Fin 6`)**: At a minimizer with all 9 diagonals `> 3.01`, if both edges
incident to `v k` are `> 2`, then `‖v k‖ = 2`! -/
theorem norm_eq_two_of_both_edges_gt_two6 {d_min : ℝ} (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min) (hmin : ∀ w ∈ Poly6 d_min, tau6 v ≤ tau6 w)
    (hdiag2 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2))) (hdiag3 : ∀ i : Fin 6, 3.01 < dist (v i)
      (v (i + 3)))
    (k : Fin 6) (he_next : 2 < dist (v k) (v (k + 1))) (he_prev : 2 < dist (v (k + 5)) (v k)) :
    ‖v k‖ = 2 := by
  by_contra hne
  have hk_gt2 : 2 < ‖v k‖ := lt_of_le_of_ne (hv.1 k).1 (Ne.symm hne)
  let v' : ℝ → Fin 6 → V3 := fun t => Function.update v k ((1 - t) • v k)
  have hv'_cont : Continuous v' := continuous_pi fun i => by
    by_cases hi : i = k; · subst hi; simp only [v', Function.update_self]; exact
      (continuous_const.sub continuous_id).smul continuous_const
    · simp only [v', Function.update_of_ne hi]; exact continuous_const
  have hv'0 : v' 0 = v := by ext i; by_cases hi : i = k <;> simp [v', hi]
  have hev_edge : ∀ w : V3, ‖w‖ ≤ 2.52 → 2 < dist (v k) w →
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < dist ((1 - t) • v k) w ∧ dist ((1 - t) • v k) w ≤
        dist (v k) w := fun w hw_le hgt => by
    have hsq_eq : ∀ t : ℝ, dist ((1 - t) • v k) w ^ 2 = (1 - t) ^ 2 * ‖v k‖ ^ 2 - 2 * (1 - t) * dot3
      (v k) w + ‖w‖ ^ 2 := fun t => by
      rw [dist_sq_eq_dot3, norm_smul, Real.norm_eq_abs, dot3_smul_left, mul_pow, sq_abs]; ring
    have hd_deriv : HasDerivAt (fun t : ℝ => dist ((1 - t) • v k) w ^ 2) (-2 * (‖v k‖ ^ 2 - dot3 (v
      k) w)) 0 := by
      simp_rw [hsq_eq]
      exact ((((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).pow 2 |>.mul_const (‖v k‖ ^
        2)).sub
        ((((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).const_mul 2).mul_const (dot3 (v k)
          w)) |>.add_const (‖w‖ ^ 2)).congr_deriv (by norm_num; ring)
    have hdot_pos : 0 < ‖v k‖ ^ 2 - dot3 (v k) w := by
      have := dist_sq_eq_dot3 (v k) w
      nlinarith [(hv.1 k).1, hw_le, norm_nonneg w, norm_nonneg (v k),
        dist_nonneg (x := v k) (y := w)]
    refine (eventually_gt_cont6 (((continuous_const.sub continuous_id).smul continuous_const).dist
      continuous_const) (by simpa using hgt)).and ?_
    filter_upwards [eventually_lt_of_hasDerivAt_neg hd_deriv (by linarith)] with t ht
    simp only [sub_zero, one_smul] at ht; nlinarith [dist_nonneg (x := (1 - t) • v k) (y := w),
      dist_nonneg (x := v k) (y := w)]
  have hev_t1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < 1 := eventually_lt_cont6 continuous_id
    zero_lt_one
  have hev_norm : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < ‖(1 - t) • v k‖ :=
    eventually_gt_cont6 (((continuous_const.sub continuous_id).smul continuous_const).norm) (by
      simpa using hk_gt2)
  obtain ⟨t, ht_pos, ht_lt1, hn_gt2, he1, he5, htdiag2, htdiag3, htang⟩ :=
    exists_pos_of_eventually_nhdsWithin
    (hev_t1.and (hev_norm.and ((hev_edge (v (k + 1)) (hv.1 (k + 1)).2 he_next).and
      ((hev_edge (v (k + 5)) (hv.1 (k + 5)).2 (by rw [dist_comm]; exact he_prev)).and
        (eventually_update_diag_ang6 hd_lo hv hdiag2 hdiag3 hv'_cont hv'0)))))
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  have hn_lt : ‖(1 - t) • v k‖ < ‖v k‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1t_pos]
    exact mul_lt_of_lt_one_left (lt_trans (by norm_num) hk_gt2) (sub_lt_self 1 ht_pos)
  have hmem := poly6_update_mem hd_lo hd_hi hv k ((1 - t) • v k) ⟨hn_gt2.le, le_trans hn_lt.le (hv.1
    k).2⟩ ⟨he1.1.le, le_trans he1.2 (hv.2.1 k).2⟩
    ⟨by rw [dist_comm]; exact he5.1.le, by
      rw [dist_comm]
      refine he5.2.trans ?_
      rw [dist_comm]
      simpa [f6_51] using (hv.2.1 (k + 5)).2⟩
    htdiag2 htdiag3 (fun p q hkpq => by
      rw [det3_smul_left]
      exact mul_nonneg h1t_pos.le (hv.2.2.2.2.1 k p q hkpq)) htang
  have hsum_v' : ∑ i : Fin 6, rhoV ‖v' t i‖ * poly6Angle (v' t) i = rhoV ‖(1 - t) • v k‖ *
    poly6Angle v k + ∑ i ∈ Finset.univ.erase k, rhoV ‖v i‖ * poly6Angle v i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; congr 1
    · refine congrArg₂ (· * ·) (by simp [v']) ?_
      have hs : ∀ {a b : Fin 6}, a ≠ k → b ≠ k → dihTri (v' t k) (v' t a) (v' t b) = dihTri (v k) (v
        a) (v b) := fun ha hb => by
        simp only [v', Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb];
          exact dihTri_smul_a h1t_pos _ _ _
      have hne : ∀ d : Fin 6, d ≠ 0 → k + d ≠ k := fun d hd => (fin6_ne_add k hd).symm
      unfold poly6Angle; rw [hs (hne 1 (by decide)) (hne 2 (by decide)), hs (hne 2 (by decide)) (hne
        4 (by decide)), hs (hne 4 (by decide)) (hne 5 (by decide))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp only [v', Function.update_of_ne hik]; rw [poly6Angle_eq_dihTri_adj hd_lo hmem i,
        poly6Angle_eq_dihTri_adj hd_lo hv i]; congr 1
      by_cases h1 : i + 1 = k
      · have h5 : i + 5 ≠ k := fun h => absurd (add_left_cancel (h1.trans h.symm)) (by decide)
        simp only [Function.update_of_ne hik, h1, Function.update_self, Function.update_of_ne h5];
          rw [← h1, dihTri_smul_b h1t_pos]
      · by_cases h5 : i + 5 = k
        · simp only [Function.update_of_ne hik, Function.update_of_ne h1, h5, Function.update_self];
          rw [← h5, dihTri_smul_c h1t_pos]
        · simp only [Function.update_of_ne hik, Function.update_of_ne h1, Function.update_of_ne h5]
  have hk_pos : 0 < poly6Angle v k := by
    rw [poly6Angle_eq_dihTri_adj hd_lo hv k]; unfold dihTri
    exact dihY_pos_of_diag_ge_301 (hv.1 k).1 (hv.1 k).2 (hv.1 (k + 1)).1 (hv.1 (k + 1)).2 (hv.1 (k +
      5)).1 (hv.1 (k + 5)).2
      (by have h := (hdiag2 (k + 5)).le; rwa [f6_52, dist_comm] at h)
      (by have h := (hv.2.1 (k + 5)).1; rwa [f6_51, dist_comm] at h)
      (by have h := (hv.2.1 (k + 5)).2; rwa [f6_51, dist_comm] at h) (hv.2.1 k).1 (hv.2.1 k).2
  have htau_lt : tau6 (v' t) < tau6 v := by
    have hrho_lt := rhoV_strictMono hn_lt; unfold tau6; rw [hsum_v', ← Finset.add_sum_erase
      Finset.univ _ (Finset.mem_univ k)]; nlinarith [hk_pos]
  linarith [hmin (v' t) hmem]

/-! ## 3. Move 2 — Flat-Vertex Great-Circle Slide (`flat_vertex_edges_eq_or_gt6`) -/

private lemma flat_tauTri_eq6 {x a b : V3} {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hx : x = r1 • a + r2 • b) (hab : 0 < ‖cross3 a b‖) (hxa : 0 < ‖cross3 x a‖) (hxb : 0 < ‖cross3
      x b‖) :
    tauTri x a b = rhoV ‖x‖ * Real.pi - (Real.pi + sol0V) := by
  have hax : cross3 a x = r2 • cross3 a b := by rw [hx]; ext j; fin_cases j <;> simp [cross3] <;>
    ring
  have hbx : cross3 b x = r1 • cross3 b a := by rw [hx]; ext j; fin_cases j <;> simp [cross3] <;>
    ring
  have hba_pos : 0 < ‖cross3 b a‖ := by rwa [cross3_anticomm, norm_neg]
  have h1 : dihTri x a b = Real.pi := by
    rw [dihTri_eq_arccos hxa hxb, show cross3 x a = (-r2) • cross3 a b by rw [cross3_anticomm, hax,
      neg_smul],
      show cross3 x b = r1 • cross3 a b by rw [cross3_anticomm, hbx, cross3_anticomm a b, smul_neg,
        neg_neg]]
    simp only [dot3_smul_left, dot3_smul_right, dot3_self, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos hr1, abs_of_pos hr2]
    rw [← Real.arccos_neg_one]; congr 1; field_simp [hr1.ne', hr2.ne', hab.ne']
  have h2 : dihTri a b x = 0 := by
    rw [dihTri_eq_arccos hab (by rwa [cross3_anticomm, norm_neg]), hax]
    simp only [dot3_smul_right, dot3_self, norm_smul, Real.norm_eq_abs, abs_of_pos hr2]; rw [←
      Real.arccos_one]; congr 1; field_simp [hr2.ne', hab.ne']
  have h3 : dihTri b x a = 0 := by
    rw [dihTri_eq_arccos (by rwa [cross3_anticomm, norm_neg]) hba_pos, hbx]
    simp only [dot3_smul_left, dot3_self, norm_smul, Real.norm_eq_abs, abs_of_pos hr1]; rw [←
      Real.arccos_one]; congr 1; field_simp [hr1.ne', hba_pos.ne']
  rw [tauTri_eq_rho_sum, h1, h2, h3]; ring

private lemma flat_slide_core6 {d_min : ℝ} (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min) (hlex : ∀ w ∈ Poly6 d_min, tau6 w = tau6 v → bbIndex6 v
      ≤ bbIndex6 w)
    (hdiag2 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2))) (hdiag3 : ∀ i : Fin 6, 3.01 < dist (v i)
      (v (i + 3)))
    (k : Fin 6) (hflat : poly6Angle v k = Real.pi)
    (a_idx b_idx : Fin 6) (hab_pair : (a_idx = k + 1 ∧ b_idx = k + 5) ∨ (a_idx = k + 5 ∧ b_idx = k +
      1))
    (hgt_a : 2 < dist (v k) (v a_idx)) (heq_b : dist (v k) (v b_idx) = 2) : False := by
  have hnorm_pos : 0 < ‖v k‖ := by linarith [(hv.1 k).1]
  obtain ⟨hc1, _, _, hc5⟩ := poly6_cross3_step12 hd_lo hv k
  have hc_a : 0 < ‖cross3 (v k) (v a_idx)‖ := by rcases hab_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    assumption
  have hc_b : 0 < ‖cross3 (v k) (v b_idx)‖ := by rcases hab_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    assumption
  have hdot_pos_gen : ∀ j : Fin 6, dist (v k) (v j) ≤ 2.52 → 0 < dot3 (v k) (v j) := fun j hle => by
    have := dist_sq_eq_dot3 (v k) (v j); nlinarith [(hv.1 k).1, (hv.1 k).2, (hv.1 j).1, (hv.1 j).2,
      dist_nonneg (x := v k) (y := v j)]
  have hdot_a := hdot_pos_gen a_idx (by
    rcases hab_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (hv.2.1 k).2
    · have h := (hv.2.1 (k + 5)).2
      rwa [f6_51, dist_comm] at h)
  have hdot_b := hdot_pos_gen b_idx (by linarith [heq_b])
  have hpi : dihTri (v k) (v (k + 1)) (v (k + 5)) = Real.pi := by rwa [← poly6Angle_eq_dihTri_adj
    hd_lo hv k]
  have hcs := cos_sin_dihTri hnorm_pos hc1 hc5 (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift k 1 5 (by
    decide)))
  have hcross_neg_15 : dot3 (cross3 (v k) (v (k + 1))) (cross3 (v k) (v (k + 5))) < 0 := by
    have hc := hcs.1; rw [hpi, Real.cos_pi] at hc; linarith [(div_eq_iff (mul_pos hc1 hc5).ne').mp
      hc.symm, mul_pos hc1 hc5]
  have hdet0 : det3 (v k) (v a_idx) (v b_idx) = 0 := by
    have hsin := hcs.2; rw [hpi, Real.sin_pi] at hsin
    have hd0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp hsin.symm).resolve_right (mul_pos hc1
      hc5).ne')).resolve_left hnorm_pos.ne'
    rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd0
    · rw [det3_swap, hd0, neg_zero]
  have hneg_ab : dot3 (cross3 (v k) (v a_idx)) (cross3 (v k) (v b_idx)) < 0 := by
    rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcross_neg_15
    · rwa [dot3_comm]
  obtain ⟨c1, c2, u, hc1', hc2', hvk_eq, hu1, huv, hua, hub, α, β, hu_span⟩ :=
    flat_vertex_cone_decomp hnorm_pos hc_a hc_b hdet0 hneg_ab (by positivity)
  let vk_slide : ℝ → V3 := fun t => Real.cos t • v k + (‖v k‖ * Real.sin t) • u; let v' : ℝ → Fin 6
    → V3 := fun t => Function.update v k (vk_slide t)
  have hnorm_slide : ∀ t : ℝ, ‖vk_slide t‖ = ‖v k‖ := fun t => sq_eq_sq₀ (norm_nonneg _)
    hnorm_pos.le |>.mp (by
    rw [← dot3_self, dot3_add_left, dot3_add_right, dot3_add_right, dot3_smul_left, dot3_smul_left,
      dot3_smul_left, dot3_smul_left,
      dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_self, dot3_comm (v k)
        u, huv, hu1]; nlinarith [Real.sin_sq_add_cos_sq t])
  have hslide_comb : ∀ t : ℝ, vk_slide t = (Real.cos t * c1 + ‖v k‖ * Real.sin t * α) • v a_idx +
    (Real.cos t * c2 + ‖v k‖ * Real.sin t * β) • v b_idx := fun t => by
    ext i; have h1 := congrArg (fun x : V3 => x.ofLp i) hvk_eq; have h2 := congrArg (fun x : V3 =>
      x.ofLp i) hu_span
    simp only [vk_slide, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢; rw [h1, h2]; ring
  have hv'_cont : Continuous v' := continuous_pi fun i => by
    by_cases hik : i = k; · subst hik; simp only [v', Function.update_self]; exact
      (Real.continuous_cos.smul continuous_const).add ((continuous_const.mul
      Real.continuous_sin).smul continuous_const)
    · simp only [v', Function.update_of_ne hik]; exact continuous_const
  have hv'0 : v' 0 = v := by ext i; by_cases hik : i = k <;> simp [v', vk_slide, hik]
  have hderiv_dist : ∀ w : V3, HasDerivAt (fun t => dist (vk_slide t) w ^ 2) (-2 * ‖v k‖ * dot3 u w)
    0 := fun w => by
    rw [show (fun t => dist (vk_slide t) w ^ 2) = fun t => ‖v k‖ ^ 2 + ‖w‖ ^ 2 - 2 * (Real.cos t *
      dot3 (v k) w + ‖v k‖ * Real.sin t * dot3 u w) from
      funext fun t => by rw [dist_sq_eq_dot3, hnorm_slide t, dot3_add_left, dot3_smul_left,
        dot3_smul_left]]
    exact ((hasDerivAt_const 0 (‖v k‖ ^ 2 + ‖w‖ ^ 2)).sub ((((Real.hasDerivAt_cos 0).mul_const (dot3
      (v k) w)).add
      (((Real.hasDerivAt_sin 0).const_mul ‖v k‖).mul_const (dot3 u w))).const_mul 2)).congr_deriv
        (by rw [Real.sin_zero, Real.cos_zero]; ring)
  have hev_a_lt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist (vk_slide t) (v a_idx) < dist (v k)
    (v a_idx) := by
    filter_upwards [eventually_lt_of_hasDerivAt_neg (hderiv_dist (v a_idx)) (by nlinarith)]
      with t ht
    simp only [vk_slide, Real.cos_zero, Real.sin_zero, one_smul, mul_zero, zero_smul,
      add_zero] at ht
    nlinarith [dist_nonneg (x := vk_slide t) (y := v a_idx),
      dist_nonneg (x := v k) (y := v a_idx)]
  have hev_b_gt2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < dist (vk_slide t) (v b_idx) := by
    filter_upwards [eventually_gt_of_hasDerivAt_pos (hderiv_dist (v b_idx)) (by nlinarith)]
      with t ht
    simp only [vk_slide, Real.cos_zero, Real.sin_zero, one_smul, mul_zero, zero_smul, add_zero,
      heq_b] at ht; nlinarith [dist_nonneg (x := vk_slide t) (y := v b_idx)]
  have hev_pos : ∀ p q : ℝ, 0 < p → ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < Real.cos t * p + ‖v
    k‖ * Real.sin t * q :=
    fun p q hp => eventually_gt_cont6 (by fun_prop) (by simpa using hp)
  have hev_a_gt2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < dist (vk_slide t) (v a_idx) :=
    eventually_gt_cont6 (by unfold vk_slide; fun_prop) (by simpa [vk_slide] using hgt_a)
  have hev_b_le : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist (vk_slide t) (v b_idx) < 2.52 :=
    eventually_lt_cont6 (by unfold vk_slide; fun_prop) (by simp [vk_slide, heq_b]; norm_num)
  obtain ⟨t, _, ha_lt, ha_gt2, hb_gt2, hb_le, htc1, htc2, htdiag2, htdiag3, htang⟩ :=
    exists_pos_of_eventually_nhdsWithin
    (hev_a_lt.and (hev_a_gt2.and (hev_b_gt2.and (hev_b_le.and ((hev_pos c1 α hc1').and ((hev_pos c2
      β hc2').and (eventually_update_diag_ang6 hd_lo hv hdiag2 hdiag3 hv'_cont hv'0)))))))
  set γ1 := Real.cos t * c1 + ‖v k‖ * Real.sin t * α; set γ2 := Real.cos t * c2 + ‖v k‖ * Real.sin t
    * β
  have hcomb : vk_slide t = γ1 • v a_idx + γ2 • v b_idx := hslide_comb t
  have hdet_s : ∀ p q : Fin 6, IsCyclic6 k p q → 0 ≤ det3 (vk_slide t) (v p) (v q) := fun p q hkpq
    => by
    rw [hcomb, det3_add_left, det3_smul_left, det3_smul_left]
    have hdet_idx : ∀ idx, (idx = k + 1 ∨ idx = k + 5) → 0 ≤ det3 (v idx) (v p) (v q) := fun idx
      hidx => by
      have hcases : (idx = p ∨ idx = q) ∨ IsCyclic6 idx p q := by
        rcases hidx with rfl | rfl
        · exact f6_cyc_adj1 k p q hkpq
        · exact f6_cyc_adj5 k p q hkpq
      rcases hcases with (rfl | rfl) | hc
      · rw [det3_self_left]
      · rw [det3_cyclic, det3_self_right]
      · exact hv.2.2.2.2.1 _ _ _ hc
    have := hdet_idx a_idx (by rcases hab_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp); have := hdet_idx
      b_idx (by rcases hab_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp); positivity
  have hmem := poly6_update_mem hd_lo hd_hi hv k (vk_slide t) (by rw [hnorm_slide]; exact hv.1 k)
    (by
      rcases hab_pair with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact ⟨ha_gt2.le, le_trans ha_lt.le (hv.2.1 k).2⟩
      · exact ⟨hb_gt2.le, hb_le.le⟩)
    (by
      rw [dist_comm]; rcases hab_pair with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact ⟨hb_gt2.le, hb_le.le⟩
      · exact ⟨ha_gt2.le, le_trans ha_lt.le (by have h := (hv.2.1 (k + 5)).2; rwa [f6_51, dist_comm]
        at h)⟩) htdiag2 htdiag3 hdet_s htang
  have htau_eq : tau6 (v' t) = tau6 v := by
    rw [tau6_eq_ear_add_rest hd_lo hmem k, tau6_eq_ear_add_rest hd_lo hv k]
    have hne1 : k + 1 ≠ k := (fin6_ne_add k (by decide : (1 : Fin 6) ≠ 0)).symm; have hne5 : k + 5 ≠
      k := (fin6_ne_add k (by decide : (5 : Fin 6) ≠ 0)).symm
    simp only [Function.update_self, Function.update_of_ne hne1, Function.update_of_ne (fin6_ne_add
      k (by decide : (2 : Fin 6) ≠ 0)).symm,
      Function.update_of_ne (fin6_ne_add k (by decide : (3 : Fin 6) ≠ 0)).symm,
        Function.update_of_ne (fin6_ne_add k (by decide : (4 : Fin 6) ≠ 0)).symm,
        Function.update_of_ne hne5]
    have hflat_tau : ∀ x : V3, ∀ p1 p5 : ℝ, 0 < p1 → 0 < p5 → x = p1 • v a_idx + p5 • v b_idx → 0 <
      ‖cross3 x (v (k + 1))‖ → 0 < ‖cross3 x (v (k + 5))‖ →
        tauTri x (v (k + 1)) (v (k + 5)) = rhoV ‖x‖ * Real.pi - (Real.pi + sol0V) := fun x p1 p5 hp1
          hp5 hx hcx1 hcx5 => by
      have hc15 : 0 < ‖cross3 (v (k + 1)) (v (k + 5))‖ := by
        have h := (poly6_cross3_step12 hd_lo hv (k + 1)).2.2.1
        rwa [f6_14] at h
      rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact flat_tauTri_eq6 hp1 hp5 hx hc15 hcx1 hcx5
      · exact flat_tauTri_eq6 hp5 hp1 (by rwa [add_comm]) hc15 hcx1 hcx5
    obtain ⟨hc_s1, _, _, hc_s5⟩ := poly6_cross3_step12 hd_lo hmem k
    simp only [Function.update_self, Function.update_of_ne hne1,
      Function.update_of_ne hne5] at hc_s1 hc_s5
    rw [hflat_tau (vk_slide t) γ1 γ2 htc1 htc2 hcomb hc_s1 hc_s5, hflat_tau (v k) c1 c2 hc1' hc2'
      hvk_eq hc1 hc5, hnorm_slide t]
  have hbb_lt : bbIndex6 (v' t) < bbIndex6 v := by
    unfold bbIndex6; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases hi1 : i = k
      · subst hi1; simp only [v', Function.update_self, Function.update_of_ne (fin6_ne_add i (by
        decide : (1 : Fin 6) ≠ 0)).symm] at hi; rcases hab_pair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
        linarith
      · by_cases hi5 : i = k + 5
        · subst hi5; simp only [v', f6_51, Function.update_self, Function.update_of_ne (fin6_ne_add
          k (by decide : (5 : Fin 6) ≠ 0)).symm, dist_comm (v (k + 5))] at hi; rcases hab_pair with
          ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> linarith
        · simp only [v', Function.update_of_ne hi1, Function.update_of_ne (f6_succ_ne i k hi5)]
            at hi
          exact hi,
    fun heq_set => by
      rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hm : k + 5 ∈ Finset.univ.filter (fun i : Fin 6 => dist (v i) (v (i + 1)) = 2) := by
          simp [f6_51, dist_comm, heq_b]
        rw [← heq_set] at hm; simp [f6_51, v', (fin6_ne_add k (by decide : (5 : Fin 6) ≠ 0)).symm,
          dist_comm (v (k + 5))] at hm; linarith
      · have hm : k ∈ Finset.univ.filter (fun i : Fin 6 => dist (v i) (v (i + 1)) = 2) := by
          simp [heq_b]
        rw [← heq_set] at hm
        simp [v', (fin6_ne_add k (by decide : (1 : Fin 6) ≠ 0)).symm] at hm
        linarith⟩)
  have := hlex (v' t) hmem htau_eq; omega

/-- **Move 2 (`Fin 6`)**: At a lex-minimizer with all 9 diagonals `> 3.01`,
a flat vertex `poly6Angle v k = π` CANNOT have one incident edge `= 2` and the other `> 2`! -/
theorem flat_vertex_edges_eq_or_gt6 {d_min : ℝ} (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min)
    (hlex : ∀ w ∈ Poly6 d_min, tau6 w = tau6 v → bbIndex6 v ≤ bbIndex6 w)
    (hdiag2 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2)))
    (hdiag3 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 3)))
    (k : Fin 6) (hflat : poly6Angle v k = Real.pi) :
    (dist (v (k + 5)) (v k) = 2 ↔ dist (v k) (v (k + 1)) = 2) := by
  constructor
  · intro h5; by_contra h1
    exact flat_slide_core6 hd_lo hd_hi hv hlex hdiag2 hdiag3 k hflat (k + 1) (k + 5) (Or.inl ⟨rfl,
      rfl⟩)
      (lt_of_le_of_ne (hv.2.1 k).1 (Ne.symm h1)) (by rw [dist_comm]; exact h5)
  · intro h1; by_contra h5
    have h5le : 2 ≤ dist (v (k + 5)) (v k) := by have h := (hv.2.1 (k + 5)).1; rwa [f6_51] at h
    exact flat_slide_core6 hd_lo hd_hi hv hlex hdiag2 hdiag3 k hflat (k + 5) (k + 1) (Or.inr ⟨rfl,
      rfl⟩)
      (by rw [dist_comm]; exact lt_of_le_of_ne h5le (Ne.symm h5)) h1

/-! ## 4. Move 3 — 1-Vertex Rodrigues Rotation (`rodrigues (v (k+5)) θ (v k)`) -/

private lemma norm_sub_smul_eq_zero6 {a b : V3} {r : ℝ}
    (hdot : dot3 a b = r * ‖b‖ ^ 2) (hnorm : ‖a‖ ^ 2 = r ^ 2 * ‖b‖ ^ 2) : a = r • b := by
  have hsq : ‖a - r • b‖ ^ 2 = 0 := by
    rw [← dot3_self, dot3_sub_left, dot3_sub_right, dot3_sub_right, dot3_smul_left, dot3_smul_left,
        dot3_smul_right, dot3_smul_right, dot3_self, dot3_self, dot3_comm b a, hdot, hnorm]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma cross3_parallel_of_det3_zero {a b c : V3}
    (ha : 0 < ‖a‖) (hab : 0 < ‖cross3 a b‖) (hac : 0 < ‖cross3 a c‖) (hdet : det3 a b c = 0) :
    cross3 a c = (‖cross3 a c‖ / ‖cross3 a b‖) • cross3 a b ∨
    cross3 a c = -(‖cross3 a c‖ / ‖cross3 a b‖) • cross3 a b := by
  have hsin := (cos_sin_dihTri ha hab hac hdet.ge).2
  rw [hdet, mul_zero, zero_div] at hsin
  have h0_pi : dihTri a b c = 0 ∨ dihTri a b c = Real.pi := by
    have hnn : 0 ≤ dihTri a b c := by rw [dihTri_eq_arccos hab hac]; exact Real.arccos_nonneg _
    have hle : dihTri a b c ≤ Real.pi := by rw [dihTri_eq_arccos hab hac]; exact Real.arccos_le_pi _
    by_contra h; push Not at h
    linarith [Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hnn (Ne.symm h.1)) (lt_of_le_of_ne hle
      h.2)]
  rcases h0_pi with h0 | hpi
  · left
    have hcos : dot3 (cross3 a b) (cross3 a c) = ‖cross3 a b‖ * ‖cross3 a c‖ := by
      have hc := (cos_sin_dihTri ha hab hac hdet.ge).1; rw [h0, Real.cos_zero] at hc
      linarith [(div_eq_iff (mul_pos hab hac).ne').mp hc.symm]
    exact norm_sub_smul_eq_zero6 (by rw [dot3_comm, hcos]; field_simp [hab.ne']) (by field_simp
      [hab.ne'])
  · exact Or.inr (cross3_antiparallel_of_dihTri_pi hab hac hpi)

private lemma det3_neg_scale_absurd6 {a b c : V3} {r : ℝ}
    (hr : 0 < r) (hbc : 0 < det3 a b c) (hnn : 0 ≤ -(r * det3 a b c)) : False := by nlinarith

private lemma rodrigues_det3_deriv_pos6 {d_min : ℝ} (hd_lo : 2 ≤ d_min)
    {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min) (hdiag2 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2)))
    (htau : tau6 v < 0.72) (k : Fin 6) (_hk_lt : poly6Angle v k < Real.pi)
    (hdet_ear_pos : 0 < det3 (v (k + 5)) (v k) (v (k + 1)))
    (hobtuse_dot : poly6Angle v (k + 1) = Real.pi → dot3 (cross3 (v (k + 5)) (v k)) (cross3 (v (k +
      1)) (v k)) < 0)
    {p q : Fin 6} (hkpq : IsCyclic6 k p q) (hzero : det3 (v k) (v p) (v q) = 0) :
    0 < dot3 (cross3 (v (k + 5)) (v k)) (cross3 (v p) (v q)) := by
  have hcr := fun {x y : Fin 6} (hxy : x ≠ y) => poly6_cross3_pos_all_of_tau_lt hd_lo hv hdiag2 htau
    hxy
  have hnorm_pos : ∀ i : Fin 6, 0 < ‖v i‖ := fun i => by linarith [(hv.1 i).1]
  have hc01 := hcr (fin6_ne_add k (by decide : (1 : Fin 6) ≠ 0))
  have hc05 := hcr (fin6_ne_add k (by decide : (5 : Fin 6) ≠ 0))
  have hc50 : 0 < ‖cross3 (v (k + 5)) (v k)‖ := by rwa [cross3_anticomm, norm_neg]
  have hc10 : 0 < ‖cross3 (v (k + 1)) (v k)‖ := by rwa [cross3_anticomm, norm_neg]
  have hcase_k5 : ∀ p : Fin 6, (p = k + 2 ∨ p = k + 3 ∨ p = k + 4) → det3 (v k) (v p) (v (k + 5)) =
    0 →
      0 < dot3 (cross3 (v (k + 5)) (v k)) (cross3 (v p) (v (k + 5))) := fun p hp hd0 => by
    have hpk5 : p ≠ k + 5 := by rcases hp with rfl | rfl | rfl <;> fin_cases k <;> decide
    have hc5p := hcr hpk5.symm
    rcases cross3_parallel_of_det3_zero (hnorm_pos (k + 5)) hc50 hc5p (by rw [det3_cyclic]; exact
      hd0) with hpar | hanti
    · have hge := hv.2.2.2.2.1 _ _ _ (by rcases hp with rfl | rfl | rfl <;> unfold IsCyclic6 <;>
      fin_cases k <;> decide : IsCyclic6 (k + 5) (k + 1) p)
      have heq' : det3 (v (k + 5)) (v (k + 1)) (v p) = -(‖cross3 (v (k + 5)) (v p)‖ / ‖cross3 (v (k
        + 5)) (v k)‖ * det3 (v (k + 5)) (v k) (v (k + 1))) := by
        have hd' : dot3 (v (k + 1)) (cross3 (v (k + 5)) (v p)) = (‖cross3 (v (k + 5)) (v p)‖ /
          ‖cross3 (v (k + 5)) (v k)‖) * dot3 (v (k + 1)) (cross3 (v (k + 5)) (v k)) := by
          conv_lhs => rw [hpar, dot3_smul_right]
        rw [det3_cyclic, det3_swap (v (k + 1)) (v (k + 5)) (v p)]; change -(dot3 (v (k + 1)) (cross3
          (v (k + 5)) (v p))) = _
        rw [hd']; change -((‖cross3 (v (k + 5)) (v p)‖ / ‖cross3 (v (k + 5)) (v k)‖) * det3 (v (k +
          1)) (v (k + 5)) (v k)) = _; rw [det3_cyclic]
      exact (det3_neg_scale_absurd6 (div_pos hc5p hc50) hdet_ear_pos (heq' ▸ hge)).elim
    · rw [cross3_anticomm (v (k + 5)) (v p), hanti, neg_smul, neg_neg, dot3_smul_right, dot3_self];
      positivity
  have hcase_k1 : ∀ q : Fin 6, (q = k + 2 ∨ q = k + 3 ∨ q = k + 4) → det3 (v k) (v (k + 1)) (v q) =
    0 →
      poly6Angle v (k + 1) = Real.pi ∧ cross3 (v (k + 1)) (v q) = -(‖cross3 (v (k + 1)) (v q)‖ /
        ‖cross3 (v (k + 1)) (v k)‖) • cross3 (v (k + 1)) (v k) := fun q hq hd0 => by
    have h1q : k + 1 ≠ q := by rcases hq with rfl | rfl | rfl <;> fin_cases k <;> decide
    have hc1q := hcr h1q
    have hanti : cross3 (v (k + 1)) (v q) = -(‖cross3 (v (k + 1)) (v q)‖ / ‖cross3 (v (k + 1)) (v
      k)‖) • cross3 (v (k + 1)) (v k) := by
      rcases cross3_parallel_of_det3_zero (hnorm_pos (k + 1)) hc10 hc1q (by rw [det3_swap (v (k +
        1)) (v q) (v k), det3_cyclic, det3_cyclic, hd0, neg_zero]) with hpar | hanti
      · have hge := hv.2.2.2.2.1 _ _ _ (by rcases hq with rfl | rfl | rfl <;> unfold IsCyclic6 <;>
        fin_cases k <;> decide : IsCyclic6 (k + 1) q (k + 5))
        have heq' : det3 (v (k + 1)) (v q) (v (k + 5)) = -(‖cross3 (v (k + 1)) (v q)‖ / ‖cross3 (v
          (k + 1)) (v k)‖ * det3 (v (k + 5)) (v k) (v (k + 1))) := by
          have hd' : dot3 (v (k + 5)) (cross3 (v (k + 1)) (v q)) = (‖cross3 (v (k + 1)) (v q)‖ /
            ‖cross3 (v (k + 1)) (v k)‖) * dot3 (v (k + 5)) (cross3 (v (k + 1)) (v k)) := by
            conv_lhs => rw [hpar, dot3_smul_right]
          rw [det3_cyclic, det3_cyclic]; change dot3 (v (k + 5)) (cross3 (v (k + 1)) (v q)) = _
          rw [hd']; change _ * det3 (v (k + 5)) (v (k + 1)) (v k) = _; rw [det3_swap]; ring
        exact (det3_neg_scale_absurd6 (div_pos hc1q hc10) hdet_ear_pos (heq' ▸ hge)).elim
      · exact hanti
    have hpi1 : poly6Angle v (k + 1) = Real.pi := by
      have hpa := poly6Angle_eq_dihTri_adj hd_lo hv (k + 1); rw [f6_11, f6_15] at hpa
      have hc12 := hcr (fin6_ne_add (k + 1) (by decide : (1 : Fin 6) ≠ 0)); rw [f6_11] at hc12
      have hd120 : det3 (v (k + 1)) (v (k + 2)) (v k) = 0 := by
        rcases hq with rfl | h34
        · rw [det3_cyclic, det3_cyclic]; exact hd0
        · have hge1 := hv.2.2.2.2.1 _ _ _ (by rcases h34 with rfl | rfl <;> unfold IsCyclic6 <;>
          fin_cases k <;> decide : IsCyclic6 (k + 1) (k + 2) q)
          have hge2 := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (k + 1) 1 5 (by decide)); rw [f6_11,
            f6_15] at hge2
          have heq : det3 (v (k + 1)) (v (k + 2)) (v q) = -(‖cross3 (v (k + 1)) (v q)‖ / ‖cross3 (v
            (k + 1)) (v k)‖) * det3 (v (k + 1)) (v (k + 2)) (v k) := by
            have hd' : dot3 (v (k + 2)) (cross3 (v (k + 1)) (v q)) = -(‖cross3 (v (k + 1)) (v q)‖ /
              ‖cross3 (v (k + 1)) (v k)‖) * dot3 (v (k + 2)) (cross3 (v (k + 1)) (v k)) := by
              conv_lhs => rw [hanti]; rw [dot3_smul_right]
            rw [det3_swap (v (k + 1)) (v q) (v (k + 2)), det3_cyclic, det3_cyclic]; change -(dot3 (v
              (k + 2)) (cross3 (v (k + 1)) (v q))) = _
            rw [hd']; change -(-(‖cross3 (v (k + 1)) (v q)‖ / ‖cross3 (v (k + 1)) (v k)‖) * det3 (v
              (k + 2)) (v (k + 1)) (v k)) = _
            rw [det3_cyclic, det3_swap (v (k + 1)) (v (k + 2)) (v k)]; ring
          have hr : 0 < ‖cross3 (v (k + 1)) (v q)‖ / ‖cross3 (v (k + 1)) (v k)‖ := div_pos hc1q hc10
          nlinarith
      have hgt0 : 0 < dihTri (v (k + 1)) (v (k + 2)) (v k) := by
        unfold dihTri
        exact dihY_pos_of_diag_ge_301 (hv.1 (k + 1)).1 (hv.1 (k + 1)).2 (hv.1 (k + 2)).1 (hv.1 (k +
          2)).2 (hv.1 k).1 (hv.1 k).2
          (by have := (hdiag2 k).le; rwa [dist_comm]) (by rw [dist_comm]; exact (hv.2.1 k).1)
          (by rw [dist_comm]; exact (hv.2.1 k).2)
          (by have := (hv.2.1 (k + 1)).1; rwa [f6_11] at this)
          (by have := (hv.2.1 (k + 1)).2; rwa [f6_11] at this)
      by_contra hne_pi
      have hlt_pi := lt_of_le_of_ne (hv.2.2.2.2.2 (k + 1)) hne_pi; rw [hpa] at hlt_pi
      linarith [det3_pos_of_dihTri_lt_pi (hnorm_pos (k + 1)) hc12 hc10 (by rw [hd120]) hgt0 hlt_pi]
    exact ⟨hpi1, hanti⟩
  rcases f6_cyc_k_split k p q hkpq with ⟨rfl, rfl⟩ | ⟨rfl, hp⟩ | ⟨rfl, hq⟩ | hint
  · exfalso; rw [det3_cyclic] at hdet_ear_pos; linarith
  · exact hcase_k5 p hp hzero
  · obtain ⟨hpi1, hanti⟩ := hcase_k1 q hq hzero
    have h1q : k + 1 ≠ q := by rcases hq with rfl | rfl | rfl <;> fin_cases k <;> decide
    rw [hanti, dot3_smul_right]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos (hcr h1q)
      hc10)) (hobtuse_dot hpi1)
  · have hp_mem : p = k + 2 ∨ p = k + 3 ∨ p = k + 4 := by rcases hint with ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ <;> simp
    have hkp : k ≠ p := by rcases hp_mem with rfl | rfl | rfl <;> fin_cases k <;> decide
    have hpq : p ≠ q := by rcases hint with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;>
      decide
    have hc0p := hcr hkp; have hcpq := hcr hpq
    obtain ⟨μ, hμ_ne, hμ_eq⟩ : ∃ μ : ℝ, μ ≠ 0 ∧ cross3 (v p) (v q) = μ • cross3 (v k) (v p) := by
      have hcc0 : cross3 (cross3 (v k) (v p)) (cross3 (v p) (v q)) = 0 := by
        have hq : dot3 (cross3 (v k) (v p)) (v q) = 0 := by
          rw [dot3_comm]
          change det3 (v q) (v k) (v p) = 0
          rw [det3_cyclic]
          exact hzero
        rw [cross3_cross3, hq, show dot3 (cross3 (v k) (v p)) (v p) = 0 by
          rw [dot3_comm]
          exact dot3_cross3_right _ _]
        simp
      have hsq : dot3 (cross3 (v k) (v p)) (cross3 (v p) (v q)) ^ 2 = ‖cross3 (v k) (v p)‖ ^ 2 *
        ‖cross3 (v p) (v q)‖ ^ 2 := by
        have hlag := dot3_cross3_cross3 (cross3 (v k) (v p)) (cross3 (v p) (v q)) (cross3 (v k) (v
          p)) (cross3 (v p) (v q))
        rw [hcc0, dot3_self, norm_zero, zero_pow (by norm_num), dot3_self, dot3_self, dot3_comm
          (cross3 (v p) (v q))] at hlag; linarith
      set μ := dot3 (cross3 (v k) (v p)) (cross3 (v p) (v q)) / ‖cross3 (v k) (v p)‖ ^ 2
      have hμ_ne : μ ≠ 0 := fun h0 => by
        rw [(div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hc0p.ne'), zero_pow (by norm_num)]
          at hsq; linarith [show 0 < ‖cross3 (v k) (v p)‖ ^ 2 * ‖cross3 (v p) (v q)‖ ^ 2 by
          positivity]
      exact ⟨μ, hμ_ne, norm_sub_smul_eq_zero6 (by rw [dot3_comm]; dsimp only [μ]; field_simp
        [hc0p.ne']) (by dsimp only [μ]; field_simp [hc0p.ne']; nlinarith [hsq])⟩
    rcases lt_or_gt_of_ne hμ_ne with hμ_neg | hμ_pos
    · have hd_0p5_nn := hv.2.2.2.2.1 k p (k + 5) (by
        rcases hp_mem with rfl | rfl | rfl <;> unfold IsCyclic6 <;> fin_cases k <;> decide)
      have hd_pq5_nn := hv.2.2.2.2.1 p q (k + 5) (by
        rcases hint with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          unfold IsCyclic6 <;> fin_cases k <;> decide)
      have hd_eq : det3 (v p) (v q) (v (k + 5)) = μ * det3 (v k) (v p) (v (k + 5)) := by
        rw [det3_cyclic, det3_cyclic, det3_cyclic (v k), det3_cyclic (v p)]; unfold det3; rw [hμ_eq,
          dot3_smul_right]
      have hd_0p5_zero : det3 (v k) (v p) (v (k + 5)) = 0 := by nlinarith
      have hpar_p5 : cross3 (v k) (v p) = (‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k + 5))‖) •
        cross3 (v k) (v (k + 5)) := by
        rcases cross3_parallel_of_det3_zero (hnorm_pos k) hc05 hc0p (by rw [det3_swap]; linarith)
          with hpar' | hanti'
        · exact hpar'
        · have hge1 := hv.2.2.2.2.1 k (k + 1) p (by
            rcases hp_mem with rfl | rfl | rfl <;> unfold IsCyclic6 <;> fin_cases k <;> decide)
          have heq' : det3 (v k) (v (k + 1)) (v p) = -(‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k +
            5))‖ * det3 (v (k + 5)) (v k) (v (k + 1))) := by
            conv_lhs =>
              rw [det3_swap (v k) (v p) (v (k + 1)), det3_cyclic, det3_cyclic]
              unfold det3
              rw [hanti', dot3_smul_right]
            rw [show dot3 (v (k + 1)) (cross3 (v k) (v (k + 5))) = -det3 (v (k + 5)) (v k) (v (k +
              1)) by
              change det3 (v (k + 1)) (v k) (v (k + 5)) = -det3 (v (k + 5)) (v k) (v (k + 1))
              rw [det3_cyclic, det3_cyclic, det3_swap]]
            ring
          exact (det3_neg_scale_absurd6 (div_pos hc0p hc05) hdet_ear_pos (heq' ▸ hge1)).elim
      rw [hμ_eq, hpar_p5, dot3_smul_right, dot3_smul_right, cross3_anticomm (v k) (v (k + 5)),
          show dot3 (-(cross3 (v k) (v (k + 5)))) (cross3 (v k) (v (k + 5))) = -(‖cross3 (v k) (v (k
            + 5))‖ ^ 2) by rw [← dot3_self]; unfold dot3; simp; ring]
      exact mul_pos_of_neg_of_neg hμ_neg (mul_neg_of_pos_of_neg (div_pos hc0p hc05) (by
        linarith [sq_pos_of_pos hc05]))
    · have hd_01p_nn := hv.2.2.2.2.1 k (k + 1) p (by
        rcases hp_mem with rfl | rfl | rfl <;> unfold IsCyclic6 <;> fin_cases k <;> decide)
      have hd_1pq_nn := hv.2.2.2.2.1 (k + 1) p q (by
        rcases hint with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          unfold IsCyclic6 <;> fin_cases k <;> decide)
      have hd_eq : det3 (v (k + 1)) (v p) (v q) = -(μ * det3 (v k) (v (k + 1)) (v p)) := by
        have h1 : det3 (v (k + 1)) (v p) (v q) = μ * det3 (v (k + 1)) (v k) (v p) := by
          unfold det3
          rw [hμ_eq, dot3_smul_right]
        rw [h1, det3_cyclic (v (k + 1)), det3_swap (v k)]; ring
      have hd_01p_zero : det3 (v k) (v (k + 1)) (v p) = 0 := by nlinarith
      have hpar01p : cross3 (v k) (v p) = (‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k + 1))‖) •
        cross3 (v k) (v (k + 1)) := by
        rcases cross3_parallel_of_det3_zero (hnorm_pos k) hc01 hc0p hd_01p_zero with hpar' | hanti'
        · exact hpar'
        · have hge1 := hv.2.2.2.2.1 k p (k + 5) (by
            rcases hp_mem with rfl | rfl | rfl <;> unfold IsCyclic6 <;> fin_cases k <;> decide)
          have heq' : det3 (v k) (v p) (v (k + 5)) = -(‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k +
            1))‖ * det3 (v (k + 5)) (v k) (v (k + 1))) := by
            conv_lhs => rw [det3_cyclic, det3_cyclic]; unfold det3; rw [hanti', dot3_smul_right]
            unfold det3; simp only [div_eq_mul_inv]; ring
          exact (det3_neg_scale_absurd6 (div_pos hc0p hc01) hdet_ear_pos (heq' ▸ hge1)).elim
      have hobt := hobtuse_dot (hcase_k1 p hp_mem hd_01p_zero).1
      rw [hμ_eq, hpar01p, dot3_smul_right, dot3_smul_right, cross3_anticomm (v (k + 1)) (v k),
          show dot3 (cross3 (v (k + 5)) (v k)) (-(cross3 (v (k + 1)) (v k))) = -(dot3 (cross3 (v (k
            + 5)) (v k)) (cross3 (v (k + 1)) (v k))) by unfold dot3; simp; ring, norm_neg]
      exact mul_pos hμ_pos (mul_pos (div_pos hc0p hc10) (by linarith))

/-- **Move 3 (`Fin 6`)**:
If `v` minimizes `tau6` on `Poly6 d_min` with `tau6 v < 0.72`, all 9 diagonals are `> 3.01`,
`poly6Angle v k < π`, AND (`poly6Angle v (k+1) < π` OR `π / 2 < poly6Angle v k`),
then **`dist (v k) (v (k+1)) = 2`**! -/
theorem rodrigues_shrink_edge_eq_two6 {d_min : ℝ} (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    (h_mono : TaumMonoY5)
    {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min)
    (hmin : ∀ w ∈ Poly6 d_min, tau6 v ≤ tau6 w)
    (hdiag2 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2)))
    (hdiag3 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 3)))
    (htau : tau6 v < 0.72)
    (k : Fin 6)
    (hk_lt : poly6Angle v k < Real.pi)
    (h_next_or_obtuse : poly6Angle v (k + 1) < Real.pi ∨ Real.pi / 2 < poly6Angle v k) :
    dist (v k) (v (k + 1)) = 2 := by
  by_contra hne
  have he_gt2 : 2 < dist (v k) (v (k + 1)) := lt_of_le_of_ne (hv.2.1 k).1 (Ne.symm hne)
  obtain ⟨hc1, _, _, hc5⟩ := poly6_cross3_step12 hd_lo hv k
  have hnorm_pos : ∀ i : Fin 6, 0 < ‖v i‖ := fun i => by linarith [(hv.1 i).1]
  have hu_ne : v (k + 5) ≠ 0 := norm_pos_iff.mp (hnorm_pos (k + 5))
  have hk_pos : 0 < poly6Angle v k := by
    rw [poly6Angle_eq_dihTri_adj hd_lo hv k]; unfold dihTri
    have h301 : 3.01 ≤ dist (v (k + 1)) (v (k + 5)) := by have h := (hdiag2 (k + 5)).le; rwa [f6_52,
      dist_comm] at h
    have he5 : 2 ≤ dist (v k) (v (k + 5)) ∧ dist (v k) (v (k + 5)) ≤ 2.52 := by
      have h := hv.2.1 (k + 5)
      rwa [f6_51, dist_comm] at h
    exact dihY_pos_of_diag_ge_301 (hv.1 k).1 (hv.1 k).2 (hv.1 (k + 1)).1 (hv.1 (k + 1)).2
      (hv.1 (k + 5)).1 (hv.1 (k + 5)).2 h301 he5.1 he5.2 (hv.2.1 k).1 (hv.2.1 k).2
  have hdet_ear_pos : 0 < det3 (v (k + 5)) (v k) (v (k + 1)) := by
    rw [det3_cyclic]
    have h_eq := poly6Angle_eq_dihTri_adj hd_lo hv k
    rw [h_eq] at hk_pos hk_lt
    exact det3_pos_of_dihTri_lt_pi (hnorm_pos k) hc1 hc5
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift k 1 5 (by decide))) hk_pos hk_lt
  have hobtuse_dot : poly6Angle v (k + 1) = Real.pi → dot3 (cross3 (v (k + 5)) (v k)) (cross3 (v (k
    + 1)) (v k)) < 0 := fun hpi1 => by
    have hobt : Real.pi / 2 < poly6Angle v k := by rcases h_next_or_obtuse with hlt1 | hobt <;>
      linarith
    rw [poly6Angle_eq_dihTri_adj hd_lo hv k] at hobt
    have hcos_neg := Real.cos_neg_of_pi_div_two_lt_of_lt hobt (by
      linarith [poly6Angle_eq_dihTri_adj hd_lo hv k])
    rw [(cos_sin_dihTri (hnorm_pos k) hc1 hc5 (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift k 1 5 (by
      decide)))).1] at hcos_neg
    rw [cross3_anticomm (v k) (v (k + 5)), cross3_anticomm (v k) (v (k + 1)), dot3_comm, show ∀ x y
      : V3, dot3 (-x) (-y) = dot3 x y from fun x y => by unfold dot3; simp]
    linarith [(div_lt_iff₀ (mul_pos hc1 hc5)).mp hcos_neg]
  let v' : ℝ → Fin 6 → V3 := fun θ => Function.update v k (rodrigues (v (k + 5)) θ (v k))
  have hv'_cont : Continuous v' := continuous_pi fun i => by
    by_cases hik : i = k
    · subst hik
      simp only [v', Function.update_self]
      exact continuous_rodrigues _ _
    · simp only [v', Function.update_of_ne hik]
      exact continuous_const
  have hv'0 : v' 0 = v := by ext i; by_cases hik : i = k <;> simp [v', rodrigues_zero, hik]
  have hev_e_lt : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist (rodrigues (v (k + 5)) θ (v k)) (v (k
    + 1)) < dist (v k) (v (k + 1)) := by
    filter_upwards [eventually_lt_of_hasDerivAt_neg (hasDerivAt_dist_sq_rodrigues hu_ne (v k) (v (k
      + 1))) (by have := inv_pos.mpr (hnorm_pos (k + 5)); nlinarith)] with θ hθ
    rw [rodrigues_zero] at hθ; nlinarith [dist_nonneg (x := rodrigues (v (k + 5)) θ (v k)) (y := v
      (k + 1)), dist_nonneg (x := v k) (y := v (k + 1))]
  have hev_det : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ p q : Fin 6, IsCyclic6 k p q → 0 ≤ det3
    (rodrigues (v (k + 5)) θ (v k)) (v p) (v q) := by
    rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q; rw
      [Filter.eventually_all]; intro hkpq
    by_cases hpos : 0 < det3 (v k) (v p) (v q)
    · have hev : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < det3 (rodrigues (v (k + 5)) θ (v k)) (v
      p) (v q) :=
        eventually_gt_cont6 (continuous_det3.comp ((continuous_rodrigues _ _).prodMk
          (continuous_const.prodMk continuous_const))) (by simpa [rodrigues_zero] using hpos)
      filter_upwards [hev] with θ hθ; exact hθ.le
    · have hzero : det3 (v k) (v p) (v q) = 0 := le_antisymm (le_of_not_gt hpos) (hv.2.2.2.2.1 _ _ _
      hkpq)
      have hd_pos := mul_pos (inv_pos.mpr (hnorm_pos (k + 5))) (rodrigues_det3_deriv_pos6 hd_lo hv
        hdiag2 htau k hk_lt hdet_ear_pos hobtuse_dot hkpq hzero)
      filter_upwards [eventually_gt_of_hasDerivAt_pos (hasDerivAt_det3_rodrigues (v (k + 5)) (v k)
        (v p) (v q)) hd_pos] with θ hθ; rw [rodrigues_zero, hzero] at hθ; exact hθ.le
  have hev_e_gt2 : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < dist (rodrigues (v (k + 5)) θ (v k))
    (v (k + 1)) :=
    eventually_gt_cont6 ((continuous_rodrigues _ _).dist continuous_const) (by simpa
      [rodrigues_zero] using he_gt2)
  obtain ⟨θ, _, he_lt, he_gt2', ⟨htdiag2, htdiag3, htang⟩, htdet⟩ :=
    exists_pos_of_eventually_nhdsWithin
    (hev_e_lt.and (hev_e_gt2.and ((eventually_update_diag_ang6 hd_lo hv hdiag2 hdiag3 hv'_cont
      hv'0).and hev_det)))
  have hmem := poly6_update_mem hd_lo hd_hi hv k (rodrigues (v (k + 5)) θ (v k))
    (by rw [norm_rodrigues hu_ne]; exact hv.1 k)
    ⟨he_gt2'.le, le_trans he_lt.le (hv.2.1 k).2⟩ (by
      rw [dist_rodrigues_axis hu_ne]
      have h := hv.2.1 (k + 5)
      rwa [f6_51] at h) htdiag2 htdiag3 htdet htang
  have htau_lt : tau6 (v' θ) < tau6 v := by
    rw [tau6_eq_ear_add_rest hd_lo hmem k, tau6_eq_ear_add_rest hd_lo hv k]
    simp only [Function.update_self, Function.update_of_ne (fin6_ne_add k (by decide : (1 : Fin 6) ≠
      0)).symm,
      Function.update_of_ne (fin6_ne_add k (by decide : (2 : Fin 6) ≠ 0)).symm,
        Function.update_of_ne (fin6_ne_add k (by decide : (3 : Fin 6) ≠ 0)).symm,
      Function.update_of_ne (fin6_ne_add k (by decide : (4 : Fin 6) ≠ 0)).symm,
        Function.update_of_ne (fin6_ne_add k (by decide : (5 : Fin 6) ≠ 0)).symm]
    have htau_swap : ∀ a b c : V3, tauTri a b c = tauTri a c b := fun a b c => by
      rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum, dihTri_sym a b c, dihTri_sym b c a,
        dihTri_sym c a b]
      ring
    suffices hlt : tauTri (rodrigues (v (k + 5)) θ (v k)) (v (k + 5)) (v (k + 1)) < tauTri (v k) (v
      (k + 5)) (v (k + 1)) by rw [htau_swap (rodrigues _ _ _), htau_swap (v k)]; linarith
    unfold tauTri; rw [norm_rodrigues hu_ne, dist_comm (rodrigues (v (k + 5)) θ (v k)) (v (k + 5)),
      dist_rodrigues_axis hu_ne, dist_comm (v (k + 5)) (v k)]
    have h301 : 3.01 ≤ dist (v (k + 5)) (v (k + 1)) := by have h := (hdiag2 (k + 5)).le; rwa [f6_52]
      at h
    have he5 : 2 ≤ dist (v k) (v (k + 5)) ∧ dist (v k) (v (k + 5)) ≤ 2.52 := by
      have h := hv.2.1 (k + 5)
      rwa [f6_51, dist_comm] at h
    have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
    exact h_mono ‖v k‖ ‖v (k + 5)‖ ‖v (k + 1)‖ (dist (v (k + 5)) (v (k + 1))) (dist (v k) (v (k +
      1))) (dist (rodrigues (v (k + 5)) θ (v k)) (v (k + 1))) (dist (v k) (v (k + 5)))
      (hv.1 k).1 (hv.1 k).2 (hv.1 (k + 5)).1 (hv.1 (k + 5)).2 (hv.1 (k + 1)).1 (hv.1 (k + 1)).2 h301
        he_gt2'.le he_lt (by linarith [(hv.2.1 k).2]) he5.1 (by linarith [he5.2]) (Or.inl (hv.2.1
        k).2)
      (by unfold deltaY; simp only [hsq]; rw [← norm_rodrigues hu_ne θ (v k), dist_comm (v k) (v (k
        + 5)), ← dist_rodrigues_axis hu_ne θ (v k), dist_comm (v (k + 5)) (rodrigues (v (k + 5)) θ
        (v k)), ← four_det3_sq_eq_deltaX]; positivity)
      (by unfold deltaY; simp only [hsq, ← four_det3_sq_eq_deltaX]; positivity)
  linarith [hmin (v' θ) hmem]

/-! ## 5. MASTER VARIATIONAL DICHOTOMY THEOREM (`poly6_lexMin_dichotomy`) -/

/-- **MASTER VARIATIONAL REDUCTION FOR `Fin 6 → V3`**:
Any lexicographic minimizer `v` of `(tau6, bbIndex6)` on `Poly6 d_min` (`2 ≤ d_min ≤ 3.01`)
with `tau6 v < 0.72` satisfies:
- **EITHER** some short diagonal `dist (v i) (v (i + 2)) ≤ 3.01`,
- **OR** some main diagonal `dist (v i) (v (i + 3)) ≤ 3.01`,
- **OR** ALL 6 perimeter edges equal `2` AND all 9 diagonals are `> 3.01` (`6T1`)! -/
theorem poly6_lexMin_dichotomy {d_min : ℝ} (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    (h_mono : TaumMonoY5)
    {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min)
    (hmin : ∀ w ∈ Poly6 d_min, tau6 v ≤ tau6 w)
    (hlex : ∀ w ∈ Poly6 d_min, tau6 w = tau6 v → bbIndex6 v ≤ bbIndex6 w)
    (htau : tau6 v < 0.72) :
    (∃ i : Fin 6, dist (v i) (v (i + 2)) ≤ 3.01) ∨
    (∃ i : Fin 6, dist (v i) (v (i + 3)) ≤ 3.01) ∨
    (∀ i : Fin 6, dist (v i) (v (i + 1)) = 2 ∧ 3.01 < dist (v i) (v (i + 2)) ∧ 3.01 < dist (v i) (v
      (i + 3))) := by
  by_cases hex_d2 : ∃ i : Fin 6, dist (v i) (v (i + 2)) ≤ 3.01
  · exact Or.inl hex_d2
  · by_cases hex_d3 : ∃ i : Fin 6, dist (v i) (v (i + 3)) ≤ 3.01
    · exact Or.inr (Or.inl hex_d3)
    · right; right
      have hdiag2 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2)) := fun i => lt_of_not_ge (fun h =>
        hex_d2 ⟨i, h⟩)
      have hdiag3 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 3)) := fun i => lt_of_not_ge (fun h =>
        hex_d3 ⟨i, h⟩)
      have hex_eq2 : ∃ i : Fin 6, dist (v i) (v (i + 1)) = 2 := by
        by_contra hnone
        have hall_gt : ∀ i : Fin 6, 2 < dist (v i) (v (i + 1)) := fun i => lt_of_le_of_ne (hv.2.1
          i).1 (fun h => hnone ⟨i, h.symm⟩)
        have hall_norm2 : ∀ i : Fin 6, ‖v i‖ = 2 := fun i =>
          norm_eq_two_of_both_edges_gt_two6 hd_lo hd_hi hv hmin hdiag2 hdiag3 i (hall_gt i)
            (by have h := hall_gt (i + 5); rwa [f6_51] at h)
        obtain ⟨k, hk_lt⟩ := exists_angle_lt_pi6 hd_lo hv htau
        have hk_obt : Real.pi / 2 < poly6Angle v k := by
          rw [poly6Angle_eq_dihTri_adj hd_lo hv k]; unfold dihTri
          have h301 : 3.01 ≤ dist (v (k + 1)) (v (k + 5)) := by
            have h := (hdiag2 (k + 5)).le
            rwa [f6_52, dist_comm] at h
          have he5 : 2 ≤ dist (v k) (v (k + 5)) ∧ dist (v k) (v (k + 5)) ≤ 2.52 := by
            have h := hv.2.1 (k + 5)
            rwa [f6_51, dist_comm] at h
          exact dihY_gt_pi_div_two_of_deltaX4_neg (deltaX4_neg_of_y2_y3_eq2 (hv.1 k).1 (hv.1 k).2
            (hall_norm2 (k + 1)) (hall_norm2 (k + 5)) h301 he5.1 he5.2 (hv.2.1 k).1 (hv.2.1 k).2)
        linarith [hall_gt k, rodrigues_shrink_edge_eq_two6 hd_lo hd_hi h_mono hv hmin hdiag2 hdiag3
          htau k hk_lt (Or.inr hk_obt)]
      have hprop : ∀ m : Fin 6, dist (v (m + 5)) (v m) = 2 → dist (v m) (v (m + 1)) = 2 := by
        intro m hm5; by_contra hne1
        have hm1_gt : 2 < dist (v m) (v (m + 1)) := lt_of_le_of_ne (hv.2.1 m).1 (Ne.symm hne1)
        have hm_lt : poly6Angle v m < Real.pi := lt_of_le_of_ne (hv.2.2.2.2.2 m) fun hflat =>
          hne1 ((flat_vertex_edges_eq_or_gt6 hd_lo hd_hi hv hlex hdiag2 hdiag3 m hflat).mp hm5)
        by_cases hm1_flat : poly6Angle v (m + 1) = Real.pi
        · have hm1_next_gt : 2 < dist (v (m + 1)) (v (m + 1 + 1)) := lt_of_le_of_ne (hv.2.1 (m +
          1)).1 fun heq => by
            have := (flat_vertex_edges_eq_or_gt6 hd_lo hd_hi hv hlex hdiag2 hdiag3 (m + 1)
              hm1_flat).mpr heq.symm
            rw [f6_15] at this; exact hne1 this
          have hnorm_m1 := norm_eq_two_of_both_edges_gt_two6 hd_lo hd_hi hv hmin hdiag2 hdiag3 (m +
            1) hm1_next_gt (by rw [f6_15]; exact hm1_gt)
          have hm_obt : Real.pi / 2 < poly6Angle v m := by
            rw [poly6Angle_eq_dihTri_adj hd_lo hv m]; unfold dihTri
            exact dihY_gt_pi_div_two_of_deltaX4_neg (deltaX4_neg_of_y2_y5_eq2 (hv.1 m).1 (hv.1 m).2
              hnorm_m1
              (hv.1 (m + 5)).1 (hv.1 (m + 5)).2 (by have h := (hdiag2 (m + 5)).le; rwa [f6_52,
                dist_comm] at h)
              (by rw [dist_comm]; exact hm5) (hv.2.1 m).1 (hv.2.1 m).2)
          exact hne1 (rodrigues_shrink_edge_eq_two6 hd_lo hd_hi h_mono hv hmin hdiag2 hdiag3 htau m
            hm_lt (Or.inr hm_obt))
        · exact hne1 (rodrigues_shrink_edge_eq_two6 hd_lo hd_hi h_mono hv hmin hdiag2 hdiag3 htau m
          hm_lt
            (Or.inl (lt_of_le_of_ne (hv.2.2.2.2.2 (m + 1)) hm1_flat)))
      have hstep : ∀ i : Fin 6, dist (v i) (v (i + 1)) = 2 → dist (v (i + 1)) (v (i + 2)) = 2 := fun
        i hi => by
        have h := hprop (i + 1) (by rw [f6_15]; exact hi); rwa [f6_11] at h
      obtain ⟨j, hj⟩ := hex_eq2
      have h1 : dist (v (j + 1)) (v (j + 1 + 1)) = 2 := by rw [f6_11]; exact hstep j hj
      have h2 : dist (v (j + 2)) (v (j + 2 + 1)) = 2 := by
        have h := hstep (j + 1) h1
        rw [f6_11, f6_12] at h
        rwa [f6_21]
      have h3 : dist (v (j + 3)) (v (j + 3 + 1)) = 2 := by
        have h := hstep (j + 2) h2
        rw [f6_21, f6_22] at h
        rwa [f6_31]
      have h4 : dist (v (j + 4)) (v (j + 4 + 1)) = 2 := by
        have h := hstep (j + 3) h3
        rw [f6_31, f6_32] at h
        rwa [f6_41]
      have h5 : dist (v (j + 5)) (v (j + 5 + 1)) = 2 := by
        have h := hstep (j + 4) h4
        rw [f6_41, f6_42] at h
        rwa [f6_51]
      intro i; refine ⟨?_, hdiag2 i, hdiag3 i⟩
      have hd : i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i = j + 3 ∨ i = j + 4 ∨ i = j + 5 := by fin_cases i
        <;> fin_cases j <;> decide
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end Kepler.Text.Local.PentHexDirect
