/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreSoundL2Plus
public import LeanPool.Kepler.Nli.Engines.LpCompact.Bridges
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesEulerCos

/-!
# Bridges L2Plus Math

Kepler.Nli.Engines.LpCompact.BridgesL2Plus — Analytic Bridges & DAG Fold Soundness for `LpCompact`
L2+.

Pure-additive companion to `Bridges.lean` & `BridgesEulerCos.lean` (compiled ONCE, ZERO modification
to any existing `LpCompact` module).

Contents:
1. Generalized weighted unimodality (`min_at_endpoints_of_weighted_deriv_neg`) and
   multi-variable pointwise Fermat-Positivity (`pos_of_fermat_disj_1D`, `pos_of_fermat_disj_2D`,
   `pos_of_fermat_disj_3D`) — pure 1st-order MVT, Standard Three.
2. Exact Taylor remainder bounds for `cosPoly10` & `sinPoly9` + `SolTan`
(`solY_gt/lt_of_solTan_sq/sqrt`)
   and `RhazimCos` (`rhazim_gt/lt_of_rhazimCos`) analytic bridges.
3. Exact algebraic derivative & weighted-unimodality identities for `M_only` (`-M'`),
   `M/u` (`Delta - x4 * Delta'`), `u/y4^2`, `CleanDerivLin`, `PureConc`, and `SimplexConc`.
4. Compositional `FoldI evalLpFunI` & `*_pos_of_treeL2Plus` soundness for ALL 8 new L2+ DAG
   builders (plus `cosElim_pos_of_treeL2Plus` for `mkCosElimAdapter` under `checkLpTreeL2Plus`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain sumX deltaXY euler_deltaX_eq)
open Kepler.Nli.Engines.OxCompact (mk2 mkc mks mk7)
open Filter
open scoped Topology


/-! ## 1. Generalized Weighted Unimodality & Multi-Variable Pointwise Fermat-Positivity -/

/-- **Generalized Weighted Unimodality**: if `W > 0` and `(W * g')' ≤ 0` on `(a, b)`,
then `min (g a) (g b) ≤ g t` for all `t ∈ [a, b]`. -/
theorem min_at_endpoints_of_weighted_deriv_neg {g g' W h' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hWpos : ∀ t ∈ Set.Icc a b, 0 < W t)
    (hWg : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => W s * g' s) (h' t) t)
    (hneg : ∀ t ∈ Set.Ioo a b, h' t ≤ 0)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    min (g a) (g b) ≤ g t := by
  set h : ℝ → ℝ := fun s => W s * g' s
  have hanti : AntitoneOn h (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun s hs => (hWg s hs).continuousAt.continuousWithinAt)
      (by rw [interior_Icc]; exact fun s hs => (hWg s (Set.Ioo_subset_Icc_self
        hs)).differentiableAt.differentiableWithinAt)
      (by
        rw [interior_Icc]
        intro s hs
        rw [(hWg s (Set.Ioo_subset_Icc_self hs)).deriv]
        exact hneg s hs)
  by_contra hlt
  push Not at hlt
  have hta : g t < g a := lt_of_lt_of_le hlt (min_le_left _ _)
  have htb : g t < g b := lt_of_lt_of_le hlt (min_le_right _ _)
  have hat : a < t := lt_of_le_of_ne ht.1 (fun he => by subst he; linarith)
  have htb_lt : t < b := lt_of_le_of_ne ht.2 (fun he => by subst he; linarith)
  have hcont : ContinuousOn g (Set.Icc a b) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Icc a b) := fun s hs => (hg s
    hs).differentiableAt.differentiableWithinAt
  obtain ⟨c1, hc1, hslope1⟩ := exists_deriv_eq_slope g hat
    (hcont.mono (Set.Icc_subset_Icc_right ht.2))
    (hdiff.mono (Set.Subset.trans Set.Ioo_subset_Icc_self (Set.Icc_subset_Icc_right ht.2)))
  obtain ⟨c2, hc2, hslope2⟩ := exists_deriv_eq_slope g htb_lt
    (hcont.mono (Set.Icc_subset_Icc_left ht.1))
    (hdiff.mono (Set.Subset.trans Set.Ioo_subset_Icc_self (Set.Icc_subset_Icc_left ht.1)))
  have hc1m : c1 ∈ Set.Icc a b := ⟨le_of_lt hc1.1, le_trans (le_of_lt hc1.2) ht.2⟩
  have hc2m : c2 ∈ Set.Icc a b := ⟨le_trans ht.1 (le_of_lt hc2.1), le_of_lt hc2.2⟩
  rw [(hg c1 hc1m).deriv] at hslope1
  rw [(hg c2 hc2m).deriv] at hslope2
  have hg1_neg : g' c1 < 0 := by rw [hslope1]; exact div_neg_of_neg_of_pos (by linarith) (by
    linarith)
  have hg2_pos : 0 < g' c2 := by rw [hslope2]; exact div_pos (by linarith) (by linarith)
  have hh1_neg : h c1 < 0 := mul_neg_of_pos_of_neg (hWpos c1 hc1m) hg1_neg
  have hh2_pos : 0 < h c2 := mul_pos (hWpos c2 hc2m) hg2_pos
  have hle : h c2 ≤ h c1 := hanti hc1m hc2m (le_of_lt (lt_trans hc1.2 hc2.1))
  linarith

/-- Pure 1st-order MVT contradiction at an interior local minimum when `(W * g')'(t₀) < 0`
with `W > 0` and `g'(t₀) = 0` (ZERO 2nd-derivative-test theorem needed!). -/
theorem not_isLocalMin_of_weighted_deriv_neg {g g' W : ℝ → ℝ} {t₀ h' : ℝ}
    (_hg0 : HasDerivAt g (g' t₀) t₀)
    (hg'_zero : g' t₀ = 0)
    (hW_ev : ∀ᶠ t in 𝓝 t₀, 0 < W t)
    (hg_ev : ∀ᶠ t in 𝓝 t₀, HasDerivAt g (g' t) t)
    (hWg : HasDerivAt (fun s => W s * g' s) h' t₀)
    (hh'_neg : h' < 0) :
    ¬ IsLocalMin g t₀ := by
  intro hmin
  -- From `HasDerivAt h h' t₀` with `h t₀ = 0` and `h' < 0`, `h t < 0` for `t ∈ (t₀, t₀ + δ]`
  have hh0 : W t₀ * g' t₀ = 0 := by rw [hg'_zero, mul_zero]
  have hsl := hWg.tendsto_slope_zero_right
  have hev_sl : ∀ᶠ d in 𝓝[>] (0 : ℝ), d⁻¹ • (W (t₀ + d) * g' (t₀ + d) - W t₀ * g' t₀) < 0 :=
    hsl.eventually (Iio_mem_nhds hh'_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_sl
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := hev_sl
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.eventually_nhds_iff.mp (hW_ev.and (hg_ev.and hmin))
  set δ : ℝ := min (δ1 / 2) (δ2 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hIcc_sub : ∀ s ∈ Set.Icc t₀ (t₀ + δ), dist s t₀ < δ2 := by
    intro s hs
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
    have : δ ≤ δ2 / 2 := min_le_right _ _
    linarith [hs.2]
  have hcont : ContinuousOn g (Set.Icc t₀ (t₀ + δ)) := fun s hs =>
    (hδ2 (hIcc_sub s hs)).2.1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo t₀ (t₀ + δ)) := fun s hs =>
    (hδ2 (hIcc_sub s (Set.Ioo_subset_Icc_self hs))).2.1.differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g (show t₀ < t₀ + δ by linarith) hcont hdiff
  have hc_sub : dist c t₀ < δ2 := hIcc_sub c (Set.Ioo_subset_Icc_self hc)
  have hWc_pos : 0 < W c := (hδ2 hc_sub).1
  have hgc : deriv g c = g' c := (hδ2 hc_sub).2.1.deriv
  set d := c - t₀
  have hd_pos : 0 < d := by linarith [hc.1]
  have hd_lt : dist d 0 < δ1 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hd_pos]
    have : δ ≤ δ1 / 2 := min_le_left _ _
    linarith [hc.2]
  have hneg_sl := hδ1 hd_lt (Set.mem_Ioi.mpr hd_pos)
  rw [hh0, sub_zero, smul_eq_mul, show t₀ + d = c by ring] at hneg_sl
  have hhc_neg : W c * g' c < 0 := by
    have hd_inv : 0 < d⁻¹ := inv_pos.mpr hd_pos
    nlinarith
  have hgc_neg : g' c < 0 := by nlinarith
  rw [hgc] at hslope
  have hlt : g (t₀ + δ) < g t₀ := by
    have : (g (t₀ + δ) - g t₀) / (t₀ + δ - t₀) < 0 := by rw [← hslope]; exact hgc_neg
    have hden : 0 < t₀ + δ - t₀ := by linarith
    rw [div_lt_iff₀ hden] at this; linarith
  have hge : g t₀ ≤ g (t₀ + δ) := (hδ2 (hIcc_sub (t₀ + δ) ⟨le_of_lt (by linarith), le_rfl⟩)).2.2
  linarith

/-- **1D Pointwise Fermat-Positivity**: if `F > 0` at endpoints `{a, b}` and at every interior
point `t ∈ (a, b)` at least one of `F t > 0`, `F' t > 0`, `F' t < 0`, or `-(W * F')'(t) > 0`
(for some locally positive weight `W`) holds, then `F > 0` on all of `[a, b]`. -/
theorem pos_of_fermat_disj_1D {F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hFa : 0 < F a) (hFb : 0 < F b)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hdisj : ∀ t ∈ Set.Ioo a b,
      0 < F t ∨ 0 < F' t ∨ F' t < 0 ∨
      ∃ (W : ℝ → ℝ) (h' : ℝ), (∀ᶠ s in 𝓝 t, 0 < W s) ∧
        HasDerivAt (fun s => W s * F' s) h' t ∧ h' < 0) :
    ∀ t ∈ Set.Icc a b, 0 < F t := by
  have hcont : ContinuousOn F (Set.Icc a b) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hcont
  have hpos₀ : 0 < F t₀ := by
    by_cases ha : t₀ = a
    · subst ha; exact hFa
    · by_cases hb : t₀ = b
      · subst hb; exact hFb
      · have ht₀_oo : t₀ ∈ Set.Ioo a b :=
          ⟨lt_of_le_of_ne ht₀.1 (Ne.symm ha), lt_of_le_of_ne ht₀.2 hb⟩
        have hloc : IsLocalMin F t₀ := hmin.isLocalMin (Icc_mem_nhds ht₀_oo.1 ht₀_oo.2)
        have hd0 : F' t₀ = 0 := hloc.hasDerivAt_eq_zero (hF t₀ ht₀)
        rcases hdisj t₀ ht₀_oo with hpos | hgt | hlt | ⟨W, h', hW_ev, hWg, hh'_neg⟩
        · exact hpos
        · linarith
        · linarith
        · have hg_ev : ∀ᶠ s in 𝓝 t₀, HasDerivAt F (F' s) s := by
            filter_upwards [Icc_mem_nhds ht₀_oo.1 ht₀_oo.2] with s hs; exact hF s hs
          exact absurd hloc (not_isLocalMin_of_weighted_deriv_neg (hF t₀ ht₀) hd0 hW_ev hg_ev hWg
            hh'_neg)
  intro t ht
  exact lt_of_lt_of_le hpos₀ (hmin ht)

/-- **2D Pointwise Fermat-Positivity**: if `F` is continuous on `K = [a1,b1] × [a2,b2]`,
strictly positive on all 4 boundary edges, and at every interior point `(t1, t2)` satisfies
`F > 0 ∨ ∂₁F > 0 ∨ ∂₁F < 0 ∨ ∂₂F > 0 ∨ ∂₂F < 0 ∨ -(W₁ ∂₁F)' > 0 ∨ -(W₂ ∂₂F)' > 0`,
then `F > 0` on all of `K`! -/
theorem pos_of_fermat_disj_2D {F F1 F2 : ℝ → ℝ → ℝ} {a1 b1 a2 b2 : ℝ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2))
    (hbdr : ∀ t1 ∈ Set.Icc a1 b1, ∀ t2 ∈ Set.Icc a2 b2,
      (t1 = a1 ∨ t1 = b1 ∨ t2 = a2 ∨ t2 = b2) → 0 < F t1 t2)
    (hD1 : ∀ t1 ∈ Set.Icc a1 b1, ∀ t2 ∈ Set.Icc a2 b2, HasDerivAt (fun s => F s t2) (F1 t1 t2) t1)
    (hD2 : ∀ t1 ∈ Set.Icc a1 b1, ∀ t2 ∈ Set.Icc a2 b2, HasDerivAt (fun s => F t1 s) (F2 t1 t2) t2)
    (hdisj : ∀ t1 ∈ Set.Ioo a1 b1, ∀ t2 ∈ Set.Ioo a2 b2,
      0 < F t1 t2 ∨ 0 < F1 t1 t2 ∨ F1 t1 t2 < 0 ∨ 0 < F2 t1 t2 ∨ F2 t1 t2 < 0 ∨
      (∃ (W : ℝ → ℝ) (h' : ℝ), (∀ᶠ s in 𝓝 t1, 0 < W s) ∧
        HasDerivAt (fun s => W s * F1 s t2) h' t1 ∧ h' < 0) ∨
      (∃ (W : ℝ → ℝ) (h' : ℝ), (∀ᶠ s in 𝓝 t2, 0 < W s) ∧
        HasDerivAt (fun s => W s * F2 t1 s) h' t2 ∧ h' < 0)) :
    ∀ t1 ∈ Set.Icc a1 b1, ∀ t2 ∈ Set.Icc a2 b2, 0 < F t1 t2 := by
  have hne : (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2).Nonempty :=
    (Set.nonempty_Icc.mpr h1).prod (Set.nonempty_Icc.mpr h2)
  obtain ⟨⟨t1, t2⟩, ⟨ht1, ht2⟩, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne hcont
  have hpos₀ : 0 < F t1 t2 := by
    by_cases hb : t1 = a1 ∨ t1 = b1 ∨ t2 = a2 ∨ t2 = b2
    · exact hbdr t1 ht1 t2 ht2 hb
    · push Not at hb
      obtain ⟨ha1, hb1, ha2, hb2⟩ := hb
      have ht1_oo : t1 ∈ Set.Ioo a1 b1 := ⟨lt_of_le_of_ne ht1.1 (Ne.symm ha1), lt_of_le_of_ne ht1.2
        hb1⟩
      have ht2_oo : t2 ∈ Set.Ioo a2 b2 := ⟨lt_of_le_of_ne ht2.1 (Ne.symm ha2), lt_of_le_of_ne ht2.2
        hb2⟩
      have hloc1 : IsLocalMin (fun s => F s t2) t1 := by
        filter_upwards [Icc_mem_nhds ht1_oo.1 ht1_oo.2] with s hs
        exact hmin (show (s, t2) ∈ Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 from ⟨hs, ht2⟩)
      have hloc2 : IsLocalMin (fun s => F t1 s) t2 := by
        filter_upwards [Icc_mem_nhds ht2_oo.1 ht2_oo.2] with s hs
        exact hmin (show (t1, s) ∈ Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 from ⟨ht1, hs⟩)
      have hd1 : F1 t1 t2 = 0 := hloc1.hasDerivAt_eq_zero (hD1 t1 ht1 t2 ht2)
      have hd2 : F2 t1 t2 = 0 := hloc2.hasDerivAt_eq_zero (hD2 t1 ht1 t2 ht2)
      rcases hdisj t1 ht1_oo t2 ht2_oo with
        hpos | h1p | h1n | h2p | h2n | ⟨W, h', hW_ev, hWg, hh'_neg⟩ | ⟨W, h', hW_ev, hWg, hh'_neg⟩
      · exact hpos
      · linarith
      · linarith
      · linarith
      · linarith
      · have hg_ev : ∀ᶠ s in 𝓝 t1, HasDerivAt (fun r => F r t2) (F1 s t2) s := by
          filter_upwards [Icc_mem_nhds ht1_oo.1 ht1_oo.2] with s hs; exact hD1 s hs t2 ht2
        exact absurd hloc1 (not_isLocalMin_of_weighted_deriv_neg (hD1 t1 ht1 t2 ht2) hd1 hW_ev hg_ev
          hWg hh'_neg)
      · have hg_ev : ∀ᶠ s in 𝓝 t2, HasDerivAt (fun r => F t1 r) (F2 t1 s) s := by
          filter_upwards [Icc_mem_nhds ht2_oo.1 ht2_oo.2] with s hs; exact hD2 t1 ht1 s hs
        exact absurd hloc2 (not_isLocalMin_of_weighted_deriv_neg (hD2 t1 ht1 t2 ht2) hd2 hW_ev hg_ev
          hWg hh'_neg)
  intro s1 hs1 s2 hs2
  exact lt_of_lt_of_le hpos₀ (hmin (show (s1, s2) ∈ Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 from ⟨hs1, hs2⟩))

/-- **3D Pointwise Fermat-Positivity**: covers `C1_std6_c171` (`S_3` 3-var Fermat on `(y4, y5,
y6)`). -/
theorem pos_of_fermat_disj_3D {F F1 F2 F3 : ℝ → ℝ → ℝ → ℝ} {a1 b1 a2 b2 a3 b3 : ℝ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3)
    (hcont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2)
      ((Set.Icc a1 b1 ×ˢ Set.Icc a2 b2) ×ˢ Set.Icc a3 b3))
    (hbdr : ∀ t1 ∈ Set.Icc a1 b1, ∀ t2 ∈ Set.Icc a2 b2, ∀ t3 ∈ Set.Icc a3 b3,
      (t1 = a1 ∨ t1 = b1 ∨ t2 = a2 ∨ t2 = b2 ∨ t3 = a3 ∨ t3 = b3) → 0 < F t1 t2 t3)
    (hD1 : ∀ t1 ∈ Set.Icc a1 b1, ∀ t2 ∈ Set.Icc a2 b2, ∀ t3 ∈ Set.Icc a3 b3,
      HasDerivAt (fun s => F s t2 t3) (F1 t1 t2 t3) t1)
    (hD2 : ∀ t1 ∈ Set.Icc a1 b1, ∀ t2 ∈ Set.Icc a2 b2, ∀ t3 ∈ Set.Icc a3 b3,
      HasDerivAt (fun s => F t1 s t3) (F2 t1 t2 t3) t2)
    (hD3 : ∀ t1 ∈ Set.Icc a1 b1, ∀ t2 ∈ Set.Icc a2 b2, ∀ t3 ∈ Set.Icc a3 b3,
      HasDerivAt (fun s => F t1 t2 s) (F3 t1 t2 t3) t3)
    (hdisj : ∀ t1 ∈ Set.Ioo a1 b1, ∀ t2 ∈ Set.Ioo a2 b2, ∀ t3 ∈ Set.Ioo a3 b3,
      0 < F t1 t2 t3 ∨ 0 < F1 t1 t2 t3 ∨ F1 t1 t2 t3 < 0 ∨
      0 < F2 t1 t2 t3 ∨ F2 t1 t2 t3 < 0 ∨ 0 < F3 t1 t2 t3 ∨ F3 t1 t2 t3 < 0 ∨
      (∃ (W : ℝ → ℝ) (h' : ℝ), (∀ᶠ s in 𝓝 t1, 0 < W s) ∧
        HasDerivAt (fun s => W s * F1 s t2 t3) h' t1 ∧ h' < 0) ∨
      (∃ (W : ℝ → ℝ) (h' : ℝ), (∀ᶠ s in 𝓝 t2, 0 < W s) ∧
        HasDerivAt (fun s => W s * F2 t1 s t3) h' t2 ∧ h' < 0) ∨
      (∃ (W : ℝ → ℝ) (h' : ℝ), (∀ᶠ s in 𝓝 t3, 0 < W s) ∧
        HasDerivAt (fun s => W s * F3 t1 t2 s) h' t3 ∧ h' < 0)) :
    ∀ t1 ∈ Set.Icc a1 b1, ∀ t2 ∈ Set.Icc a2 b2, ∀ t3 ∈ Set.Icc a3 b3, 0 < F t1 t2 t3 := by
  have hne : ((Set.Icc a1 b1 ×ˢ Set.Icc a2 b2) ×ˢ Set.Icc a3 b3).Nonempty :=
    ((Set.nonempty_Icc.mpr h1).prod (Set.nonempty_Icc.mpr h2)).prod (Set.nonempty_Icc.mpr h3)
  obtain ⟨⟨⟨t1, t2⟩, t3⟩, ⟨⟨ht1, ht2⟩, ht3⟩, hmin⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_isMinOn hne hcont
  have hpos₀ : 0 < F t1 t2 t3 := by
    by_cases hb : t1 = a1 ∨ t1 = b1 ∨ t2 = a2 ∨ t2 = b2 ∨ t3 = a3 ∨ t3 = b3
    · exact hbdr t1 ht1 t2 ht2 t3 ht3 hb
    · push Not at hb
      obtain ⟨ha1, hb1, ha2, hb2, ha3, hb3⟩ := hb
      have ht1_oo : t1 ∈ Set.Ioo a1 b1 := ⟨lt_of_le_of_ne ht1.1 (Ne.symm ha1), lt_of_le_of_ne ht1.2
        hb1⟩
      have ht2_oo : t2 ∈ Set.Ioo a2 b2 := ⟨lt_of_le_of_ne ht2.1 (Ne.symm ha2), lt_of_le_of_ne ht2.2
        hb2⟩
      have ht3_oo : t3 ∈ Set.Ioo a3 b3 := ⟨lt_of_le_of_ne ht3.1 (Ne.symm ha3), lt_of_le_of_ne ht3.2
        hb3⟩
      have hloc1 : IsLocalMin (fun s => F s t2 t3) t1 := by
        filter_upwards [Icc_mem_nhds ht1_oo.1 ht1_oo.2] with s hs
        exact hmin (show ((s, t2), t3) ∈ (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2) ×ˢ Set.Icc a3 b3 from
          ⟨⟨hs, ht2⟩, ht3⟩)
      have hloc2 : IsLocalMin (fun s => F t1 s t3) t2 := by
        filter_upwards [Icc_mem_nhds ht2_oo.1 ht2_oo.2] with s hs
        exact hmin (show ((t1, s), t3) ∈ (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2) ×ˢ Set.Icc a3 b3 from
          ⟨⟨ht1, hs⟩, ht3⟩)
      have hloc3 : IsLocalMin (fun s => F t1 t2 s) t3 := by
        filter_upwards [Icc_mem_nhds ht3_oo.1 ht3_oo.2] with s hs
        exact hmin (show ((t1, t2), s) ∈ (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2) ×ˢ Set.Icc a3 b3 from
          ⟨⟨ht1, ht2⟩, hs⟩)
      have hd1 : F1 t1 t2 t3 = 0 := hloc1.hasDerivAt_eq_zero (hD1 t1 ht1 t2 ht2 t3 ht3)
      have hd2 : F2 t1 t2 t3 = 0 := hloc2.hasDerivAt_eq_zero (hD2 t1 ht1 t2 ht2 t3 ht3)
      have hd3 : F3 t1 t2 t3 = 0 := hloc3.hasDerivAt_eq_zero (hD3 t1 ht1 t2 ht2 t3 ht3)
      rcases hdisj t1 ht1_oo t2 ht2_oo t3 ht3_oo with
        hpos | h1p | h1n | h2p | h2n | h3p | h3n |
        ⟨W, h', hW_ev, hWg, hh'_neg⟩ | ⟨W, h', hW_ev, hWg, hh'_neg⟩ | ⟨W, h', hW_ev, hWg, hh'_neg⟩
      · exact hpos
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · have hg_ev : ∀ᶠ s in 𝓝 t1, HasDerivAt (fun r => F r t2 t3) (F1 s t2 t3) s := by
          filter_upwards [Icc_mem_nhds ht1_oo.1 ht1_oo.2] with s hs; exact hD1 s hs t2 ht2 t3 ht3
        exact absurd hloc1 (not_isLocalMin_of_weighted_deriv_neg (hD1 t1 ht1 t2 ht2 t3 ht3) hd1
          hW_ev hg_ev hWg hh'_neg)
      · have hg_ev : ∀ᶠ s in 𝓝 t2, HasDerivAt (fun r => F t1 r t3) (F2 t1 s t3) s := by
          filter_upwards [Icc_mem_nhds ht2_oo.1 ht2_oo.2] with s hs; exact hD2 t1 ht1 s hs t3 ht3
        exact absurd hloc2 (not_isLocalMin_of_weighted_deriv_neg (hD2 t1 ht1 t2 ht2 t3 ht3) hd2
          hW_ev hg_ev hWg hh'_neg)
      · have hg_ev : ∀ᶠ s in 𝓝 t3, HasDerivAt (fun r => F t1 t2 r) (F3 t1 t2 s) s := by
          filter_upwards [Icc_mem_nhds ht3_oo.1 ht3_oo.2] with s hs; exact hD3 t1 ht1 t2 ht2 s hs
        exact absurd hloc3 (not_isLocalMin_of_weighted_deriv_neg (hD3 t1 ht1 t2 ht2 t3 ht3) hd3
          hW_ev hg_ev hWg hh'_neg)
  intro s1 hs1 s2 hs2 s3 hs3
  exact lt_of_lt_of_le hpos₀ (hmin (show ((s1, s2), s3) ∈ (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2) ×ˢ
    Set.Icc a3 b3 from ⟨⟨hs1, hs2⟩, hs3⟩))

/-! ## 2. `cosPoly10` & `sinPoly9` Exact Taylor Bounds + `SolTan` / `RhazimCos` Bridges -/

/-- Degree-10 even Horner polynomial for `cos(u)` (matches `cosSinPolyBlock` verbatim). -/
noncomputable def cosPoly10 (u : ℝ) : ℝ :=
  1 + u * u * (-1 / 2 + u * u * (1 / 24 + u * u * (-1 / 720 + u * u * (1 / 40320 + u * u * (-1 /
    3628800)))))

/-- Degree-9 odd Horner polynomial for `sin(u)` (matches `cosSinPolyBlock` verbatim). -/
noncomputable def sinPoly9 (u : ℝ) : ℝ :=
  u * (1 + u * u * (-1 / 6 + u * u * (1 / 120 + u * u * (-1 / 5040 + u * u * (1 / 362880)))))

private theorem l2_nonneg_of_deriv {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ f' t) :
    ∀ t, 0 ≤ t → 0 ≤ f t := by
  intro t ht
  have hmono : MonotoneOn f (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hd s).deriv]; exact hnn s (le_of_lt (by rw [interior_Icc] at hs; exact
        hs.1)))
  exact le_trans hf0 (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

/-- Combined exact Taylor remainder bounds for `cosPoly10` and `sinPoly9` on ALL of `ℝ`:
- `|cos u - cosPoly10 u| ≤ |u|^12 / 479001600`
- `|sin u - sinPoly9 u| ≤ |u|^11 / 39916800`. -/
theorem cosPoly10_sinPoly9_bound (u : ℝ) :
    |Real.cos u - cosPoly10 u| ≤ |u| ^ 12 / 479001600 ∧
    |Real.sin u - sinPoly9 u| ≤ |u| ^ 11 / 39916800 := by
  have h0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ 1 - Real.cos s := fun s _ => by linarith [Real.cos_le_one s]
  have h1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ s - Real.sin s :=
    l2_nonneg_of_deriv (by simp) (fun s => ((hasDerivAt_id s).sub (Real.hasDerivAt_sin
      s)).congr_deriv (by ring)) h0
  have h2 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.cos s - (1 - s ^ 2 / 2) :=
    l2_nonneg_of_deriv (by norm_num) (fun s => ((Real.hasDerivAt_cos s).sub
      ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv (by ring))
        h1
  have h3 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sin s - (s - s ^ 3 / 6) :=
    l2_nonneg_of_deriv (by norm_num) (fun s => ((Real.hasDerivAt_sin s).sub
      ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv (by ring)) h2
  have h4 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s :=
    l2_nonneg_of_deriv (by norm_num) (fun s => ((((hasDerivAt_const s (1 : ℝ)).sub
      ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
      (Real.hasDerivAt_cos s)).congr_deriv (by ring)) h3
  have h5 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s :=
    l2_nonneg_of_deriv (by norm_num) (fun s => ((((hasDerivAt_id s).sub
      ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 5 s).div_const 120)).sub
      (Real.hasDerivAt_sin s)).congr_deriv (by ring)) h4
  have h6 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) :=
    l2_nonneg_of_deriv (by norm_num) (fun s => ((Real.hasDerivAt_cos s).sub
      ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720))).congr_deriv
        (by ring)) h5
  have h7 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040) :=
    l2_nonneg_of_deriv (by norm_num) (fun s => ((Real.hasDerivAt_sin s).sub
      ((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
      ((hasDerivAt_pow 5 s).div_const 120)).sub ((hasDerivAt_pow 7 s).div_const 5040))).congr_deriv
        (by ring)) h6
  have h8 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320) -
    Real.cos s :=
    l2_nonneg_of_deriv (by norm_num) (fun s => ((((((hasDerivAt_const s (1 : ℝ)).sub
      ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
      ((hasDerivAt_pow 6 s).div_const 720)).add ((hasDerivAt_pow 8 s).div_const 40320)).sub
      (Real.hasDerivAt_cos s)).congr_deriv (by ring)) h7
  have h9 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880) -
    Real.sin s :=
    l2_nonneg_of_deriv (by norm_num) (fun s => ((((((hasDerivAt_id s).sub
      ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 5 s).div_const 120)).sub
      ((hasDerivAt_pow 7 s).div_const 5040)).add ((hasDerivAt_pow 9 s).div_const 362880)).sub
      (Real.hasDerivAt_sin s)).congr_deriv (by ring)) h8
  have h10 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 /
    40320 - s ^ 10 / 3628800) :=
    l2_nonneg_of_deriv (by norm_num) (fun s => ((Real.hasDerivAt_cos s).sub
      ((((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720)).add
      ((hasDerivAt_pow 8 s).div_const 40320)).sub ((hasDerivAt_pow 10 s).div_const
        3628800))).congr_deriv (by ring)) h9
  have h11 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 /
    362880 - s ^ 11 / 39916800) :=
    l2_nonneg_of_deriv (by norm_num) (fun s => ((Real.hasDerivAt_sin s).sub
      ((((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
      ((hasDerivAt_pow 5 s).div_const 120)).sub ((hasDerivAt_pow 7 s).div_const 5040)).add
      ((hasDerivAt_pow 9 s).div_const 362880)).sub ((hasDerivAt_pow 11 s).div_const
        39916800))).congr_deriv (by ring)) h10
  have h12 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - s ^ 10
    / 3628800 + s ^ 12 / 479001600) - Real.cos s :=
    l2_nonneg_of_deriv (by norm_num) (fun s => (((((((hasDerivAt_const s (1 : ℝ)).sub
      ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
      ((hasDerivAt_pow 6 s).div_const 720)).add ((hasDerivAt_pow 8 s).div_const 40320)).sub
      ((hasDerivAt_pow 10 s).div_const 3628800)).add ((hasDerivAt_pow 12 s).div_const
        479001600)).sub
      (Real.hasDerivAt_cos s) |>.congr_deriv (by ring)) h11
  have hpos : ∀ s : ℝ, 0 ≤ s →
      |Real.cos s - cosPoly10 s| ≤ s ^ 12 / 479001600 ∧
      |Real.sin s - sinPoly9 s| ≤ s ^ 11 / 39916800 := by
    intro s hs
    have hc : cosPoly10 s = 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - s ^ 10 /
      3628800 := by
      unfold cosPoly10; ring
    have hsn : sinPoly9 s = s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880 := by
      unfold sinPoly9; ring
    have hnn12 : (0 : ℝ) ≤ s ^ 12 / 479001600 := by positivity
    have hnn11 : (0 : ℝ) ≤ s ^ 11 / 39916800 := by positivity
    constructor
    · rw [hc, abs_le]; constructor <;> linarith [h10 s hs, h12 s hs]
    · rw [hsn, abs_le]; constructor <;> linarith [h9 s hs, h11 s hs]
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]; exact hpos u hu
  · have hnu : 0 ≤ -u := by linarith
    rw [abs_of_neg (lt_of_not_ge hu)]
    obtain ⟨hc, hsn⟩ := hpos (-u) hnu
    have hce : Real.cos (-u) - cosPoly10 (-u) = Real.cos u - cosPoly10 u := by
      rw [Real.cos_neg]; unfold cosPoly10; ring
    have hse : Real.sin (-u) - sinPoly9 (-u) = -(Real.sin u - sinPoly9 u) := by
      rw [Real.sin_neg]; unfold sinPoly9; ring
    rw [hce] at hc; rw [hse, abs_neg] at hsn
    exact ⟨hc, hsn⟩

/-- **`SolTan` bridge (`useSq = false`, 1-`sqrt`)**: proves `2 * u < solY` from
`sqrt(Delta) * (cosPoly10 u - rem) - (2*eulerA) * (sinPoly9 u + rem) > 0`. -/
theorem solY_gt_of_solTan_sqrt {y1 y2 y3 y4 y5 y6 u rem : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu2 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hu3 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hea : 0 < twoEulerAY y1 y2 y3 y4 y5 y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu_lo : -(Real.pi / 2) < u) (hu_hi : u < Real.pi / 2)
    (hrem_c : |u| ^ 12 / 479001600 ≤ rem)
    (hrem_s : |u| ^ 11 / 39916800 ≤ rem)
    (hcert : 0 < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * (cosPoly10 u - rem) -
      twoEulerAY y1 y2 y3 y4 y5 y6 * (sinPoly9 u + rem)) :
    2 * u < solY y1 y2 y3 y4 y5 y6 := by
  obtain ⟨hbc, hbs⟩ := cosPoly10_sinPoly9_bound u
  have hcos_ge : cosPoly10 u - rem ≤ Real.cos u := by linarith [(abs_le.mp hbc).1]
  have hsin_le : Real.sin u ≤ sinPoly9 u + rem := by linarith [(abs_le.mp hbs).2]
  have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨hu_lo, hu_hi⟩
  have hsd_pos : 0 < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_pos.mpr hd
  have htan_lt : Real.tan u < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * (twoEulerAY y1 y2 y3 y4 y5
    y6)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcos_pos]
    have hmul : twoEulerAY y1 y2 y3 y4 y5 y6 * Real.sin u <
        Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * Real.cos u := by nlinarith
    have hmul' := mul_lt_mul_of_pos_right hmul (inv_pos.mpr hea)
    have hinv : twoEulerAY y1 y2 y3 y4 y5 y6 * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹ = 1 :=
      mul_inv_cancel₀ (ne_of_gt hea)
    calc Real.sin u
        = (twoEulerAY y1 y2 y3 y4 y5 y6 * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹) * Real.sin u := by rw
          [hinv, one_mul]
      _ = twoEulerAY y1 y2 y3 y4 y5 y6 * Real.sin u * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹ := by ring
      _ < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * Real.cos u * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹ :=
        hmul'
      _ = Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹ * Real.cos u := by
        ring
  have hatn : u < Real.arctan (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * (twoEulerAY y1 y2 y3 y4 y5
    y6)⁻¹) := by
    rw [← Real.arctan_tan hu_lo hu_hi]
    exact Real.arctan_strictMono htan_lt
  rw [solY_eq_two_arctan_eulerA y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hu1 hu2 hu3 hea hd]
  linarith

/-- **`SolTan` bridge (`useSq = false`, `negSign = true`)**: proves `solY < 2 * u`. -/
theorem solY_lt_of_solTan_sqrt {y1 y2 y3 y4 y5 y6 u rem : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu2 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hu3 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hea : 0 < twoEulerAY y1 y2 y3 y4 y5 y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu_lo : -(Real.pi / 2) < u) (hu_hi : u < Real.pi / 2)
    (hrem_c : |u| ^ 12 / 479001600 ≤ rem)
    (hrem_s : |u| ^ 11 / 39916800 ≤ rem)
    (hcert : 0 < twoEulerAY y1 y2 y3 y4 y5 y6 * (sinPoly9 u - rem) -
      Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * (cosPoly10 u + rem)) :
    solY y1 y2 y3 y4 y5 y6 < 2 * u := by
  obtain ⟨hbc, hbs⟩ := cosPoly10_sinPoly9_bound u
  have hcos_le : Real.cos u ≤ cosPoly10 u + rem := by linarith [(abs_le.mp hbc).2]
  have hsin_ge : sinPoly9 u - rem ≤ Real.sin u := by linarith [(abs_le.mp hbs).1]
  have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨hu_lo, hu_hi⟩
  have hsd_pos : 0 < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_pos.mpr hd
  have htan_gt : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹ < Real.tan
    u := by
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos]
    have hmul : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * Real.cos u <
        twoEulerAY y1 y2 y3 y4 y5 y6 * Real.sin u := by nlinarith
    have hmul' := mul_lt_mul_of_pos_right hmul (inv_pos.mpr hea)
    have hinv : twoEulerAY y1 y2 y3 y4 y5 y6 * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹ = 1 :=
      mul_inv_cancel₀ (ne_of_gt hea)
    calc Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹ * Real.cos u
        = Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * Real.cos u * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹ := by
          ring
      _ < twoEulerAY y1 y2 y3 y4 y5 y6 * Real.sin u * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹ := hmul'
      _ = (twoEulerAY y1 y2 y3 y4 y5 y6 * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹) * Real.sin u := by ring
      _ = Real.sin u := by rw [hinv, one_mul]
  have hatn : Real.arctan (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * (twoEulerAY y1 y2 y3 y4 y5 y6)⁻¹)
    < u := by
    rw [← Real.arctan_tan hu_lo hu_hi]
    exact Real.arctan_strictMono htan_gt
  rw [solY_eq_two_arctan_eulerA y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hu1 hu2 hu3 hea hd]
  linarith

/-- **`SolTan` bridge (`useSq = true`, pure poly, `negSign = false`)**: proves `2 * u < solY`. -/
theorem solY_gt_of_solTan_sq {y1 y2 y3 y4 y5 y6 u rem : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu2 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hu3 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hea : 0 < twoEulerAY y1 y2 y3 y4 y5 y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu_lo : -(Real.pi / 2) < u) (hu_hi : u < Real.pi / 2)
    (hcl_nn : 0 ≤ cosPoly10 u - rem)
    (hrem_c : |u| ^ 12 / 479001600 ≤ rem)
    (hrem_s : |u| ^ 11 / 39916800 ≤ rem)
    (hcert : 0 < deltaY y1 y2 y3 y4 y5 y6 * ((cosPoly10 u - rem) * (cosPoly10 u - rem)) -
      (twoEulerAY y1 y2 y3 y4 y5 y6 * twoEulerAY y1 y2 y3 y4 y5 y6) *
        ((sinPoly9 u + rem) * (sinPoly9 u + rem))) :
    2 * u < solY y1 y2 y3 y4 y5 y6 := by
  refine solY_gt_of_solTan_sqrt hy1 hy2 hy3 hu1 hu2 hu3 hea hd hu_lo hu_hi hrem_c hrem_s ?_
  have hsd_sq : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) =
      deltaY y1 y2 y3 y4 y5 y6 := Real.mul_self_sqrt (le_of_lt hd)
  have hsd_nn : 0 ≤ Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_nonneg _
  set A := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * (cosPoly10 u - rem)
  set B := twoEulerAY y1 y2 y3 y4 y5 y6 * (sinPoly9 u + rem)
  have hAnn : 0 ≤ A := mul_nonneg hsd_nn hcl_nn
  have hsq : B * B < A * A := by
    have hA2 : A * A = deltaY y1 y2 y3 y4 y5 y6 * ((cosPoly10 u - rem) * (cosPoly10 u - rem)) := by
      simp only [A]; linear_combination ((cosPoly10 u - rem) * (cosPoly10 u - rem)) * hsd_sq
    have hB2 : B * B = (twoEulerAY y1 y2 y3 y4 y5 y6 * twoEulerAY y1 y2 y3 y4 y5 y6) *
        ((sinPoly9 u + rem) * (sinPoly9 u + rem)) := by simp only [B]; ring
    linarith
  nlinarith

/-- **`SolTan` bridge (`useSq = true`, pure poly, `negSign = true`)**: proves `solY < 2 * u`. -/
theorem solY_lt_of_solTan_sq {y1 y2 y3 y4 y5 y6 u rem : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu2 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hu3 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hea : 0 < twoEulerAY y1 y2 y3 y4 y5 y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu_lo : -(Real.pi / 2) < u) (hu_hi : u < Real.pi / 2)
    (hsl_nn : 0 ≤ sinPoly9 u - rem)
    (hrem_c : |u| ^ 12 / 479001600 ≤ rem)
    (hrem_s : |u| ^ 11 / 39916800 ≤ rem)
    (hcert : 0 < (twoEulerAY y1 y2 y3 y4 y5 y6 * twoEulerAY y1 y2 y3 y4 y5 y6) *
        ((sinPoly9 u - rem) * (sinPoly9 u - rem)) -
      deltaY y1 y2 y3 y4 y5 y6 * ((cosPoly10 u + rem) * (cosPoly10 u + rem))) :
    solY y1 y2 y3 y4 y5 y6 < 2 * u := by
  refine solY_lt_of_solTan_sqrt hy1 hy2 hy3 hu1 hu2 hu3 hea hd hu_lo hu_hi hrem_c hrem_s ?_
  have hsd_sq : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) =
      deltaY y1 y2 y3 y4 y5 y6 := Real.mul_self_sqrt (le_of_lt hd)
  set A := twoEulerAY y1 y2 y3 y4 y5 y6 * (sinPoly9 u - rem)
  set B := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * (cosPoly10 u + rem)
  have hAnn : 0 ≤ A := mul_nonneg (le_of_lt hea) hsl_nn
  have hsq : B * B < A * A := by
    have hB2 : B * B = deltaY y1 y2 y3 y4 y5 y6 * ((cosPoly10 u + rem) * (cosPoly10 u + rem)) := by
      simp only [B]; linear_combination ((cosPoly10 u + rem) * (cosPoly10 u + rem)) * hsd_sq
    have hA2 : A * A = (twoEulerAY y1 y2 y3 y4 y5 y6 * twoEulerAY y1 y2 y3 y4 y5 y6) *
        ((sinPoly9 u - rem) * (sinPoly9 u - rem)) := by simp only [A]; ring
    linarith
  nlinarith

/-- **`RhazimCos` bridge (`negSign = false`)**: proves `L < rho y1 * dihY y1..y6`
reusing `dihY_gt_of_cosElim` & `negSinPoly11`. -/
theorem rhazim_gt_of_rhazimCos {y1 y2 y3 y4 y5 y6 L rem : ℝ}
    (hy1 : 0 < y1) (hrho : 0 < rho y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hL0 : 0 ≤ L * (rho y1)⁻¹) (hLpi : L * (rho y1)⁻¹ ≤ Real.pi)
    (hrem : |L * (rho y1)⁻¹ - Real.pi / 2| ^ 13 / 6227020800 ≤ rem)
    (hcert : 0 < (negSinPoly11 (L * (rho y1)⁻¹ - Real.pi / 2) - rem) *
      (Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) *
       Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5))) -
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    L < rho y1 * dihY y1 y2 y3 y4 y5 y6 := by
  have hdih := dihY_gt_of_cosElim hy1 hd hu126 hu135 hL0 hLpi hrem hcert
  have hmul := mul_lt_mul_of_pos_left hdih hrho
  have h1 : rho y1 * (L * (rho y1)⁻¹) = L := by field_simp [ne_of_gt hrho]
  linarith

/-- **`RhazimCos` bridge (`negSign = true`)**: proves `rho y1 * dihY y1..y6 < L`. -/
theorem rhazim_lt_of_rhazimCos {y1 y2 y3 y4 y5 y6 L rem : ℝ}
    (hy1 : 0 < y1) (hrho : 0 < rho y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hL0 : 0 ≤ L * (rho y1)⁻¹) (hLpi : L * (rho y1)⁻¹ ≤ Real.pi)
    (hrem : |L * (rho y1)⁻¹ - Real.pi / 2| ^ 13 / 6227020800 ≤ rem)
    (hcert : 0 < deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
      (negSinPoly11 (L * (rho y1)⁻¹ - Real.pi / 2) + rem) *
      (Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) *
       Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5)))) :
    rho y1 * dihY y1 y2 y3 y4 y5 y6 < L := by
  have hdih := dihY_lt_of_cosElim hy1 hd hu126 hu135 hL0 hLpi hrem hcert
  have hmul := mul_lt_mul_of_pos_left hdih hrho
  have h1 : rho y1 * (L * (rho y1)⁻¹) = L := by field_simp [ne_of_gt hrho]
  linarith

/-! ## 3. Exact Algebraic Identities for `M`, `M'`, `M_only`, `M/u`, `u/y4^2`, `PureConc`,
`SimplexConc` -/

/-- Exact polynomial numerator `M` of `∂taum/∂y4 = y4 * M / (y2 * y3 * u * sqrt(Delta))`
matching `mMpBlock` verbatim! -/
noncomputable def mPolyCore (e1 e2 e3 y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let a1 := x2 + x3 - x4; let a2 := x1 + x3 - x5; let a3 := x1 + x2 - x6
  let d42 := deltaX4 x2 x3 x1 x5 x6 x4
  let d43 := deltaX4 x3 x1 x2 x6 x4 x5
  let u := 4 * (x2 * x3) - a1 * a1
  let c1 := 2 * (e1 * (y1 * (y2 * y3)))
  c1 * u + ((e2 * y3) * (d42 * a1 - a3 * u) + (e3 * y2) * (d43 * a1 - a2 * u))

/-- Exact `x4`-derivative `M' = ∂M/∂x4` matching `mMpBlock` verbatim! -/
noncomputable def mpPolyCore (e1 e2 e3 y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let a1 := x2 + x3 - x4; let a2 := x1 + x3 - x5; let a3 := x1 + x2 - x6
  let d42 := deltaX4 x2 x3 x1 x5 x6 x4
  let d43 := deltaX4 x3 x1 x2 x6 x4 x5
  let up := 2 * a1
  let c1 := 2 * (e1 * (y1 * (y2 * y3)))
  c1 * up - (e2 * y3) * (a3 * a1 + d42) - (e3 * y2) * (a2 * a1 + d43)

/-- Exact cancellation-free `Delta - x4 * Delta'` identity used by `mkMuNodes`. -/
theorem delta_sub_x4_deltaDeriv (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 - x4 * deltaX4 x1 x2 x3 x4 x5 x6 =
      x1 * (x4 * x4 - (x2 - x3) * (x2 - x3)) - x2 * ((x1 + x3 - x5) * (x1 + x3 - x5)) -
      x3 * ((x1 + x2 - x6) * (x1 + x2 - x6)) + (x2 + x3) * ((x1 + x3 - x5) * (x1 + x2 - x6)) := by
  unfold deltaX deltaX4; ring

/-- Exact `y4`-derivative of `mPolyCore` is `2 * y4 * mpPolyCore`! -/
theorem hasDerivAt_mPolyCore_y4 (e1 e2 e3 y1 y2 y3 y4 y5 y6 : ℝ) :
    HasDerivAt (fun q => mPolyCore e1 e2 e3 y1 y2 y3 q y5 y6)
      (2 * y4 * mpPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6) y4 := by
  have hq2 : HasDerivAt (fun q : ℝ => q * q) (2 * y4) y4 :=
    ((hasDerivAt_id y4).mul (hasDerivAt_id y4)).congr_deriv (by dsimp only [id_eq]; ring)
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x5 := y5 * y5; set x6 := y6 * y6
  set a2 := x1 + x3 - x5; set a3 := x1 + x2 - x6
  set c1 := 2 * (e1 * (y1 * (y2 * y3)))
  have ha1 : HasDerivAt (fun q : ℝ => x2 + x3 - q * q) (-(2 * y4)) y4 :=
    ((hasDerivAt_const y4 (x2 + x3)).sub hq2).congr_deriv (by ring)
  have hu : HasDerivAt (fun q : ℝ => 4 * (x2 * x3) - (x2 + x3 - q * q) * (x2 + x3 - q * q))
      (2 * y4 * (2 * (x2 + x3 - y4 * y4))) y4 :=
    ((hasDerivAt_const y4 (4 * (x2 * x3))).sub (ha1.mul ha1)).congr_deriv (by ring)
  have hd42 : HasDerivAt (fun q : ℝ => deltaX4 x2 x3 x1 x5 x6 (q * q)) (2 * y4 * a3) y4 := by
    have hlin : (fun q : ℝ => deltaX4 x2 x3 x1 x5 x6 (q * q)) =
        fun q => deltaX4 x2 x3 x1 x5 x6 0 + a3 * (q * q) := by
      funext q; unfold deltaX4; dsimp only [a3]; ring
    rw [hlin]
    exact ((hasDerivAt_const y4 _).add (hq2.const_mul a3)).congr_deriv (by ring)
  have hd43 : HasDerivAt (fun q : ℝ => deltaX4 x3 x1 x2 x6 (q * q) x5) (2 * y4 * a2) y4 := by
    have hlin : (fun q : ℝ => deltaX4 x3 x1 x2 x6 (q * q) x5) =
        fun q => deltaX4 x3 x1 x2 x6 0 x5 + a2 * (q * q) := by
      funext q; unfold deltaX4; dsimp only [a2]; ring
    rw [hlin]
    exact ((hasDerivAt_const y4 _).add (hq2.const_mul a2)).congr_deriv (by ring)
  have ht1 := hu.const_mul c1
  have ht2 := ((hd42.mul ha1).sub (hu.const_mul a3)).const_mul (e2 * y3)
  have ht3 := ((hd43.mul ha1).sub (hu.const_mul a2)).const_mul (e3 * y2)
  have hsum := ht1.add (ht2.add ht3)
  exact hsum.congr_deriv (by unfold mpPolyCore; dsimp only [x1, x2, x3, x5, x6, a2, a3, c1]; ring)

/-- Exact `y4`-derivative of `deltaY y1 y2 y3 q y5 y6` is `2 * q * deltaX4`. -/
theorem hasDerivAt_deltaY_y4 (y1 y2 y3 y4 y5 y6 : ℝ) :
    HasDerivAt (fun q => deltaY y1 y2 y3 q y5 y6)
      (2 * y4 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) y4 := by
  have hq2 : HasDerivAt (fun q : ℝ => q * q) (2 * y4) y4 :=
    ((hasDerivAt_id y4).mul (hasDerivAt_id y4)).congr_deriv (by dsimp only [id_eq]; ring)
  have hpoly : (fun q : ℝ => deltaY y1 y2 y3 q y5 y6) =
      fun q => deltaX (y1 * y1) (y2 * y2) (y3 * y3) 0 (y5 * y5) (y6 * y6) +
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) 0 (y5 * y5) (y6 * y6) * (q * q) -
        (y1 * y1) * ((q * q) * (q * q)) := by
    funext q; unfold deltaY deltaX deltaX4; ring
  rw [hpoly]
  exact (((hasDerivAt_const y4 _).add (hq2.const_mul _)).sub ((hq2.mul hq2).const_mul
    _)).congr_deriv
    (by unfold deltaX4; ring)

/-- Exact `y4`-derivative of `upsX (y2*y2) (y3*y3) (q*q)` is `2 * q * (2 * a1)`. -/
theorem hasDerivAt_upsX_y4 (y2 y3 y4 : ℝ) :
    HasDerivAt (fun q => upsX (y2 * y2) (y3 * y3) (q * q))
      (2 * y4 * (2 * (y2 * y2 + y3 * y3 - y4 * y4))) y4 := by
  have hq2 : HasDerivAt (fun q : ℝ => q * q) (2 * y4) y4 :=
    ((hasDerivAt_id y4).mul (hasDerivAt_id y4)).congr_deriv (by dsimp only [id_eq]; ring)
  have hpoly : (fun q : ℝ => upsX (y2 * y2) (y3 * y3) (q * q)) =
      fun q => 4 * ((y2 * y2) * (y3 * y3)) - (y2 * y2 + y3 * y3 - q * q) * (y2 * y2 + y3 * y3 - q *
        q) := by
    funext q; unfold upsX; ring
  rw [hpoly]
  have ha1 : HasDerivAt (fun q : ℝ => y2 * y2 + y3 * y3 - q * q) (-(2 * y4)) y4 :=
    ((hasDerivAt_const y4 (y2 * y2 + y3 * y3)).sub hq2).congr_deriv (by ring)
  exact ((hasDerivAt_const y4 _).sub (ha1.mul ha1)).congr_deriv (by ring)

/-- Exact algebraic equivalence `num1 = 32 * M / (y1 * y2^3 * y3^3)`,
giving `taumCombo_hasDerivAt_y4_M`! -/
theorem num1_eq_32_mPolyCore (e1 e2 e3 y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0) (hy3 : y3 ≠ 0) :
    num1 e1 e2 e3 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) =
      32 * mPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6 / (y1 * (y2 * y2 * y2) * (y3 * y3 * y3)) := by
  unfold num1 xrr mPolyCore deltaX4
  field_simp [hy1, hy2, hy3]
  ring

theorem taumCombo_hasDerivAt_y4_M (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) :
    HasDerivAt (fun q => taum y1 y2 y3 q y5 y6 + a * dihY y1 y2 y3 q y5 y6)
      (y4 * mPolyCore (rho y1 + a) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 /
        (y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y4 :=
          by
  have hbase := taumCombo_hasDerivAt_y4 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hd hu4
  refine hbase.congr_deriv ?_
  have hnum := num1_eq_32_mPolyCore (rho y1 + a) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
    (ne_of_gt hy1) (ne_of_gt hy2) (ne_of_gt hy3)
  have hxrr_u : xrr y2 y3 y4 * (16 - xrr y2 y3 y4) =
      16 * upsX (y2 * y2) (y3 * y3) (y4 * y4) / ((y2 * y2) * (y3 * y3)) := by
    unfold xrr upsX; field_simp [ne_of_gt hy2, ne_of_gt hy3]; ring
  have hdx : deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) =
      (8 / (y1 * y2 * y3)) ^ 2 * deltaY y1 y2 y3 y4 y5 y6 := by
    rw [delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2) (ne_of_gt hy3)]
    unfold deltaY; field_simp [ne_of_gt hy1, ne_of_gt hy2, ne_of_gt hy3]; ring
  have hsd : Real.sqrt (deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)) =
      (8 / (y1 * y2 * y3)) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := by
    rw [hdx, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hnum, mul_assoc (2 : ℝ) (xrr y2 y3 y4) (16 - xrr y2 y3 y4), hxrr_u, hsd]
  have hsD : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hu4ne : upsX (y2 * y2) (y3 * y3) (y4 * y4) ≠ 0 := ne_of_gt hu4
  field_simp [ne_of_gt hy1, ne_of_gt hy2, ne_of_gt hy3, hu4ne, hsD]
  ring

/-- **`M_only` weighted unimodality (`W = y2 * y3 * u * sqrt(Delta) / y4`)**:
if `-M'(y4) > 0` on `(a, b)`, then `taum` attains its minimum on `[a, b]` at `{a, b}`! -/
theorem taum_min_at_endpoints_of_mOnly {y1 y2 y3 y5 y6 a b y4 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (ha : 0 < a)
    (hd : ∀ q ∈ Set.Icc a b, 0 < deltaY y1 y2 y3 q y5 y6)
    (hu : ∀ q ∈ Set.Icc a b, 0 < upsX (y2 * y2) (y3 * y3) (q * q))
    (hmp : ∀ q ∈ Set.Ioo a b, 0 ≤ -mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6)
    (hy4 : y4 ∈ Set.Icc a b) :
    min (taum y1 y2 y3 a y5 y6) (taum y1 y2 y3 b y5 y6) ≤ taum y1 y2 y3 y4 y5 y6 := by
  set g : ℝ → ℝ := fun q => taum y1 y2 y3 q y5 y6
  set g' : ℝ → ℝ := fun q => q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
    (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6))
  set W : ℝ → ℝ := fun q => y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3
    q y5 y6) / q
  refine min_at_endpoints_of_weighted_deriv_neg (g := g) (g' := g') (W := W)
    (h' := fun q => 2 * q * mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6) ?_ ?_ ?_ ?_ hy4
  · intro q hq
    have hq_pos : 0 < q := lt_of_lt_of_le ha hq.1
    have h := taumCombo_hasDerivAt_y4_M 0 y1 y2 y3 q y5 y6 hy1 hy2 hy3 hq_pos (hd q hq) (hu q hq)
    simpa [g, g'] using h
  · intro q hq
    have hq_pos : 0 < q := lt_of_lt_of_le ha hq.1
    have hsd : 0 < Real.sqrt (deltaY y1 y2 y3 q y5 y6) := Real.sqrt_pos.mpr (hd q hq)
    have huq : 0 < upsX (y2 * y2) (y3 * y3) (q * q) := hu q hq
    dsimp only [W]; positivity
  · intro q hq
    have hq_pos : 0 < q := lt_of_lt_of_le ha hq.1
    have hM := hasDerivAt_mPolyCore_y4 (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6
    -- Show `W s * g' s = mPolyCore ... s ...` locally around `q`? Wait: it holds on ALL of `[a,
    -- b]`!
    -- Even better: `HasDerivAt` is a local property, wait `HasDerivAt.congr_of_eventuallyEq` needs
    -- an open neighborhood,
    -- whereas `min_at_endpoints_of_weighted_deriv_neg` only needs `HasDerivAt` on `Icc`!
    -- Wait: at endpoints `a` and `b`, `W s * g' s` might not equal `mPolyCore` outside `[a, b]` if
    -- `u` or `D` vanishes outside!
    -- Solution: use `HasDerivAt` of `mPolyCore` directly on `Set.Icc`? Wait: `W(q) * g'(q) =
    -- mPolyCore` wherever `q ≠ 0 ∧ u ≠ 0 ∧ deltaY > 0`!
    -- And `{s | s ≠ 0 ∧ upsX (y2^2) (y3^2) (s^2) ≠ 0 ∧ 0 < deltaY ... s ...}` is OPEN and contains
    -- `q`!
    have hev : (fun s => W s * g' s) =ᶠ[𝓝 q] (fun s => mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3
      s y5 y6) := by
      have h1 : ∀ᶠ s in 𝓝 q, (0 : ℝ) < s := (continuousAt_id.eventually (Ioi_mem_nhds hq_pos))
      have h2 : ∀ᶠ s in 𝓝 q, (0 : ℝ) < upsX (y2 * y2) (y3 * y3) (s * s) :=
        ((hasDerivAt_upsX_y4 y2 y3 q).continuousAt.eventually (Ioi_mem_nhds (hu q hq)))
      have h3 : ∀ᶠ s in 𝓝 q, (0 : ℝ) < deltaY y1 y2 y3 s y5 y6 :=
        ((hasDerivAt_deltaY_y4 y1 y2 y3 q y5 y6).continuousAt.eventually (Ioi_mem_nhds (hd q hq)))
      filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
      dsimp only [W, g']
      set Us := upsX (y2 * y2) (y3 * y3) (s * s)
      have hUs : Us ≠ 0 := ne_of_gt hs2
      have hsd : Real.sqrt (deltaY y1 y2 y3 s y5 y6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs3)
      field_simp [ne_of_gt hs1, ne_of_gt hy2, ne_of_gt hy3, hUs, hsd]
    exact hM.congr_of_eventuallyEq hev
  · intro q hq
    have hq_pos : 0 < q := lt_trans ha hq.1
    have := hmp q hq
    nlinarith

/-- **`M/u` weighted derivative target** matching `mkMuNodes` verbatim! -/
noncomputable def muCore (cLin y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let a1 := x2 + x3 - x4; let a2 := x1 + x3 - x5; let a3 := x1 + x2 - x6
  let u := 4 * (x2 * x3) - a1 * a1
  let up := 2 * a1
  let M := mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
  let Mp := mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
  let muNum := M * up - Mp * u
  if cLin = 0 then muNum
  else
    let D := deltaY y1 y2 y3 y4 y5 y6
    let Dm := x1 * (x4 * x4 - (x2 - x3) * (x2 - x3)) - x2 * (a2 * a2) - x3 * (a3 * a3) + (x2 + x3) *
      (a2 * a3)
    2 * muNum * u⁻¹ + cLin * ((y2 * y3 * u) * (Dm * (y4 * x4 * Real.sqrt D)⁻¹))

/-- **`M/u` weighted derivative identity (`W = y2 * y3 * sqrt(Delta) / y4`)** for `g(q) = taum +
cLin * q`. -/
theorem taum_weighted_deriv_mu {cLin y1 y2 y3 y4 y5 y6 : ℝ}
    (_hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) :
    let g' : ℝ → ℝ := fun q => q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
        (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6)) + cLin
    let W : ℝ → ℝ := fun q => y2 * y3 * Real.sqrt (deltaY y1 y2 y3 q y5 y6) / q
    HasDerivAt (fun q => W q * g' q)
      (if cLin = 0 then -(2 * y4 / (upsX (y2 * y2) (y3 * y3) (y4 * y4)) ^ 2) * muCore 0 y1 y2 y3 y4
        y5 y6
       else -(y4 / upsX (y2 * y2) (y3 * y3) (y4 * y4)) * muCore cLin y1 y2 y3 y4 y5 y6) y4 := by
  intro g' W
  have hev : (fun s => W s * g' s) =ᶠ[𝓝 y4]
      (fun s => mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 s y5 y6 / upsX (y2 * y2) (y3 * y3) (s
        * s) +
        cLin * (y2 * y3 * Real.sqrt (deltaY y1 y2 y3 s y5 y6) / s)) := by
    have h1 : ∀ᶠ s in 𝓝 y4, (0 : ℝ) < s := continuousAt_id.eventually (Ioi_mem_nhds hy4)
    have h2 : ∀ᶠ s in 𝓝 y4, (0 : ℝ) < upsX (y2 * y2) (y3 * y3) (s * s) :=
      (hasDerivAt_upsX_y4 y2 y3 y4).continuousAt.eventually (Ioi_mem_nhds hu4)
    have h3 : ∀ᶠ s in 𝓝 y4, (0 : ℝ) < deltaY y1 y2 y3 s y5 y6 :=
      (hasDerivAt_deltaY_y4 y1 y2 y3 y4 y5 y6).continuousAt.eventually (Ioi_mem_nhds hd)
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
    dsimp only [W, g']
    set Us := upsX (y2 * y2) (y3 * y3) (s * s)
    have hUs : Us ≠ 0 := ne_of_gt hs2
    have hsd : Real.sqrt (deltaY y1 y2 y3 s y5 y6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs3)
    field_simp [ne_of_gt hs1, ne_of_gt hy2, ne_of_gt hy3, hUs, hsd]
  have hM := hasDerivAt_mPolyCore_y4 (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
  have hU := hasDerivAt_upsX_y4 y2 y3 y4
  have hD := hasDerivAt_deltaY_y4 y1 y2 y3 y4 y5 y6
  have hsD : HasDerivAt (fun s => Real.sqrt (deltaY y1 y2 y3 s y5 y6))
      (2 * y4 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
        (2 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y4 :=
    hD.sqrt (ne_of_gt hd)
  have h1 := hM.div hU (ne_of_gt hu4)
  have h2 := ((hsD.const_mul (y2 * y3)).div (hasDerivAt_id y4) (ne_of_gt hy4)).const_mul cLin
  have hsum := (h1.add h2).congr_of_eventuallyEq hev
  refine hsum.congr_deriv ?_
  have hu_eq : 4 * ((y2 * y2) * (y3 * y3)) - (y2 * y2 + y3 * y3 - y4 * y4) * (y2 * y2 + y3 * y3 - y4
    * y4) =
      upsX (y2 * y2) (y3 * y3) (y4 * y4) := by unfold upsX; ring
  have hDm_eq := delta_sub_x4_deltaDeriv (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  have hsd_sq : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ^ 2 = deltaY y1 y2 y3 y4 y5 y6 :=
    Real.sq_sqrt (le_of_lt hd)
  have hsd_ne : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hu_ne : upsX (y2 * y2) (y3 * y3) (y4 * y4) ≠ 0 := ne_of_gt hu4
  dsimp only [Pi.mul_apply, Pi.div_apply, id_eq]
  by_cases hc : cLin = 0
  · subst hc; simp only [↓reduceIte, muCore, hu_eq]
    set U := upsX (y2 * y2) (y3 * y3) (y4 * y4)
    field_simp [hu_ne]; ring
  · simp only [hc, ↓reduceIte, muCore, hu_eq]
    rw [← hDm_eq]
    set SD := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
    set U := upsX (y2 * y2) (y3 * y3) (y4 * y4)
    have hD_eq : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) = SD ^ 2 :=
      hsd_sq.symm
    rw [hD_eq]
    field_simp [hu_ne, ne_of_gt hy4, hsd_ne]; ring

/-- **`u/y4^2` weighted derivative target** matching `mkUy2Nodes` verbatim! -/
noncomputable def uy2Core (cLin y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let D := deltaY y1 y2 y3 y4 y5 y6
  let Dp := deltaX4 x1 x2 x3 x4 x5 x6
  let M := mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
  let Mp := mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
  let base := M * (1 + x4 * (Dp * D⁻¹)) - (2 * x4) * Mp
  if cLin = 0 then base
  else base + (2 * cLin) * ((y2 * y3 * ((x4 * x4 - (x2 - x3) * (x2 - x3)) * y4⁻¹)) * Real.sqrt D)

/-- **`u/y4^2` weighted derivative identity (`W = y2 * y3 * u / y4^2`)** for `g(q) = taum + cLin *
q`. -/
theorem taum_weighted_deriv_uy2 {cLin y1 y2 y3 y4 y5 y6 : ℝ}
    (_hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) :
    let g' : ℝ → ℝ := fun q => q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
        (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6)) + cLin
    let W : ℝ → ℝ := fun q => y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) / (q * q)
    HasDerivAt (fun q => W q * g' q)
      (-(1 / (y4 * y4 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) * uy2Core cLin y1 y2 y3 y4 y5 y6) y4
        := by
  intro g' W
  have hev : (fun s => W s * g' s) =ᶠ[𝓝 y4]
      (fun s => mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 s y5 y6 / (s * Real.sqrt (deltaY y1 y2
        y3 s y5 y6)) +
        cLin * (y2 * y3 * upsX (y2 * y2) (y3 * y3) (s * s) / (s * s))) := by
    have h1 : ∀ᶠ s in 𝓝 y4, (0 : ℝ) < s := continuousAt_id.eventually (Ioi_mem_nhds hy4)
    have h2 : ∀ᶠ s in 𝓝 y4, (0 : ℝ) < upsX (y2 * y2) (y3 * y3) (s * s) :=
      (hasDerivAt_upsX_y4 y2 y3 y4).continuousAt.eventually (Ioi_mem_nhds hu4)
    have h3 : ∀ᶠ s in 𝓝 y4, (0 : ℝ) < deltaY y1 y2 y3 s y5 y6 :=
      (hasDerivAt_deltaY_y4 y1 y2 y3 y4 y5 y6).continuousAt.eventually (Ioi_mem_nhds hd)
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
    dsimp only [W, g']
    set Us := upsX (y2 * y2) (y3 * y3) (s * s)
    have hUs : Us ≠ 0 := ne_of_gt hs2
    have hsd : Real.sqrt (deltaY y1 y2 y3 s y5 y6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs3)
    field_simp [ne_of_gt hs1, ne_of_gt hy2, ne_of_gt hy3, hUs, hsd]
  have hM := hasDerivAt_mPolyCore_y4 (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
  have hU := hasDerivAt_upsX_y4 y2 y3 y4
  have hD := hasDerivAt_deltaY_y4 y1 y2 y3 y4 y5 y6
  have hsD : HasDerivAt (fun s => Real.sqrt (deltaY y1 y2 y3 s y5 y6))
      (2 * y4 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
        (2 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y4 :=
    hD.sqrt (ne_of_gt hd)
  have hsd_ne : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have h1 := hM.div ((hasDerivAt_id y4).mul hsD) (mul_ne_zero (ne_of_gt hy4) hsd_ne)
  have hq2 : HasDerivAt (fun s : ℝ => s * s) (2 * y4) y4 :=
    ((hasDerivAt_id y4).mul (hasDerivAt_id y4)).congr_deriv (by dsimp only [id_eq]; ring)
  have h2 := ((hU.const_mul (y2 * y3)).div hq2 (mul_ne_zero (ne_of_gt hy4) (ne_of_gt
    hy4))).const_mul cLin
  have hsum := (h1.add h2).congr_of_eventuallyEq hev
  refine hsum.congr_deriv ?_
  have hsd_sq : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ^ 2 = deltaY y1 y2 y3 y4 y5 y6 :=
    Real.sq_sqrt (le_of_lt hd)
  dsimp only [Pi.mul_apply, Pi.div_apply, id_eq]
  by_cases hc : cLin = 0
  · subst hc; simp only [↓reduceIte, uy2Core]
    set SD := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
    rw [show deltaY y1 y2 y3 y4 y5 y6 = SD ^ 2 from hsd_sq.symm]
    field_simp [ne_of_gt hy4, hsd_ne]; ring
  · simp only [hc, ↓reduceIte, uy2Core]
    set SD := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
    rw [show deltaY y1 y2 y3 y4 y5 y6 = SD ^ 2 from hsd_sq.symm]; unfold upsX
    field_simp [ne_of_gt hy4, hsd_ne]; ring

/-- **`M/u` weighted unimodality corollary**: if `0 ≤ muCore cLin ...` on `(a, b)`,
then `taum + cLin * y4` attains its minimum on `[a, b]` at `{a, b}`! -/
theorem taum_min_at_endpoints_of_mu {cLin y1 y2 y3 y5 y6 a b y4 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (ha : 0 < a)
    (hd : ∀ q ∈ Set.Icc a b, 0 < deltaY y1 y2 y3 q y5 y6)
    (hu : ∀ q ∈ Set.Icc a b, 0 < upsX (y2 * y2) (y3 * y3) (q * q))
    (hmu : ∀ q ∈ Set.Ioo a b, 0 ≤ muCore cLin y1 y2 y3 q y5 y6)
    (hy4 : y4 ∈ Set.Icc a b) :
    min (taum y1 y2 y3 a y5 y6 + cLin * a) (taum y1 y2 y3 b y5 y6 + cLin * b) ≤
      taum y1 y2 y3 y4 y5 y6 + cLin * y4 := by
  set g : ℝ → ℝ := fun q => taum y1 y2 y3 q y5 y6 + cLin * q
  set g' : ℝ → ℝ := fun q => q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
    (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6)) + cLin
  set W : ℝ → ℝ := fun q => y2 * y3 * Real.sqrt (deltaY y1 y2 y3 q y5 y6) / q
  refine min_at_endpoints_of_weighted_deriv_neg (g := g) (g' := g') (W := W)
    (h' := fun q => if cLin = 0 then -(2 * q / (upsX (y2 * y2) (y3 * y3) (q * q)) ^ 2) * muCore 0 y1
      y2 y3 q y5 y6
                    else -(q / upsX (y2 * y2) (y3 * y3) (q * q)) * muCore cLin y1 y2 y3 q y5 y6) ?_
                      ?_ ?_ ?_ hy4
  · intro q hq
    have hq_pos : 0 < q := lt_of_lt_of_le ha hq.1
    have h1 : HasDerivAt (fun s => taum y1 y2 y3 s y5 y6)
        (q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
          (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6))) q :=
            by
      simpa using taumCombo_hasDerivAt_y4_M 0 y1 y2 y3 q y5 y6 hy1 hy2 hy3 hq_pos (hd q hq) (hu q
        hq)
    have h2 : HasDerivAt (fun s => cLin * s) cLin q := by
      simpa using (hasDerivAt_id q).const_mul cLin
    exact h1.add h2
  · intro q hq
    have hq_pos : 0 < q := lt_of_lt_of_le ha hq.1
    have hsd : 0 < Real.sqrt (deltaY y1 y2 y3 q y5 y6) := Real.sqrt_pos.mpr (hd q hq)
    dsimp only [W]; positivity
  · intro q hq
    exact taum_weighted_deriv_mu (cLin := cLin) hy1 hy2 hy3 (lt_of_lt_of_le ha hq.1) (hd q hq) (hu q
      hq)
  · intro q hq
    have hq_pos : 0 < q := lt_trans ha hq.1
    have huq : 0 < upsX (y2 * y2) (y3 * y3) (q * q) := hu q (Set.Ioo_subset_Icc_self hq)
    have hm := hmu q hq
    by_cases hc : cLin = 0
    · subst hc; simp only [↓reduceIte]
      have hpos : 0 ≤ 2 * q / (upsX (y2 * y2) (y3 * y3) (q * q)) ^ 2 := by positivity
      nlinarith
    · simp only [hc, ↓reduceIte]
      have hpos : 0 ≤ q / upsX (y2 * y2) (y3 * y3) (q * q) := by positivity
      nlinarith

/-- **`u/y4^2` weighted unimodality corollary**: if `0 ≤ uy2Core cLin ...` on `(a, b)`,
then `taum + cLin * y4` attains its minimum on `[a, b]` at `{a, b}`! -/
theorem taum_min_at_endpoints_of_uy2 {cLin y1 y2 y3 y5 y6 a b y4 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (ha : 0 < a)
    (hd : ∀ q ∈ Set.Icc a b, 0 < deltaY y1 y2 y3 q y5 y6)
    (hu : ∀ q ∈ Set.Icc a b, 0 < upsX (y2 * y2) (y3 * y3) (q * q))
    (huy : ∀ q ∈ Set.Ioo a b, 0 ≤ uy2Core cLin y1 y2 y3 q y5 y6)
    (hy4 : y4 ∈ Set.Icc a b) :
    min (taum y1 y2 y3 a y5 y6 + cLin * a) (taum y1 y2 y3 b y5 y6 + cLin * b) ≤
      taum y1 y2 y3 y4 y5 y6 + cLin * y4 := by
  set g : ℝ → ℝ := fun q => taum y1 y2 y3 q y5 y6 + cLin * q
  set g' : ℝ → ℝ := fun q => q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
    (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6)) + cLin
  set W : ℝ → ℝ := fun q => y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) / (q * q)
  refine min_at_endpoints_of_weighted_deriv_neg (g := g) (g' := g') (W := W)
    (h' := fun q => -(1 / (q * q * Real.sqrt (deltaY y1 y2 y3 q y5 y6))) * uy2Core cLin y1 y2 y3 q
      y5 y6) ?_ ?_ ?_ ?_ hy4
  · intro q hq
    have hq_pos : 0 < q := lt_of_lt_of_le ha hq.1
    have h1 : HasDerivAt (fun s => taum y1 y2 y3 s y5 y6)
        (q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
          (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6))) q :=
            by
      simpa using taumCombo_hasDerivAt_y4_M 0 y1 y2 y3 q y5 y6 hy1 hy2 hy3 hq_pos (hd q hq) (hu q
        hq)
    have h2 : HasDerivAt (fun s => cLin * s) cLin q := by
      simpa using (hasDerivAt_id q).const_mul cLin
    exact h1.add h2
  · intro q hq
    have hq_pos : 0 < q := lt_of_lt_of_le ha hq.1
    have huq : 0 < upsX (y2 * y2) (y3 * y3) (q * q) := hu q hq
    dsimp only [W]; positivity
  · intro q hq
    exact taum_weighted_deriv_uy2 (cLin := cLin) hy1 hy2 hy3 (lt_of_lt_of_le ha hq.1) (hd q hq) (hu
      q hq)
  · intro q hq
    have hq_pos : 0 < q := lt_trans ha hq.1
    have hsd : 0 < Real.sqrt (deltaY y1 y2 y3 q y5 y6) := Real.sqrt_pos.mpr (hd q
      (Set.Ioo_subset_Icc_self hq))
    have hpos : 0 ≤ 1 / (q * q * Real.sqrt (deltaY y1 y2 y3 q y5 y6)) := by positivity
    have := huy q hq
    nlinarith

/-- **`PureConc` core expression** matching `mkPureConcNodes` verbatim! -/
noncomputable def pureConcCore (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let a1 := x2 + x3 - x4
  let u := 4 * (x2 * x3) - a1 * a1
  let up := 2 * a1
  let D := deltaY y1 y2 y3 y4 y5 y6
  let Dp := deltaX4 x1 x2 x3 x4 x5 x6
  let M := mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
  let Mp := mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
  M * (x4 * ((2 * up) * u⁻¹ + Dp * D⁻¹) - 1) - (2 * x4) * Mp

/-- **`PureConc` 2nd-derivative identity**: `d²/dy4² taum = -pureConcCore / (y2 * y3 * u *
sqrt(Delta))`! -/
theorem taum_second_deriv_y4_eq_pureConc {y1 y2 y3 y4 y5 y6 : ℝ}
    (_hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (_hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) :
    HasDerivAt
      (fun q => q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
        (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6)))
      (-pureConcCore y1 y2 y3 y4 y5 y6 /
        (y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y4 :=
          by
  have hM := hasDerivAt_mPolyCore_y4 (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
  have hU := hasDerivAt_upsX_y4 y2 y3 y4
  have hD := hasDerivAt_deltaY_y4 y1 y2 y3 y4 y5 y6
  have hsD : HasDerivAt (fun s => Real.sqrt (deltaY y1 y2 y3 s y5 y6))
      (2 * y4 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
        (2 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y4 :=
    hD.sqrt (ne_of_gt hd)
  have hsd_ne : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hu_ne : upsX (y2 * y2) (y3 * y3) (y4 * y4) ≠ 0 := ne_of_gt hu4
  have hden_ne : y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
    ≠ 0 := by
    positivity
  have hnum := (hasDerivAt_id y4).mul hM
  have hden := (hU.const_mul (y2 * y3)).mul hsD
  refine (hnum.div hden hden_ne).congr_deriv ?_
  have hu_eq : 4 * ((y2 * y2) * (y3 * y3)) - (y2 * y2 + y3 * y3 - y4 * y4) * (y2 * y2 + y3 * y3 - y4
    * y4) =
      upsX (y2 * y2) (y3 * y3) (y4 * y4) := by unfold upsX; ring
  have hsd_sq : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ^ 2 = deltaY y1 y2 y3 y4 y5 y6 :=
    Real.sq_sqrt (le_of_lt hd)
  dsimp only [Pi.mul_apply, Pi.div_apply, id_eq]
  simp only [pureConcCore, hu_eq]
  set SD := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
  set U := upsX (y2 * y2) (y3 * y3) (y4 * y4)
  rw [show deltaY y1 y2 y3 y4 y5 y6 = SD ^ 2 from hsd_sq.symm]
  field_simp [ne_of_gt hy2, ne_of_gt hy3, hu_ne, hsd_ne]; ring


end Kepler.Nli.Engines.LpCompact
