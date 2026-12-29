/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicTimeGrid
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitMetricComposition

/-! # Continuum dyadic off grid metric -/

@[expose] public section

open Filter TopologicalSpace
open scoped Topology

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}

private theorem floor_bounds (k : ℕ) (t : ℝ) :
    t - ((2 : ℝ) ^ k)⁻¹ < (⌊(2 : ℝ) ^ k * t⌋ : ℝ) / (2 : ℝ) ^ k ∧
      (⌊(2 : ℝ) ^ k * t⌋ : ℝ) / (2 : ℝ) ^ k ≤ t := by
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have h₁ := Int.sub_one_lt_floor ((2 : ℝ) ^ k * t)
  have h₂ := Int.floor_le ((2 : ℝ) ^ k * t)
  constructor
  · apply (lt_div_iff₀ hp).2
    have hinv : ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k = 1 := inv_mul_cancel₀ (ne_of_gt hp)
    nlinarith only [h₁, hinv]
  · apply (div_le_iff₀ hp).2
    nlinarith only [h₂]

private theorem tendsto_floor (t : ℝ) :
    Tendsto (fun k : ℕ => (⌊(2 : ℝ) ^ k * t⌋ : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 t) := by
  have hmesh : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1))
  have hlower : Tendsto (fun k : ℕ => t - ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hmesh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
    (fun k => (floor_bounds k t).1.le) (fun k => (floor_bounds k t).2)

private theorem tendsto_point (u v a b : ℕ → ℝ) (x y t s : ℝ)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (ha : Tendsto a atTop (𝓝 t)) (hb : Tendsto b atTop (𝓝 s))
    (hab : ∀ n, a n < b n) (hts : t < s) :
    Tendsto (fun n => (⟨![u n, v n, a n, b n], hab n⟩ : X)) atTop
      (𝓝 ⟨![x, y, t, s], hts⟩) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact hu
  · exact hv
  · exact ha
  · exact hb

/-- The fixed-seam metric inequality extends from common dyadic levels to all
strict triples, by continuity (DOV `L:metric-strong`). -/
theorem dyadic_metric_upper_to_real
    (g : C(X, ℝ))
    (hgrid : ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
      (∃ k : ℕ, (∃ a : ℤ, (2 : ℝ) ^ k * t = a) ∧
        (∃ b : ℤ, (2 : ℝ) ^ k * r = b) ∧
        (∃ c : ℤ, (2 : ℝ) ^ k * s = c)) →
      ∀ z : ℝ, g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ ≤
        g ⟨![x, y, t, s], htr.trans hrs⟩)
    (x y t r s : ℝ) (htr : t < r) (hrs : r < s) (z : ℝ) :
    g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ ≤
      g ⟨![x, y, t, s], htr.trans hrs⟩ := by
  -- Use the same floor resolution for all three time endpoints.
  let f : ℕ → ℝ → ℝ := fun k a => (⌊(2 : ℝ) ^ k * a⌋ : ℝ) / (2 : ℝ) ^ k
  have ht : Tendsto (fun k => f k t) atTop (𝓝 t) := tendsto_floor t
  have hr : Tendsto (fun k => f k r) atTop (𝓝 r) := tendsto_floor r
  have hs : Tendsto (fun k => f k s) atTop (𝓝 s) := tendsto_floor s
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((ht.eventually_lt hr htr).and (hr.eventually_lt hs hrs))
  have hn : Tendsto (fun n : ℕ => N + n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
  have htr' (n : ℕ) : f (N+n) t < f (N+n) r := (hN (N+n) (Nat.le_add_right N n)).1
  have hrs' (n : ℕ) : f (N+n) r < f (N+n) s := (hN (N+n) (Nat.le_add_right N n)).2
  have hgrid' (n : ℕ) : ∃ k : ℕ, (∃ a : ℤ, (2 : ℝ) ^ k * f (N+n) t = a) ∧
      (∃ b : ℤ, (2 : ℝ) ^ k * f (N+n) r = b) ∧
      (∃ c : ℤ, (2 : ℝ) ^ k * f (N+n) s = c) := by
    refine ⟨N+n, ⟨⌊(2 : ℝ)^(N+n) * t⌋, ?_⟩,
      ⟨⌊(2 : ℝ)^(N+n) * r⌋, ?_⟩, ⟨⌊(2 : ℝ)^(N+n) * s⌋, ?_⟩⟩ <;>
      dsimp [f] <;> field_simp
  -- Continuity at each fixed seam passes the grid inequality to the limit.
  have hl := tendsto_point (fun _ => x) (fun _ => z) _ _ x z t r
    tendsto_const_nhds tendsto_const_nhds (ht.comp hn) (hr.comp hn) htr' htr
  have hh := tendsto_point (fun _ => z) (fun _ => y) _ _ z y r s
    tendsto_const_nhds tendsto_const_nhds (hr.comp hn) (hs.comp hn) hrs' hrs
  have hp := tendsto_point (fun _ => x) (fun _ => y) _ _ x y t s
    tendsto_const_nhds tendsto_const_nhds (ht.comp hn) (hs.comp hn)
    (fun n => (htr' n).trans (hrs' n)) (htr.trans hrs)
  apply le_of_tendsto_of_tendsto ((g.continuous.tendsto _).comp hl |>.add
    ((g.continuous.tendsto _).comp hh)) ((g.continuous.tendsto _).comp hp)
  exact Filter.Eventually.of_forall fun n => hgrid x y _ _ _ (htr' n) (hrs' n) (hgrid' n) z

/-- Dyadic witnesses extend to attained composition using the all-real
fixed-seam inequality and uniform distant-seam decay. The latter is
the deterministic consequence of DOV `C:infty-blowup` used in
`L:metric-strong` to bound the approximating witnesses. -/
theorem dyadic_metric_attainment_to_real
    (g : C(X, ℝ))
    (hupper : ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
      (∃ k : ℕ, (∃ a : ℤ, (2 : ℝ) ^ k * t = a) ∧
        (∃ b : ℤ, (2 : ℝ) ^ k * r = b) ∧
        (∃ c : ℤ, (2 : ℝ) ^ k * s = c)) →
      ∃ z : ℝ, g ⟨![x, y, t, s], htr.trans hrs⟩ ≤
        g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩)
    (hlower : ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
      ∀ z : ℝ, g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ ≤
        g ⟨![x, y, t, s], htr.trans hrs⟩)
    (hdecay : ∀ (R a b A : ℝ), ∃ Z : ℝ, ∀ (x z t u : ℝ),
      |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b → ∀ htu : t < u,
      g ⟨![x, z, t, u], htu⟩ ≤ A ∧ g ⟨![z, x, t, u], htu⟩ ≤ A)
    (x y t r s : ℝ) (htr : t < r) (hrs : r < s) :
    ∃ z : ℝ, g ⟨![x, y, t, s], htr.trans hrs⟩ =
      g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ := by
  let f : ℕ → ℝ → ℝ := fun k a => (⌊(2 : ℝ) ^ k * a⌋ : ℝ) / (2 : ℝ) ^ k
  have ht : Tendsto (fun k => f k t) atTop (𝓝 t) := tendsto_floor t
  have hr : Tendsto (fun k => f k r) atTop (𝓝 r) := tendsto_floor r
  have hs : Tendsto (fun k => f k s) atTop (𝓝 s) := tendsto_floor s
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((ht.eventually_lt hr htr).and (hr.eventually_lt hs hrs))
  have hn : Tendsto (fun n : ℕ => N + n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
  have htr' (n : ℕ) : f (N+n) t < f (N+n) r := (hN (N+n) (Nat.le_add_right N n)).1
  have hrs' (n : ℕ) : f (N+n) r < f (N+n) s := (hN (N+n) (Nat.le_add_right N n)).2
  have hgrid' (n : ℕ) : ∃ k : ℕ, (∃ a : ℤ, (2 : ℝ) ^ k * f (N+n) t = a) ∧
      (∃ b : ℤ, (2 : ℝ) ^ k * f (N+n) r = b) ∧
      (∃ c : ℤ, (2 : ℝ) ^ k * f (N+n) s = c) := by
    refine ⟨N+n, ⟨⌊(2 : ℝ)^(N+n) * t⌋, ?_⟩,
      ⟨⌊(2 : ℝ)^(N+n) * r⌋, ?_⟩, ⟨⌊(2 : ℝ)^(N+n) * s⌋, ?_⟩⟩ <;>
      dsimp [f] <;> field_simp
  let parent (n : ℕ) : X := ⟨![x, y, f (N+n) t, f (N+n) s], (htr' n).trans (hrs' n)⟩
  have hp : Tendsto parent atTop (𝓝 ⟨![x, y, t, s], htr.trans hrs⟩) :=
    tendsto_point _ _ _ _ x y t s tendsto_const_nhds tendsto_const_nhds
      (ht.comp hn) (hs.comp hn) (fun n => (htr' n).trans (hrs' n)) (htr.trans hrs)
  have hgp := (g.continuous.tendsto _).comp hp
  -- Grid witnesses attain equality by the fixed-seam inequality.
  choose Z hZ using fun n => hupper x y _ _ _ (htr' n) (hrs' n) (hgrid' n)
  have heq (n : ℕ) : g (parent n) =
      g ⟨![x, Z n, f (N+n) t, f (N+n) r], htr' n⟩ +
      g ⟨![Z n, y, f (N+n) r, f (N+n) s], hrs' n⟩ :=
    le_antisymm (hZ n) (hlower _ _ _ _ _ (htr' n) (hrs' n) (Z n))
  -- Decay and a lower bound on the convergent parent values confine the seams.
  let B : ℝ := g ⟨![x, y, t, s], htr.trans hrs⟩ - 1
  let R : ℝ := max |x| |y|
  obtain ⟨D, hD⟩ := hdecay R (t-1) (s+1) (B/2-1)
  have htime₁ : ∀ᶠ n in atTop, t-1 ≤ f (N+n) t :=
    ((ht.comp hn).eventually_const_lt (by linarith : t-1 < t)).mono fun _ h => h.le
  have htime₂ : ∀ᶠ n in atTop, f (N+n) s ≤ s+1 :=
    ((hs.comp hn).eventually_lt_const (by linarith : s < s+1)).mono fun _ h => h.le
  have hparent : ∀ᶠ n in atTop, B < g (parent n) :=
    hgp.eventually_const_lt (by dsimp [B]; linarith)
  have hbounded : ∀ᶠ n in atTop, Z n ∈ Set.Icc (-(max D 0)) (max D 0) := by
    filter_upwards [htime₁, htime₂, hparent] with n htn hsn hpn
    have hz : |Z n| < max D 0 := by
      by_contra hnot
      have hz' : D ≤ |Z n| := (le_max_left D 0).trans (le_of_not_gt hnot)
      have hleft := (hD x (Z n) _ _ (le_max_left _ _) hz' htn
        ((hrs' n).le.trans hsn) (htr' n)).1
      have hright := (hD y (Z n) _ _ (le_max_right _ _) hz'
        (htn.trans (htr' n).le) hsn (hrs' n)).2
      rw [heq n] at hpn
      linarith
    exact ⟨by linarith [neg_abs_le (Z n)], by linarith [le_abs_self (Z n)]⟩
  -- Pass the equality along a convergent subsequence of optimizers.
  obtain ⟨z, _, ψ, hψ, hz⟩ := isCompact_Icc.tendsto_subseq' hbounded.frequently
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hl := tendsto_point _ _ _ _ x z t r tendsto_const_nhds hz
    ((ht.comp hn).comp hψt) ((hr.comp hn).comp hψt) (fun n => htr' (ψ n)) htr
  have hh := tendsto_point _ _ _ _ z y r s hz tendsto_const_nhds
    ((hr.comp hn).comp hψt) ((hs.comp hn).comp hψt) (fun n => hrs' (ψ n)) hrs
  have hc := ((g.continuous.tendsto _).comp hl).add ((g.continuous.tendsto _).comp hh)
  refine ⟨z, tendsto_nhds_unique (hgp.comp hψt) ?_⟩
  apply hc.congr'
  filter_upwards with n
  exact (heq (ψ n)).symm

/-- The Lean compactness argument confines every maximizing seam for
parents in a compact set. The supplied uniform distant-seam decay
comes from DOV `C:infty-blowup` in the proof of `L:metric-strong`. -/
theorem compact_maximizing_seam_bound
    (g : C(X, ℝ))
    (hdecay : ∀ (R a b A : ℝ), ∃ Z : ℝ, ∀ (x z t u : ℝ),
      |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b → ∀ htu : t < u,
      g ⟨![x, z, t, u], htu⟩ ≤ A ∧ g ⟨![z, x, t, u], htu⟩ ≤ A)
    (K : Set X) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
      (⟨![x, y, t, s], htr.trans hrs⟩ : X) ∈ K → ∀ z : ℝ,
      g ⟨![x, y, t, s], htr.trans hrs⟩ =
        g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ → |z| ≤ B := by
  -- Compactness bounds each parent coordinate and bounds its value below.
  have hc (i : Fin 4) : Continuous (fun p : X => |p.val i|) :=
    ((continuous_apply i).comp continuous_subtypeVal).abs
  choose C hC using fun i : Fin 4 => hK.bddAbove_image (hc i).continuousOn
  obtain ⟨L, hL⟩ := hK.bddBelow_image g.continuous.continuousOn
  let R : ℝ := max (max (C 0) (C 1)) (max (C 2) (C 3))
  obtain ⟨D, hD⟩ := hdecay R (-R) R (L/2-1)
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro x y t r s htr hrs hp z heq
  have hx : |x| ≤ R := (hC 0 ⟨_, hp, rfl⟩).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  have hy : |y| ≤ R := (hC 1 ⟨_, hp, rfl⟩).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  have ht : |t| ≤ R := (hC 2 ⟨_, hp, rfl⟩).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hs : |s| ≤ R := (hC 3 ⟨_, hp, rfl⟩).trans (le_trans (le_max_right _ _) (le_max_right _ _))
  have hl : L ≤ g ⟨![x, y, t, s], htr.trans hrs⟩ := hL ⟨_, hp, rfl⟩
  by_contra hnot
  have hz : D ≤ |z| := (le_max_left D 0).trans (le_of_lt (lt_of_not_ge hnot))
  have hleft := (hD x z t r hx hz (by linarith [neg_abs_le t])
    (by linarith [le_abs_self s]) htr).1
  have hright := (hD y z r s hy hz (by linarith [neg_abs_le t])
    (by linarith [le_abs_self s]) hrs).2
  rw [heq] at hl
  linarith

/-- Common-level dyadic composition transfers to every strict real-time
triple as in DOV `L:metric-strong`. The hypotheses give uniform distant-seam
decay, the deterministic input from `C:infty-blowup`. -/
theorem dyadic_metric_composition_to_real
    (g : C(X, ℝ))
    (hgrid : ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
      (∃ k : ℕ, (∃ a : ℤ, (2 : ℝ) ^ k * t = a) ∧
        (∃ b : ℤ, (2 : ℝ) ^ k * r = b) ∧
        (∃ c : ℤ, (2 : ℝ) ^ k * s = c)) →
      (∀ z : ℝ, g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ ≤
        g ⟨![x, y, t, s], htr.trans hrs⟩) ∧
      (∃ z : ℝ, g ⟨![x, y, t, s], htr.trans hrs⟩ ≤
        g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩))
    (hdecay : ∀ (R a b A : ℝ), ∃ Z : ℝ, ∀ (x z t u : ℝ),
      |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b → ∀ htu : t < u,
      g ⟨![x, z, t, u], htu⟩ ≤ A ∧ g ⟨![z, x, t, u], htu⟩ ≤ A) :
    (∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s), ∀ z : ℝ,
      g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ ≤
        g ⟨![x, y, t, s], htr.trans hrs⟩) ∧
    (∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s), ∃ z : ℝ,
      g ⟨![x, y, t, s], htr.trans hrs⟩ =
        g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩) ∧
    (∀ K : Set X, IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
      (⟨![x, y, t, s], htr.trans hrs⟩ : X) ∈ K → ∀ z : ℝ,
      g ⟨![x, y, t, s], htr.trans hrs⟩ =
        g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ → |z| ≤ B) := by
  have hlower := dyadic_metric_upper_to_real g (fun x y t r s htr hrs h =>
    (hgrid x y t r s htr hrs h).1)
  refine ⟨hlower, ?_, fun K hK => compact_maximizing_seam_bound g hdecay K hK⟩
  exact dyadic_metric_attainment_to_real g
    (fun x y t r s htr hrs h => (hgrid x y t r s htr hrs h).2) hlower hdecay

end PathLaws.DL
