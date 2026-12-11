/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedBodyPlaneGridBounds
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellTorusRegrade
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellPositiveRoof
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10FixedBody
import Mathlib.GroupTheory.GroupAction.Pointwise
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Body Plane Hard Limit -/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- Limit of the exact finite-band torus actions at side 2πn, aperture sn·A,
and the Laurent grade of the indicated physical angular band. -/
def IsFixedBodyHardTorusLimit {d : ℕ} (A F : Set (PhysicalSpace d))
    (s T : ℝ) : Prop :=
  ∃ (K : ℕ → Finset (LaurentModes d)) (act : ℕ → ℝ),
    (∀ n k, k ∈ K n ↔ k ∈ fixedCellLaurentGrade
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) '' F) n) ∧
    (∀ n : ℕ, 0 < n → ∃ (hL : 0 < 2 * Real.pi * (n : ℝ))
      (inside : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)),
        IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) (K n) ((s * (n : ℝ)) • A) inside)
          0 (act n)) ∧
    Tendsto (fun n : ℕ => act n / (s * (n : ℝ))^(d + 1)) atTop (𝓝 T)

private theorem fixedBody_bounded_positive_torus_family {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (cA : Convex ℝ A) (cF : Convex ℝ F)
    (a0 : (0 : PhysicalSpace d) ∈ interior A)
    (f0 : (0 : PhysicalSpace d) ∈ interior F) :
    ∃ M > 0, ∃ S > 0,
      (∀ x ∈ A, ‖x‖ ≤ M) ∧
      (∀ s : ℝ, 0 < s → s < S → s * M ≤ Real.pi / 4) ∧
      (∀ s : ℝ, 0 < s → s < S → ∀ β : ℝ, 0 < β → β ≤ 2 →
        ∃ T > 0, IsFixedBodyHardTorusLimit A (β • F) s T) := by
  classical
  obtain ⟨MA, ba⟩ := hA.isBounded.subset_closedBall (0 : PhysicalSpace d)
  obtain ⟨MF, bf⟩ := hF.isBounded.subset_closedBall (0 : PhysicalSpace d)
  let Amax := max 1 MA
  let J := max 1 MF
  let B := closedBall (0 : PhysicalSpace d) (2 * J + 1)
  let M := max 1 ((2 * J + 1) / (2 * Real.pi))
  let K₀ := C182LargeR.shiftRate M Amax + Real.log (8 * ((64 / Real.pi) * (d : ℝ))^2)
  let C := Real.pi * Real.log 4 / 16
  have p₂ : 0 < 2 * Real.pi := by positivity
  have Apos : 0 < Amax := zero_lt_one.trans_le (le_max_left _ _)
  have Jpos : 0 < J := zero_lt_one.trans_le (le_max_left _ _)
  have Cpos : 0 < C := div_pos (mul_pos Real.pi_pos (Real.log_pos (by norm_num))) (by norm_num)
  let κ := max (32 / Real.pi) (K₀ / C)
  have κpos : 0 < κ := (div_pos (by norm_num : (0 : ℝ) < 32) Real.pi_pos).trans_le (le_max_left _
    _)
  have rate : K₀ ≤ (Real.pi * Real.log 4) * κ / 16 := by
    calc
      _ ≤ κ * C := (div_le_iff₀ Cpos).mp (le_max_right _ _)
      _ = _ := by dsimp only [C]; ring
  have ap (x) (hx : x ∈ A) : ‖x‖ ≤ Amax :=
    (by simpa only [mem_closedBall, dist_eq_norm, sub_zero] using ba hx : ‖x‖ ≤ MA).trans
      (le_max_right _ _)
  have fp (x) (hx : x ∈ F) : ‖x‖ ≤ J :=
    (by simpa only [mem_closedBall, dist_eq_norm, sub_zero] using bf hx : ‖x‖ ≤ MF).trans
      (le_max_right _ _)
  have freq (x) (hx : x ∈ eq10CycleBand B) : ‖x‖ ≤ M := by
    have h : ‖(2 * Real.pi) • x‖ ≤ 2 * J + 1 := by
      simpa only [B, mem_closedBall, dist_eq_norm, sub_zero] using (show (2 * Real.pi) • x ∈ B
        from hx)
    rw [norm_smul, Real.norm_of_nonneg p₂.le] at h
    exact ((le_div_iff₀ p₂).2 (by linarith only [h])).trans (le_max_right _ _)
  let S := min (Real.pi / (4 * Amax)) (1 / (κ * (1 + Real.sqrt (d : ℝ))))
  have Spos : 0 < S := lt_min (div_pos Real.pi_pos (mul_pos (by norm_num) Apos))
    (div_pos zero_lt_one (mul_pos κpos (by positivity)))
  have small (s : ℝ) (_ : 0 < s) (hs : s < S) : s * Amax ≤ Real.pi / 4 := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ)<4) Apos)).mp (hs.trans_le (min_le_left _
      _))
    linarith only [h]
  refine ⟨Amax, Apos, S, Spos, ap, small, ?_⟩
  intro s hs hS β hb hβ
  have squeeze : Real.sqrt (d : ℝ) * (κ * s) ≤ 1 := by
    have hp : 0 < κ * (1 + Real.sqrt (d : ℝ)) := mul_pos κpos (by positivity)
    have h := (lt_div_iff₀ hp).mp (hS.trans_le (min_le_right _ _))
    nlinarith only [h, mul_nonneg κpos.le hs.le]
  let N := ⌈1 / s⌉₊
  have Nr : 1 ≤ s * (N : ℝ) := by
    have h := (div_le_iff₀ hs).mp (Nat.le_ceil (1 / s))
    simpa only [N, mul_comm s] using h
  have Nd : 1 ≤ (κ * s) * (2 * Real.pi * (N : ℝ)) / 64 := by
    have hκ : (32 : ℝ) ≤ κ * Real.pi := (div_le_iff₀ Real.pi_pos).mp (le_max_left _ _)
    have hN := mul_le_mul_of_nonneg_left Nr (show 0 ≤ 2 * Real.pi * κ by positivity)
    exact (le_div_iff₀ (by norm_num : (0 : ℝ)<64)).mpr (by nlinarith only [hκ, hN])
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let E := e '' (β • F)
  have eback : e.symm '' E = β • F := by
    rw [show E = e '' (β • F) from rfl, Set.image_image]
    simp only [LinearEquiv.symm_apply_apply, Set.image_id']
  have ht : IsCompact E :=
    (hF.smul _).image (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).continuous
  have ct : Convex ℝ E := (cF.smul β).linear_image e.toLinearMap
  have it : (0 : Fin d → ℝ) ∈ interior E := by
    rw [← show (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) '' interior (β • F) = interior E
      from (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).image_interior _]
    have o : (0 : PhysicalSpace d) ∈ interior (β • F) := by
      rw [interior_smul₀ hb.ne']
      exact ⟨0, f0, smul_zero _⟩
    exact ⟨0, o, rfl⟩
  have betaBound (u) (hu : u ∈ β • F) : ‖u‖ ≤ 2 * J := by
    obtain ⟨v, hv, rfl⟩ := mem_smul_set.mp hu
    rw [norm_smul, Real.norm_of_nonneg hb.le]
    exact mul_le_mul hβ (fp v hv) (norm_nonneg _) (by norm_num)
  have pad : ∀ u ∈ e.symm '' E, ∀ x : PhysicalSpace d,
      (∀ i, |x.ofLp i| ≤ κ * s) → u + x ∈ B := by
    intro u hu x hx
    rw [eback] at hu
    have hX := (eq10BoxNorm x (mul_nonneg κpos.le hs.le) hx).trans squeeze
    apply mem_closedBall.mpr
    rw [dist_eq_norm, sub_zero]
    exact (norm_add_le _ _).trans (add_le_add (betaBound u hu) hX)
  have coord : ∀ u ∈ E, ∀ i, |u i| ≤ 2 * J := by
    rintro u ⟨v, hv, rfl⟩ i
    have q := (PiLp.norm_apply_le v i).trans (betaBound v hv)
    change |v.ofLp i| ≤ 2 * J
    simpa only [Real.norm_eq_abs] using q
  obtain ⟨K, roof, act, ε, θ, Q, ep, tp, qp, km, ri, blo, rp, rout, rdir, rAct, lim⟩ :=
    fixedCell_printed_positive_hard_roof hd E ht ct it A hA cA a0
      hs κpos (le_max_left _ _) Apos.le (by positivity : 0 ≤ 2 * J) ap (small s hs hS)
      Nr Nd rate B isClosed_closedBall.measurableSet pad freq coord
  exact ⟨_, div_pos (mul_pos (by norm_num : (0 : ℝ)<2) rp) (pow_pos hs _), K, act, km, rAct, lim⟩

private theorem fixedBody_actual_torus_regrade {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (ha : IsCompact A) (hf : IsCompact F)
    (ca : Convex ℝ A) (cf : Convex ℝ F) (f0 : (0 : PhysicalSpace d) ∈ F)
    {s M β T Tβ : ℝ} (hs : 0 < s) (hb : 0 < β)
    (body : ∀ x ∈ A, ‖x‖ ≤ M) (small : s * M ≤ Real.pi / 4)
    (bare : IsFixedBodyHardTorusLimit A F s T)
    (scaled : IsFixedBodyHardTorusLimit A (β • F) s Tβ) :
    Tβ = β^(d + 1) * T := by
  obtain ⟨K, a, k, aA, l⟩ := bare
  obtain ⟨Kβ, aβ, kβ, aB, lβ⟩ := scaled
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let U := e '' F
  have hc : IsCompact U := hf.image (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).continuous
  have cv : Convex ℝ U := cf.linear_image e.toLinearMap
  have o : (0 : Fin d → ℝ) ∈ U := ⟨0, f0, by simp⟩
  have g : ∀ n j, j ∈ Kβ n ↔ j ∈ fixedCellLaurentGrade (β • U) n := by
    intro n j
    simpa only [image_smul_set, U, e] using kβ n j
  exact fixedCell_printed_torus_homothetic_regrade hd U hc cv o A ha ca hs hb body small
    K Kβ a aβ k g aA aB l lβ

/-- Exact ordered s→0 squeeze. Eventual comparisons are only demanded at
each fixed s. The supremum/infimum construction does not commute limits. -/
private theorem fixedBody_ordered_final_squeeze (f T : ℝ → ℝ) (p : ℕ)
    {b S : ℝ} (hb : 0 < b) (hS : 0 < S)
    (hβ : ∀ s, 0 < s → s < S → 1 / 2 ≤ 1 - b * s)
    (Tpos : ∀ s, 0 < s → s < S → 0 < T s)
    (caps : ∀ s, 0 < s → s < S → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ R : ℝ in atTop, (1-b * s)^p * T s - ε ≤ f R ∧ f R ≤ T s + ε) :
    ∃ L : ℝ, 0 < L ∧ Tendsto f atTop (𝓝 L) ∧ Tendsto T (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  let s₁ := S / 2
  have s₁0 : 0 < s₁ := half_pos hS
  have s₁S : s₁ < S := half_lt_self hS
  have p₁ : 0 < (1-b * s₁)^p * T s₁ :=
    mul_pos (pow_pos (lt_of_lt_of_le (by norm_num) (hβ s₁ s₁0 s₁S)) _) (Tpos s₁ s₁0 s₁S)
  let M := T s₁ + 1
  let U : Set ℝ := {u | ∀ᶠ R : ℝ in atTop, f R ≤ u}
  have Mmem : M ∈ U := (caps s₁ s₁0 s₁S 1 zero_lt_one).mono fun _ hh => hh.2
  have pre (s : ℝ) (hs : 0 < s) (hsS : s < S) (ε : ℝ) (hε : 0 < ε)
      {u : ℝ} (hu : u ∈ U) : (1-b * s)^p * T s - ε ≤ u := by
    obtain ⟨_, h⟩ := ((caps s hs hsS ε hε).and (show ∀ᶠ R : ℝ in atTop, f R ≤ u from hu)).exists
    exact h.1.1.trans h.2
  have Une : U.Nonempty := ⟨M, Mmem⟩
  have UL : BddBelow U :=
    ⟨_, fun _ hu => pre s₁ s₁0 s₁S _ (half_pos p₁) hu⟩
  let L := sInf U
  have Lpos : 0 < L :=
    (show 0 < (1-b * s₁)^p * T s₁ - ((1-b * s₁)^p * T s₁) / 2 by linarith only [p₁]).trans_le
      (le_csInf Une (fun _ hu => pre s₁ s₁0 s₁S _ (half_pos p₁) hu))
  have get (s : ℝ) (hs : 0 < s) (hsS : s < S) (ε : ℝ) (hε : 0 < ε) :
      (1-b * s)^p * T s - ε ≤ L ∧ L ≤ T s + ε :=
    ⟨le_csInf Une (fun _ hu => pre s hs hsS ε hε hu),
      csInf_le UL ((caps s hs hsS ε hε).mono fun _ z => z.2)⟩
  let B := (M + 1) / ((1 / 2 : ℝ)^p)
  have Tbound (s : ℝ) (hs : 0 < s) (hsS : s < S) : T s ≤ B := by
    have q := pre s hs hsS 1 zero_lt_one Mmem
    apply (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) p)).2
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (hβ s hs hsS) p) (Tpos s hs hsS).le
    linarith only [q, h]
  have near (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → s < S ∧ (1-(1-b * s)^p) * T s < ε := by
    have cont : Continuous (fun s : ℝ => (1-(1-b * s)^p) * B) := by fun_prop
    have lim : Tendsto (fun s : ℝ => (1-(1-b * s)^p) * B) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero, sub_zero, one_pow, sub_self, zero_mul] using (cont.continuousAt
        (x:=0)).tendsto
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp ((tendsto_order.1 lim).2 ε hε)
    refine ⟨min δ S, lt_min hδ hS, fun s hs hsm => ?_⟩
    have sS := hsm.trans_le (min_le_right δ S)
    have coeff : 0 ≤ 1-(1-b * s)^p := by
      apply sub_nonneg.mpr
      simpa only [one_pow] using pow_le_pow_left₀
        ((show (0 : ℝ) ≤ 1 / 2 by norm_num).trans (hβ s hs sS))
        (sub_le_self _ (mul_nonneg hb.le hs.le)) p
    have e := hδs (show s ∈ ball (0 : ℝ) δ by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
      exact hsm.trans_le (min_le_left δ S))
    exact ⟨sS, (mul_le_mul_of_nonneg_left (Tbound s hs sS) coeff).trans_lt e⟩
  refine ⟨L, Lpos, ?_, ?_⟩
  · apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ, hδ, close⟩ := near (ε / 4) (by positivity)
    have hs := half_pos hδ
    obtain ⟨hS', little⟩ := close (δ / 2) hs (half_lt_self hδ)
    obtain ⟨lo, hi⟩ := get (δ / 2) hs hS' (ε / 4) (by positivity)
    filter_upwards [caps (δ / 2) hs hS' (ε / 4) (by positivity)] with R hR
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith only [little, hi, hR.1, hε]
    · linarith only [little, lo, hR.2, hε]
  · apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ, hδ, close⟩ := near (ε / 2) (by positivity)
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨δ, hδ, ?_⟩
    rintro s ⟨hball, hpos⟩
    have hs : 0 < s := hpos
    have hd' : s < δ := by rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs] at hball
    obtain ⟨hS', little⟩ := close s hs hd'
    obtain ⟨lo, hi⟩ := get s hs hS' (ε / 4) (by positivity)
    change dist (T s) L < ε
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith only [hi, hε]
    · linarith only [lo, little, hε]

-- Use the ordinary default heartbeat budget.
/-- The same fixed physical-plane hard Fredholm action has a strictly
positive finite normalized limit, and the actual small-cell torus rates
converge to it. Eq. (10) is used at fixed s and α, then α tends to zero
for that fixed s, and only then s tends to zero. No probability process
or stochastic void identity is part of this theorem. -/
theorem fixedBody_printed_plane_hard_limit {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (cA : Convex ℝ A) (cF : Convex ℝ F)
    (a0 : (0 : PhysicalSpace d) ∈ interior A)
    (f0 : (0 : PhysicalSpace d) ∈ interior F) :
    ∃ (act T : ℝ → ℝ) (S L : ℝ), 0 < S ∧ 0 < L ∧
      (∀ R : ℝ, 1 ≤ R → IsEq10SpatialAction (eq10PlaneInside F (R • A)) 0 (act R)) ∧
      (∀ s : ℝ, 0 < s → s < S → 0 < T s ∧ IsFixedBodyHardTorusLimit A F s (T s)) ∧
      Tendsto (fun R : ℝ => act R / R^(d + 1)) atTop (𝓝 L) ∧
      Tendsto T (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  classical
  obtain ⟨act, actions, mono⟩ :=
    fixedBody_printed_plane_hard_action_monotone hd A F hA hF cA (interior_subset a0)
  have action (R : ℝ) (hR : 1 ≤ R) : IsEq10SpatialAction (eq10PlaneInside F (R • A)) 0 (act R) :=
    (actions R hR).1
  obtain ⟨r, rp, rF⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp f0)
  have Fr : closedBall (0 : PhysicalSpace d) (r / 2) ⊆ F :=
    (closedBall_subset_ball (half_lt_self rp)).trans rF
  obtain ⟨b, hb, S₀, hS₀, cap⟩ :=
    fixedBody_printed_eq10_real_caps hd A F hA hF cF (half_pos rp) Fr act action mono
  obtain ⟨M, _, S₁, hS₁, body, small, torus⟩ :=
    fixedBody_bounded_positive_torus_family hd A F hA hF cA cF a0 f0
  let S := min S₀ (min S₁ (1 / (2 * b)))
  have hS : 0 < S := lt_min hS₀ (lt_min hS₁ (by positivity))
  have bhalf (s : ℝ) (_ : 0 < s) (hs : s < S) : 1 / 2 ≤ 1-b * s := by
    have h := (lt_div_iff₀ (show 0 < 2 * b by positivity)).mp
      (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [h]
  have Sshort (s : ℝ) (hs : s < S) : s < S₁ := hs.trans_le ((min_le_right _ _).trans (min_le_left
    _ _))
  have bare (s : ℝ) (hs : 0 < s) (hsS : s < S) : ∃ T > 0, IsFixedBodyHardTorusLimit A F s T := by
    simpa only [one_smul] using torus s hs (Sshort s hsS) 1 zero_lt_one (by norm_num)
  let T (s : ℝ) : ℝ := if h : 0 < s ∧ s < S then Classical.choose (bare s h.1 h.2) else 0
  have tor (s : ℝ) (hs : 0 < s) (hsS : s < S) : 0 < T s ∧ IsFixedBodyHardTorusLimit A F s (T s)
    := by
    simpa only [T, dite_eq_left (And.intro hs hsS)] using Classical.choose_spec (bare s hs hsS)
  have caps (s : ℝ) (hs : 0 < s) (hsS : s < S) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ R : ℝ in atTop, (1-b * s)^(d + 1) * T s - ε ≤ act R / R^(d + 1) ∧
        act R / R^(d + 1) ≤ T s + ε := by
    let β := 1-b * s
    have bpos : 0 < β := lt_of_lt_of_le (by norm_num) (bhalf s hs hsS)
    have b₂ : β ≤ 2 := by dsimp [β]; linarith only [mul_nonneg hb.le hs.le]
    have continuousScale : Continuous (fun α : ℝ => (1 + α)^(d + 1) * T s) := by fun_prop
    have limα : Tendsto (fun α : ℝ => (1 + α)^(d + 1) * T s) (𝓝 0) (𝓝 (T s)) := by
      simpa only [add_zero, one_pow, one_mul] using (continuousScale.continuousAt (x:=0)).tendsto
    obtain ⟨δ, δp, δcap⟩ := Metric.mem_nhds_iff.mp
      ((tendsto_order.1 limα).2 (T s + ε / 2) (by linarith only [hε]))
    let α := min (δ / 2) (1 / 2)
    have αpos : 0 < α := lt_min (half_pos δp) (by norm_num)
    have αsmall : α ≤ 1 / 2 := min_le_right _ _
    have αcap := δcap (show α ∈ ball (0 : ℝ) δ by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos αpos]
      exact (min_le_left _ _).trans_lt (half_lt_self δp))
    obtain ⟨Tₘ, _, tm⟩ := torus s hs (Sshort s hsS) β bpos b₂
    obtain ⟨Tₚ, _, tp⟩ := torus s hs (Sshort s hsS) (1 + α)
      (by linarith only [αpos]) (by linarith only [αsmall])
    have mr := fixedBody_actual_torus_regrade hd A F hA hF cA cF (interior_subset f0) hs bpos
      body (small s hs (Sshort s hsS)) (tor s hs hsS).2 tm
    have pr := fixedBody_actual_torus_regrade hd A F hA hF cA cF (interior_subset f0) hs
      (show 0 < 1 + α by linarith only [αpos]) body (small s hs (Sshort s hsS)) (tor s hs hsS).2 tp
    obtain ⟨Km, am, km, hm, lm⟩ := tm
    obtain ⟨Kp, ap, kp, hp, lp⟩ := tp
    have comp := cap s hs (hsS.trans_le (min_le_left _ _)) α αpos
      Km Kp am ap km kp hm hp lm lp (ε / 2) (half_pos hε)
    filter_upwards [comp] with R hR
    rw [mr, pr] at hR
    change (1 + α)^(d + 1) * T s < T s + ε / 2 at αcap
    change β^(d + 1) * T s - ε ≤ act R / R^(d + 1) ∧ act R / R^(d + 1) ≤ T s + ε
    constructor
    · linarith only [hR.1, hε]
    · linarith only [hR.2, αcap]
  obtain ⟨L, Lpos, lP, lT⟩ := fixedBody_ordered_final_squeeze
    (fun R : ℝ => act R / R^(d + 1)) T (d + 1) hb hS bhalf (fun s hs hsS => (tor s hs hsS).1) caps
  exact ⟨act, T, S, L, hS, Lpos, action, tor, lP, lT⟩

end C181Broader
