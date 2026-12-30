/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ModelFactsB
public import LeanPool.MandelbrotLocalConnectivity.KahnTreeBase
public import LeanPool.MandelbrotLocalConnectivity.ArmWire

/-!
# The structure of a superattracting quadratic polynomial, III: small components, local connectivity

`f_a^p(0) = 0`. `null`: only finitely many bounded Fatou components have diameter larger than `ε`:
a component `W` outside the immediate basin has a chart on the closed disk, the components that
`f^n` maps onto `W` have
the same chart followed by an inverse branch, and these branches contract (`expand_all`).
`fill_lc`: the filled Julia set is locally connected, if the Julia set is the image of the circle
by a continuous map
(`ArmWire.JuliaExt`, ACCEPTED). `fill_conn`: it is connected.
-/

public section

open Set Filter Topology Metric Complex Function
open MLC.Thurston (z)

namespace MLC.MFacts
open MLC.Prim MLC.CoverFacts MLC.Centers MLC.Delay MLC.FinOrb

variable {a : ℂ} {p : ℕ} {V W : Set ℂ}

section Super
variable (hp : 0 < p) (h0 : z a p = 0)
include hp h0

/-- every component has a centered chart -/
theorem chart_all (hRM : Ident.RiemannMapping) (hC : Caratheodory) (hJ : HypJordan)
    (hV : Prim.Comp (fill a) V) : ∃ g, Ch a V g :=
  by
  obtain ⟨m, i, h⟩ := comp_level hp h0 hV
  exact chart_exists hp h0 hRM hC hJ m V hV ⟨i, h⟩

omit hp h0 in
lemma pre_fin (hW : W.Nonempty) : {V | Prim.Comp (fill a) V ∧ f a '' V = W}.Finite := by
  obtain ⟨w, hw⟩ := hW
  obtain ⟨u, hu⟩ := Prim.f_surj a w
  refine (Set.toFinite {cp a u, cp a (-u)}).subset ?_
  rintro V ⟨hV, h⟩
  rw [← h] at hw
  obtain ⟨v, hv, hv'⟩ := hw
  rcases Prim.f_eq (hv'.trans hu.symm) with h1 | h1
  · left; rw [← h1]; exact comp_cp hV hv
  · right; rw [mem_singleton_iff, ← h1]; exact comp_cp hV hv

lemma level_fin (m : ℕ) :
    {V | Prim.Comp (fill a) V ∧ ∃ i, (f a)^[m] '' V = Prim.U a i}.Finite := by
  induction m with
  | zero =>
    refine ((Finset.range p).image fun j => Prim.U a j).finite_toSet.subset ?_
    rintro V ⟨-, i, hi⟩
    rw [iterate_zero, image_id] at hi
    exact
      Finset.mem_coe.2
        (Finset.mem_image.2
          ⟨i % p, Finset.mem_range.2 (Nat.mod_lt _ hp), by rw [hi, U_eq, U_eq, z_mod h0]⟩)
  | succ m
    ih =>
    have h1 :
      (⋃ W ∈ {V | Prim.Comp (fill a) V ∧ ∃ i, (f a)^[m] '' V = Prim.U a i},
          {V | Prim.Comp (fill a) V ∧ f a '' V = W}).Finite :=
      ih.biUnion fun W hW => pre_fin hW.1.nonempty
    refine h1.subset ?_
    rintro V ⟨hV, i, hi⟩
    exact
      mem_iUnion₂.2
        ⟨f a '' V, ⟨hV.image (fill_cpt a), i, by rw [← hi, iterate_succ, image_comp]⟩, hV,
          rfl⟩

/--
the map `f^n` between components, when it avoids the critical point, is a rotation in centered
charts
-/
lemma rot_chart (hRM : Ident.RiemannMapping) (hV : Prim.Comp (fill a) V)
    (hW : Prim.Comp (fill a) W) (hWB : Disjoint W (Bas a)) {n : ℕ} (hn : (f a)^[n] '' V = W)
    {g h : ℂ → ℂ} (G : Ch a V g) (H : Ch a W h) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ b ∈ closedBall (0 : ℂ) 1, (f a)^[n] (g b) = h (u * b) :=
  by
  have hc0 : (f a)^[n] (g 0) = h 0 :=
    by
    refine Cen.unique hp h0 hRM hW ?_ H.cen
    obtain ⟨h1, m, i, hi⟩ := G.cen
    exact
      ⟨hn ▸ mem_image_of_mem _ h1, m, n + i, by
        rw [← iterate_add_apply, add_comm, iterate_add_apply, hi, ← z_add]⟩
  obtain ⟨u, d, hu, hd, hE⟩ :=
    chart_map (T := (f a)^[n]) (it_diff a n) G H (fun w hw => hn ▸ mem_image_of_mem _ hw)
      (fun w hw h1 => hV.mem_of_int hw ((int_iter n).1 (hW.sub_int h1)))
      (fun w hw =>
        ⟨fun h1 => by
          refine Cen.unique hp h0 hRM hV ⟨hw, ?_⟩ G.cen
          obtain ⟨-, m, i, hi⟩ := H.cen
          exact ⟨m + n, i, by rw [iterate_add_apply, h1, hi]⟩, fun h1 => by rw [h1, hc0]⟩)
  have hinj : InjOn (f a)^[n] V := by
    have hg := G.cen.1
    have hgi : g 0 ∈ intK a := by rw [← int_fill]; exact hV.sub_int hg
    rw [comp_cp hV hg]
    refine iter_inj hRM hgi n fun i hi h1 => ?_
    have h2 : (0 : ℂ) ∈ (f a)^[i] '' V := by rw [comp_cp hV hg, iter_cp hgi]; exact h1
    obtain ⟨v, hv, hv0⟩ := h2
    have h3 : (f a)^[n] v ∈ Bas a :=
      by
      have : n = (n - i) + i := by omega
      rw [this, iterate_add_apply, hv0]; exact orb_bas hp h0 _
    exact disjoint_left.1 hWB (hn ▸ mem_image_of_mem _ hv) h3
  obtain rfl : d = 1 := by
    by_contra hne
    have hζ := Complex.isPrimitiveRoot_exp d hd.ne'
    set ζ := exp (2 * Real.pi * I / d)
    have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hd.ne'
    have m1 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have m2 : ζ * (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_mul, hζ1]; norm_num
    have e1 := hE _ (ball_subset_closedBall m1)
    have e2 := hE _ (ball_subset_closedBall m2)
    rw [mul_pow, hζ.pow_eq_one, one_mul, ← e1] at e2
    have e3 :=
      G.J.inj' m2 m1 (hinj (G.im ▸ mem_image_of_mem _ m2) (G.im ▸ mem_image_of_mem _ m1) e2)
    have e4 : ζ = 1 := by linear_combination 2 * e3
    exact hζ.ne_one (by omega) e4
  exact ⟨u, hu, fun b hb => by rw [hE b hb, pow_one]⟩

/--
the components that are mapped onto a given component outside the immediate basin after a long
time are small
-/
lemma shrink_comp (hRM : Ident.RiemannMapping) (hC : Caratheodory) (hJ : HypJordan)
    (hW : Prim.Comp (fill a) W) (hWB : Disjoint W (Bas a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∀ V, Prim.Comp (fill a) V → (f a)^[n] '' V = W → ∀ u ∈ V, ∀ v ∈ V, dist u v ≤ ε :=
  by
  obtain ⟨h, H⟩ := chart_all hp h0 hRM hC hJ hW
  have hcB : ∀ b ∈ closedBall (0 : ℂ) 1, h b ∈ fill a ∧ h b ∉ Bas a := fun b hb =>
    by
    have h1 : h b ∈ closure W := H.cl ▸ mem_image_of_mem _ hb
    exact
      ⟨closure_minimal hW.sub (fill_cpt a).isClosed h1,
        disjoint_left.1 (hWB.closure_left (bas_open hp h0)) h1⟩
  have hR :
    ∀ b : ℂ,
      ∃ R r : ℝ,
        b ∈ closedBall (0 : ℂ) 1 →
          0 < R ∧
            0 < r ∧
              (∀ j, 1 ≤ j → (f a)^[j] 0 ∉ ball (h b) R) ∧
                ∀ y ∈ ball b r ∩ closedBall 0 1, h y ∈ ball (h b) (R / 2) :=
    fun b => by
    by_cases hb : b ∈ closedBall (0 : ℂ) 1
    · obtain ⟨R, h1, h2⟩ := exists_disk hp h0 (hcB b hb).2
      obtain ⟨r, h3, h4⟩ :=
        Metric.mem_nhdsWithin_iff.1 (H.J.cont b hb (ball_mem_nhds (h b) (half_pos h1)))
      exact ⟨R, r, fun _ => ⟨h1, h3, h2, fun y hy => h4 hy⟩⟩
    · exact ⟨0, 0, fun h => absurd h hb⟩
  choose R r hRr using hR
  obtain ⟨t, ht, hcov⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).elim_nhds_subcover (fun b => ball b (r b)) fun b hb =>
      ball_mem_nhds _ (hRr b hb).2.1
  obtain ⟨l, hl, hl'⟩ :=
    lebesgue_number_lemma_of_metric (s := closedBall (0 : ℂ) 1) (ι := t) (c := fun b =>
      ball b.val (r b.val)) (isCompact_closedBall _ _) (fun b => isOpen_ball)
      (hcov.trans fun y hy => by
        obtain ⟨b, hb, hy⟩ := mem_iUnion₂.1 hy
        exact mem_iUnion.2 ⟨⟨b, hb⟩, hy⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / l)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNl : 2 / (N : ℝ) < l := by rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hl] at hN; linarith
  have hsm :
    ∀ᶠ n in atTop,
      ∀ b ∈ t,
        ∀ S : Set ℂ,
          IsPreconnected S →
            MapsTo (f a)^[n] S (ball (h b) (R b / 2)) →
              ∀ u ∈ S, ∀ v ∈ S, dist u v < ε / N :=
    (eventually_all_finset t).2 fun b hb =>
      by
      obtain ⟨h1, h2, h3, h4⟩ := hRr b (ht b hb)
      exact
        small h1 h3
          (fun δ hδ => expand_all hp h0 (hcB b (ht b hb)).1 (hcB b (ht b hb)).2 h1 h3 hδ)
          (by positivity)
  filter_upwards [hsm] with n hn V hV hVW u hu v hv
  obtain ⟨g, G⟩ := chart_all hp h0 hRM hC hJ hV
  obtain ⟨ω, hω, hE⟩ := rot_chart hp h0 hRM hV hW hWB hVW G H
  rw [← G.im] at hu hv
  obtain ⟨β, hβ, rfl⟩ := hu
  obtain ⟨β', hβ', rfl⟩ := hv
  have hβ := ball_subset_closedBall hβ
  have hβ' := ball_subset_closedBall hβ'
  set P : ℕ → ℂ := fun k => β + ((k / N : ℝ) : ℂ) * (β' - β) with hP
  have hPm : ∀ k ≤ N, P k ∈ closedBall (0 : ℂ) 1 := fun k hk =>
    by
    have h1 : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one hN0]; exact_mod_cast hk⟩
    have := (convex_closedBall (0 : ℂ) 1).add_smul_sub_mem hβ hβ' h1
    rwa [real_smul] at this
  have hstep : ∀ k < N, dist (g (P k)) (g (P (k + 1))) ≤ ε / N := fun k hk =>
    by
    have m1 := hPm k hk.le
    have m2 := hPm (k + 1) hk
    have hd : dist (P k) (P (k + 1)) < l :=
      by
      have e : P k - P (k + 1) = ((-(1 / N) : ℝ) : ℂ) * (β' - β) := by
        simp only [hP]
        push_cast; ring
      rw [dist_eq_norm, e, norm_mul, norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
      have h2 : ‖β' - β‖ ≤ 2 := by
        have := norm_sub_le β' β
        rw [mem_closedBall_zero_iff] at hβ hβ'; linarith
      calc
        1 / (N : ℝ) * ‖β' - β‖ ≤ 1 / N * 2 := by gcongr
        _ < l := by rw [one_div_mul_eq_div]; exact hNl
    have hSb : segment ℝ (P k) (P (k + 1)) ⊆ closedBall 0 1 :=
      (convex_closedBall _ _).segment_subset m1 m2
    have hSl : segment ℝ (P k) (P (k + 1)) ⊆ ball (P k) l :=
      (convex_ball _ _).segment_subset (mem_ball_self hl)
        (by rw [mem_ball, dist_comm]; exact hd)
    have hrot : ∀ {b : ℂ}, b ∈ closedBall (0 : ℂ) 1 → ω * b ∈ closedBall (0 : ℂ) 1 :=
      fun hb => by rw [mem_closedBall_zero_iff] at hb ⊢; rwa [norm_mul, hω, one_mul]
    obtain ⟨⟨b, hb⟩, hbl⟩ := hl' (ω * P k) (hrot m1)
    refine
      (hn b hb (g '' segment ℝ (P k) (P (k + 1)))
          ((convex_segment _ _).isPreconnected.image _ (G.J.cont.mono hSb)) ?_ _
          (mem_image_of_mem _ (left_mem_segment _ _ _)) _
          (mem_image_of_mem _ (right_mem_segment _ _ _))).le
    rintro _ ⟨s, hs, rfl⟩
    rw [hE s (hSb hs)]
    refine (hRr b (ht b hb)).2.2.2 _ ⟨hbl ?_, hrot (hSb hs)⟩
    rw [mem_ball_iff_norm, ← mul_sub, norm_mul, hω, one_mul, ← mem_ball_iff_norm];
    exact hSl hs
  have h5 :=
    dist_le_range_sum_of_dist_le (f := fun k => g (P k)) (d := fun _ => ε / N) N
      fun {k} hk => hstep k hk
  have e0 : P 0 = β := by simp [hP]
  have e1 : P N = β' := by simp only [hP]; rw [div_self hN0.ne']; simp
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN0.ne', e0,
    e1] at h5
  exact h5

/-- **The field `null`** -/
theorem null (hRM : Ident.RiemannMapping) (hC : Caratheodory) (hJ : HypJordan) {ε : ℝ}
    (hε : 0 < ε) : {V | Prim.Comp (fill a) V ∧ ε < diam V}.Finite := by
  classical
  set L : ℕ → Set (Set ℂ) := fun m =>
    {V | Prim.Comp (fill a) V ∧ ∃ i, (f a)^[m] '' V = Prim.U a i} with hL
  have hdis : ∀ W ∈ L 1 \ L 0, Disjoint W (Bas a) := fun W hW =>
    by
    rw [Bas, disjoint_iUnion_right]
    intro i
    rw [disjoint_left]
    intro w h1 h2
    apply hW.2
    refine ⟨hW.1.1, i, ?_⟩
    rw [iterate_zero, image_id]
    exact hW.1.1.eq_of (U_comp hp h0 i) ⟨w, h1, h2⟩
  have hev :
    ∀ᶠ n in atTop,
      ∀ W ∈ L 1 \ L 0,
        ∀ V, Prim.Comp (fill a) V → (f a)^[n] '' V = W → ∀ u ∈ V, ∀ v ∈ V, dist u v ≤ ε :=
    (eventually_all_finite ((level_fin hp h0 1).subset sdiff_subset)).2 fun W hW =>
      shrink_comp hp h0 hRM hC hJ hW.1.1 (hdis W hW) hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ((Set.finite_le_nat N).biUnion fun m _ => level_fin hp h0 m).subset ?_
  rintro V ⟨hV, hVε⟩
  have hex : ∃ m, V ∈ L m := by obtain ⟨m, i, h⟩ := comp_level hp h0 hV; exact ⟨m, hV, i, h⟩
  refine mem_iUnion₂.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_contra hcon
  have hcon : N < Nat.find hex := not_le.1 hcon
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  obtain ⟨-, i, hi⟩ := Nat.find_spec hex
  rw [hm] at hi
  have h1 : (f a)^[m] '' V ∈ L 1 \ L 0 :=
    by
    refine
      ⟨⟨comp_iter hV m, i, by rw [← image_comp, ← iterate_add, add_comm]; exact hi⟩, ?_⟩
    rintro ⟨-, j, hj⟩
    rw [iterate_zero, image_id] at hj
    exact Nat.find_min hex (show m < Nat.find hex by omega) ⟨hV, j, hj⟩
  exact
    absurd (diam_le_of_forall_dist_le hε.le (hN m (by omega) _ h1 V hV rfl)) (not_le.2 hVε)

end Super

/-! ### Local connectivity -/

/-- a continuous image of an interval is locally connected -/
lemma path_lc {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) : KahnTree.LC (γ '' Icc 0 1) :=
  by
  intro x hx O hO
  have h1 :
    ∀ s : ℝ,
      ∃ r : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ γ s = x → 0 < r ∧ ∀ t ∈ ball s r ∩ Icc 0 1, γ t ∈ O :=
    fun s => by
    by_cases hs : s ∈ Icc (0 : ℝ) 1 ∧ γ s = x
    · obtain ⟨r, h3, h4⟩ := Metric.mem_nhdsWithin_iff.1 (hγ s hs.1 (by rw [hs.2]; exact hO))
      exact ⟨r, fun _ => ⟨h3, fun t ht => h4 ht⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose r hr using h1
  set Q : Set ℝ := ⋃ s ∈ {s | s ∈ Icc (0 : ℝ) 1 ∧ γ s = x}, ball s (r s) with hQ
  have hQo : IsOpen Q := isOpen_biUnion fun s _ => isOpen_ball
  have hmem : ∀ s, s ∈ Icc (0 : ℝ) 1 ∧ γ s = x → s ∈ ball s (r s) ∩ Icc 0 1 := fun s hs =>
    ⟨mem_ball_self (hr s hs).1, hs.1⟩
  refine ⟨γ '' (Q ∩ Icc 0 1), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    obtain ⟨s, hs, hst⟩ := mem_iUnion₂.1 ht
    exact ⟨(hr s hs).2 t ⟨hst, ht'⟩, mem_image_of_mem _ ht'⟩
  · refine isPreconnected_of_forall x ?_
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    obtain ⟨s, hs, hst⟩ := mem_iUnion₂.1 ht
    refine
      ⟨γ '' (ball s (r s) ∩ Icc 0 1),
        image_mono
          (inter_subset_inter_left _
            (subset_biUnion_of_mem (u := fun s => ball s (r s)) hs)),
        ⟨s, hmem s hs, hs.2⟩, ⟨t, ⟨hst, ht'⟩, rfl⟩, ?_⟩
    exact
      ((convex_ball s (r s)).inter (convex_Icc 0 1)).isPreconnected.image _
        (hγ.mono inter_subset_right)
  · obtain ⟨s, hs, hsx⟩ := hx
    exact ⟨s, ⟨mem_iUnion₂.2 ⟨s, ⟨hs, hsx⟩, mem_ball_self (hr s ⟨hs, hsx⟩).1⟩, hs⟩, hsx⟩
  · have h2 : IsClosed (γ '' (Icc 0 1 \ Q)) :=
      ((isCompact_Icc.diff hQo).image_of_continuousOn (hγ.mono sdiff_subset)).isClosed
    have h3 : x ∉ γ '' (Icc 0 1 \ Q) :=
      by
      rintro ⟨s, ⟨hs, hsQ⟩, hsx⟩
      exact hsQ (mem_iUnion₂.2 ⟨s, ⟨hs, hsx⟩, mem_ball_self (hr s ⟨hs, hsx⟩).1⟩)
    filter_upwards [nhdsWithin_le_nhds (h2.isOpen_compl.mem_nhds h3),
      self_mem_nhdsWithin] with y y1 y2
    obtain ⟨t, ht, rfl⟩ := y2
    by_cases h4 : t ∈ Q
    · exact mem_image_of_mem _ ⟨h4, ht⟩
    · exact absurd (mem_image_of_mem γ (⟨ht, h4⟩ : t ∈ Icc 0 1 \ Q)) y1

/-- the closure of a component meets the Julia set -/
lemma cl_meets (hV : Prim.Comp (fill a) V) : (closure V ∩ frontier (fill a)).Nonempty :=
  by
  have hb : Bornology.IsBounded V := (fill_cpt a).isBounded.subset hV.sub
  have h1 : (frontier V).Nonempty :=
    nonempty_frontier_iff.2 ⟨hV.nonempty, fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)⟩
  obtain ⟨v, hv⟩ := h1
  rw [hV.isOpen.frontier_eq] at hv
  exact
    ⟨v, hv.1,
      bd_iff.2
        ⟨closure_minimal hV.sub (fill_cpt a).isClosed hv.1, fun h =>
          hv.2 (hV.mem_of_int hv.1 h)⟩⟩

/-- the filled Julia set is connected if the Julia set is -/
theorem fill_conn (hJc : IsPreconnected (frontier (fill a))) : IsPreconnected (fill a) :=
  by
  rcases (frontier (fill a)).eq_empty_or_nonempty with h | ⟨j, hj⟩
  · intro
    have h1 : interior (fill a) = ∅ := by
      by_contra hne
      obtain ⟨w, hw⟩ := ne_empty_iff_nonempty.1 hne
      obtain ⟨v, -, hv⟩ :=
        cl_meets (V := connectedComponentIn (interior (fill a)) w) ⟨w, hw, rfl⟩
      rw [h] at hv; exact hv
    have h2 : fill a = ∅ :=
      eq_empty_iff_forall_notMem.2 fun w hw =>
        by
        by_cases h3 : w ∈ interior (fill a)
        · rw [h1] at h3; exact h3
        · have := bd_iff.2 ⟨hw, h3⟩; rw [h] at this; exact this
    rw [h2]; exact isPreconnected_empty _
  refine isPreconnected_of_forall j fun w hw => ?_
  by_cases h3 : w ∈ interior (fill a)
  · have hV : Prim.Comp (fill a) (connectedComponentIn (interior (fill a)) w) :=
      ⟨w, h3, rfl⟩
    obtain ⟨v, hv, hv'⟩ := cl_meets hV
    exact
      ⟨_,
        union_subset (closure_minimal hV.sub (fill_cpt a).isClosed)
          (fill_cpt a).isClosed.frontier_subset,
        Or.inr hj, Or.inl (subset_closure (mem_connectedComponentIn h3)),
        hV.conn.closure.union v hv hv' hJc⟩
  · exact ⟨_, (fill_cpt a).isClosed.frontier_subset, hj, bd_iff.2 ⟨hw, h3⟩, hJc⟩

/-- the closure of a component is locally connected -/
lemma cl_lc {g : ℂ → ℂ} (G : Ch a V g) : KahnTree.LC (closure V) :=
  by
  intro x hx O hO
  rw [← G.cl] at hx ⊢
  obtain ⟨b, hb, rfl⟩ := hx
  obtain ⟨χ, x1, x2⟩ := exists_inv (isCompact_closedBall (0 : ℂ) 1) G.J.cont G.J.inj
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.1 (G.J.cont b hb hO)
  refine
    ⟨g '' (ball b r ∩ closedBall 0 1), ?_,
      ((convex_ball _ _).inter (convex_closedBall _ _)).isPreconnected.image _
        (G.J.cont.mono inter_subset_right),
      ⟨b, ⟨mem_ball_self hr, hb⟩, rfl⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact ⟨hr' hy, mem_image_of_mem _ hy.2⟩
  · filter_upwards [x1 (g b) (mem_image_of_mem _ hb)
        (by rw [x2 b hb]; exact ball_mem_nhds _ hr), self_mem_nhdsWithin] with y y1 y2
    obtain ⟨b', hb', rfl⟩ := y2
    rw [mem_preimage, x2 b' hb'] at y1
    exact ⟨b', ⟨y1, hb'⟩, rfl⟩

/--
**Local connectivity of the filled Julia set**, from that of the Julia set and the smallness of
the components
-/
theorem fill_lc (hnull : ∀ ε > 0, {V | Prim.Comp (fill a) V ∧ ε < diam V}.Finite)
    (hch : ∀ V, Prim.Comp (fill a) V → ∃ g, Ch a V g)
    (hJl : KahnTree.LC (frontier (fill a))) : KahnTree.LC (fill a) :=
  by
  intro x hx O hO
  by_cases hxi : x ∈ interior (fill a)
  · obtain ⟨r, hr, hr'⟩ :=
      Metric.mem_nhds_iff.1 (inter_mem hO (mem_interior_iff_mem_nhds.1 hxi))
    exact
      ⟨ball x r, hr', (convex_ball x r).isPreconnected, mem_ball_self hr,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)⟩
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨A, a1, a2, a3, a4⟩ :=
    hJl x (bd_iff.2 ⟨hx, hxi⟩) (ball x (ε / 4)) (ball_mem_nhds _ (by positivity))
  obtain ⟨η₀, hη₀, hA₀⟩ := Metric.mem_nhdsWithin_iff.1 a4
  set η := min η₀ (ε / 4) with hη
  have hη0 : 0 < η := by positivity
  have hA : ball x η ∩ frontier (fill a) ⊆ A :=
    (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))).trans hA₀
  have hfin := hnull (η / 2) (by positivity)
  have hN :
    ∀ V,
      ∃ N : Set ℂ,
        Prim.Comp (fill a) V ∧ x ∈ closure V →
          N ⊆ ball x ε ∩ closure V ∧ IsPreconnected N ∧ x ∈ N ∧ N ∈ 𝓝[closure V] x :=
    fun V => by
    by_cases h : Prim.Comp (fill a) V ∧ x ∈ closure V
    · obtain ⟨g, G⟩ := hch V h.1
      obtain ⟨N, hN⟩ := cl_lc G x h.2 (ball x ε) (ball_mem_nhds _ hε)
      exact ⟨N, fun _ => hN⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose N hN using hN
  set B₁ : Set (Set ℂ) := {V | (Prim.Comp (fill a) V ∧ η / 2 < diam V) ∧ x ∈ closure V} with
    hB₁
  set B₂ : Set (Set ℂ) :=
    {V | (Prim.Comp (fill a) V ∧ diam V ≤ η / 2) ∧ (closure V ∩ A).Nonempty} with hB₂
  have hbd : ∀ {V}, Prim.Comp (fill a) V → Bornology.IsBounded (closure V) := fun hV =>
    ((fill_cpt a).isBounded.subset hV.sub).closure
  have hclK : ∀ {V}, Prim.Comp (fill a) V → closure V ⊆ fill a := fun hV =>
    closure_minimal hV.sub (fill_cpt a).isClosed
  have hAK : A ⊆ fill a := fun w hw => (fill_cpt a).isClosed.frontier_subset (a1 hw).2
  refine ⟨A ∪ ((⋃ V ∈ B₁, N V) ∪ ⋃ V ∈ B₂, closure V), ?_, ?_, Or.inl a3, ?_⟩
  · refine
      union_subset (fun w hw => ⟨hεO (ball_subset_ball (by linarith) (a1 hw).1), hAK hw⟩)
        (union_subset (iUnion₂_subset fun V hV => ?_) (iUnion₂_subset fun V hV => ?_))
    · exact fun w hw =>
        ⟨hεO ((hN V ⟨hV.1.1, hV.2⟩).1 hw).1, hclK hV.1.1 ((hN V ⟨hV.1.1, hV.2⟩).1 hw).2⟩
    · obtain ⟨v, hv, hvA⟩ := hV.2
      refine fun w hw => ⟨hεO ?_, hclK hV.1.1 hw⟩
      have h1 := dist_le_diam_of_mem (hbd hV.1.1) hw hv
      rw [diam_closure] at h1
      have h2 := mem_ball.1 (a1 hvA).1
      have h3 : η ≤ ε / 4 := min_le_right _ _
      rw [mem_ball]
      linarith [dist_triangle w v x, hV.1.2]
  · refine isPreconnected_of_forall x ?_
    rintro w (hw | hw | hw)
    · exact ⟨A, subset_union_left, a3, hw, a2⟩
    · obtain ⟨V, hV, hw⟩ := mem_iUnion₂.1 hw
      obtain ⟨-, n2, n3, -⟩ := hN V ⟨hV.1.1, hV.2⟩
      exact
        ⟨N V,
          (subset_biUnion_of_mem (u := N) hV).trans
            (subset_union_left.trans subset_union_right),
          n3, hw, n2⟩
    · obtain ⟨V, hV, hw⟩ := mem_iUnion₂.1 hw
      obtain ⟨v, hv, hvA⟩ := hV.2
      exact
        ⟨A ∪ closure V,
          union_subset_union_right _
            ((subset_biUnion_of_mem (u := fun V => closure V) hV).trans subset_union_right),
          Or.inl a3, Or.inr hw, a2.union v hvA hv hV.1.1.conn.closure⟩
  · have e1 :
      ∀ᶠ y in 𝓝[fill a] x,
        ∀ V ∈ {V | Prim.Comp (fill a) V ∧ η / 2 < diam V},
          y ∈ closure V → x ∈ closure V ∧ y ∈ N V :=
      by
      refine (eventually_all_finite hfin).2 fun V hV => ?_
      by_cases h : x ∈ closure V
      · have h1 :=
          eventually_nhdsWithin_iff.1
            (show ∀ᶠ y in 𝓝[closure V] x, y ∈ N V from (hN V ⟨hV.1, h⟩).2.2.2)
        filter_upwards [nhdsWithin_le_nhds h1] with y hy hy' using ⟨h, hy hy'⟩
      · filter_upwards [nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds h)] with
          y hy hy' using absurd hy' hy
    filter_upwards [e1, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds x (half_pos hη0))] with y y1 y2 y3
    by_cases hyi : y ∈ interior (fill a)
    · have hV : Prim.Comp (fill a) (connectedComponentIn (interior (fill a)) y) :=
        ⟨y, hyi, rfl⟩
      have hyV := subset_closure (mem_connectedComponentIn hyi)
      set V := connectedComponentIn (interior (fill a)) y
      rcases lt_or_ge (η / 2) (diam V) with h | h
      · obtain ⟨h1, h2⟩ := y1 V ⟨hV, h⟩ hyV
        exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨V, ⟨⟨hV, h⟩, h1⟩, h2⟩))
      · refine Or.inr (Or.inr (mem_iUnion₂.2 ⟨V, ⟨⟨hV, h⟩, ?_⟩, hyV⟩))
        obtain ⟨v, hv, hvJ⟩ := cl_meets hV
        refine ⟨v, hv, hA ⟨?_, hvJ⟩⟩
        have h1 := dist_le_diam_of_mem (hbd hV) hv hyV
        rw [diam_closure] at h1
        rw [mem_ball] at y3 ⊢
        linarith [dist_triangle v y x]
    · exact Or.inl (hA ⟨ball_subset_ball (by linarith) y3, bd_iff.2 ⟨y2, hyi⟩⟩)

/-- the Julia set is a continuous image of the interval -/
theorem julia_path (hJE : ArmWire.JuliaExt) (hp : 0 < p) (h0 : z a p = 0) {Φ : ℂ → ℂ}
    (hΦ : ArcOrder.Boettcher a Φ) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = frontier (fill a) :=
  by
  obtain ⟨ψ, p1, p2, p3⟩ := hJE a p Φ hp h0 hΦ
  have he : ∀ t : ℝ, ‖exp (2 * Real.pi * t * I)‖ = 1 := fun t =>
    by
    have : (2 * Real.pi * t * I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  refine
    ⟨fun t => ψ (exp (2 * Real.pi * t * I)), p1.comp (by fun_prop) fun t _ => (he t).ge,
      Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    have h1 := ArmWire.ext_Gr hΦ p1 p2 _ (he t).ge
    rw [he, Real.log_one] at h1
    refine
      bd_iff.2
        ⟨by rw [fill_eq]; exact h1,
          ArmWire.ext_notMem hΦ p1 p2 isOpen_interior (fun w hw => ?_) (he t).ge⟩
    have := interior_subset hw
    rwa [fill_eq] at this
  · intro w hw
    rw [fill_eq] at hw
    obtain ⟨ζ, hζ, rfl⟩ := p3 hw
    rw [mem_sphere_zero_iff_norm] at hζ
    obtain ⟨θ, hθ⟩ := (norm_eq_one_iff ζ).1 hζ
    refine
      ⟨Int.fract (θ / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    simp only []; congr 1
    rw [← hθ]
    refine exp_eq_exp_iff_exists_int.2 ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
    have h1 : (θ : ℂ) = (θ / (2 * Real.pi) : ℝ) * (2 * Real.pi) := by push_cast; field_simp
    have h2 :
      ((Int.fract (θ / (2 * Real.pi)) : ℝ) : ℂ) =
        (θ / (2 * Real.pi) : ℝ) - (⌊θ / (2 * Real.pi)⌋ : ℂ) :=
      by rw [Int.fract]; push_cast; ring
    rw [h2]; push_cast at h1 ⊢; linear_combination (-I) * h1

end MLC.MFacts
