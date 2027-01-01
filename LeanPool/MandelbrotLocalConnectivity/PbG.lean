/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnAD
public import LeanPool.MandelbrotLocalConnectivity.FbrA

/-! # Tools for the pull-back argument (`Tun.PullBack`): the preimages of the little sets are dense

Proof: `notes-review/PullBack-proof.md`, 6.3.
`dense_pre`: let `f_c^n : U → V` be a quadratic-like restriction with connected filled set `K ∋
0`, and `B = ⋃_{i<n} f_c^i(K)`, with connected complement. Then every open subset of the filled
Julia set contains a point that some iterate of `f_c` maps into `B`.
The proof uses inverse branches of the iterates only: no classification of the components of the
interior, no fixed points, no theorem on wandering domains.
`dense_co`: this applies to the parameters of a copy (other than the root), with `B = ⋃_{i<n}
f_c^i(Kn c n)`.
* `shadow`: if the orbit of a disk in the filled Julia set avoids `B`, no point near `f^k(z)`,
  relative to the distance of `f^k(z)` from `B`, is ever mapped into `B`;
* `no_limit`: such an orbit has no limit point outside `B`;
* `not_to`: and it does not converge to `B`. -/

@[expose] public section

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen
open MLC.Prim (fill)

variable {c z : ℂ} {r : ℝ} {B : Set ℂ}

/-- an orbit that ends in a large disk has always been there -/
lemma hback {N : ℕ} {y : ℂ} {R : ℝ} (hR : 2 + ‖c‖ ≤ R) (hy : ‖(f c)^[N] y‖ ≤ R) : ‖y‖ ≤ R := by
  by_contra! hc
  exact absurd (hy.trans_lt hc) (not_lt.2 (Vertex.escape (hR.trans hc.le) N))

/-- the orbit of a point of the filled Julia set is bounded -/
lemma orb_le (hz : z ∈ fill c) : ∃ R : ℝ, 0 ≤ R ∧ ∀ k, ‖(f c)^[k] z‖ ≤ R :=
  by
  obtain ⟨R, hR⟩ :=
    (show Bornology.IsBounded (range fun n : ℕ => (f c)^[n] z) from hz).exists_norm_le
  exact ⟨max R 0, le_max_right _ _, fun k => (hR _ ⟨k, rfl⟩).trans (le_max_left _ _)⟩

/--
**Shadowing**: `z` is the centre of a disk of the filled Julia set whose orbit avoids `B` -/
theorem shadow (hB : B.Nonempty) (h0 : ∀ i, 1 ≤ i → (f c)^[i] 0 ∈ B) (hr : 0 < r)
    (hf : ball z r ⊆ fill c) (hBc : IsClosed B)
    (hav : ∀ k, ∀ w ∈ ball z r, (f c)^[k] w ∉ B) :
    ∃ κ > 0, ∀ k m w, ‖w - (f c)^[k] z‖ ≤ κ * infDist ((f c)^[k] z) B → (f c)^[m] w ∉ B :=
  by
  obtain ⟨R₀, hR₀, horb⟩ := orb_le (hf (mem_ball_self hr))
  obtain ⟨b₀, hb₀⟩ := hB
  set R := max (2 + ‖c‖) (R₀ + (R₀ + ‖b₀‖)) with hRdef
  have hR : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨min (1 / 2) (r / (4 * R)), by positivity, fun k m w hw hm => ?_⟩
  set x := (f c)^[k] z with hx
  set δ := infDist x B with hδ
  have hδ0 : 0 < δ := (hBc.notMem_iff_infDist_pos ⟨b₀, hb₀⟩).1 (hav k z (mem_ball_self hr))
  have hδR : δ ≤ R₀ + ‖b₀‖ :=
    by
    refine (infDist_le_dist_of_mem hb₀).trans ?_
    rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith [horb k])
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ0.ne'
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨G, g1, g2, g3⟩ :=
    Fbr.branch c (k := fun t => x + δ * t) (by fun_prop)
      (fun i hi t ht e =>
        by
        refine
          notMem_of_dist_lt_infDist (s := B) (x := x) (y := x + δ * t) ?_
            (by rw [e]; exact h0 i hi)
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, norm_real,
          Real.norm_of_nonneg hδ0.le]
        exact mul_lt_of_lt_one_right hδ0 (mem_ball_zero_iff.1 ht))
      k z (by simp [hx])
  have hGR : ∀ t ∈ ball (0 : ℂ) 1, ‖G t‖ ≤ R := fun t ht =>
    by
    refine hback (le_max_left _ _) (N := k) ?_
    rw [g2 t ht]
    refine (norm_add_le _ _).trans (le_trans ?_ (le_max_right _ _))
    rw [norm_mul, norm_real, Real.norm_of_nonneg hδ0.le]
    exact
      add_le_add (horb k)
        ((mul_le_of_le_one_right hδ0.le (mem_ball_zero_iff.1 ht).le).trans hδR)
  set t := (w - x) / δ with ht
  have htn : ‖t‖ ≤ min (1 / 2) (r / (4 * R)) := by
    rw [ht, norm_div, norm_real, Real.norm_of_nonneg hδ0.le, div_le_iff₀ hδ0]; exact hw
  have ht1 : t ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 ((htn.trans (min_le_left _ _)).trans_lt (by norm_num))
  have h1 :=
    Complex.dist_le_div_mul_dist_of_mapsTo_ball g1 (R₂ := 2 * R)
      (fun s hs => by
        rw [mem_closedBall, dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hGR s hs, hGR 0 h00]))
      ht1
  have h2 : G t ∈ ball z r := by
    rw [mem_ball, ← g3]
    refine h1.trans_lt ?_
    rw [dist_zero_right, div_one]
    calc
      2 * R * ‖t‖ ≤ 2 * R * (r / (4 * R)) :=
        mul_le_mul_of_nonneg_left (htn.trans (min_le_right _ _)) (by positivity)
      _ = r / 2 := by field_simp; ring
      _ < r := half_lt_self hr
  refine hav (m + k) _ h2 ?_
  rw [iterate_add_apply, g2 t ht1]
  have : x + δ * t = w := by rw [ht]; field_simp; ring
  rwa [this]

/-- growth outside the disk of radius `2 + |c|` -/
lemma grow {w : ℂ} (h : 2 + ‖c‖ ≤ ‖w‖) : ∀ {N : ℕ}, 0 < N → 2 * ‖w‖ ≤ ‖(f c)^[N] w‖ := by
  intro N hN
  obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have h1 : 2 * ‖w‖ ≤ ‖f c w‖ := by
    have h2 : ‖w ^ 2‖ ≤ ‖w ^ 2 + c‖ + ‖c‖ := by
      calc _ = ‖(w ^ 2 + c) - c‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
    rw [norm_pow] at h2
    change _ ≤ ‖w ^ 2 + c‖
    nlinarith [norm_nonneg c, norm_nonneg w]
  rw [iterate_succ_apply]
  exact h1.trans (Vertex.escape (by linarith [norm_nonneg w]) N)

/-- **No limit point outside `B`.** -/
theorem no_limit (hB : IsCompact B) (hBn : B.Nontrivial) (hBp : IsPreconnected Bᶜ) (h0 : ∀ i,
    1 ≤ i → (f c)^[i] 0 ∈ B) (hr : 0 < r) (hf : ball z r ⊆ fill c) {x : ℂ} (hx : x ∉ B) :
    ¬ MapClusterPt x atTop fun k => (f c)^[k] z := by
  intro hcl
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hcont : ∀ r, Continuous (f c)^[r] := fun r => (Pseudo.f_iter_diff c r).continuous
  obtain ⟨𝒰, hU, hUx⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  obtain ⟨P, hP0, hP'⟩ := RectF.uniformization Bᶜ hB.isClosed.isOpen_compl (by rwa [compl_compl])
      x hx
  have hP : Cusp.Univ Bᶜ P := ⟨hP'.diff, hP'.maps, hP'.der, hP'.lift⟩
  -- the parameters `T k → 0` with `P (T k) = f^k z`
  obtain ⟨T, hT, hT0⟩ : ∃ T : ℕ → ℂ, Tendsto T 𝒰 (𝓝 0) ∧ ∀ᶠ k in (𝒰 : Filter ℕ), P (T k) =
      (f c)^[k] z := by
    have h1 := ((hP.diff.analyticAt (isOpen_ball.mem_nhds
        h00)).hasStrictDerivAt).hasStrictFDerivAt_equiv (hP.deriv_ne 0 h00)
    have h2 := h1.localInverse_continuousAt.tendsto
    have h3 := h1.eventually_right_inverse
    rw [h1.localInverse_apply_image] at h2
    rw [hP0] at h2 h3
    exact ⟨_, h2.comp hUx, hUx.eventually h3⟩
  have hT1 : ∀ᶠ k in (𝒰 : Filter ℕ), ‖T k‖ < 1 := by
    filter_upwards [hT.eventually (isOpen_ball.mem_nhds h00)] with k hk using mem_ball_zero_iff.1 hk
  -- the inverse branches
  have hbr : ∀ k, ∃ G : ℂ → ℂ, ‖T k‖ < 1 → P (T k) = (f c)^[k] z → DifferentiableOn ℂ G (ball 0 1)
      ∧ (∀ t ∈ ball (0 : ℂ) 1, (f c)^[k] (G t) = P t) ∧ G (T k) = z := fun k => by
    by_cases h1 : ‖T k‖ < 1
    · by_cases h2 : P (T k) = (f c)^[k] z
      · have h1' : ‖-T k‖ < 1 := by rwa [norm_neg]
        obtain ⟨G, g1, g2, g3⟩ := Fbr.branch c (k := fun t => P (Cusp.mob (T k) t))
            (hP.diff.comp (Cusp.differentiableOn_mob h1) (Cusp.mapsTo_mob h1))
          (fun i hi t ht e => hP.maps (Cusp.mapsTo_mob h1 ht) (by rw [e]; exact h0 i hi))
              k z (by rw [Cusp.mob_zero, h2])
        refine ⟨fun t => G (Cusp.mob (-T k) t), fun _ _ => ⟨g1.comp (Cusp.differentiableOn_mob
            h1') (Cusp.mapsTo_mob h1'), fun t ht => ?_, ?_⟩⟩
        · rw [g2 _ (Cusp.mapsTo_mob h1' ht), Cusp.mob_neg_mob h1 (mem_ball_zero_iff.1 ht)]
        · have : Cusp.mob (-T k) (T k) = 0 := by simp [Cusp.mob]
          simp only [this, g3]
      · exact ⟨0, fun _ h => absurd h h2⟩
    · exact ⟨0, fun h => absurd h h1⟩
  choose G hG using hbr
  have hG' : ∀ᶠ k in (𝒰 : Filter ℕ), DifferentiableOn ℂ (G k) (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1,
      (f c)^[k] (G k t) = P t) ∧ G k (T k) = z := by
    filter_upwards [hT1, hT0] with k h1 h2 using hG k h1 h2
  obtain ⟨g, hg, hgT⟩ := Ident.montel (𝒰 := 𝒰) isOpen_ball (F := G) fun t ht => by
    obtain ⟨ρ, hρ, hρU⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds ht)
    obtain ⟨C, hC⟩ := ((isCompact_closedBall t ρ).image_of_continuousOn (hP.diff.continuousOn.mono
        hρU)).isBounded.exists_norm_le
    refine ⟨ρ, hρ, max (2 + ‖c‖) C, ?_⟩
    filter_upwards [hG'] with k hk
    obtain ⟨h1, h2, -⟩ := hk
    refine ⟨h1.mono (ball_subset_closedBall.trans hρU), fun w hw => hback (le_max_left _ _) (N :=
        k) ?_⟩
    have hw' := ball_subset_closedBall hw
    rw [h2 w (hρU hw')]
    exact (hC _ (mem_image_of_mem P hw')).trans (le_max_right _ _)
  -- the limit is not constant
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, ∀ k, ‖deriv (f c)^[k] z‖ ≤ R₁ := by
    refine ⟨(2 + ‖c‖) / (r / 2), fun k => ?_⟩
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) (Pseudo.f_iter_diff c
        k).diffContOnCl fun w hw => ?_
    have h1 : w ∈ fill c := hf (sphere_subset_closedBall.trans (closedBall_subset_ball
        (half_lt_self hr)) hw)
    obtain ⟨R, -, hR⟩ := orb_le h1
    refine AMap.isBounded_of_iter (n := 1) one_pos (R := R) fun j => ?_
    rw [iterate_one, ← iterate_add_apply]; exact hR _
  have hdg : deriv g 0 ≠ 0 := by
    have h1 : Tendsto (fun k => deriv (G k) (T k)) 𝒰 (𝓝 (deriv g 0)) := by
      have h2 := hgT.deriv (hG'.mono fun k h => h.1) isOpen_ball
      exact h2.tendsto_comp ((hg.deriv isOpen_ball).continuousOn 0 h00) h00
          (tendsto_nhdsWithin_iff.2 ⟨hT, hT1.mono fun k h => mem_ball_zero_iff.2 h⟩)
    have h2 : Tendsto (fun k => ‖deriv P (T k)‖) 𝒰 (𝓝 ‖deriv P 0‖) :=
      ((((hP.diff.deriv isOpen_ball).continuousOn).continuousAt (isOpen_ball.mem_nhds
          h00)).tendsto.comp hT).norm
    have h3 : ‖deriv P 0‖ ≤ R₁ * ‖deriv g 0‖ := by
      refine le_of_tendsto_of_tendsto h2 (h1.norm.const_mul R₁) ?_
      filter_upwards [hG', hT1] with k hk' a4
      obtain ⟨a1, a2, a3⟩ := hk'
      have hk := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 a4)
      have d1 := (a1.differentiableAt hk).hasDerivAt
      have d2 : HasDerivAt (f c)^[k] (deriv (f c)^[k] z) (G k (T k)) := by rw [a3]; exact
          (Pseudo.f_iter_diff c k z).hasDerivAt
      have d3 : HasDerivAt (fun t => (f c)^[k] (G k t)) (deriv (f c)^[k] z * deriv (G k) (T k))
          (T k) := HasDerivAt.comp (h₂ := (f c)^[k]) (h := G k) _ d2 d1
      have e := d3.unique (((hP.diff.differentiableAt hk).hasDerivAt).congr_of_eventuallyEq (by
          filter_upwards [hk] with t ht using a2 t ht))
      rw [← e, norm_mul]
      exact mul_le_mul_of_nonneg_right (hR₁ k) (norm_nonneg _)
    intro h4
    rw [h4, norm_zero, mul_zero] at h3
    exact hP.deriv_ne 0 h00 (norm_le_zero_iff.1 h3)
  -- a point far outside
  obtain ⟨R₀, hR₀⟩ := hB.isBounded.exists_norm_le
  obtain ⟨q, hqn, hqB⟩ : ∃ q : ℂ, 2 * (2 + ‖c‖) < ‖q‖ ∧ q ∉ B := by
    have h1 : (0 : ℝ) ≤ max (2 * (2 + ‖c‖)) R₀ + 1 :=
      by have := le_max_left (2 * (2 + ‖c‖)) R₀; have := norm_nonneg c; linarith
    refine ⟨((max (2 * (2 + ‖c‖)) R₀ + 1 : ℝ) : ℂ), ?_, fun h => ?_⟩
    · rw [norm_real, Real.norm_of_nonneg h1]; linarith [le_max_left (2 * (2 + ‖c‖)) R₀]
    · have := hR₀ _ h; rw [norm_real, Real.norm_of_nonneg h1] at this; linarith [le_max_right (2 *
        (2 + ‖c‖)) R₀]
  obtain ⟨s, hs, hsq⟩ := hP.surj hB.isClosed.isOpen_compl hBp q hqB
  obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ > 0, ball s ρ ⊆ ball 0 1 ∩ P ⁻¹' {w | ‖q‖ / 2 < ‖w‖} := by
    refine Metric.isOpen_iff.1 (hP.diff.continuousOn.isOpen_inter_preimage isOpen_ball (isOpen_lt
        continuous_const continuous_norm)) s ⟨hs, ?_⟩
    change _ < ‖P s‖; rw [hsq]; exact half_lt_self (lt_trans (by positivity) hqn)
  have hsub : ball s ρ ⊆ ball 0 1 := fun w hw => (hρs hw).1
  -- Hurwitz: `G k` takes the value `G i s` near `s`
  have hH : ∃ k, ((∀ t ∈ ball (0 : ℂ) 1, (f c)^[k] (G k t) = P t)) ∧ ∃ᶠ i in (𝒰 : Filter ℕ),
      ∃ a ∈ ball s ρ, G k a = G i s := by
    by_contra! hcon
    have h1 : ∀ᶠ p : ℕ × ℕ in (𝒰 : Filter ℕ).curry 𝒰, DifferentiableOn ℂ (G p.1) (ball 0 1)
        ∧ ∀ a ∈ ball s ρ, G p.1 a ≠ G p.2 s := by
      rw [Filter.eventually_curry_iff]
      filter_upwards [hG'] with k hk'
      obtain ⟨a1, a2, -⟩ := hk'
      have h2 := hcon k a2
      filter_upwards [h2] with i hi using ⟨a1, hi⟩
    have hne : ((𝒰 : Filter ℕ).curry (𝒰 : Filter ℕ)).NeBot := by
      rw [Filter.neBot_iff]; intro h
      have h2 : ∀ᶠ p in (𝒰 : Filter ℕ).curry (𝒰 : Filter ℕ), False := by rw [h]; exact
          Filter.eventually_bot
      rw [Filter.eventually_curry_iff] at h2
      exact h2.exists.elim fun _ h => h.exists.elim fun _ h => h
    have hle : (𝒰 : Filter ℕ).curry 𝒰 ≤ (𝒰 : Filter ℕ) ×ˢ 𝒰 := Filter.curry_le_prod
    have hF : TendstoLocallyUniformlyOn (fun p : ℕ × ℕ => G p.1) g ((𝒰 : Filter ℕ).curry 𝒰)
        (ball s ρ) := fun u hu w hw => by
      obtain ⟨t, ht, h⟩ := hgT.mono hsub u hu w hw
      exact ⟨t, ht, (tendsto_fst.mono_left hle).eventually h⟩
    rcases Ident.hurwitz_ne isOpen_ball (convex_ball s ρ).isPreconnected hF (hg.mono hsub) (a :=
        fun p : ℕ × ℕ => G p.2 s) (b := g s)
      ((hgT.tendsto_at hs).comp (tendsto_snd.mono_left hle)) (fun w hw => by
        obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 isOpen_ball w hw
        exact ⟨δ, hδ, h1.mono fun p hp => ⟨hp.1.mono (hδs.trans hsub), fun a ha => hp.2 a (hδs
            ha)⟩⟩) with h2 | h2
    · exact h2 s (mem_ball_self hρ) rfl
    · have h3 := (hg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        (analyticOnNhd_const (v := g s)) (convex_ball (0 : ℂ) 1).isPreconnected hs
        (Filter.eventually_of_mem (ball_mem_nhds s hρ) h2)
      have h4 : g =ᶠ[𝓝 0] fun _ => g s := Filter.eventually_of_mem (isOpen_ball.mem_nhds h00) h3
      exact hdg (by rw [h4.deriv_eq]; simp)
  obtain ⟨k, hk, hi⟩ := hH
  obtain ⟨i, ⟨a, ha, e⟩, hi1, hki⟩ := (hi.and_eventually (hG'.and (hU (eventually_gt_atTop
      k)))).exists
  have h1 := hi1.2.1 s hs
  have h2 : ‖q‖ / 2 < ‖P a‖ := (hρs ha).2
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt hki
  rw [← e, show k + N + 1 = (N + 1) + k by ring] at h1
  rw [iterate_add_apply, hk a (hsub ha), hsq] at h1
  have h3 := grow (c := c) (w := P a) (by linarith) N.succ_pos
  rw [h1] at h3
  linarith

/-! ## Orbits that converge to the little sets -/

/-- a square root near a given one -/
lemma root_near (v a : ℂ) : ∃ b : ℂ, b ^ 2 = a ∧ ‖b - v‖ * ‖v‖ ≤ ‖a - v ^ 2‖ :=
  by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
  have key : ∀ b : ℂ, b ^ 2 = a → ‖b - v‖ ≤ ‖b + v‖ → ‖b - v‖ * ‖v‖ ≤ ‖a - v ^ 2‖ :=
    fun b hb h =>
    by
    have h1 : ‖v‖ ≤ ‖b + v‖ :=
      by
      have h2 : ‖(2 : ℂ) * v‖ ≤ ‖b + v‖ + ‖b - v‖ := by
        calc
          _ = ‖(b + v) - (b - v)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      rw [norm_mul, Complex.norm_two] at h2; linarith
    calc
      _ ≤ ‖b - v‖ * ‖b + v‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by rw [← norm_mul, ← hb]; congr 1; ring
  rcases le_total ‖b - v‖ ‖b + v‖ with h | h
  · exact ⟨b, hb, key b hb h⟩
  · have e1 : ‖-b - v‖ = ‖b + v‖ := by rw [← norm_neg]; congr 1; ring
    have e2 : ‖-b + v‖ = ‖b - v‖ := by rw [← norm_neg]; congr 1; ring
    exact ⟨-b, by rw [neg_sq, hb], key (-b) (by rw [neg_sq, hb]) (by rw [e1, e2]; exact h)⟩

/-- preimages near an orbit that stays away from `0` -/
lemma back_near {κ : ℝ} (hκ : 0 < κ) (y : ℂ) :
    ∀ (N : ℕ) (x : ℂ),
      (∀ j < N, κ ≤ ‖(f c)^[j] x‖) →
        ∃ w, (f c)^[N] w = y ∧ ‖w - x‖ * κ ^ N ≤ ‖y - (f c)^[N] x‖
  | 0, x, _ => ⟨y, rfl, by simp⟩
  | N + 1, x, h =>
    by
    obtain ⟨w, h1, h2⟩ :=
      back_near hκ y N (f c x) fun j hj => by
        rw [← iterate_succ_apply]
        exact h (j + 1) (by omega)
    obtain ⟨b, h3, h4⟩ := root_near x (w - c)
    refine ⟨b, ?_, ?_⟩
    · rw [iterate_succ_apply, show f c b = w by change b ^ 2 + c = w; rw [h3]; ring, h1]
    · rw [iterate_succ_apply]
      refine le_trans ?_ h2
      rw [pow_succ', ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine
        (mul_le_mul_of_nonneg_left (h 0 N.succ_pos) (norm_nonneg _)).trans
          (h4.trans (le_of_eq ?_))
      congr 1; change _ = w - (x ^ 2 + c); ring

lemma lip {R : ℝ} {x b : ℂ} (hR : 1 ≤ R) (hx : ∀ j, ‖(f c)^[j] x‖ ≤ R)
    (hb : ∀ j, ‖(f c)^[j] b‖ ≤ R) :
    ∀ N : ℕ, ‖(f c)^[N] x - (f c)^[N] b‖ ≤ (2 * R) ^ N * ‖x - b‖
  | 0 => by simp
  | N + 1 => by
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    set u := (f c)^[N] x
    set v := (f c)^[N] b
    have h1 : ‖f c u - f c v‖ = ‖u + v‖ * ‖u - v‖ :=
      by rw [← norm_mul]; congr 1; change u ^ 2 + c - (v ^ 2 + c) = _; ring
    rw [h1]
    exact
      mul_le_mul ((norm_add_le _ _).trans (by linarith [hx N, hb N])) (lip hR hx hb N)
        (norm_nonneg _) (by linarith)

section
variable {g : ℂ → ℂ} {U V : Set ℂ}

/-- lifting a disk through a quadratic-like map -/
lemma lift_QL (h : QL g U V) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball 0 1))
    (hkV : MapsTo k (ball 0 1) V) (h0 : ∀ t ∈ ball (0 : ℂ) 1, k t ≠ g 0) {w : ℂ}
    (hw : w ∈ U) (e : g w = k 0) :
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball 0 1) ∧
        MapsTo G (ball 0 1) U ∧ (∀ t ∈ ball (0 : ℂ) 1, g (G t) = k t) ∧ G 0 = w :=
  by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h2.exists_inv
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hv : ∀ t ∈ ball (0 : ℂ) 1, χ (k t) ≠ 0 := fun t ht h =>
    h0 t ht (by rw [← hr _ (hkV ht), h, h2.zero])
  obtain ⟨l, l1, l2⟩ :=
    Lin.exists_log isOpen_ball (convex_ball (0 : ℂ) 1) ⟨0, h00⟩ (hχ.comp hk hkV) hv
  have hsq : ∀ t, exp (l t / 2) ^ 2 = exp (l t) := fun t => by
    rw [← exp_natCast_mul]; congr 1
    push_cast; ring
  have hs1 : ∀ t ∈ ball (0 : ℂ) 1, exp (l t / 2) ∈ ball (0 : ℂ) 1 := fun t ht =>
    by
    have h4 := mem_ball_zero_iff.1 (hm (hkV ht))
    have h5 := congrArg norm ((hsq t).trans (l2 t ht))
    rw [norm_pow] at h5
    rw [mem_ball_zero_iff]
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [h5, one_pow]; exact h4
  obtain ⟨t₀, ht₀, rfl⟩ : w ∈ ψ '' ball 0 1 := by rw [h1.image]; exact hw
  have h6 : t₀ ^ 2 = exp (l 0 / 2) ^ 2 :=
    by
    rw [hsq, l2 0 h00]
    change _ = χ (k 0)
    rw [← e, h3 _ ht₀, hl _ (sq_mem_ball ht₀)]
  have hψU : MapsTo ψ (ball 0 1) U := fun t ht => h1.image ▸ mem_image_of_mem _ ht
  have hd : DifferentiableOn ℂ (fun t => exp (l t / 2)) (ball 0 1) := (l1.div_const 2).cexp
  have hneg : ∀ t ∈ ball (0 : ℂ) 1, -t ∈ ball (0 : ℂ) 1 := fun t ht => by
    rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
  have hval : ∀ t ∈ ball (0 : ℂ) 1, φ (exp (l t / 2) ^ 2) = k t := fun t ht => by
    rw [hsq, l2 t ht]; exact hr _ (hkV ht)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h6 with h7 | h7
  · exact
      ⟨fun t => ψ (exp (l t / 2)), h1.diff.comp hd hs1, fun t ht => hψU (hs1 t ht),
        fun t ht => by rw [h3 _ (hs1 t ht), hval t ht], by rw [h7]⟩
  · refine
      ⟨fun t => ψ (-exp (l t / 2)), h1.diff.comp hd.neg fun t ht => hneg _ (hs1 t ht),
        fun t ht => hψU (hneg _ (hs1 t ht)), fun t ht => ?_, by rw [h7]⟩
    rw [h3 _ (hneg _ (hs1 t ht)), neg_sq, hval t ht]

/-- the same for the iterates, for disks outside the filled set -/
lemma lift_iter (h : QL g U V) (h0 : (0 : ℂ) ∈ Kf g U) {k : ℂ → ℂ}
    (hk : DifferentiableOn ℂ k (ball 0 1)) (hkV : MapsTo k (ball 0 1) (V \ Kf g U)) :
    ∀ (J : ℕ) (w : ℂ),
      (∀ j < J, g^[j] w ∈ U) →
        g^[J] w = k 0 →
          ∃ G : ℂ → ℂ,
            DifferentiableOn ℂ G (ball 0 1) ∧
              MapsTo G (ball 0 1) (V \ Kf g U) ∧
                (∀ t ∈ ball (0 : ℂ) 1, g^[J] (G t) = k t) ∧ G 0 = w
  | 0, w, _, e => ⟨k, hk, hkV, fun t _ => rfl, e.symm⟩
  | J + 1, w, hw, e =>
    by
    obtain ⟨G, g1, g2, g3, g4⟩ :=
      lift_iter h h0 hk hkV J (g w)
        (fun j hj => by rw [← iterate_succ_apply]; exact hw (j + 1) (by omega))
        (by rw [← iterate_succ_apply]; exact e)
    obtain ⟨G', a1, a2, a3, a4⟩ :=
      lift_QL h g1 (fun t ht => (g2 ht).1) (fun t ht e => (g2 ht).2 (e ▸ Kf_maps h0))
        (hw 0 J.succ_pos) g4.symm
    refine
      ⟨G', a1, fun t ht => ⟨h.2.2 (subset_closure (a2 ht)), fun h1 => (g2 ht).2 ?_⟩,
        fun t ht => ?_, a4⟩
    · rw [← a3 t ht]; exact Kf_maps h1
    · rw [iterate_succ_apply, a3 t ht, g3 t ht]
end

/-- the union of the little sets -/
def Lt (c : ℂ) (n : ℕ) (U : Set ℂ) : Set ℂ := ⋃ i ∈ Finset.range n, (f c)^[i] '' Kf (f c)^[n] U

section
variable {n : ℕ} {U V : Set ℂ}

lemma mem_Lt {y : ℂ} : y ∈ Lt c n U ↔ ∃ i < n, ∃ u ∈ Kf (f c)^[n] U, (f c)^[i] u = y := by
  simp only [Lt, mem_iUnion₂, Finset.mem_range, mem_image, exists_prop]

lemma Lt_iter (hn : 0 < n) {u : ℂ} (hu : u ∈ Kf (f c)^[n] U) (i : ℕ) : (f c)^[i] u ∈ Lt c n U := by
  refine mem_Lt.2 ⟨i % n, Nat.mod_lt _ hn, ((f c)^[n])^[i / n] u, ?_, ?_⟩
  · intro j; rw [← iterate_add_apply]; exact hu _
  · rw [← iterate_mul, ← iterate_add_apply, Nat.mod_add_div]

lemma Lt_compact (h : QL (f c)^[n] U V) : IsCompact (Lt c n U) :=
  Finset.isCompact_biUnion _ fun i _ => h.isCompact_Kf.image (Pseudo.f_iter_diff c i).continuous

/-- **The orbit does not converge to the little sets.** -/
theorem not_to (hn : 0 < n) (h : QL (f c)^[n] U V) (h0 : (0 : ℂ) ∈ Kf (f c)^[n] U) (h0i : ∀ i,
    0 < i → i < n → ∀ u ∈ Kf (f c)^[n] U, (f c)^[i] u ≠ 0)
    (hr : 0 < r) (hf : ball z r ⊆ fill c) (hav : ∀ k, ∀ w ∈ ball z r, (f c)^[k] w ∉ Lt c n U)
        : ¬ Tendsto (fun k => infDist ((f c)^[k] z) (Lt c n U)) atTop (𝓝 0) := by
  intro hto
  set K := Kf (f c)^[n] U with hK
  have hKc : IsCompact K := h.isCompact_Kf
  have hBc : IsCompact (Lt c n U) := Lt_compact h
  have hBn : (Lt c n U).Nonempty := ⟨_, Lt_iter hn h0 0⟩
  have hcont : ∀ r, Continuous (f c)^[r] := fun r => (Pseudo.f_iter_diff c r).continuous
  obtain ⟨κ, hκ, hsh⟩ := shadow hBn (fun i _ => Lt_iter hn h0 i) hr hf hBc.isClosed hav
  -- constants
  obtain ⟨R, hR1, hRz, hRb⟩ : ∃ R : ℝ, 1 ≤ R ∧ (∀ k, ‖(f c)^[k] z‖ ≤ R) ∧ ∀ b ∈ Lt c n U,
      ‖b‖ ≤ R := by
    obtain ⟨R₁, -, h1⟩ := orb_le (hf (mem_ball_self hr))
    obtain ⟨R₂, h2⟩ := hBc.isBounded.exists_norm_le
    exact ⟨max 1 (max R₁ R₂), le_max_left _ _, fun k => (h1 k).trans ((le_max_left _ _).trans
        (le_max_right _ _)), fun b hb => (h2 b hb).trans ((le_max_right _ _).trans (le_max_right _
        _))⟩
  obtain ⟨κ₁, hκ₁, hκ1, hlow⟩ : ∃ κ₁ : ℝ, 0 < κ₁ ∧ κ₁ ≤ 1 ∧ ∀ i, 0 < i → i < n → ∀ u ∈ K,
      2 * κ₁ ≤ ‖(f c)^[i] u‖ := by
    have h1 : IsCompact (⋃ i ∈ Finset.Ioo 0 n, (f c)^[i] '' K) := Finset.isCompact_biUnion _ fun i
        _ => hKc.image (hcont i)
    have h2 : (0 : ℂ) ∉ ⋃ i ∈ Finset.Ioo 0 n, (f c)^[i] '' K := fun h3 => by
      obtain ⟨i, hi, u, hu, e⟩ := mem_iUnion₂.1 h3
      rw [Finset.mem_Ioo] at hi
      exact h0i i hi.1 hi.2 u hu e
    obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 h1.isClosed.isOpen_compl 0 h2
    refine ⟨min 1 (ε / 2), by positivity, min_le_left _ _, fun i hi hin u hu => ?_⟩
    by_contra! h4
    refine h3 (mem_ball_zero_iff.2 (h4.trans_le ?_)) (mem_iUnion₂.2 ⟨i, Finset.mem_Ioo.2 ⟨hi,
        hin⟩, u, hu, rfl⟩)
    linarith [min_le_right 1 (ε / 2)]
  have hUo : IsOpen U := h.isOpen
  have hVo : IsOpen V := by obtain ⟨⟨ψ, φ, -, h2, -⟩, -⟩ := h; exact isOpen_unif h2
  set U₁ := U ∩ (f c)^[n] ⁻¹' U with hU₁
  have hU₁o : IsOpen U₁ := hUo.inter (hUo.preimage (hcont n))
  have hKU₁ : K ⊆ U₁ := fun u hu => ⟨hu 0, hu 1⟩
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ (∀ a ∈ K, ball a η ⊆ U₁) ∧ ∀ a ∈ U, ball a η ⊆ V := by
    obtain ⟨η₁, h1, h2⟩ := hKc.exists_thickening_subset_open hU₁o hKU₁
    obtain ⟨η₂, h3, h4⟩ := h.2.1.exists_thickening_subset_open hVo h.2.2
    exact ⟨min η₁ η₂, lt_min h1 h3, fun a ha => ((ball_subset_ball (min_le_left _ _)).trans
        (ball_subset_thickening ha _)).trans h2,
      fun a ha => ((ball_subset_ball (min_le_right _ _)).trans (ball_subset_thickening
          (subset_closure ha) _)).trans h4⟩
  set A := (2 * R) ^ n with hA
  have hA1 : 1 ≤ A := one_le_pow₀ (by linarith)
  -- a small distance
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4⟩ : ∃ ε : ℝ, 0 < ε ∧ A * ε ≤ κ₁ ∧ A * ε < η ∧ ε ≤ η / 2 ∧ 16 *
      (ε / η) * A ≤ κ * κ₁ ^ n := by
    have hA0 : 0 < A := by linarith
    refine ⟨min (min (κ₁ / A) (η / (2 * A))) (κ * κ₁ ^ n * η / (16 * A)), by positivity, ?_, ?_,
        ?_, ?_⟩
    · calc _ ≤ A * (κ₁ / A) := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _
        _)) hA0.le
        _ = κ₁ := by field_simp
    · calc _ ≤ A * (η / (2 * A)) := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
        (min_le_right _ _)) hA0.le
        _ = η / 2 := by field_simp
        _ < η := half_lt_self hη
    · refine ((min_le_left _ _).trans (min_le_right _ _)).trans ?_
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    · calc _ ≤ 16 * (κ * κ₁ ^ n * η / (16 * A) / η) * A := by gcongr; exact min_le_right _ _
        _ = κ * κ₁ ^ n := by field_simp
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hto.eventually (gt_mem_nhds hε))
  set x := (f c)^[k] z with hx
  have horb : ∀ j, (f c)^[j] x = (f c)^[j + k] z := fun j => by rw [iterate_add_apply]
  have hxR : ∀ j, ‖(f c)^[j] x‖ ≤ R := fun j => by rw [horb]; exact hRz _
  have hxB : ∀ j, (f c)^[j] x ∉ Lt c n U := fun j => by rw [horb]; exact hav _ z (mem_ball_self hr)
  have hxε : ∀ j, infDist ((f c)^[j] x) (Lt c n U) < ε := fun j => by rw [horb]; exact hk _ (by
      omega)
  -- the nearest little set
  obtain ⟨b, hb, hbd⟩ := hBc.exists_infDist_eq_dist hBn x
  have hbR : ∀ j, ‖(f c)^[j] b‖ ≤ R := fun j => by
    obtain ⟨i, -, u, hu, rfl⟩ := mem_Lt.1 hb
    rw [← iterate_add_apply]; exact hRb _ (Lt_iter hn hu _)
  rw [dist_eq_norm] at hbd
  have hδ : ‖x - b‖ < ε := by rw [← hbd]; exact hxε 0
  obtain ⟨N, hNn, hbN, hNl⟩ : ∃ N ≤ n, (f c)^[N] b ∈ K ∧ ∀ j < N, 2 * κ₁ ≤ ‖(f c)^[j] b‖ := by
    obtain ⟨i, hi, u, hu, rfl⟩ := mem_Lt.1 hb
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨0, hn.le, hu, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · refine ⟨n - i, Nat.sub_le _ _, ?_, fun j hj => ?_⟩
      · rw [← iterate_add_apply, Nat.sub_add_cancel hi.le]; exact Kf_maps hu
      · rw [← iterate_add_apply]; exact hlow _ (by omega) (by omega) u hu
  have hlip : ∀ j ≤ n, ‖(f c)^[j] x - (f c)^[j] b‖ ≤ A * ‖x - b‖ := fun j hj =>
    (lip hR1 hxR hbR j).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hj)
        (norm_nonneg _))
  have hAε : A * ‖x - b‖ ≤ A * ε := mul_le_mul_of_nonneg_left hδ.le (by linarith)
  have hxl : ∀ j < N, κ₁ ≤ ‖(f c)^[j] x‖ := fun j hj => by
    have h1 := hNl j hj
    have h2 := (hlip j (hj.le.trans hNn)).trans (hAε.trans hε1)
    have h3 := norm_sub_norm_le ((f c)^[j] b) ((f c)^[j] x)
    rw [norm_sub_rev] at h3
    linarith
  set x' := (f c)^[N] x with hx'
  set b' := (f c)^[N] b with hb'
  have hx'U : x' ∈ U₁ := hη1 b' hbN (by
    rw [mem_ball, dist_eq_norm]
    exact (hlip N hNn).trans_lt (hAε.trans_lt hε2))
  -- the first exit
  have hit : ∀ j, ((f c)^[n])^[j] x' = (f c)^[n * j + N] x := fun j => by rw [← iterate_mul,
      iterate_add_apply]
  have hx'K : ∀ j, ((f c)^[n])^[j] x' ∉ K := fun j h1 => hxB (n * j + N)
      (by rw [← hit]; exact Lt_iter hn h1 0)
  classical
  have hex : ∃ j, ((f c)^[n])^[j] x' ∉ U₁ := by
    by_contra! h1
    exact hx'K 0 fun j => (h1 j).1
  set J := Nat.find hex with hJ
  have hJ1 := Nat.find_spec hex
  have hJ2 : ∀ j < J, ((f c)^[n])^[j] x' ∈ U₁ := fun j hj => not_not.1 (Nat.find_min hex hj)
  set X := ((f c)^[n])^[J] x' with hX
  have hXU : X ∈ U := by
    rcases Nat.eq_zero_or_pos J with h1 | h1
    · exact absurd hx'U (by rw [hX, h1] at hJ1; exact hJ1)
    · have h2 := (hJ2 (J - 1) (by omega)).2
      change (f c)^[n] (((f c)^[n])^[J - 1] x') ∈ U at h2
      rwa [← iterate_succ_apply' (f c)^[n], show (J - 1).succ = J by omega] at h2
  have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hkb : ∀ t ∈ ball (0 : ℂ) 1, X + η * t ∈ ball X η := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hη.le]
    exact mul_lt_of_lt_one_right hη (mem_ball_zero_iff.1 ht)
  obtain ⟨G, g1, g2, g3, g4⟩ := lift_iter h h0 (k := fun t => X + η * t) (by fun_prop)
    (fun t ht => ⟨hη2 X hXU (hkb t ht), fun h1 => hJ1 (hη1 _ h1
      (by rw [mem_ball_comm]; exact hkb t ht))⟩) J x' (fun j hj => (hJ2 j hj).1) (by simp [hX])
  have hGi : InjOn G (ball 0 1) := fun s hs t ht e => by
    have h1 := g3 s hs
    rw [e, g3 t ht] at h1
    exact (mul_left_cancel₀ hηc (add_left_cancel h1)).symm
  -- the point of `B` near `X`
  obtain ⟨p, hp, hpd⟩ := hBc.exists_infDist_eq_dist hBn X
  have hpX : ‖p - X‖ < ε := by
    rw [← dist_eq_norm, dist_comm, ← hpd, hX, hit]; exact hxε _
  set t := (p - X) / η with ht
  have htn : ‖t‖ ≤ ε / η := by rw [ht, norm_div, norm_real, Real.norm_of_nonneg hη.le]; exact
      div_le_div_of_nonneg_right hpX.le hη.le
  have hεη : ε / η ≤ 1 / 2 := by rw [div_le_iff₀ hη]; linarith
  have ht1 : t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have hGt : (f c)^[n * J] (G t) = p := by rw [iterate_mul, g3 t ht1, ht]; field_simp; ring
  -- Koebe
  obtain ⟨k1, k2⟩ := Two.koebe_disk one_pos g1 hGi
  rw [one_mul, g4] at k1
  have k3 : ‖deriv G 0‖ / 4 ≤ ‖x' - b'‖ := by
    by_contra! h1
    obtain ⟨s, hs, e⟩ := k1 (show b' ∈ ball x' _ by rw [mem_ball, dist_comm, dist_eq_norm]; exact
        h1)
    exact (g2 hs).2 (e ▸ hbN)
  have k4 := k2 (1 / 2) (by norm_num)
  have k5 : ‖G t - x'‖ ≤ 16 * (ε / η) * ‖x' - b'‖ := by
    have h1 := k2 (ε / η) (by linarith) t (by simpa using htn)
    rw [g4, one_mul] at h1
    refine h1.trans ?_
    have h2 : (1 / 4 : ℝ) ≤ (1 - ε / η) ^ 2 := by nlinarith
    have h3 : 0 ≤ ε / η := by positivity
    rw [div_le_iff₀ (by linarith)]
    have h4 : ‖deriv G 0‖ * (ε / η) ≤ 4 * ‖x' - b'‖ * (ε / η) := mul_le_mul_of_nonneg_right (by
        linarith) h3
    refine h4.trans ?_
    have h5 : 0 ≤ 16 * (ε / η) * ‖x' - b'‖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h5]
  -- back to `x`
  obtain ⟨w, w1, w2⟩ := back_near hκ₁ (G t) N x hxl
  refine hsh k (n * J + N) w ?_ ?_
  · rw [← hx, hbd]
    have h1 : ‖w - x‖ * κ₁ ^ n ≤ κ * ‖x - b‖ * κ₁ ^ n := by
      calc _ ≤ ‖w - x‖ * κ₁ ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hκ₁.le hκ1
          hNn) (norm_nonneg _)
        _ ≤ 16 * (ε / η) * ‖x' - b'‖ := w2.trans k5
        _ ≤ 16 * (ε / η) * (A * ‖x - b‖) := mul_le_mul_of_nonneg_left (hlip N hNn) (by positivity)
        _ = 16 * (ε / η) * A * ‖x - b‖ := by ring
        _ ≤ κ * κ₁ ^ n * ‖x - b‖ := mul_le_mul_of_nonneg_right hε4 (norm_nonneg _)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h1 (by positivity)
  · rw [iterate_add_apply, w1, hGt]; exact hp

/--
**The preimages of the little sets are dense in the filled Julia set**, up to its boundary.
-/
theorem dense_pre (hn : 0 < n) (h : QL (f c)^[n] U V) (h0 : (0 : ℂ) ∈ Kf (f c)^[n] U)
    (h0i : ∀ i, 0 < i → i < n → ∀ u ∈ Kf (f c)^[n] U, (f c)^[i] u ≠ 0)
    (hBn : (Lt c n U).Nontrivial) (hBp : IsPreconnected (Lt c n U)ᶜ) {O : Set ℂ}
    (hO : IsOpen O) (hOn : O.Nonempty) (hOf : O ⊆ fill c) :
    ∃ w ∈ O, ∃ k, (f c)^[k] w ∈ Lt c n U :=
  by
  by_contra! hav
  obtain ⟨z, hz⟩ := hOn
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO z hz
  have hf := hrO.trans hOf
  have hBc := Lt_compact h
  refine not_to hn h h0 h0i hr hf (fun k w hw => hav w (hrO hw) k) ?_
  by_contra hto
  rw [Metric.tendsto_atTop] at hto
  push Not at hto
  obtain ⟨ε, hε, h1⟩ := hto
  obtain ⟨R, -, hR⟩ := orb_le (hf (mem_ball_self hr))
  have hC : IsCompact (closedBall (0 : ℂ) R ∩ {x | ε ≤ infDist x (Lt c n U)}) :=
    (isCompact_closedBall 0 R).inter_right
      (isClosed_le continuous_const (continuous_infDist_pt _))
  obtain ⟨x, hx, hcl⟩ :=
    hC.exists_mapClusterPt_of_frequently (l := atTop) (f := fun k => (f c)^[k] z)
      (by
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨k, hk, h2⟩ := h1 N
        rw [dist_zero_right, Real.norm_of_nonneg infDist_nonneg] at h2
        exact ⟨k, hk, mem_closedBall_zero_iff.2 (hR k), h2⟩)
  refine no_limit hBc hBn hBp (fun i _ => Lt_iter hn h0 i) hr hf (fun hxB => ?_) hcl
  have h2 : ε ≤ infDist x (Lt c n U) := hx.2
  rw [infDist_zero_of_mem hxB] at h2
  linarith

end

/-! ## The parameters of a copy -/

open MLC.Tun (Po Co Kn)

/-- the critical point has derivative zero, so it is not a repelling periodic point -/
lemma not_rep_zero {n : ℕ} (hn : 0 < n) : deriv (f c)^[n] 0 = 0 :=
  by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h3 : HasDerivAt (f c) 0 0 :=
    by
    have h4 : HasDerivAt (fun x : ℂ => x ^ 2 + c) (((2 : ℕ) : ℂ) * 0 ^ (2 - 1)) 0 :=
      (hasDerivAt_pow 2 (0 : ℂ)).add_const c
    rw [show ((2 : ℕ) : ℂ) * 0 ^ (2 - 1) = 0 by simp] at h4
    exact h4
  rw [iterate_succ, ((Pseudo.f_iter_diff c j (f c 0)).hasDerivAt.comp (0 : ℂ) h3).deriv,
    mul_zero]

/--
the little sets of a parameter of the copy: `0` is only in the first, and their union does not
separate the plane
-/
theorem co_sets {n : ℕ} {t t' : ℝ} {r : ℂ} (P : Po n t t' r) (hc : c ∈ Co n t t' r)
    (hr : c ≠ r) :
    ∃ U V,
      QL (f c)^[n] U V ∧
        (0 : ℂ) ∈ Kf (f c)^[n] U ∧
          Kn c n = Kf (f c)^[n] U ∧
            (∀ i, 0 < i → i < n → ∀ u ∈ Kf (f c)^[n] U, (f c)^[i] u ≠ 0) ∧
              (Lt c n U).Nontrivial ∧ IsPreconnected (Lt c n U)ᶜ :=
  by
  have hn := Tn.npos P
  obtain ⟨U, V, β, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := Tn.resOff n t t' r P c hc hr
  have hT : Fbr.Touch c n (Kf (f c)^[n] U) β :=
    by
    by_cases hs : SameOrb t t'
    · exact fun i k hik hk y hy => (h9 hs).meet i k hik hk y hy
    · exact fun i k hik hk y hy => absurd hy.2 (Set.disjoint_left.1 (h8 hs i k hik hk) hy.1)
  have hβ0 : β ≠ 0 := fun e => by rw [e, not_rep_zero hn, norm_zero] at h6; linarith
  have hE : Fbr.Un c n U = Lt c n U := by
    ext y; constructor
    · intro hy
      obtain ⟨i, -, u, hu, rfl⟩ := mem_iUnion₂.1 hy
      exact Lt_iter hn hu i
    · intro hy
      obtain ⟨i, -, u, hu, rfl⟩ := mem_Lt.1 hy
      exact Fbr.image_sub hn (topQL h1) i ⟨u, hu, rfl⟩
  refine ⟨U, V, h1, h2, Tn.kn_of hn h1 h2 h3, fun i hi hin u hu e => ?_, ?_, ?_⟩
  · exact hβ0 ((hT 0 i hi hin 0 ⟨⟨0, h2, rfl⟩, ⟨u, hu, e⟩⟩).1).symm
  · obtain ⟨y, hy, hyβ⟩ := h7.nonempty
    exact ⟨y, by simpa using Lt_iter hn hy 0, β, by simpa using Lt_iter hn h4 0, hyβ⟩
  · rw [← hE]; exact (Fbr.un_nonsep hn (topQL h1) h3 hT).2

/-- **6.3 for the parameters of a copy** -/
theorem dense_co {n : ℕ} {t t' : ℝ} {r : ℂ} (P : Po n t t' r) (hc : c ∈ Co n t t' r)
    (hr : c ≠ r) {O : Set ℂ} (hO : IsOpen O) (hOn : O.Nonempty) (hOf : O ⊆ fill c) :
    ∃ w ∈ O, ∃ k, ∃ i < n, (f c)^[k] w ∈ (f c)^[i] '' Kn c n :=
  by
  obtain ⟨U, V, h1, h2, h3, h4, h5, h6⟩ := co_sets P hc hr
  obtain ⟨w, hw, k, hk⟩ := dense_pre (Tn.npos P) h1 h2 h4 h5 h6 hO hOn hOf
  obtain ⟨i, hi, u, hu, e⟩ := mem_Lt.1 hk
  exact ⟨w, hw, k, i, hi, u, by rw [h3]; exact hu, e⟩

end MLC.Pb
