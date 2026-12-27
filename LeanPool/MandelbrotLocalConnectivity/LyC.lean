/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.Schwarz
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.Beurling.Kernel

/-! # Boundary parameters, III: the direction, estimates

Paper proof: `notes-review/Lyubich99-plan.md`, section 3, P7a (revised). Let `G j → g` and `I j →
id` be as in `Mating` (`Fam`), `d j = max |I j - id|` on the boundary of a neighborhood `A` of the
filled Julia set `K`.
* `ext_max`: the maximum principle in the exterior of a set, for bounded functions;
* `Fam.out`: `|I j z - z| ≤ d j |z| / r` outside `A`; `Fam.v_bd`: `|G j - g| ≤ C d j` near the
  closure of `A`;
* `Fam.lb`: `(I j - id) / d j` is locally bounded outside `K`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ly
open NoWanderingDomains

/-! ## 1. The maximum principle in an exterior domain -/

lemma pow_le {t m c : ℝ} (hm : 0 ≤ m) (h : ∀ n : ℕ, t ^ n ≤ c * m ^ n) : t ≤ m :=
  by
  by_contra hcon
  rw [not_le] at hcon
  have ht : 0 < t := hm.trans_lt hcon
  have h1 : Tendsto (fun n : ℕ => c * (m / t) ^ n) atTop (𝓝 (c * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          ((div_lt_one ht).2 hcon)).const_mul
      c
  have h2 : (1 : ℝ) ≤ c * 0 :=
    ge_of_tendsto h1
      (Eventually.of_forall fun n => by
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]; exact h n)
  linarith

/-- **the maximum principle in the exterior of `W`** -/
theorem ext_max {W : Set ℂ} {F : ℂ → ℂ} {m B : ℝ} (hW : IsOpen W) (h0 : (0 : ℂ) ∈ W)
    (hd : DifferentiableOn ℂ F (closure W)ᶜ) (hc : ContinuousOn F Wᶜ)
    (hB : ∀ z ∉ W, ‖F z‖ ≤ B) (hm : 0 ≤ m) (hf : ∀ z ∈ frontier W, ‖F z‖ ≤ m) :
    ∀ z ∉ W, ‖F z‖ ≤ m :=
  by
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW 0 h0
  have hr' : ∀ z ∉ W, r ≤ ‖z‖ := fun z hz =>
    not_lt.1 fun h => hz (hrW (mem_ball_zero_iff.2 h))
  intro z₀ hz₀
  by_cases hzc : z₀ ∈ closure W
  · exact hf z₀ ⟨hzc, by rwa [hW.interior_eq]⟩
  have hz0 : 0 < ‖z₀‖ := hr.trans_le (hr' z₀ hz₀)
  refine pow_le (c := ‖z₀‖ / r) hm fun n => ?_
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z₀ hz₀)
  have key : ∀ᶠ R : ℝ in atTop, ‖F z₀‖ ^ n / ‖z₀‖ ≤ m ^ n / r + B ^ n / R :=
    by
    filter_upwards [eventually_gt_atTop ‖z₀‖] with R hR
    have hR0 : 0 < R := hz0.trans hR
    set Ω := (closure W)ᶜ ∩ ball (0 : ℂ) R with hΩ
    have hcl : closure Ω ⊆ Wᶜ :=
      (closure_mono inter_subset_left).trans
        (closure_minimal (compl_subset_compl.2 subset_closure) hW.isClosed_compl)
    have hne : ∀ z ∈ Wᶜ, z ≠ 0 := fun z hz h => hz (h ▸ h0)
    have h1 : DiffContOnCl ℂ (fun z => F z ^ n / z) Ω :=
      ⟨((hd.mono inter_subset_left).pow n).div differentiableOn_id fun z hz =>
          hne z fun h => hz.1 (subset_closure h),
        ((hc.mono hcl).pow n).div continuousOn_id fun z hz => hne z (hcl hz)⟩
    have h2 : ∀ z ∈ frontier Ω, ‖F z ^ n / z‖ ≤ m ^ n / r + B ^ n / R := fun z hz =>
      by
      have hzW : z ∉ W := hcl (frontier_subset_closure hz)
      rw [norm_div, norm_pow]
      have e1 : 0 ≤ m ^ n / r := by positivity
      have e2 : 0 ≤ B ^ n / R := by positivity
      rcases frontier_inter_subset _ _ hz with ⟨h3, -⟩ | ⟨-, h3⟩
      · rw [frontier_compl] at h3
        have h4 : ‖F z‖ ^ n / ‖z‖ ≤ m ^ n / r :=
          div_le_div₀ (by positivity)
            (pow_le_pow_left₀ (norm_nonneg _) (hf z (frontier_closure_subset h3)) n) hr
            (hr' z hzW)
        linarith
      · rw [frontier_ball _ hR0.ne', mem_sphere_zero_iff_norm] at h3
        have h4 : ‖F z‖ ^ n / ‖z‖ ≤ B ^ n / R := by
          rw [h3]
          exact
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB z hzW) n)
              hR0.le
        linarith
    have h5 :=
      Complex.norm_le_of_forall_mem_frontier_norm_le
        (isBounded_ball.subset inter_subset_right) h1 h2
        (subset_closure (show z₀ ∈ Ω from ⟨hzc, mem_ball_zero_iff.2 hR⟩))
    rwa [norm_div, norm_pow] at h5
  have h6 : Tendsto (fun R : ℝ => m ^ n / r + B ^ n / R) atTop (𝓝 (m ^ n / r + 0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).const_add _
  have h7 := ge_of_tendsto h6 key
  rw [add_zero, div_le_iff₀ hz0] at h7
  calc
    _ ≤ _ := h7
    _ = _ := by ring

/-- a continuous function on a closed set with a limit at infinity is bounded -/
lemma bdd_of_lim {S : Set ℂ} {F : ℂ → ℂ} {a : ℂ} (hS : IsClosed S) (hc : ContinuousOn F S)
    (h : Tendsto F (cocompact ℂ) (𝓝 a)) : ∃ B, ∀ z ∈ S, ‖F z‖ ≤ B :=
  by
  have h1 : ∀ᶠ z in cocompact ℂ, ‖F z‖ < ‖a‖ + 1 :=
    h.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨C, hC, h2⟩ := mem_cocompact.1 h1
  obtain ⟨B, hB⟩ :=
    (hC.inter_right hS).exists_bound_of_continuousOn (hc.mono inter_subset_right)
  refine ⟨max B (‖a‖ + 1), fun z hz => ?_⟩
  by_cases hzC : z ∈ C
  · exact (hB z ⟨hzC, hz⟩).trans (le_max_left _ _)
  · exact (h2 hzC).le.trans (le_max_right _ _)

/-- a Lipschitz bound from a bound of the values -/
lemma lip {F : ℂ → ℂ} {c z : ℂ} {r M : ℝ} (hd : DifferentiableOn ℂ F (ball c r))
    (hM : ∀ w ∈ ball c r, ‖F w‖ ≤ M) (hz : z ∈ ball c r) :
    ‖F z - F c‖ ≤ 2 * M / r * ‖z - c‖ :=
  by
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.1 hz)
  have :=
    Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M) hd
      (fun w hw => by
        rw [mem_closedBall, dist_eq_norm]
        linarith [norm_sub_le (F w) (F c), hM w hw, hM c (mem_ball_self hr)])
      hz
  rwa [dist_eq_norm, dist_eq_norm] at this

/-! ## 2. The estimates -/

/-- the situation of `Mating`, for all indices -/
structure Fam (g : ℂ → ℂ) (K A U₀ U₁ : Set ℂ) (G I : ℕ → ℂ → ℂ) (d : ℕ → ℝ) : Prop where
  compK : IsCompact K
  zero : (0 : ℂ) ∈ K
  openA : IsOpen A
  bddA : Bornology.IsBounded A
  KA : K ⊆ A
  AU : closure A ⊆ U₁
  open₁ : IsOpen U₁
  sub : U₁ ⊆ U₀
  open₀ : IsOpen U₀
  gd : DifferentiableOn ℂ g U₀
  gA : ∀ z ∈ frontier A, g z ∉ closure A
  gK : ∀ z ∈ U₁, z ∉ K → g z ∉ K
  g' : ∀ z ∈ U₁, z ∉ K → deriv g z ≠ 0
  esc : ∀ z ∈ closure A, z ∉ K → ∃ n, g^[n] z ∉ closure A
  Gd : ∀ j, DifferentiableOn ℂ (G j) U₀
  Gl : TendstoUniformlyOn G g atTop U₀
  Id : ∀ j, DifferentiableOn ℂ (I j) Kᶜ
  Il : TendstoLocallyUniformlyOn I id atTop Kᶜ
  Ia : ∀ j, ∃ a, Tendsto (fun z => I j z / z) (cocompact ℂ) (𝓝 a)
  rel : ∀ j, ∀ z ∈ U₁, z ∉ K → I j z ∈ U₀ ∧ I j (g z) = G j (I j z)
  d0 : ∀ j, 0 < d j
  dle : ∀ j, ∀ z ∈ frontier A, ‖I j z - z‖ ≤ d j
  dat : ∀ j, ∃ z ∈ frontier A, ‖I j z - z‖ = d j

variable {g : ℂ → ℂ} {K A U₀ U₁ : Set ℂ} {G I : ℕ → ℂ → ℂ} {d : ℕ → ℝ}

lemma Fam.fc (_ : Fam g K A U₀ U₁ G I d) (hb : Bornology.IsBounded A) :
    IsCompact (frontier A) :=
  hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

lemma Fam.fK (S : Fam g K A U₀ U₁ G I d) : frontier A ⊆ Kᶜ := fun z hz h => by
  rw [S.openA.frontier_eq] at hz; exact hz.2 (S.KA h)

lemma Fam.dl (S : Fam g K A U₀ U₁ G I d) : Tendsto d atTop (𝓝 0) :=
  by
  have h1 :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact S.compK.isClosed.isOpen_compl).1 S.Il _
      S.fK (S.fc S.bddA)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 ε hε] with j hj
  obtain ⟨z, hz, e⟩ := S.dat j
  have := hj z hz
  rw [id, dist_comm, dist_eq_norm, e] at this
  rwa [Real.dist_0_eq_abs, abs_of_pos (S.d0 j)]

/-- the bound outside `A`, for one map -/
theorem out1 {J : ℂ → ℂ} {m : ℝ} (hKA : K ⊆ A) (hA : IsOpen A) (h0 : (0 : ℂ) ∈ A)
    (hJ : DifferentiableOn ℂ J Kᶜ)
    (ha : ∃ a, Tendsto (fun z => J z / z) (cocompact ℂ) (𝓝 a)) (hm : 0 ≤ m)
    (hf : ∀ z ∈ frontier A, ‖J z - z‖ ≤ m) {r : ℝ} (hr : 0 < r) (hrA : ball 0 r ⊆ A) :
    ∀ z ∉ A, ‖J z - z‖ ≤ m / r * ‖z‖ :=
  by
  have hr' : ∀ z ∉ A, r ≤ ‖z‖ := fun z hz =>
    not_lt.1 fun h => hz (hrA (mem_ball_zero_iff.2 h))
  intro z hz
  have hAK : Aᶜ ⊆ Kᶜ := compl_subset_compl.2 hKA
  have hne : ∀ z ∈ Aᶜ, z ≠ 0 := fun z hz h => hz (h ▸ h0)
  have hd : DifferentiableOn ℂ (fun z => J z / z - 1) Aᶜ :=
    ((hJ.mono hAK).div differentiableOn_id hne).sub_const 1
  obtain ⟨a, ha⟩ := ha
  obtain ⟨B, hB⟩ := bdd_of_lim hA.isClosed_compl hd.continuousOn (ha.sub_const 1)
  have h1 :=
    ext_max (F := fun z => J z / z - 1) (m := m / r) hA h0
      (hd.mono (compl_subset_compl.2 subset_closure)) hd.continuousOn hB
      (div_nonneg hm hr.le)
      (fun w hw =>
        by
        have hwA : w ∉ A := by rw [hA.frontier_eq] at hw; exact hw.2
        rw [show J w / w - 1 = (J w - w) / w by rw [sub_div, div_self (hne w hwA)],
          norm_div]
        exact div_le_div₀ hm (hf w hw) hr (hr' w hwA))
      z hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (hne z hz)
  rwa [show J z / z - 1 = (J z - z) / z by rw [sub_div, div_self (hne z hz)], norm_div,
    div_le_iff₀ hz0] at h1

/-- **the bound outside `A`** -/
theorem Fam.out (S : Fam g K A U₀ U₁ G I d) :
    ∃ r : ℝ, 0 < r ∧ ∀ j, ∀ z ∉ A, ‖I j z - z‖ ≤ d j / r * ‖z‖ :=
  by
  obtain ⟨r, hr, hrA⟩ := Metric.isOpen_iff.1 S.openA 0 (S.KA S.zero)
  exact
    ⟨r, hr, fun j =>
      out1 S.KA S.openA (S.KA S.zero) (S.Id j) (S.Ia j) (S.d0 j).le (S.dle j) hr hrA⟩

/-- **the bound of `G j - g` near the closure of `A`** -/
theorem Fam.v_bd (S : Fam g K A U₀ U₁ G I d) : ∃ (A' : Set ℂ) (C : ℝ), IsOpen A' ∧ closure A ⊆ A'
    ∧ A' ⊆ U₁ ∧ ∀ᶠ j in atTop, ∀ w ∈ A', ‖G j w - g w‖ ≤ C * d j := by
  have hcA : IsCompact (closure A) := S.bddA.isCompact_closure
  obtain ⟨r, hr, hout⟩ := S.out
  -- the neighborhood
  have hTo : IsOpen (A ∪ (U₁ ∩ g ⁻¹' (closure A)ᶜ)) := S.openA.union ((S.gd.continuousOn.mono
      S.sub).isOpen_inter_preimage S.open₁ isClosed_closure.isOpen_compl)
  obtain ⟨r₁, hr₁, h1⟩ := hcA.exists_cthickening_subset_open hTo fun z hz => by
    by_cases hzA : z ∈ A
    · exact Or.inl hzA
    · exact Or.inr ⟨S.AU hz, S.gA z ⟨hz, by rwa [S.openA.interior_eq]⟩⟩
  have hc1 : IsCompact (cthickening r₁ (closure A)) := hcA.cthickening
  have hsU : cthickening r₁ (closure A) ⊆ U₁ := h1.trans (union_subset (subset_closure.trans S.AU)
      inter_subset_left)
  have hgo : ∀ z ∈ cthickening r₁ (closure A), z ∉ A → g z ∉ closure A := fun z hz hzA => ((h1
      hz).resolve_left hzA).2
  -- a radius for the Lipschitz bounds
  obtain ⟨r₂, hr₂, h2⟩ := hc1.exists_cthickening_subset_open S.open₀ (hsU.trans S.sub)
  have hb : ∀ z ∈ cthickening r₁ (closure A), ball z r₂ ⊆ U₀ := fun z hz w hw => h2
      (mem_cthickening_of_dist_le w z r₂ _ hz (mem_ball.1 hw).le)
  have hb' : ∀ z ∈ cthickening r₁ (closure A), ball z r₂ ⊆ cthickening r₂ (cthickening r₁ (closure
      A)) := fun z hz w hw => mem_cthickening_of_dist_le w z r₂ _ hz (mem_ball.1 hw).le
  obtain ⟨M, hM⟩ := hc1.cthickening (r := r₂) |>.exists_bound_of_continuousOn
      (S.gd.continuousOn.mono h2)
  obtain ⟨M₁, hM₁⟩ := hc1.exists_bound_of_continuousOn (f := g) (S.gd.continuousOn.mono (hsU.trans
      S.sub))
  obtain ⟨R, hR⟩ := hc1.isBounded.exists_norm_le
  have hM0 : 0 ≤ M := by
    obtain ⟨z, hz, -⟩ := S.dat 0
    exact (norm_nonneg _).trans (hM z (hb' z (self_subset_cthickening _ (frontier_subset_closure
        hz)) (mem_ball_self hr₂)))
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (self_subset_cthickening _ (subset_closure (S.KA
      S.zero))))
  set C := M₁ / r + 2 * M / r₂ * (R / r) + R / r with hC
  have hdr : Tendsto (fun j => d j / r * R) atTop (𝓝 0) :=
    by simpa using (S.dl.div_const r).mul_const R
  -- the bound outside `A`
  have hout' : ∀ᶠ j in atTop, ∀ w ∈ cthickening r₁ (closure A), w ∉ A → ‖G j w - g w‖ ≤ C * d j :=
      by
    filter_upwards [hdr.eventually (gt_mem_nhds hr₂), Metric.tendstoUniformlyOn_iff.1 S.Gl (r₂ /
        2) (half_pos hr₂)] with j a1 a2 w hw hwA
    have hwK : w ∉ K := fun h => hwA (S.KA h)
    have b0 := hout j w hwA
    have b1 : ‖I j w - w‖ ≤ d j / r * R := b0.trans (mul_le_mul_of_nonneg_left (hR w hw)
        (div_nonneg (S.d0 j).le hr.le))
    have b2 : I j w ∈ ball w r₂ := by rw [mem_ball, dist_eq_norm]; exact b1.trans_lt a1
    obtain ⟨b3, b4⟩ := S.rel j w (hsU hw) hwK
    have c1 := lip (S.gd.mono (hb w hw)) (fun u hu => hM u (hb' w hw hu)) b2
    have c2 := lip (F := fun z => G j z - g z) (M := r₂ / 2) (((S.Gd j).sub S.gd).mono (hb w hw))
        (fun u hu => by have := a2 u (hb w hw hu); rw [dist_comm, dist_eq_norm] at this; exact
        this.le) b2
    have c3 := hout j (g w) fun h => hgo w hw hwA (subset_closure h)
    have c4 : ‖I j (g w) - g w‖ ≤ d j / r * M₁ := c3.trans (mul_le_mul_of_nonneg_left (hM₁ w hw)
        (div_nonneg (S.d0 j).le hr.le))
    have e : G j w - g w = (I j (g w) - g w) - (g (I j w) - g w) - ((G j (I j w) - g (I j w))
        - (G j w - g w)) := by rw [b4]; ring
    rw [show 2 * (r₂ / 2) / r₂ = 1 by field_simp, one_mul] at c2
    have c5 : 2 * M / r₂ * ‖I j w - w‖ ≤ 2 * M / r₂ * (d j / r * R) := mul_le_mul_of_nonneg_left
        b1 (by positivity)
    rw [e]
    calc _ ≤ ‖I j (g w) - g w‖ + ‖g (I j w) - g w‖ + ‖(G j (I j w) - g (I j w)) - (G j w - g w)‖
        := (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ d j / r * M₁ + 2 * M / r₂ * (d j / r * R) + d j / r * R := by linarith
      _ = C * d j := by rw [hC]; ring
  refine ⟨thickening r₁ (closure A), C, isOpen_thickening, self_subset_thickening hr₁ _,
      (thickening_subset_cthickening _ _).trans hsU, ?_⟩
  filter_upwards [hout'] with j hj w hw
  have hw' := thickening_subset_cthickening _ _ hw
  by_cases hwA : w ∈ A
  · have h3 : DiffContOnCl ℂ (fun z => G j z - g z) A := (((S.Gd j).sub S.gd).mono (S.AU.trans
      S.sub)).diffContOnCl
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => G j z - g z)
        S.bddA h3 (fun z hz => ?_) (subset_closure hwA)
    exact hj z (self_subset_cthickening _ (frontier_subset_closure hz))
        (by rw [S.openA.frontier_eq] at hz; exact hz.2)
  · exact hj w hw' hwA

/-- **`(I j - id) / d j` is locally bounded outside `K`** -/
theorem Fam.lb (S : Fam g K A U₀ U₁ G I d) : ∀ z ∉ K, ∃ C : ℝ, ∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 z,
    ‖I u.1 u.2 - u.2‖ ≤ C * d u.1 := by
  obtain ⟨r, hr, hout⟩ := S.out
  obtain ⟨A', C₃, hA'o, hA', hAU', hv⟩ := S.v_bd
  have hKo := S.compK.isClosed.isOpen_compl
  -- outside the closure of `A`
  have h1 : ∀ z ∉ closure A, ∃ C : ℝ, ∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 z, ‖I u.1 u.2 - u.2‖ ≤ C * d u.1
      := fun z hz => by
    refine ⟨(‖z‖ + 1) / r, ?_⟩
    have a1 : ∀ᶠ w in 𝓝 z, w ∉ closure A ∧ ‖w‖ < ‖z‖ + 1 := Filter.Eventually.and
        (isClosed_closure.isOpen_compl.mem_nhds hz) (continuous_norm.continuousAt.eventually
        (gt_mem_nhds (lt_add_one _)))
    filter_upwards [tendsto_snd.eventually a1] with u hu
    refine (hout u.1 u.2 fun h => hu.1 (subset_closure h)).trans ?_
    calc _ ≤ d u.1 / r * (‖z‖ + 1) := mul_le_mul_of_nonneg_left hu.2.le (div_nonneg (S.d0 _).le
        hr.le)
      _ = _ := by ring
  -- one step
  have h2 : ∀ z ∈ closure A, z ∉ K → (∃ C : ℝ, ∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 (g z), ‖I u.1 u.2 - u.2‖
      ≤ C * d u.1) → ∃ C : ℝ, ∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 z, ‖I u.1 u.2 - u.2‖ ≤ C * d u.1 :=
      fun z hz hzK ⟨C, hC⟩ => by
    have hzU := S.AU hz
    have hga : AnalyticAt ℂ g z := S.gd.analyticAt (S.open₀.mem_nhds (S.sub hzU))
    have hg' := S.g' z hzU hzK
    set c := ‖deriv g z‖ with hc
    have hc0 : 0 < c := norm_pos_iff.2 hg'
    -- the lower bound for the differences of `g`
    have a1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, z), ‖g p.1 - g p.2 - deriv g z * (p.1 - p.2)‖ ≤ c / 2 * ‖p.1 -
        p.2‖ := by
      have := (hasStrictDerivAt_iff_hasStrictFDerivAt.1 hga.hasStrictDerivAt).isLittleO.def
          (half_pos hc0)
      filter_upwards [this] with p hp
      simpa [mul_comm] using hp
    have a2 : Tendsto (fun u : ℕ × ℂ => I u.1 u.2) (atTop ×ˢ 𝓝 z) (𝓝 z) := by
      have b1 := (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 S.Il) z hzK
      rw [hKo.nhdsWithin_eq hzK] at b1
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [b1 (Metric.dist_mem_uniformity (half_pos hε)), tendsto_snd.eventually
          (ball_mem_nhds z (half_pos hε))] with u c1 c2
      have c1 : dist (id u.2) (I u.1 u.2) < ε / 2 := c1
      have c2 : dist u.2 z < ε / 2 := c2
      rw [id] at c1
      linarith [dist_triangle_left (I u.1 u.2) z u.2]
    have a3 : Tendsto (fun u : ℕ × ℂ => (I u.1 u.2, u.2)) (atTop ×ˢ 𝓝 z) (𝓝 (z, z)) :=
        a2.prodMk_nhds tendsto_snd
    have a4 : Tendsto (fun u : ℕ × ℂ => (u.1, g u.2)) (atTop ×ˢ 𝓝 z) (atTop ×ˢ 𝓝 (g z)) :=
        tendsto_fst.prodMk (hga.continuousAt.tendsto.comp tendsto_snd)
    refine ⟨(C + C₃) / (c / 2), ?_⟩
    filter_upwards [a3.eventually a1, a4.eventually hC, tendsto_fst.eventually hv,
        a2.eventually (hA'o.mem_nhds (hA' hz)), tendsto_snd.eventually (S.open₁.mem_nhds hzU),
        tendsto_snd.eventually (hKo.mem_nhds hzK)] with u b1 b2 b3 b4 b5 b6
    obtain ⟨-, b7⟩ := S.rel u.1 u.2 b5 b6
    have b8 := b3 _ b4
    rw [← b7] at b8
    have e1 : deriv g z * (I u.1 u.2 - u.2) = (I u.1 (g u.2) - g u.2) - (I u.1 (g u.2)
        - g (I u.1 u.2)) - (g (I u.1 u.2) - g u.2 - deriv g z * (I u.1 u.2 - u.2)) := by ring
    have e2 : c * ‖I u.1 u.2 - u.2‖ ≤ C * d u.1 + C₃ * d u.1 + c / 2 * ‖I u.1 u.2 - u.2‖ := by
      rw [hc, ← norm_mul, e1]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b2 b8)) b1)
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hc0)]
    linarith
  have h3 : ∀ n : ℕ, ∀ z ∉ K, g^[n] z ∉ closure A → ∃ C : ℝ, ∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 z,
      ‖I u.1 u.2 - u.2‖ ≤ C * d u.1 := fun n => by
    induction n with
    | zero => exact fun z _ hz => h1 z hz
    | succ n ih =>
      intro z hzK hz
      by_cases hzA : z ∈ closure A
      · exact h2 z hzA hzK (ih _ (S.gK z (S.AU hzA) hzK) (by rwa [Function.iterate_succ_apply]
          at hz))
      · exact h1 z hzA
  intro z hz
  by_cases hzA : z ∈ closure A
  · obtain ⟨n, hn⟩ := S.esc z hzA hz; exact h3 n z hz hn
  · exact h1 z hzA

end MLC.Ly
