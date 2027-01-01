/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.ExtendFrom
public import LeanPool.MandelbrotLocalConnectivity.CaraA
public import LeanPool.MandelbrotLocalConnectivity.CoverH
public import LeanPool.MandelbrotLocalConnectivity.QcCompA

/-!
# Carathéodory's theorem for Jordan domains: continuity

By the theorem of Schoenflies a bounded domain `U` with a Jordan curve as boundary is the image of
the open disk under a homeomorphism `σ` of the plane (`jordan_ball`). The inversion at `w ∈ U`
maps the
complement of `U`, with infinity, onto a compact set `K` that is a continuous image of the closed
disk, so locally connected (`inv_lc`), and the Riemann map `φ` of `U` to the Riemann map of the
complement of
`K` (`inv_ext`). So `Cara.exists_lim` gives the limits of `φ` at the circle (`cont_ext`).
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Cara
open MLC.Annul MLC.CoverFacts MLC.Delay

/-! ## 1. Jordan domains -/

lemma sub_of_meets {A U : Set ℂ} (hA : IsPreconnected A) (hU : IsOpen U)
    (hd : Disjoint A (frontier U)) (hn : (A ∩ U).Nonempty) : A ⊆ U :=
  by
  refine
    hA.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
      (disjoint_left.2 fun x h1 h2 => h2 (subset_closure h1)) (fun x hx => ?_) hn
  by_cases h : x ∈ U
  · exact Or.inl h
  · exact Or.inr fun h2 => disjoint_left.1 hd hx (by rw [hU.frontier_eq]; exact ⟨h2, h⟩)

/-- two compact sets do not cover the plane -/
lemma not_cover (σ τ : ℂ ≃ₜ ℂ) (h : ∀ x : ℂ, ‖σ.symm x‖ ≤ 1 ∨ ‖τ.symm x‖ ≤ 1) : False :=
  by
  have h3 : (univ : Set ℂ) ⊆ σ '' closedBall 0 1 ∪ τ '' closedBall 0 1 := fun x _ =>
    by
    rcases h x with h | h
    · exact Or.inl ⟨_, mem_closedBall_zero_iff.2 h, σ.apply_symm_apply x⟩
    · exact Or.inr ⟨_, mem_closedBall_zero_iff.2 h, τ.apply_symm_apply x⟩
  exact
    noncompact_univ ℂ
      ((((isCompact_closedBall _ _).image σ.continuous).union
            ((isCompact_closedBall _ _).image τ.continuous)).of_isClosed_subset
        isClosed_univ h3)

lemma exists_t {z : ℂ} (hz : ‖z‖ = 1) : ∃ t ∈ Ico (0 : ℝ) 1, ex t = z := by
  have h0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact one_pos)
  have h1 : (lo z).im = 0 := by
    have h3 := ex_norm (lo z)
    rw [ex_lo h0, hz, eq_comm, Real.exp_eq_one_iff] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by positivity)
  refine ⟨Int.fract (lo z).re, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  have h2 : ex (Int.fract (lo z).re : ℝ) = ex (lo z) := ex_eq.2 ⟨⌊(lo z).re⌋, by
    apply Complex.ext
    · simp [Int.fract_add_floor]
    · simp [h1]⟩
  rw [h2, ex_lo h0]

lemma ex_real_norm (t : ℝ) : ‖ex t‖ = 1 := by rw [ex_norm]; simp

lemma ex_real_inj {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : ex s = ex t) : s = t :=
  by
  obtain ⟨n, hn⟩ := ex_eq.1 h
  have h2 : t = s + n := by exact_mod_cast hn
  have h3 : (n : ℝ) < 1 := by linarith [hs.1, ht.2]
  have h4 : (-1 : ℝ) < n := by linarith [hs.2, ht.1]
  have h5 : n = 0 := by
    have h6 : n < 1 := by exact_mod_cast h3
    have h7 : -1 < n := by exact_mod_cast h4
    omega
  rw [h5] at h2; simpa using h2.symm

/-- a bounded Jordan domain is the image of the disk under a homeomorphism of the plane -/
theorem jordan_ball (hS : Schoenflies) {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUn : U.Nonempty) (hUb : Bornology.IsBounded U) (hJ : JordanBdry U) :
    ∃ σ : ℂ ≃ₜ ℂ, σ '' sphere 0 1 = frontier U ∧ U = σ '' ball 0 1 :=
  by
  obtain ⟨γ, h1, h2, h3⟩ := hJ
  have hm : ∀ t : ℝ, ex t ∈ sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (ex_real_norm t)
  have hexc := ex_diff.continuous
  obtain ⟨σ, hσ⟩ :=
    hS (fun t => γ ⟨ex t, hm t⟩)
      (h1.comp ((by fun_prop : Continuous fun t : ℝ => ex t).subtype_mk hm)).continuousOn
      (by congr 2; have := ex_add_one 0; rw [zero_add] at this; exact_mod_cast this.symm)
      fun s hs t ht h => ex_real_inj hs ht (congrArg Subtype.val (h2 h))
  have hσ' : σ '' sphere 0 1 = frontier U :=
    by
    rw [hσ, ← h3]
    ext x; constructor
    · rintro ⟨t, -, rfl⟩; exact mem_range_self _
    · rintro ⟨⟨z, hz⟩, rfl⟩
      obtain ⟨t, ht, rfl⟩ := exists_t (mem_sphere_zero_iff_norm.1 hz)
      exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  refine ⟨σ, hσ', ?_⟩
  have hoff : ∀ v : ℂ, ‖v‖ ≠ 1 → σ v ∉ frontier U := fun v hv h => by
    rw [← hσ', σ.injective.mem_set_image, mem_sphere_zero_iff_norm] at h; exact hv h
  have hoff' : ∀ x ∈ U, ‖σ.symm x‖ ≠ 1 := fun x hx h =>
    by
    have h4 : x ∈ frontier U := by rw [← hσ']; exact ⟨_, mem_sphere_zero_iff_norm.2 h,
        σ.apply_symm_apply x⟩
    rw [hU.frontier_eq] at h4; exact h4.2 hx
  obtain ⟨x, hx⟩ := hUn
  rcases QcCompo.dich hUc σ.symm.continuous.continuousOn hoff' with h | h
  · refine
      Subset.antisymm (fun y hy => ⟨_, mem_ball_zero_iff.2 (h y hy), σ.apply_symm_apply y⟩)
        (sub_of_meets ((convex_ball _ _).isPreconnected.image _ σ.continuous.continuousOn)
          hU ?_ ⟨x, ⟨_, mem_ball_zero_iff.2 (h x hx), σ.apply_symm_apply x⟩, hx⟩)
    rw [disjoint_left]; rintro _ ⟨v, hv, rfl⟩; exact hoff v (mem_ball_zero_iff.1 hv).ne
  · exfalso
    have h4 : σ '' {v | 1 < ‖v‖} ⊆ U :=
      sub_of_meets ((MotionFacts.out_conn 1 one_pos).image _ σ.continuous.continuousOn) hU
        (by rw [disjoint_left]; rintro _ ⟨v, hv, rfl⟩; exact hoff v (ne_of_gt hv))
        ⟨x, ⟨_, h x hx, σ.apply_symm_apply x⟩, hx⟩
    obtain ⟨B, hB0, hB⟩ := hUb.exists_pos_norm_lt
    refine not_cover σ (Homeomorph.mulLeft₀ (B : ℂ) (by exact_mod_cast hB0.ne')) fun x => ?_
    by_cases hx : ‖σ.symm x‖ ≤ 1
    · exact Or.inl hx
    · right
      have h5 := hB x (h4 ⟨_, not_le.1 hx, σ.apply_symm_apply x⟩)
      have h6 :
        (Homeomorph.mulLeft₀ (B : ℂ) (by exact_mod_cast hB0.ne')).symm x = (B : ℂ)⁻¹ * x :=
        rfl
      rw [h6, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hB0.le,
        inv_mul_le_iff₀ hB0];
      linarith

/-! ## 2. The inversion -/

/-- the image of the complement of `U` under the inversion at `w`, with infinity -/
def Kv (U : Set ℂ) (w : ℂ) : Set ℂ := {z | z = 0 ∨ w + z⁻¹ ∉ U}

section
variable {φ : ℂ → ℂ} {U : Set ℂ} {w : ℂ}

theorem inv_lc {σ : ℂ ≃ₜ ℂ} (hσ : U = σ '' ball 0 1) (hw : w ∈ U) :
    IsCompact (Kv U w) ∧ LocallyConnectedSpace (Kv U w) := by
  classical
  set q : ℂ → ℂ := fun z => if z = 0 then 0 else (σ z⁻¹ - w)⁻¹ with hq
  have hout : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → σ z⁻¹ ∉ U := fun z hz h0 h =>
    by
    rw [hσ, σ.injective.mem_set_image, mem_ball_zero_iff, norm_inv] at h
    have h1 := mem_closedBall_zero_iff.1 hz
    exact absurd h (not_lt.2 ((one_le_inv₀ (norm_pos_iff.2 h0)).2 h1))
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → σ z⁻¹ - w ≠ 0 := fun z hz h0 h =>
    hout z hz h0 (by rw [sub_eq_zero.1 h]; exact hw)
  have hqc : ContinuousOn q (closedBall 0 1) := fun z hz =>
    by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h0 : z = 0
    · subst h0
      rw [continuousAt_iff_punctured_nhds]
      have h1 :
        Tendsto (σ.trans (Homeomorph.addRight (-w))) (Bornology.cobounded ℂ)
          (Bornology.cobounded ℂ) :=
        by
          rw [Metric.cobounded_eq_cocompact]
          exact (Homeomorph.isClosedEmbedding _).tendsto_cocompact
      have h2 := tendsto_inv₀_cobounded.comp (h1.comp (tendsto_inv₀_nhdsNE_zero (α := ℂ)))
      have h3 : q 0 = 0 := by simp [hq]
      rw [h3]
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [hq]; rw [ite_eq_right (show z ≠ 0 from hz), sub_eq_add_neg]; rfl
    · have h1 : ContinuousAt (fun z => (σ z⁻¹ - w)⁻¹) z :=
        ((σ.continuous.continuousAt.comp (continuousAt_inv₀ h0)).sub
              continuousAt_const).inv₀
          (hne z hz h0)
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds h0] with y hy
      simp only [hq]; rw [ite_eq_right hy]
  have himg : q '' closedBall 0 1 = Kv U w :=
    by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases h0 : z = 0
      · left; simp [hq, h0]
      · right; simp only [hq]; rw [ite_eq_right h0, inv_inv, add_sub_cancel];
        exact hout z hz h0
    · intro hx
      by_cases h0 : x = 0
      · exact ⟨0, by simp, by simp [hq, h0]⟩
      · have h1 := hx.resolve_left h0
        rw [hσ] at h1
        have h2 : 1 ≤ ‖σ.symm (w + x⁻¹)‖ :=
          not_lt.1 fun h => h1 ⟨_, mem_ball_zero_iff.2 h, σ.apply_symm_apply _⟩
        have h3 : σ.symm (w + x⁻¹) ≠ 0 := norm_pos_iff.1 (by linarith)
        have hmem : (σ.symm (w + x⁻¹))⁻¹ ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_inv]
          exact inv_le_one_of_one_le₀ h2
        refine ⟨(σ.symm (w + x⁻¹))⁻¹, hmem, ?_⟩
        simp only [hq];
        rw [ite_eq_right (inv_ne_zero h3), inv_inv, σ.apply_symm_apply, add_sub_cancel_left,
          inv_inv]
  refine ⟨himg ▸ (isCompact_closedBall _ _).image_of_continuousOn hqc, ?_⟩
  have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let Q : closedBall (0 : ℂ) 1 → Kv U w := fun z => ⟨q z, himg ▸ mem_image_of_mem q z.property⟩
  have hQ : Continuous Q := (continuousOn_iff_continuous_domRestrict.1 hqc).subtype_mk _
  have hQs : Surjective Q := fun ⟨x, hx⟩ =>
    by
    rw [← himg] at hx
    obtain ⟨z, hz, h⟩ := hx
    exact ⟨⟨z, hz⟩, Subtype.ext h⟩
  exact (hQ.isClosedMap.isQuotientMap hQ hQs).isCoinducing.locallyConnectedSpace

/-- the inverse of the Riemann map -/
noncomputable def iv (φ : ℂ → ℂ) : ℂ → ℂ := invFunOn φ (ball 0 1)

lemma iv_mem (H : RiemannMap φ U w) {u : ℂ} (hu : u ∈ U) : iv φ u ∈ ball (0 : ℂ) 1 :=
  invFunOn_mem (H.image.symm ▸ hu : u ∈ φ '' ball 0 1)
lemma φ_iv (H : RiemannMap φ U w) {u : ℂ} (hu : u ∈ U) : φ (iv φ u) = u :=
  invFunOn_eq (H.image.symm ▸ hu : u ∈ φ '' ball 0 1)
lemma iv_φ (H : RiemannMap φ U w) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : iv φ (φ z) = z :=
  H.inj.leftInvOn_invFunOn hz
lemma iv_cont (H : RiemannMap φ U w) {u : ℂ} (hu : u ∈ U) : ContinuousAt (iv φ) u :=
  by
  have h :=
    MLC.Chart.hasDerivAt_invFunOn isOpen_ball H.diff H.inj (iv_mem H hu)
      (Koebe.deriv_ne_zero_of_injOn isOpen_ball H.diff H.inj (iv_mem H hu))
  rw [φ_iv H hu] at h; exact h.continuousAt

lemma inv_mem_ball {ζ : ℂ} (h : 1 < ‖ζ‖) : ζ⁻¹ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ h

lemma φ_ne (H : RiemannMap φ U w) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (h0 : z ≠ 0) :
    φ z - w ≠ 0 := fun h =>
  h0 (H.inj hz (mem_ball_self one_pos) (by rw [H.zero, sub_eq_zero.1 h]))

/-- the inversion of the Riemann map -/
theorem inv_ext (H : RiemannMap φ U w) :
    Ext (Kv U w) (fun ζ => (φ ζ⁻¹ - w)⁻¹) (fun u => (iv φ (w + u⁻¹))⁻¹) :=
  by
  have hz : ∀ ζ : ℂ, 1 < ‖ζ‖ → ζ ≠ 0 := fun ζ h => norm_pos_iff.1 (one_pos.trans h)
  have hn : ∀ ζ : ℂ, 1 < ‖ζ‖ → φ ζ⁻¹ - w ≠ 0 := fun ζ h =>
    φ_ne H (inv_mem_ball h) (inv_ne_zero (hz ζ h))
  have hK : ∀ u ∉ Kv U w, u ≠ 0 ∧ w + u⁻¹ ∈ U := fun u hu => by
    simp only [Kv, mem_ofPred_eq, not_or, not_not] at hu; exact hu
  have hi : ∀ u ∉ Kv U w, iv φ (w + u⁻¹) ≠ 0 := fun u hu h =>
    by
    have h1 := φ_iv H (hK u hu).2
    rw [h, H.zero] at h1
    exact inv_ne_zero (hK u hu).1 (by linear_combination -h1)
  refine ⟨?_, fun ζ hζ h => ?_, ?_, ?_, fun u hu => ?_, fun ζ hζ => ?_, fun u hu => ?_⟩
  · refine
      DifferentiableOn.inv ((H.diff.comp ?_ fun ζ hζ => inv_mem_ball hζ).sub_const w)
        fun ζ hζ => hn ζ hζ
    exact fun ζ hζ => (differentiableAt_inv (hz ζ hζ)).differentiableWithinAt
  · rcases h with h | h
    · exact inv_ne_zero (hn ζ hζ) h
    · rw [inv_inv, add_sub_cancel] at h; exact h (H.maps (inv_mem_ball hζ))
  · refine (tendsto_inv₀_nhdsNE_zero (α := ℂ)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h1 : Tendsto φ (𝓝 0) (𝓝 w) := by
        have :=
          (H.diff.differentiableAt
              (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.tendsto;
        rwa [H.zero] at this
      have h2 := (h1.comp (tendsto_inv₀_cobounded (α := ℂ))).sub_const w
      rw [sub_self] at h2; exact h2
    · filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1)] with
        ζ hζ using hn ζ hζ
  · refine (tendsto_inv₀_nhdsNE_zero (α := ℂ)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h1 : Tendsto (iv φ) (𝓝 w) (𝓝 0) :=
        by
        have := (iv_cont H H.mem).tendsto
        rwa [show iv φ w = 0 by have := iv_φ H (mem_ball_self one_pos); rwa [H.zero] at this] at
          this
      have h2 := (tendsto_inv₀_cobounded (α := ℂ)).const_add w
      rw [add_zero] at h2; exact h1.comp h2
    · have hU : U ∈ 𝓝 w :=
        by
        rw [← H.zero, ← H.image, ←
          ((H.diff.analyticAt
                  (isOpen_ball.mem_nhds
                    (mem_ball_self one_pos))).hasStrictDerivAt).map_nhds_eq
            (norm_pos_iff.1 H.pos)]
        exact image_mem_map (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      have h2 := (tendsto_inv₀_cobounded (α := ℂ)).const_add w
      rw [add_zero] at h2
      filter_upwards [h2.eventually hU,
        tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with u h3 h4
      exact hi u fun h => h.elim (norm_pos_iff.1 h4) fun h => h h3
  · have h1 := mem_ball_zero_iff.1 (iv_mem H (hK u hu).2)
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 (hi u hu))).2 h1
  · rw [inv_inv, add_sub_cancel, iv_φ H (inv_mem_ball hζ), inv_inv]
  · rw [inv_inv, φ_iv H (hK u hu).2, add_sub_cancel_left, inv_inv]

/-- **Continuous extension** of the Riemann map of a Jordan domain -/
theorem cont_ext (H : RiemannMap φ U w) (hUb : Bornology.IsBounded U) {σ : ℂ ≃ₜ ℂ}
    (hσ : U = σ '' ball 0 1) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ EqOn g φ (ball 0 1) :=
  by
  obtain ⟨hK, hlc⟩ := inv_lc hσ H.mem
  have X := inv_ext H
  have hcl : closedBall (0 : ℂ) 1 ⊆ closure (ball 0 1) := by rw [closure_ball _ one_ne_zero]
  refine
    ⟨extendFrom (ball 0 1) φ, continuousOn_extendFrom hcl fun u hu => ?_, fun z hz =>
      extendFrom_eq (subset_closure hz) (H.diff.continuousOn z hz)⟩
  by_cases hu1 : u ∈ ball (0 : ℂ) 1
  · exact ⟨_, H.diff.continuousOn u hu1⟩
  have hun : ‖u‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.1 hu)
      (not_lt.1 fun h => hu1 (mem_ball_zero_iff.2 h))
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hun]; exact one_pos)
  have := mem_closure_iff_nhdsWithin_neBot.1 (hcl hu)
  obtain ⟨y, hy⟩ := exists_lim hK X hlc (v := u⁻¹) (by rw [norm_inv, hun, inv_one])
  have hev : ∀ᶠ z in 𝓝[ball 0 1] u, z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hu0)] with z h1 h2 using ⟨h1, h2⟩
  have h1 : Tendsto (fun z : ℂ => z⁻¹) (𝓝[ball 0 1] u) (𝓝[{w | 1 < ‖w‖}] u⁻¹) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_inv₀ hu0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hev] with z hz
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hz.2)).2 (mem_ball_zero_iff.1 hz.1)
  have h2 : Tendsto (fun z => (φ z - w)⁻¹) (𝓝[ball 0 1] u) (𝓝 y) :=
    (hy.comp h1).congr fun z => by simp only [Function.comp, inv_inv]
  obtain ⟨B, hB0, hB⟩ := hUb.exists_pos_norm_lt
  have hy0 : y ≠ 0 :=
    by
    have h3 : (B + ‖w‖)⁻¹ ≤ ‖y‖ :=
      by
      refine ge_of_tendsto h2.norm ?_
      filter_upwards [hev] with z hz
      rw [norm_inv]
      have h4 := norm_sub_le (φ z) w
      have h5 := hB _ (H.maps hz.1)
      exact inv_anti₀ (norm_pos_iff.2 (φ_ne H hz.1 hz.2)) (by linarith)
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h3)
  refine ⟨w + y⁻¹, ((h2.inv₀ hy0).const_add w).congr fun z => ?_⟩
  rw [inv_inv, add_sub_cancel]

/-- the boundary goes to the boundary -/
lemma bd_front (H : RiemannMap φ U w) {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (he : EqOn g φ (ball 0 1)) {u : ℂ} (hu : ‖u‖ = 1) : g u ∈ closure U ∧ g u ∉ U :=
  by
  have huc : u ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact hu.le
  have := mem_closure_iff_nhdsWithin_neBot.1 huc
  have h1 : Tendsto g (𝓝[ball 0 1] u) (𝓝 (g u)) :=
    (hg u (mem_closedBall_zero_iff.2 hu.le)).mono_left
      (nhdsWithin_mono _ ball_subset_closedBall)
  refine
    ⟨mem_closure_of_tendsto h1
        (by filter_upwards [self_mem_nhdsWithin] with z hz; rw [he hz]; exact H.maps hz),
      fun h => ?_⟩
  have h2 : Tendsto (fun z : ℂ => z) (𝓝[ball 0 1] u) (𝓝 (iv φ (g u))) :=
    ((iv_cont H h).tendsto.comp h1).congr'
      (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [Function.comp]; rw [he hz, iv_φ H hz])
  have h3 := tendsto_nhds_unique h2 (tendsto_id.mono_left nhdsWithin_le_nhds)
  have h4 := mem_ball_zero_iff.1 (iv_mem H h)
  rw [h3] at h4
  exact h4.ne hu

end

end MLC.Cara
