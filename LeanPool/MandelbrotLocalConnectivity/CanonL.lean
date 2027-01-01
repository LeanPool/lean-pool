/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Lemniscate
public import LeanPool.MandelbrotLocalConnectivity.CanonI

/-!
# The annular cover at the outer end

`outerCoverExists`: the annular cover at the boundary of `U` exists. This follows from
uniformization, `CoverFacts.PlaneUnif`, and the Riemann mapping theorem. In the coordinate `v = 1
/ Θ(χ x)`, where `χ : U → 𝔻` is
a Riemann map and `Θ` is the exterior Riemann map of `χ (K 0)`, the surface `U \ 𝒦` is a bounded
domain, and its end at the boundary of `U` is a full continuum, so that `CoverFacts.exists_AC`
applies.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.CanonProof
open MLC.Funnel MLC.Annul MLC.CoverFacts

lemma pre_out : IsPreconnected {v : ℂ | 1 ≤ ‖v‖} := by
  have : {v : ℂ | 1 ≤ ‖v‖} = exp '' {z : ℂ | 0 ≤ z.re} := by
    ext v; constructor
    · intro hv
      have hv' : 1 ≤ ‖v‖ := hv
      have h0 : v ≠ 0 := norm_pos_iff.1 (by linarith)
      exact ⟨log v, by rw [mem_ofPred_eq, log_re]; exact Real.log_nonneg hv, exp_log h0⟩
    · rintro ⟨z, hz, rfl⟩; rw [mem_ofPred_eq, norm_exp]; exact Real.one_le_exp hz
  rw [this]; exact (convex_halfSpace_re_ge 0).isPreconnected.image _ continuous_exp.continuousOn

/--
`A` contains the points of the disk near the circle: then `A` and the outside of the disk form a
connected set
-/
lemma pre_union {A : Set ℂ} (hA : IsPreconnected A) {r : ℝ} (hr : r < 1)
    (h : ∀ v : ℂ, r < ‖v‖ → ‖v‖ < 1 → v ∈ A) : IsPreconnected (A ∪ {v | 1 ≤ ‖v‖}) :=
  by
  have h2 : (1 : ℂ) ∈ closure A :=
    by
    have k1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
      simpa using (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto k1 ?_
    filter_upwards [Ioo_mem_nhdsLT (show max r 0 < 1 by simp [hr])] with t ht
    have h0 : 0 < t := (le_max_right _ _).trans_lt ht.1
    exact
      h _ (by
          rw [norm_real, Real.norm_of_nonneg h0.le]
          exact (le_max_left _ _).trans_lt ht.1)
        (by rw [norm_real, Real.norm_of_nonneg h0.le]; exact ht.2)
  have h3 : IsPreconnected (insert 1 A) :=
    hA.subset_closure (subset_insert _ _) (insert_subset h2 subset_closure)
  have h4 := h3.union 1 (mem_insert _ _) (show (1 : ℂ) ∈ {v : ℂ | 1 ≤ ‖v‖} by simp) pre_out
  convert h4 using 1
  ext v; simp only [mem_union, mem_insert_iff, mem_ofPred_eq]
  constructor
  · rintro (h | h); exacts [.inl (.inr h), .inr h]
  · rintro ((rfl | h) | h); exacts [.inr (by simp), .inl h, .inr h]

lemma inv_gt {v : ℂ} (h0 : v ≠ 0) (h1 : ‖v‖ < 1) : 1 < ‖v⁻¹‖ := by
  rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 h1

lemma ext_cont {L : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext L φ Θ) {v : ℂ} (h0 : v ≠ 0)
    (h1 : ‖v‖ < 1) : ContinuousAt (fun v => φ v⁻¹) v :=
  by
  have h2 : ContinuousAt φ v⁻¹ :=
    (X.φ_diff.differentiableAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (inv_gt h0 h1))).continuousAt
  exact ContinuousAt.comp (g := φ) (f := fun v : ℂ => v⁻¹) h2 (continuousAt_inv₀ h0)

/--
in the coordinate `v`, the complement of a compact set is open, with the point `v = 0` at infinity
-/
lemma open_v {L : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext L φ Θ) {C : Set ℂ} (hC : IsCompact C) :
    IsOpen {v : ℂ | ‖v‖ < 1 ∧ (v = 0 ∨ φ v⁻¹ ∉ C)} :=
  isOpen_iff_mem_nhds.2 fun v ⟨h1, h2⟩ =>
    by
    have h3 : ∀ᶠ w : ℂ in 𝓝 v, ‖w‖ < 1 :=
      continuous_norm.continuousAt.eventually_lt_const h1
    by_cases h0 : v = 0
    · subst h0
      have h4 : ∀ᶠ w : ℂ in 𝓝[≠] 0, φ w⁻¹ ∉ C :=
        (X.φ_inf.comp tendsto_inv₀_nhdsNE_zero).eventually
          (Bornology.isBounded_def.1 hC.isBounded)
      rw [eventually_nhdsWithin_iff] at h4
      filter_upwards [h3, h4] with w k1 k2
      exact ⟨k1, or_iff_not_imp_left.2 k2⟩
    · have h4 :=
        (ext_cont X h0 h1).eventually_mem
          (hC.isClosed.isOpen_compl.mem_nhds (h2.resolve_left h0))
      filter_upwards [h3, h4] with w k1 k2 using ⟨k1, .inr k2⟩

/--
The covering of `U \ 𝒦` that belongs to a loop around the ideal boundary of `U` is an annulus of
finite modulus, embedded near its end. The other ends have such a covering by hypothesis in
`Surf.CanonicalDiagram`. Proved below, `outerCoverExists`. -/
def OuterCoverExists : Prop :=
  ∀ (U : Set ℂ) (p : ℕ) [NeZero p] (K : ZMod p → Set ℂ),
    Holes U K → ∃ h P, OuterCover U (⋃ i, K i) h P

private lemma unif_inverse {ψ : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (hψ : Unif ψ U a)
    (hU : IsOpen U) :
    ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ U ∧ MapsTo χ U (ball 0 1) ∧
      (∀ x ∈ U, ψ (χ x) = x) ∧ ∀ w ∈ ball (0 : ℂ) 1, χ (ψ w) = w := by
  have hsj : ∀ x ∈ U, x ∈ ψ '' ball 0 1 := fun x hx => by rw [hψ.image]; exact hx
  have e1 : ∀ x ∈ U, invFunOn ψ (ball 0 1) x ∈ ball (0 : ℂ) 1 := fun x hx => invFunOn_mem (hsj x
      hx)
  have e2 : ∀ x ∈ U, ψ (invFunOn ψ (ball 0 1) x) = x := fun x hx => invFunOn_eq (hsj x hx)
  have e3 : ∀ w ∈ ball (0 : ℂ) 1, invFunOn ψ (ball 0 1) (ψ w) = w := fun w hw =>
      hψ.inj.leftInvOn_invFunOn hw
  have hs : ∀ w ∈ ball (0 : ℂ) 1, HasStrictDerivAt ψ (deriv ψ w) w ∧ deriv ψ w ≠ 0 := fun w hw =>
    ⟨(hψ.diff.analyticAt (isOpen_ball.mem_nhds hw)).hasStrictDerivAt,
        Koebe.deriv_ne_zero_of_injOn isOpen_ball hψ.diff hψ.inj hw⟩
  have hc : ContinuousOn (invFunOn ψ (ball 0 1)) U := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    intro N hN
    have h1 := image_mem_map (m := ψ) (inter_mem hN (isOpen_ball.mem_nhds (e1 x hx)))
    rw [(hs _ (e1 x hx)).1.map_nhds_eq (hs _ (e1 x hx)).2, e2 x hx] at h1
    refine mem_map.2 (mem_of_superset h1 ?_)
    rintro y ⟨z, hz, e⟩
    rw [mem_preimage, ← e, e3 z hz.2]; exact hz.1
  exact ⟨_, MLC.Harnack.differentiableOn_of_lift (p := ψ) (f := fun x => x) hU
      differentiableOn_id hc e2 fun x hx => ⟨_, (hs _ (e1 x hx)).2, (hs _ (e1 x hx)).1⟩, e1, e2,
      e3⟩

theorem outerCoverExists (hU : PlaneUnif) (hRM : Ident.RiemannMapping) : OuterCoverExists := by
  intro U p _ K H
  have hR := extRiemann hRM
  obtain ⟨ψ, a, hψ⟩ := H.unif
  obtain ⟨χ, c1, c2, c3, c4⟩ := unif_inverse hψ H.open'
  have ψm : MapsTo ψ (ball 0 1) U := fun w hw => by rw [← hψ.image]; exact ⟨w, hw, rfl⟩
  have χi : InjOn χ U := fun x hx y hy e => by rw [← c3 x hx, e, c3 y hy]
  -- the disk picture
  set L : Set ℂ := χ '' K 0 with hL
  set M : Set ℂ := χ '' ⋃ i, K i with hM
  have hKU : (⋃ i, K i) ⊆ U := iUnion_subset H.sub
  have hKc : IsCompact (⋃ i, K i) := isCompact_iUnion H.compact
  have Lc : IsCompact L := (H.compact 0).image_of_continuousOn (c1.continuousOn.mono (H.sub 0))
  have Mc : IsCompact M := hKc.image_of_continuousOn (c1.continuousOn.mono hKU)
  have LM : L ⊆ M := image_mono (subset_iUnion K 0)
  have MB : M ⊆ ball 0 1 := by rintro _ ⟨x, hx, rfl⟩; exact c2 (hKU hx)
  have rad : ∀ C ⊆ ball (0 : ℂ) 1, IsCompact C → ∃ r < 1, ∀ v ∈ C, ‖v‖ ≤ r := fun C hC hc => by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, one_pos, by simp⟩
    · obtain ⟨v, hv, h1⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖v‖, mem_ball_zero_iff.1 (hC hv), fun w hw => h1 hw⟩
  have hUc : IsPreconnected U := by rw [← hψ.image]; exact
    (convex_ball _ _).isPreconnected.image _ hψ.diff.continuousOn
  obtain ⟨φ', Θ', X'⟩ := hR _ (H.compact 0) (H.conn 0) (H.full 0) (H.nontriv 0)
  have UKc : IsPreconnected (U \ K 0) := conn_sdiff X' (H.compact 0).isClosed H.open' hUc (H.sub 0)
  have Lf : IsPreconnected Lᶜ := by
    have h1 := UKc.image χ (c1.continuousOn.mono sdiff_subset)
    obtain ⟨r, hr, h2⟩ := rad L (LM.trans MB) Lc
    have h3 := pre_union h1 hr fun v k1 k2 => ⟨ψ v, ⟨ψm (mem_ball_zero_iff.2 k2),
        fun h => absurd (h2 v ⟨_, h, c4 v (mem_ball_zero_iff.2 k2)⟩) (not_le.2 k1)⟩,
        c4 v (mem_ball_zero_iff.2 k2)⟩
    convert h3 using 1
    ext v; constructor
    · intro hv
      by_cases k : ‖v‖ < 1
      · exact .inl ⟨ψ v, ⟨ψm (mem_ball_zero_iff.2 k), fun h => hv ⟨_, h, c4 v (mem_ball_zero_iff.2
          k)⟩⟩, c4 v (mem_ball_zero_iff.2 k)⟩
      · exact .inr (not_lt.1 k)
    · rintro (⟨x, hx, rfl⟩ | hv) ⟨y, hy, e⟩
      · exact hx.2 (by rw [← χi (H.sub 0 hy) hx.1 e]; exact hy)
      · have := mem_ball_zero_iff.1 (c2 (H.sub 0 hy)); rw [e] at this; exact absurd this (not_lt.2
          hv)
  have Ln : L.Nontrivial := by
    obtain ⟨x, hx, y, hy, hne⟩ := H.nontriv 0
    exact ⟨χ x, ⟨x, hx, rfl⟩, χ y, ⟨y, hy, rfl⟩, fun e => hne (χi (H.sub 0 hx) (H.sub 0 hy) e)⟩
  obtain ⟨φ, Θ, X⟩ := hR L Lc ((H.conn 0).image χ (c1.continuousOn.mono (H.sub 0))) Lf Ln
  have Θ0 : ∀ w ∉ L, Θ w ≠ 0 := fun w hw => norm_pos_iff.1 (by linarith [X.Θ_norm w hw])
  have Θi : ∀ w ∉ L, (Θ w)⁻¹ ≠ 0 ∧ ‖(Θ w)⁻¹‖ < 1 ∧ φ (Θ w)⁻¹⁻¹ = w := fun w hw => ⟨inv_ne_zero (Θ0
      w hw), by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (X.Θ_norm w hw), by rw [inv_inv,
      X.φ_Θ w hw]⟩
  have Θc : ContinuousOn (fun w => (Θ w)⁻¹) Lᶜ := X.Θ_contOn.inv₀ Θ0
  -- the end
  obtain ⟨ρ, hρ, hfar⟩ := X.far isOpen_ball (LM.trans MB)
  set r := Real.exp (-ρ) with hrd
  have hr1 : r < 1 := by rw [hrd, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hr0 : 0 < r := Real.exp_pos _
  have near1 : ∀ v : ℂ, r < ‖v‖ → ‖v‖ < 1 → φ v⁻¹ ∈ ball (0 : ℂ) 1 := fun v k1 k2 => by
    have h0 : 0 < ‖v‖ := hr0.trans k1
    refine hfar _ (inv_gt (norm_pos_iff.1 h0) k2) ?_
    rw [norm_inv, inv_lt_comm₀ h0 (Real.exp_pos _), ← Real.exp_neg]; exact k1
  set N : Set ℂ := {v | ‖v‖ < 1 ∧ (v = 0 ∨ φ v⁻¹ ∉ ball (0 : ℂ) 1)} with hN
  set E : Set ℂ := {v | ‖v‖ < 1 ∧ (v = 0 ∨ φ v⁻¹ ∉ M)}ᶜ with hE
  have Eo : IsClosed E := (open_v X Mc).isClosed_compl
  have Nr : ∀ v ∈ N, ‖v‖ ≤ r := fun v ⟨h1, h2⟩ => by
    by_contra! h3
    rcases h2 with rfl | h2
    · rw [norm_zero] at h3; linarith
    · exact h2 (near1 v h3 h1)
  have Ncl : IsClosed N := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro v hv
    by_cases h1 : r < ‖v‖
    · filter_upwards [continuous_norm.continuousAt.eventually_const_lt h1] with w hw h2 using
        absurd (Nr w h2) (not_le.2 hw)
    · have h2 : ‖v‖ < 1 := (not_lt.1 h1).trans_lt hr1
      have h3 : v ≠ 0 := fun h => hv ⟨h2, .inl h⟩
      have h4 : φ v⁻¹ ∈ ball (0 : ℂ) 1 := by by_contra h; exact hv ⟨h2, .inr h⟩
      filter_upwards [(ext_cont X h3 h2).eventually_mem (isOpen_ball.mem_nhds h4),
          isOpen_ne.mem_nhds h3] with w k1 k2 k3
      exact (k3.2.resolve_left k2) k1
  have Nc : IsCompact N := Metric.isCompact_of_isClosed_isBounded Ncl (isBounded_closedBall.subset
      fun v hv => mem_closedBall_zero_iff.2 (Nr v hv))
  have N0 : (0 : ℂ) ∈ N := ⟨by simp, .inl rfl⟩
  have out : ∀ w : ℂ, 1 ≤ ‖w‖ → w ∉ L := fun w hw h => absurd (mem_ball_zero_iff.1 (MB (LM h)))
      (not_lt.2 hw)
  have Nim : ∀ w : ℂ, 1 ≤ ‖w‖ → (Θ w)⁻¹ ∈ N := fun w hw => ⟨(Θi w (out w hw)).2.1,
      .inr (by rw [(Θi w (out w hw)).2.2]; simpa using hw)⟩
  have Nconn : IsConnected N := by
    refine ⟨⟨0, N0⟩, ?_⟩
    have h2 := pre_out.image (fun w => (Θ w)⁻¹) (Θc.mono fun w hw => out w hw)
    refine h2.subset_closure ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩; exact Nim w hw
    · rintro v ⟨k1, k2⟩
      by_cases h0 : v = 0
      · subst h0
        have h3 : Tendsto (fun w => (Θ w)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
            tendsto_inv₀_cobounded.comp X.Θ_inf
        refine mem_closure_of_tendsto h3 ?_
        filter_upwards [Bornology.isBounded_def.1 (isBounded_ball (x := (0 : ℂ)) (r := 1))]
            with w hw
        exact ⟨w, by simpa using hw, rfl⟩
      · refine subset_closure ⟨φ v⁻¹, by simpa using k2.resolve_left h0, ?_⟩
        beta_reduce; rw [X.Θ_φ _ (inv_gt h0 k1), inv_inv]
  have Nn : N.Nontrivial := ⟨0, N0, (Θ 2)⁻¹, Nim 2 (by norm_num), (Θi 2 (out 2 (by
      norm_num))).1.symm⟩
  have UL : ∀ x ∈ U \ K 0, χ x ∉ L := fun x hx ⟨y, hy, e⟩
    => hx.2 (by rw [← χi (H.sub 0 hy) hx.1 e]; exact hy)
  let σ : ℂ → ℂ := fun x => (Θ (χ x))⁻¹
  let τ : ℂ → ℂ := fun v => ψ (φ v⁻¹)
  have σc : ContinuousOn σ (U \ K 0) := Θc.comp (c1.continuousOn.mono sdiff_subset) UL
  have τσ : ∀ x ∈ U \ K 0, τ (σ x) = x := fun x hx => by simp only [τ, σ]; rw [(Θi _ (UL x
      hx)).2.2, c3 x hx.1]
  have στ : ∀ v : ℂ, v ≠ 0 → ‖v‖ < 1 → φ v⁻¹ ∈ ball (0 : ℂ) 1 → σ (τ v) = v := fun v h0 h1 h2 =>
      by simp only [τ, σ]; rw [c4 _ h2, X.Θ_φ _ (inv_gt h0 h1), inv_inv]
  have τU : ∀ v : ℂ, v ≠ 0 → ‖v‖ < 1 → φ v⁻¹ ∈ ball (0 : ℂ) 1 → τ v ∈ U \ K 0 := fun v h0 h1 h2 =>
      ⟨ψm h2, fun h => X.φ_notMem _ (inv_gt h0 h1) ⟨_, h, c4 _ h2⟩⟩
  have Nf : IsPreconnected Nᶜ := by
    have h1 := UKc.image σ σc
    have key : ∀ v : ℂ, v ≠ 0 → ‖v‖ < 1 → φ v⁻¹ ∈ ball (0 : ℂ) 1 → v ∈ σ '' (U \ K 0) :=
        fun v h0 h1 h2 => ⟨τ v, τU v h0 h1 h2, στ v h0 h1 h2⟩
    have h3 := pre_union h1 hr1 fun v k1 k2 => key v (norm_pos_iff.1 (hr0.trans k1))
        k2 (near1 v k1 k2)
    convert h3 using 1
    ext v; constructor
    · intro hv
      by_cases k : ‖v‖ < 1
      · have h0 : v ≠ 0 := fun h => hv ⟨k, .inl h⟩
        exact .inl (key v h0 k (by by_contra h; exact hv ⟨k, .inr h⟩))
      · exact .inr (not_lt.1 k)
    · rintro (⟨x, hx, rfl⟩ | hv) ⟨k1, k2⟩
      · have h4 := Θi _ (UL x hx)
        refine (k2.resolve_left h4.1) ?_
        change φ (Θ (χ x))⁻¹⁻¹ ∈ _
        rw [h4.2.2]; exact c2 hx.1
      · exact absurd k1 (not_lt.2 hv)
  -- the surface
  have hY : ∀ v, v ∈ (N ∪ E)ᶜ ↔ v ≠ 0 ∧ ‖v‖ < 1 ∧ φ v⁻¹ ∈ ball (0 : ℂ) 1 ∧ φ v⁻¹ ∉ M := fun v => by
    rw [compl_union, hE, compl_compl]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h0 : v ≠ 0 := fun h => h1 ⟨h2, .inl h⟩
      exact ⟨h0, h2, by by_contra h; exact h1 ⟨h2, .inr h⟩, h3.resolve_left h0⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨fun h => (h.2.resolve_left h1) h3, h2, .inr h4⟩
  have τY : ∀ v ∈ (N ∪ E)ᶜ, τ v ∈ U \ ⋃ i, K i := fun v hv => by
    obtain ⟨h1, h2, h3, h4⟩ := (hY v).1 hv
    exact ⟨ψm h3, fun h => h4 ⟨_, h, c4 _ h3⟩⟩
  have YK : U \ (⋃ i, K i) ⊆ U \ K 0 := sdiff_subset_sdiff_right (subset_iUnion K 0)
  have σY : ∀ x ∈ U \ ⋃ i, K i, σ x ∈ (N ∪ E)ᶜ := fun x hx => by
    have h4 := Θi _ (UL x (YK hx))
    refine (hY _).2 ⟨h4.1, h4.2.1, ?_⟩
    change φ (Θ (χ x))⁻¹⁻¹ ∈ _ ∧ φ (Θ (χ x))⁻¹⁻¹ ∉ _
    rw [h4.2.2]; exact ⟨c2 hx.1, fun ⟨y, hy, e⟩ => hx.2 (by rw [← χi (hKU hy) hx.1 e]; exact hy)⟩
  have στY : ∀ v ∈ (N ∪ E)ᶜ, σ (τ v) = v := fun v hv => by
    obtain ⟨h1, h2, h3, -⟩ := (hY v).1 hv; exact στ v h1 h2 h3
  have τd : DifferentiableOn ℂ τ (N ∪ E)ᶜ := fun v hv => by
    obtain ⟨h1, h2, h3, -⟩ := (hY v).1 hv
    have k1 : DifferentiableAt ℂ φ v⁻¹ := X.φ_diff.differentiableAt ((isOpen_lt continuous_const
        continuous_norm).mem_nhds (inv_gt h1 h2))
    have k2 : DifferentiableAt ℂ ψ (φ v⁻¹) := hψ.diff.differentiableAt (isOpen_ball.mem_nhds h3)
    exact (k2.comp v (k1.comp v (differentiableAt_inv h1))).differentiableWithinAt
  have hYe : (N ∪ E)ᶜ = σ '' (U \ ⋃ i, K i) := by
    ext v; exact ⟨fun hv => ⟨τ v, τY v hv, στY v hv⟩, by rintro ⟨x, hx, rfl⟩; exact σY x hx⟩
  have hne : (U \ ⋃ i, K i).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    have h1 : U = ⋃ i, K i := h.antisymm hKU
    have h2 : U = univ := IsClopen.eq_univ ⟨by rw [h1]; exact H.closed, H.open'⟩ ((H.conn
        0).nonempty.mono (H.sub 0))
    exact noncompact_univ ℂ (by rw [← h2, h1]; exact hKc)
  have hYc : IsConnected (N ∪ E)ᶜ := by rw [hYe]; exact ⟨hne.image _, (H.preconn hR).image _
      (σc.mono YK)⟩
  have hNE : Disjoint N E := disjoint_left.2 fun v ⟨h1, h2⟩ h3 => h3 ⟨h1, h2.imp_right fun h h' =>
      h (MB h')⟩
  obtain ⟨φ₁, Θ₁, X₁⟩ := hR N Nc Nconn Nf Nn
  obtain ⟨Q, h, A⟩ := exists_AC hU X₁ Nc Nn Eo hNE hYc (isBounded_ball.subset fun v hv =>
      mem_ball_zero_iff.2 ((hY v).1 hv).2.1)
  have hYo : IsOpen (N ∪ E)ᶜ := (Ncl.union Eo).isOpen_compl
  have hd : Disjoint N (N ∪ E)ᶜ := disjoint_left.2 fun v hv h => h (.inl hv)
  refine ⟨h, fun z => τ (Q z), A.h_pos, τd.comp A.diff A.maps, fun z hz => by simp only [A.period
      z hz], ⟨fun z hz => τY _ (A.maps hz), ?_⟩, fun z hz w hw e => ?_, fun C hC hCc => ?_⟩
  · let g : ((N ∪ E)ᶜ : Set ℂ) ≃ₜ (U \ ⋃ i, K i : Set ℂ) :=
      { toFun := fun v => ⟨τ v, τY v v.property⟩
        invFun := fun x => ⟨σ x, σY x x.property⟩
        left_inv := fun v => Subtype.ext (στY v v.property)
        right_inv := fun x => Subtype.ext (τσ x (YK x.property))
        continuous_toFun := (τd.continuousOn.comp_continuous continuous_subtypeVal fun v =>
            v.property).subtype_mk _
        continuous_invFun := ((σc.mono YK).comp_continuous continuous_subtypeVal fun v =>
            v.property).subtype_mk _ }
    exact (A.covering hYo).homeomorph_comp g
  · have hs : S (h / 2) ⊆ S h := S_mono (by linarith [A.h_pos])
    refine (A.collar Nc Nconn hd).inj z hz w hw ?_
    rw [← στY _ (A.maps (hs hz)), ← στY _ (A.maps (hs hw))]; exact congrArg σ e
  · have hCc' : IsCompact (χ '' C) := hCc.image_of_continuousOn (c1.continuousOn.mono hC)
    obtain ⟨ε, e1, e2⟩ := A.low _ (open_v X hCc') fun v ⟨h1, h2⟩ => ⟨h1, h2.imp_right fun h ⟨x,
        hx, e⟩ => h (by rw [← e]; exact c2 (hC hx))⟩
    refine ⟨ε, e1, fun z hz hz' hzC => ?_⟩
    obtain ⟨h1, -, h3, -⟩ := (hY _).1 (A.maps hz)
    exact ((e2 z hz hz').2.resolve_left h1) ⟨_, hzC, c4 _ h3⟩

/-! ## Normalization of the metric -/

end MLC.CanonProof
