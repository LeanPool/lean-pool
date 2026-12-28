/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AnnulA
public import LeanPool.MandelbrotLocalConnectivity.LemmaA2

/-! # Riemann maps of the components of `{|P| < L}`

`lemniscateRiemann`: `LemniscateRiemann` follows from the Riemann mapping theorem and the maximum
principle, so it is not a separate hypothesis.
-/

public section

open Set Filter Topology Metric Complex Polynomial

namespace MLC
open MLC.Annul

lemma frontier_comp_subset {K : Set ℂ} (hK : IsClosed K) (x : ℂ) :
    frontier (connectedComponentIn Kᶜ x) ⊆ K :=
  by
  intro w hw
  by_contra h
  have ho := hK.isOpen_compl.connectedComponentIn (x := x)
  obtain ⟨v, hv1, hv2⟩ :=
    mem_closure_iff_nhds.1 (frontier_subset_closure hw) _
      (hK.isOpen_compl.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn (show w ∈ Kᶜ from h)))
  have h1 : connectedComponentIn Kᶜ w = connectedComponentIn Kᶜ x :=
    (connectedComponentIn_eq hv1).trans (connectedComponentIn_eq hv2).symm
  rw [ho.frontier_eq] at hw
  exact hw.2 (h1 ▸ mem_connectedComponentIn (show w ∈ Kᶜ from h))

theorem lemniscateRiemann (hRM : Ident.RiemannMapping) : LemniscateRiemann :=
  by
  intro P hP L x y hy
  set S : Set ℂ := {c | ‖P.eval c‖ < L} with hS
  have hc : Continuous fun z => P.eval z := P.continuous
  have hSo : IsOpen S := isOpen_lt hc.norm continuous_const
  have hne : connectedComponentIn S x ≠ univ := fun h =>
    by
    have hd : (P - C (L : ℂ)).degree ≠ 0 := by
      rw [degree_sub_C (natDegree_pos_iff_degree_pos.1 hP)];
      exact (natDegree_pos_iff_degree_pos.1 hP).ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hd
    have h1 : P.eval z = L := by simpa [IsRoot, sub_eq_zero] using hz
    have h2 : z ∈ S := connectedComponentIn_subset S x (h ▸ mem_univ z)
    rw [hS, mem_ofPred_eq, h1, norm_real, Real.norm_eq_abs] at h2
    exact absurd h2 (not_lt.2 (le_abs_self L))
  have hull :
    ∀ K ⊆ connectedComponentIn S x,
      IsCompact K →
        ∀ u ∉ K,
          Bornology.IsBounded (connectedComponentIn Kᶜ u) → u ∈ connectedComponentIn S x :=
    by
    intro K hKU hK u hu hb
    set D := connectedComponentIn Kᶜ u with hD
    have huD : u ∈ D := mem_connectedComponentIn hu
    have hfr : frontier D ⊆ K := frontier_comp_subset hK.isClosed u
    have hDn : D ≠ univ := fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)
    obtain ⟨v, hv⟩ : (frontier D).Nonempty := nonempty_frontier_iff.2 ⟨⟨u, huD⟩, hDn⟩
    obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn ⟨v, hfr hv⟩ hc.norm.continuousOn
    have hmL : ‖P.eval m‖ < L := connectedComponentIn_subset S x (hKU hm)
    have hle : closure D ⊆ S := fun z hz =>
      (Complex.norm_le_of_forall_mem_frontier_norm_le hb P.differentiable.diffContOnCl
            (fun w hw => hmax (hfr hw)) hz).trans_lt
        hmL
    have hcl : IsPreconnected (closure D) := isPreconnected_connectedComponentIn.closure
    have h1 := hcl.subset_connectedComponentIn (frontier_subset_closure hv) hle
    rw [← connectedComponentIn_eq (hKU (hfr hv))] at h1
    exact h1 (subset_closure huD)
  obtain ⟨ψ, χ, h1, h2, -, h4, h5, h6, h7⟩ :=
    hRM _ hSo.connectedComponentIn isPreconnected_connectedComponentIn hne hull y hy
  exact
    ⟨ψ, h1, fun a ha b hb h => by rw [← h5 a ha, h, h5 b hb],
      Subset.antisymm (image_subset_iff.2 h2) fun z hz => ⟨χ z, h4 hz, h6 z hz⟩, h7⟩

lemma shift_cobounded (a : ℂ) :
    Tendsto (fun z : ℂ => z + a) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) :=
  by
  refine
    tendsto_norm_atTop_iff_cobounded.1
      (tendsto_atTop_mono (f := fun z : ℂ => ‖z‖ + -‖a‖) (fun z => ?_)
        (tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop))
  have := norm_sub_le (z + a) a
  rw [add_sub_cancel_right] at this; linarith

/--
**The Riemann mapping theorem for the complement of a full continuum** follows from
`Ident.RiemannMapping` by the inversion `z ↦ 1/(z - k)`, `k ∈ K`.
-/
theorem extRiemann (hRM : Ident.RiemannMapping) : ExtRiemann :=
  by
  intro K hK hKc hKf hKn
  obtain ⟨k, hk, k', hk', hkk⟩ := hKn
  set U : Set ℂ := {v | v = 0 ∨ k + v⁻¹ ∉ K} with hU
  have h0U : (0 : ℂ) ∈ U := .inl rfl
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  have hinf : Tendsto (fun v : ℂ => k + v⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
    by
    have := (shift_cobounded k).comp (tendsto_inv₀_nhdsNE_zero (α := ℂ))
    simpa [Function.comp_def, add_comm] using this
  have hKco : ∀ᶠ z in Bornology.cobounded ℂ, z ∉ K :=
    Bornology.isBounded_def.1 hK.isBounded
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    by_cases h : v = 0
    · subst h
      have := eventually_nhdsWithin_iff.1 (hinf.eventually hKco)
      filter_upwards [this] with v hv
      by_cases h : v = 0
      · exact .inl h
      · exact .inr (hv h)
    · have h1 : k + v⁻¹ ∈ Kᶜ := hv.resolve_left h
      have h2 : ContinuousAt (fun v : ℂ => k + v⁻¹) v :=
        continuousAt_const.add (continuousAt_inv₀ h)
      filter_upwards [h2.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds h1)] with v
        hv using .inr hv
  have hne0 : ∀ z ∉ K, z - k ≠ 0 := fun z hz h =>
    hz (by rw [sub_eq_zero.1 h]; exact hk)
  have hUim : ∀ z ∉ K, (z - k)⁻¹ ∈ U := fun z hz =>
    .inr (by rw [inv_inv, add_sub_cancel]; exact hz)
  have hUp : IsPreconnected U :=
    by
    have h1 : IsPreconnected ((fun z => (z - k)⁻¹) '' Kᶜ) :=
      hKf.image _ fun z hz =>
        ((continuousAt_id.sub continuousAt_const).inv₀ (hne0 z hz)).continuousWithinAt
    refine h1.subset_closure ?_ fun v hv => ?_
    · rintro _ ⟨z, hz, rfl⟩; exact hUim z hz
    · by_cases h : v = 0
      · subst h
        have h2 : Tendsto (fun z : ℂ => (z - k)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
          by
          have := (tendsto_inv₀_cobounded (α := ℂ)).comp (shift_cobounded (-k))
          simpa [Function.comp_def, sub_eq_add_neg] using this
        exact mem_closure_of_tendsto h2 (hKco.mono fun z hz => ⟨z, hz, rfl⟩)
      · exact subset_closure ⟨_, hv.resolve_left h, by simp⟩
  have hUn : U ≠ univ := fun h =>
    by
    have h1 : (k' - k)⁻¹ ∈ U := h ▸ mem_univ _
    rcases h1 with h1 | h1
    · exact hkk (sub_eq_zero.1 (inv_eq_zero.1 h1)).symm
    · rw [inv_inv, add_sub_cancel] at h1; exact h1 hk'
  have hull :
    ∀ L ⊆ U,
      IsCompact L →
        ∀ x ∉ L, Bornology.IsBounded (connectedComponentIn Lᶜ x) → x ∈ U :=
    by
    intro L hLU hL x hx hb
    by_contra hxU
    have hx0 : x ≠ 0 := fun h => hxU (.inl h)
    have hxK : k + x⁻¹ ∈ K := by by_contra h; exact hxU (.inr h)
    set D := connectedComponentIn Lᶜ x with hD
    have hDo : IsOpen D := hL.isClosed.isOpen_compl.connectedComponentIn
    have hEo : IsOpen (Lᶜ \ D) :=
      by
      rw [isOpen_iff_mem_nhds]
      intro v hv
      filter_upwards [hL.isClosed.isOpen_compl.connectedComponentIn.mem_nhds
          (mem_connectedComponentIn hv.1)] with
        u hu
      refine ⟨connectedComponentIn_subset _ _ hu, fun h => hv.2 ?_⟩
      have h1 : connectedComponentIn Lᶜ v = D :=
        (connectedComponentIn_eq hu).trans (connectedComponentIn_eq h).symm
      rw [← h1]; exact mem_connectedComponentIn hv.1
    have hg : ∀ z, z ≠ k → ContinuousAt (fun z : ℂ => (z - k)⁻¹) z := fun z hz =>
      (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hz)
    set A : Set ℂ := {z | z ≠ k ∧ (z - k)⁻¹ ∈ D} with hA
    set B : Set ℂ := {z | z = k ∨ (z - k)⁻¹ ∈ Lᶜ \ D} ∩ {z | z ∉ A} with hB
    have hAo : IsOpen A :=
      isOpen_iff_mem_nhds.2 fun z hz => by
        filter_upwards [isOpen_ne.mem_nhds hz.1,
          (hg z hz.1).eventually_mem (hDo.mem_nhds hz.2)] with u h1 h2 using ⟨h1, h2⟩
    have hBo : IsOpen B :=
      isOpen_iff_mem_nhds.2 fun z hz =>
        by
        by_cases h : z = k
        · subst h
          have h1 :
            Tendsto (fun u : ℂ => (u - z)⁻¹) (𝓝[≠] z) (Bornology.cobounded ℂ) :=
            by
            refine
              tendsto_inv₀_nhdsNE_zero.comp
                (tendsto_nhdsWithin_iff.2
                  ⟨?_, eventually_nhdsWithin_of_forall fun u hu => sub_ne_zero.2 hu⟩)
            have : Tendsto (fun u : ℂ => u - z) (𝓝 z) (𝓝 (z - z)) :=
              (continuous_id.sub continuous_const).tendsto z
            rw [sub_self] at this
            exact this.mono_left nhdsWithin_le_nhds
          have h2 :=
            eventually_nhdsWithin_iff.1
              (h1.eventually
                (show ∀ᶠ z in Bornology.cobounded ℂ, z ∉ D ∪ L from
                  Bornology.isBounded_def.1 (hb.union hL.isBounded)))
          filter_upwards [h2] with u hu
          by_cases h : u = z
          · exact ⟨.inl h, fun h' => h'.1 h⟩
          · have := hu h
            rw [mem_union, not_or] at this
            exact ⟨.inr ⟨this.2, this.1⟩, fun h' => this.1 h'.2⟩
        · have h1 := hz.1.resolve_left h
          filter_upwards [isOpen_ne.mem_nhds h,
            (hg z h).eventually_mem (hEo.mem_nhds h1)] with u h2 h3 using
            ⟨.inr h3, fun h' => h3.2 h'.2⟩
    have hcov : K ⊆ A ∪ B := fun z hz =>
      by
      by_cases h : z ∈ A
      · exact .inl h
      · refine .inr ⟨?_, h⟩
        by_cases h1 : z = k
        · exact .inl h1
        · refine .inr ⟨fun h2 => ?_, fun h2 => h ⟨h1, h2⟩⟩
          rcases hLU h2 with h3 | h3
          · exact h1 (sub_eq_zero.1 (inv_eq_zero.1 h3))
          · rw [inv_inv, add_sub_cancel] at h3; exact h3 hz
    obtain ⟨z, -, hz1, hz2⟩ :=
      hKc.isPreconnected A B hAo hBo hcov
        ⟨_, hxK, fun h => hx0 (by simpa using h), by
          rw [add_sub_cancel_left, inv_inv]; exact mem_connectedComponentIn hx⟩
        ⟨k, hk, .inl rfl, fun h => h.1 rfl⟩
    exact hz2.2 hz1
  obtain ⟨ψ, χ, h1, h2, h3, h4, h5, h6, h7⟩ := hRM U hUo hUp hUn hull 0 h0U
  have hχ0 : χ 0 = 0 := by have := h5 0 (mem_ball_self one_pos); rwa [h7] at this
  have hin : ∀ w : ℂ, 1 < ‖w‖ → w⁻¹ ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hw
  have hψ0 : ∀ w : ℂ, 1 < ‖w‖ → ψ w⁻¹ ≠ 0 := fun w hw h =>
    by
    have h8 := h5 _ (hin w hw)
    rw [h, hχ0] at h8
    have : w = 0 := inv_eq_zero.1 h8.symm
    rw [this, norm_zero] at hw; linarith
  have hχ1 : ∀ v ∈ U, v ≠ 0 → χ v ≠ 0 := fun v hv hv0 h =>
    hv0 (by rw [← h6 v hv, h, h7])
  have hψc : ContinuousAt ψ 0 :=
    (h1.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
  have hχc : ContinuousAt χ 0 := (h3.differentiableAt (hUo.mem_nhds h0U)).continuousAt
  refine
    ⟨fun w => k + (ψ w⁻¹)⁻¹, fun u => (χ (u - k)⁻¹)⁻¹, fun w hw => ?_, fun w hw => ?_,
      ?_, ?_, fun u hu => ?_, fun w hw => ?_, fun u hu => ?_⟩
  · have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
    have h8 : DifferentiableAt ℂ (fun w => ψ w⁻¹) w :=
      DifferentiableAt.comp (g := ψ) w
        (h1.differentiableAt (isOpen_ball.mem_nhds (hin w hw)))
        (differentiableAt_inv hw0)
    exact ((h8.inv (hψ0 w hw)).const_add k).differentiableWithinAt
  · exact (h2 (hin w hw)).resolve_left (hψ0 w hw)
  · refine hinf.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := hψc.tendsto.comp (tendsto_inv₀_cobounded (α := ℂ)); rwa [h7] at this
    · filter_upwards [tendsto_norm_cobounded_atTop.eventually
          (eventually_gt_atTop 1)] with
        w hw using hψ0 w hw
  · have h8 : Tendsto (fun z : ℂ => (z - k)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
      by
      have := (tendsto_inv₀_cobounded (α := ℂ)).comp (shift_cobounded (-k))
      simpa [Function.comp_def, sub_eq_add_neg] using this
    refine tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := hχc.tendsto.comp h8; rwa [hχ0] at this
    · filter_upwards [hKco] with z hz using
        hχ1 _ (hUim z hz) (inv_ne_zero (hne0 z hz))
  · have h8 := h4 (hUim u hu)
    rw [norm_inv]
    exact
      (one_lt_inv₀ (norm_pos_iff.2 (hχ1 _ (hUim u hu) (inv_ne_zero (hne0 u hu))))).2
        (mem_ball_zero_iff.1 h8)
  · simp only [add_sub_cancel_left, inv_inv, h5 _ (hin w hw)]
  · simp only [inv_inv, h6 _ (hUim u hu), add_sub_cancel]

end MLC
