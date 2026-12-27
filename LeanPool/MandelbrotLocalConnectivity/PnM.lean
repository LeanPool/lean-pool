/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RectFactA
public import LeanPool.MandelbrotLocalConnectivity.NcH

/-!
# Homeomorphisms of a disk onto the plane: extension and lift

`notes-review/AL-blueprint-B.md`, T14 (the markings of a tower for `J > 0`), part 1. No isotopy is
used.

* `Ho U Θ`: `Θ` is a homeomorphism of the open set `U` onto the plane.
* `plane_ext`: an embedding of a neighborhood of a full continuum `Q` agrees near `Q` with a
  homeomorphism of the plane (Schoenflies for the boundary of a disk around `Q` and for its image,
  and Alexander's cone outside). `ho_ext`: the same
  for a disk `U` in place of the plane.
* `ho_lift`: a proper open map `F : U' → U` of degree two is lifted by a homeomorphism `Θ'` of
  `U'` with `Θ'² + d = Θ ∘ F`, if a branch `B` is given near one connected set through the
  critical point; `Θ' = B` near this set.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

namespace MLC.Pn
open MLC.CanonProof MLC.Annul MLC.AlignM

/-- `Θ` is a homeomorphism of the open set `U` onto the plane -/
structure Ho (U : Set ℂ) (Θ : ℂ → ℂ) : Prop where
  ou : IsOpen U
  cont : ContinuousOn Θ U
  inj : InjOn Θ U
  opn : ∀ O ⊆ U, IsOpen O → IsOpen (Θ '' O)
  sur : Θ '' U = univ

namespace Ho
variable {U : Set ℂ} {Θ : ℂ → ℂ} (M : Ho U Θ)
include M

/-- the inverse -/
theorem exists_inv :
    ∃ Λ : ℂ → ℂ, Continuous Λ ∧ (∀ w, Λ w ∈ U ∧ Θ (Λ w) = w) ∧ ∀ u ∈ U, Λ (Θ u) = u :=
  by
  have h1 : ∀ w, w ∈ Θ '' U := fun w => by rw [M.sur]; trivial
  choose Λ h2 h3 using h1
  have h4 : ∀ u ∈ U, Λ (Θ u) = u := fun u hu => M.inj (h2 _) hu (h3 _)
  refine ⟨Λ, continuous_def.2 fun O hO => ?_, fun w => ⟨h2 w, h3 w⟩, h4⟩
  have : Λ ⁻¹' O = Θ '' (U ∩ O) := by
    ext w
    refine ⟨fun h => ⟨Λ w, ⟨h2 w, h⟩, h3 w⟩, ?_⟩
    rintro ⟨u, ⟨h5, h6⟩, rfl⟩
    rw [mem_preimage, h4 u h5]
    exact h6
  rw [this]; exact M.opn _ inter_subset_left (M.ou.inter hO)

lemma comp (H : ℂ ≃ₜ ℂ) : Ho U (H ∘ Θ) where
  ou := M.ou
  cont := H.continuous.comp_continuousOn M.cont
  inj := H.injective.comp_injOn M.inj
  opn := fun O hO ho => by rw [image_comp]; exact H.isOpenMap _ (M.opn O hO ho)
  sur := by rw [image_comp, M.sur, image_univ, H.surjective.range_eq]
end Ho

/-- a disk is homeomorphic to the plane -/
theorem ho_unif {U : Set ℂ} (h : ∃ ψ a, Unif ψ U a) : ∃ Ω, Ho U Ω :=
  by
  obtain ⟨ψ, a, H⟩ := h
  have hU := PlanarPairs.isOpen_of_unif ⟨_, _, H⟩
  set e := OpenPartialHomeomorph.univUnitBall (E := ℂ) with he
  have hs : e.source = univ := rfl
  have ht : e.target = ball 0 1 := rfl
  have hin : ∀ z ∈ ball (0 : ℂ) 1, invFunOn ψ (ball 0 1) (ψ z) = z := fun z hz =>
    H.inj.leftInvOn_invFunOn hz
  have hin' :
    ∀ u ∈ U, invFunOn ψ (ball 0 1) u ∈ ball (0 : ℂ) 1 ∧ ψ (invFunOn ψ (ball 0 1) u) = u :=
    fun u hu => by rw [← H.image] at hu; exact ⟨invFunOn_mem hu, invFunOn_eq hu⟩
  have op : ∀ O ⊆ ball (0 : ℂ) 1, IsOpen O → IsOpen (ψ '' O) := fun O hO ho =>
    Short.isOpen_image ho (H.diff.mono hO) (H.inj.mono hO)
  have ci : ContinuousOn (invFunOn ψ (ball 0 1)) U :=
    by
    refine (continuousOn_open_iff hU).2 fun O hO => ?_
    have : U ∩ invFunOn ψ (ball 0 1) ⁻¹' O = ψ '' (ball 0 1 ∩ O) :=
      by
      ext u; constructor
      · rintro ⟨h1, h2⟩; exact ⟨_, ⟨(hin' u h1).1, h2⟩, (hin' u h1).2⟩
      · rintro ⟨z, ⟨h1, h2⟩, rfl⟩;
        exact ⟨H.image ▸ mem_image_of_mem ψ h1, by rw [mem_preimage, hin z h1]; exact h2⟩
    rw [this]; exact op _ inter_subset_left (isOpen_ball.inter hO)
  refine
    ⟨fun u => e.symm (invFunOn ψ (ball 0 1) u), hU,
      e.continuousOn_symm.comp ci fun u hu => (hin' u hu).1, fun u hu v hv h => ?_,
      fun O hO ho => ?_, eq_univ_of_forall fun w => ?_⟩
  · have h1 := e.symm.injOn (hin' u hu).1 (hin' v hv).1 h
    rw [← (hin' u hu).2, h1, (hin' v hv).2]
  · have h1 : IsOpen (invFunOn ψ (ball 0 1) '' O) :=
      by
      have : invFunOn ψ (ball 0 1) '' O = ball 0 1 ∩ ψ ⁻¹' O :=
        by
        ext z; constructor
        · rintro ⟨u, hu, rfl⟩;
          exact ⟨(hin' u (hO hu)).1, by rw [mem_preimage, (hin' u (hO hu)).2]; exact hu⟩
        · rintro ⟨h1, h2⟩; exact ⟨ψ z, h2, hin z h1⟩
      rw [this]; exact H.diff.continuousOn.isOpen_inter_preimage isOpen_ball ho
    rw [← image_image e.symm]
    exact
      e.symm.isOpen_image_of_subset_source h1
        (by rintro _ ⟨u, hu, rfl⟩; exact (hin' u (hO hu)).1)
  · have h1 : e w ∈ ball (0 : ℂ) 1 := e.map_source (hs ▸ mem_univ w)
    exact ⟨ψ (e w), H.image ▸ mem_image_of_mem ψ h1,
      by dsimp only; rw [hin _ h1]; exact e.left_inv (hs ▸ mem_univ w)⟩

/-! ## 1. The extension -/

/-- a full continuum has small Jordan domains around it -/
theorem exists_jd {Q V : Set ℂ} (hQ : IsCompact Q) (hc : IsConnected Q)
    (hf : IsPreconnected Qᶜ) (hn : Q.Nontrivial) (hV : IsOpen V) (hQV : Q ⊆ V) :
    ∃ D, JordanDomain D ∧ Q ⊆ interior D ∧ D ⊆ V :=
  by
  obtain ⟨φ, Θ, X⟩ := extRiemann Nc.rm Q hQ hc hf hn
  obtain ⟨ρ, hρ, far⟩ := X.far hV hQV
  set r := Real.exp (ρ / 2) with hr
  have r1 : 1 < r := Real.one_lt_exp_iff.2 (half_pos hρ)
  have r2 : r < Real.exp ρ := Real.exp_lt_exp.2 (by linarith)
  set D : Set ℂ := {u | u ∈ Q ∨ ‖Θ u‖ ≤ r} with hD
  set D' : Set ℂ := {u | u ∈ Q ∨ ‖Θ u‖ < r} with hD'
  have hDV : D ⊆ V := fun u hu => by
    by_cases hQu : u ∈ Q
    · exact hQV hQu
    · rw [← X.φ_Θ u hQu]; exact far _ (X.Θ_norm u hQu) ((hu.resolve_left hQu).trans_lt r2)
  have o1 : IsOpen Dᶜ :=
    isOpen_iff_mem_nhds.2 fun u hu =>
      by
      have hu : u ∉ Q ∧ r < ‖Θ u‖ := by simpa [hD] using hu
      filter_upwards [hQ.isClosed.isOpen_compl.mem_nhds hu.1,
        (X.Θ_cont hu.1).norm.eventually_const_lt hu.2] with v h1 h2 h3
      exact h3.elim h1 fun h => absurd h (not_le.2 h2)
  have o2 : IsOpen D' :=
    isOpen_iff_mem_nhds.2 fun u hu =>
      by
      by_cases hQu : u ∈ Q
      · filter_upwards [X.near hQu (sub_pos.2 r1)] with v hv
        by_cases h : v ∈ Q
        exacts [.inl h, .inr (by have := hv h; linarith)]
      · filter_upwards [(X.Θ_cont hQu).norm.eventually_lt_const (hu.resolve_left hQu)] with
          v hv using .inr hv
  have hD'D : D' ⊆ D := fun u hu => hu.imp id le_of_lt
  have hi : D' ⊆ interior D := interior_maximal hD'D o2
  have hb : IsCompact D :=
    by
    refine isCompact_of_isClosed_isBounded ⟨o1⟩ ?_
    obtain ⟨B, hB⟩ := X.bdd (Real.exp ρ)
    refine
      (hQ.isBounded.union (isBounded_closedBall (x := (0 : ℂ)) (r := B))).subset fun u hu =>
        ?_
    by_cases hQu : u ∈ Q
    · exact .inl hQu
    · exact .inr (by
            rw [mem_closedBall_zero_iff, ← X.φ_Θ u hQu]
            exact hB _ (X.Θ_norm u hQu) ((hu.resolve_left hQu).trans_lt r2))
  obtain ⟨x, hx⟩ := hc.nonempty
  have hv : ∀ t : ℝ, ‖(r : ℂ) * exp ((2 * Real.pi * t : ℝ) * I)‖ = r := fun t => by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hv1 : ∀ t : ℝ, (r : ℂ) * exp ((2 * Real.pi * t : ℝ) * I) ∈ {w : ℂ | 1 < ‖w‖} :=
    fun t => by rw [mem_ofPred_eq, hv]; exact r1
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  refine
    ⟨D,
      ⟨hb, ⟨x, hi (.inl hx)⟩, fun t => φ (r * exp ((2 * Real.pi * t : ℝ) * I)), ?_, ?_,
        fun t ht t' ht' h => ?_, ?_⟩,
      fun u hu => hi (.inl hu), hDV⟩
  · exact X.φ_diff.continuousOn.comp (by fun_prop) fun t _ => hv1 t
  · have : exp ((2 * Real.pi * (1 : ℝ) : ℝ) * I) = exp ((2 * Real.pi * (0 : ℝ) : ℝ) * I) :=
      by push_cast; simp
    exact congrArg (fun x => φ (r * x)) this.symm
  · have h1 := X.inj (hv1 t) (hv1 t') h
    have h2 := mul_left_cancel₀ hr0 h1
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2
    have h3 : 2 * Real.pi * t = 2 * Real.pi * t' + n * (2 * Real.pi) := by
      have := congrArg Complex.im hn; simpa using this
    have hp := Real.two_pi_pos
    have h4 : t = t' + n :=
      by
      have : 2 * Real.pi * (t - t' - n) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hp.ne'
      linarith
    have h5 : n = 0 :=
      by
      have a1 : (n : ℝ) < 1 := by linarith [ht.2, ht'.1]
      have a2 : (-1 : ℝ) < n := by linarith [ht.1, ht'.2]
      have b1 : n < 1 := by exact_mod_cast a1
      have b2 : -1 < n := by exact_mod_cast a2
      omega
    rw [h4, h5]; simp
  · refine Subset.antisymm (fun u hu => ?_) ?_
    · rw [(⟨o1⟩ : IsClosed D).frontier_eq] at hu
      have h1 : u ∉ D' := fun h => hu.2 (hi h)
      have h2 : u ∉ Q := fun h => h1 (.inl h)
      have h3 : ‖Θ u‖ = r :=
        le_antisymm (hu.1.resolve_left h2) (not_lt.1 fun h => h1 (.inr h))
      obtain ⟨t, ht, e⟩ : ∃ t ∈ Icc (0 : ℝ) 1, Θ u = r * exp ((2 * Real.pi * t : ℝ) * I) :=
        by
        have hp := Real.two_pi_pos
        obtain ⟨n, hn⟩ : ∃ n : ℤ, (Θ u).arg / (2 * Real.pi) + n ∈ Icc (0 : ℝ) 1 :=
          ⟨-⌊(Θ u).arg / (2 * Real.pi)⌋, by
            constructor
            · push_cast
              linarith [Int.floor_le ((Θ u).arg / (2 * Real.pi))]
            · push_cast
              linarith [Int.lt_floor_add_one ((Θ u).arg / (2 * Real.pi))]⟩
        refine ⟨_, hn, ?_⟩
        have h4 :
          ((2 * Real.pi * ((Θ u).arg / (2 * Real.pi) + n) : ℝ) : ℂ) * I =
            (Θ u).arg * I + n * (2 * Real.pi * I) :=
          by
          have :
            2 * Real.pi * ((Θ u).arg / (2 * Real.pi) + n) = (Θ u).arg + n * (2 * Real.pi) :=
            by field_simp
          rw [this]; push_cast; ring
        rw [h4, exp_add, exp_int_mul_two_pi_mul_I, mul_one, ← h3]
        exact (norm_mul_exp_arg_mul_I _).symm
      exact ⟨t, ht, by dsimp only; rw [← e, X.φ_Θ u h2]⟩
    · rintro _ ⟨t, -, rfl⟩
      dsimp only
      set w := (r : ℂ) * exp ((2 * Real.pi * t : ℝ) * I) with hw
      have w1 : 1 < ‖w‖ := by rw [hv]; exact r1
      rw [frontier_eq_closure_inter_closure]
      refine ⟨subset_closure (.inr (by rw [X.Θ_φ w w1, hv])), ?_⟩
      have h1 : Tendsto (fun s : ℝ => φ (s * w)) (𝓝[>] 1) (𝓝 (φ w)) :=
        by
        have h2 : ContinuousAt (fun s : ℝ => (s : ℂ) * w) 1 := by fun_prop
        have h3 : ContinuousAt φ (((1 : ℝ) : ℂ) * w) := by
          rw [ofReal_one, one_mul]
          exact X.φ_diff.continuousOn.continuousAt (Ext.isOpen_ext.mem_nhds w1)
        have h4 := (ContinuousAt.comp (f := fun s : ℝ => (s : ℂ) * w) h3 h2).tendsto
        simp only [comp_def, ofReal_one, one_mul] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs : 1 < s := hs
      have h5 : ‖(s : ℂ) * w‖ = s * r := by
        rw [norm_mul, hv, norm_real, Real.norm_of_nonneg (by linarith)]
      have h6 : r < s * r := by nlinarith
      have h7 : 1 < ‖(s : ℂ) * w‖ := by rw [h5]; linarith
      rintro (h | h)
      · exact X.φ_notMem _ h7 h
      · rw [X.Θ_φ _ h7, h5] at h; linarith

/--
**An embedding of a neighborhood of a full continuum agrees near it with a homeomorphism of the
plane.**
-/
theorem plane_ext {Q V : Set ℂ} (hQ : IsCompact Q) (hc : IsConnected Q)
    (hf : IsPreconnected Qᶜ) (hn : Q.Nontrivial) (hV : IsOpen V) (hQV : Q ⊆ V) {Θ₀ : ℂ → ℂ}
    (c0 : ContinuousOn Θ₀ V) (i0 : InjOn Θ₀ V) (op : ∀ O ⊆ V, IsOpen O → IsOpen (Θ₀ '' O)) :
    ∃ (H : ℂ ≃ₜ ℂ) (O : Set ℂ), IsOpen O ∧ Q ⊆ O ∧ O ⊆ V ∧ EqOn H Θ₀ O :=
  by
  obtain ⟨D, hJ, hQD, hDV⟩ := exists_jd hQ hc hf hn hV hQV
  have hint : interior (Θ₀ '' D) = Θ₀ '' interior D :=
    by
    refine
      Subset.antisymm (fun w hw => ?_)
        (interior_maximal (image_mono interior_subset)
          (op _ (interior_subset.trans hDV) isOpen_interior))
    obtain ⟨u, hu, rfl⟩ := interior_subset hw
    refine
      ⟨u,
        mem_interior.2
          ⟨V ∩ Θ₀ ⁻¹' interior (Θ₀ '' D), ?_, c0.isOpen_inter_preimage hV isOpen_interior,
            hDV hu, hw⟩,
        rfl⟩
    rintro v ⟨v1, v2⟩
    obtain ⟨v', h1, h2⟩ := interior_subset v2
    exact i0 (hDV h1) v1 h2 ▸ h1
  have hJ' : JordanDomain (Θ₀ '' D) :=
    by
    obtain ⟨h1, h2, J, j1, j2, j3, j4⟩ := hJ
    have hJD : J '' Icc 0 1 ⊆ D := j4 ▸ h1.isClosed.frontier_subset
    refine
      ⟨h1.image_of_continuousOn (c0.mono hDV), hint ▸ h2.image _, Θ₀ ∘ J,
        c0.comp j1 fun t ht => hDV (hJD (mem_image_of_mem J ht)), congrArg Θ₀ j2,
        i0.comp j3 fun t ht => hDV (hJD (mem_image_of_mem J (Ico_subset_Icc_self ht))), ?_⟩
    rw [(h1.image_of_continuousOn (c0.mono hDV)).isClosed.frontier_eq, hint, image_comp, ←
      j4, h1.isClosed.frontier_eq, (i0.mono hDV).image_sdiff_subset interior_subset]
  obtain ⟨g, hg⟩ := jordan_chart schoenflies hJ
  obtain ⟨g', hg'⟩ := jordan_chart schoenflies hJ'
  have gi : g '' ball 0 1 = interior D := by
    rw [← hg, ← g.image_interior, interior_closedBall _ one_ne_zero]
  have gi' : g' '' ball 0 1 = Θ₀ '' interior D := by
    rw [← hint, ← hg', ← g'.image_interior, interior_closedBall _ one_ne_zero]
  set α : ℂ → ℂ := fun z => g'.symm (Θ₀ (g z)) with hα
  have gD : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ D := fun z hz => hg ▸ mem_image_of_mem g hz
  have αc : ContinuousOn α (closedBall 0 1) :=
    g'.symm.continuous.comp_continuousOn
      (c0.comp g.continuous.continuousOn fun z hz => hDV (gD z hz))
  have αi : InjOn α (closedBall 0 1) := fun z hz w hw h =>
    g.injective (i0 (hDV (gD z hz)) (hDV (gD w hw)) (g'.symm.injective h))
  have im : ∀ A A' B : Set ℂ, g '' A = B → g' '' A' = Θ₀ '' B → α '' A = A' :=
    fun A A' B h1 h2 =>
    by
    have : α '' A = g'.symm '' (Θ₀ '' (g '' A)) := by rw [image_image, image_image]
    rw [this, h1, ← h2, image_image]; simp
  have α1 : α '' closedBall 0 1 = closedBall 0 1 := im _ _ _ hg hg'
  have α2 : α '' ball 0 1 = ball 0 1 := im _ _ _ gi gi'
  have α3 : α '' sphere 0 1 = sphere 0 1 := by
    rw [← closedBall_sdiff_ball, αi.image_sdiff_subset ball_subset_closedBall, α1, α2]
  have mS : MapsTo α (sphere 0 1) (sphere 0 1) := fun z hz => α3 ▸ mem_image_of_mem α hz
  set k : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then α z else RectF.cone α z with hk
  have k1 : ∀ z, ‖z‖ ≤ 1 → k z = α z := fun z hz => by simp [hk, hz]
  have k2 : ∀ z, 1 < ‖z‖ → k z = RectF.cone α z := fun z hz => by simp [hk, not_le.2 hz]
  have n1 : ∀ z, ‖z‖ ≤ 1 → ‖k z‖ ≤ 1 := fun z hz => by
    rw [k1 z hz, ← mem_closedBall_zero_iff, ← α1];
    exact mem_image_of_mem α (mem_closedBall_zero_iff.2 hz)
  have n2 : ∀ z, 1 < ‖z‖ → ‖k z‖ = ‖z‖ := fun z hz => by rw [k2 z hz, RectF.cone_norm mS]
  have kc : Continuous k :=
    by
    refine
      continuous_if_le continuous_norm continuous_const
        (αc.mono fun z hz => mem_closedBall_zero_iff.2 hz)
        (RectF.cone_cont (αc.mono sphere_subset_closedBall) mS).continuousOn fun z hz => ?_
    exact (RectF.cone_sphere (mem_sphere_zero_iff_norm.2 hz)).symm
  have ki : Injective k := fun z w h =>
    by
    rcases le_or_gt ‖z‖ 1 with hz | hz <;> rcases le_or_gt ‖w‖ 1 with hw | hw
    · rw [k1 z hz, k1 w hw] at h;
      exact αi (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hw) h
    · have := n1 z hz; rw [h, n2 w hw] at this; linarith
    · have := n1 w hw; rw [← h, n2 z hz] at this; linarith
    · rw [k2 z hz, k2 w hw] at h;
      exact RectF.cone_inj mS (αi.mono sphere_subset_closedBall) h
  have ks : Surjective k := fun w =>
    by
    rcases le_or_gt ‖w‖ 1 with hw | hw
    · obtain ⟨z, hz, e⟩ : w ∈ α '' closedBall 0 1 := by rw [α1]; exact mem_closedBall_zero_iff.2 hw
      exact ⟨z, by rw [k1 z (mem_closedBall_zero_iff.1 hz), e]⟩
    · obtain ⟨z, e⟩ := RectF.cone_surj (α3 ▸ surjOn_image α _) w
      have : ‖z‖ = ‖w‖ := by rw [← e, RectF.cone_norm mS]
      exact ⟨z, by rw [k2 z (this ▸ hw), e]⟩
  have kp : Tendsto k (cocompact ℂ) (cocompact ℂ) :=
    by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine (tendsto_norm_cobounded_atTop (E := ℂ)).congr' ?_
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually
        (eventually_gt_atTop 1)] with
      z hz using (n2 z hz).symm
  have hcl : IsClosedMap k := (isProperMap_iff_tendsto_cocompact.2 ⟨kc, kp⟩).isClosedMap
  let kh : ℂ ≃ₜ ℂ := (Equiv.ofBijective k ⟨ki, ks⟩).toHomeomorphOfContinuousClosed kc hcl
  have hkh : ∀ z, kh z = k z := fun _ => rfl
  refine
    ⟨(g.symm.trans kh).trans g', interior D, isOpen_interior, hQD,
      interior_subset.trans hDV, fun u hu => ?_⟩
  obtain ⟨z, hz, rfl⟩ : u ∈ g '' closedBall 0 1 := hg ▸ interior_subset hu
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hkh,
    k1 z (mem_closedBall_zero_iff.1 hz), hα, Homeomorph.apply_symm_apply]

/-- the same for a disk in place of the plane -/
theorem ho_ext {U Q V : Set ℂ} (hU : ∃ ψ a, Unif ψ U a) (hQ : IsCompact Q)
    (hc : IsConnected Q) (hf : IsPreconnected Qᶜ) (hn : Q.Nontrivial) (hV : IsOpen V)
    (hQV : Q ⊆ V) (hVU : V ⊆ U) {Θ₀ : ℂ → ℂ} (c0 : ContinuousOn Θ₀ V) (i0 : InjOn Θ₀ V)
    (op : ∀ O ⊆ V, IsOpen O → IsOpen (Θ₀ '' O)) :
    ∃ (Θ : ℂ → ℂ) (O : Set ℂ), Ho U Θ ∧ IsOpen O ∧ Q ⊆ O ∧ O ⊆ V ∧ EqOn Θ Θ₀ O :=
  by
  obtain ⟨Ω, M⟩ := ho_unif hU
  obtain ⟨Λ, l1, l2, l3⟩ := M.exists_inv
  have hQU := hQV.trans hVU
  have mV : MapsTo Λ (Ω '' V) V := by rintro _ ⟨u, hu, rfl⟩; rw [l3 u (hVU hu)]; exact hu
  have iL : ∀ O ⊆ Ω '' V, Λ '' O = V ∩ Ω ⁻¹' O := fun O hO =>
    by
    ext u; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨mV (hO hw), by rw [mem_preimage, (l2 w).2]; exact hw⟩
    · rintro ⟨h1, h2⟩; exact ⟨Ω u, h2, l3 u (hVU h1)⟩
  obtain ⟨H, O, o1, o2, o3, o4⟩ :=
    plane_ext (Q := Ω '' Q) (V := Ω '' V) (Θ₀ := Θ₀ ∘ Λ)
      (hQ.image_of_continuousOn (M.cont.mono hQU)) (hc.image _ (M.cont.mono hQU))
      (Tn.borsuk _ _ hQ hf (M.cont.mono hQU) (M.inj.mono hQU))
      (hn.image_of_injOn (M.inj.mono hQU)) (M.opn V hVU hV) (image_mono hQV)
      (c0.comp l1.continuousOn mV)
      (fun w hw w' hw' h => by
        have := i0 (mV hw) (mV hw') h
        rw [← (l2 w).2, this, (l2 w').2])
      fun O hO ho => by
        rw [image_comp, iL O hO]
        exact op _ inter_subset_left ((M.cont.mono hVU).isOpen_inter_preimage hV ho)
  exact
    ⟨H ∘ Ω, V ∩ Ω ⁻¹' O, M.comp H, (M.cont.mono hVU).isOpen_inter_preimage hV o1,
      fun u hu => ⟨hQV hu, o2 (mem_image_of_mem Ω hu)⟩, inter_subset_left, fun u hu => by
      rw [comp_apply, o4 hu.2, comp_apply, l3 u (hVU hu.1)]⟩

end MLC.Pn
