/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlC
public import LeanPool.MandelbrotLocalConnectivity.BuA
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.Beurling.Kernel

/-!
# The steps of the tower are proper

`Tw.Tower` says that `fs k : U (k+1) → U k` is a covering off the flowers. `tw_proper`,
`tw_proper_t`: preimages of compact sets are compact. (`fs k` is onto: `tw_onto` in `FlH`.)

`proper_of_cover`. Off `C` this is general (`cov_compact`: a covering with finite fibers is
proper). Near `C`: let `M ⊆ U` be a compact neighborhood of `C`. The preimage of `∂M` is a compact
subset of the disk `U'`,
so there is a ring `A` at the edge of `U'` that does not meet it, and `F(A)` is in the interior of
`M` or outside `M`. In the first case `U ∖ M` is in the image of the compact rest of `U'`; then
`U` is compact,
which is not possible. So `F(A)` is outside `M`, and the preimage of `M` is in the compact rest.
-/

public section

open Set Filter Topology Complex Metric Function

namespace MLC.Fl
open MLC.Tw MLC.CanonProof

/-- a covering with finite fibers is proper -/
theorem cov_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] {f : X → Y} (hf : IsCoveringMap f)
    (hfin : ∀ y, (f ⁻¹' { y }).Finite) {M : Set Y} (hM : IsCompact M) :
    IsCompact (f ⁻¹' M) :=
  by
  obtain ⟨K, hK, hK'⟩ : ∃ K, IsCompact K ∧ f ⁻¹' M ⊆ K :=
    by
    refine
      hM.induction_on (p := fun s => ∃ K, IsCompact K ∧ f ⁻¹' s ⊆ K)
        ⟨∅, isCompact_empty, by simp⟩
        (fun s t hst ⟨K, h1, h2⟩ => ⟨K, h1, (preimage_mono hst).trans h2⟩)
        (fun s t ⟨K, h1, h2⟩ ⟨K', h3, h4⟩ =>
          ⟨K ∪ K', h1.union h3, by rw [preimage_union]; exact union_subset_union h2 h4⟩)
        fun y _ => ?_
    obtain ⟨-, W, w1, w2, -, H, w3⟩ := hf y
    have := (hfin y).to_subtype
    obtain ⟨N, n1, n2, n3⟩ := exists_compact_subset w2 w1
    have h1 : IsCompact ((Subtype.val : W → Y) ⁻¹' N) := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.2 n3];
      exact n1
    refine
      ⟨N, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 n2),
        (fun x => ((H.symm x : f ⁻¹' W) : X)) ''
          (((Subtype.val : W → Y) ⁻¹' N) ×ˢ (univ : Set (f ⁻¹' { y }))),
        (h1.prod finite_univ.isCompact).image
          (continuous_subtypeVal.comp H.symm.continuous),
        fun x hx => ?_⟩
    have hx' : x ∈ f ⁻¹' W := n3 hx
    exact ⟨H ⟨x, hx'⟩, ⟨by rw [mem_preimage, w3]; exact hx, mem_univ _⟩, by simp⟩
  exact hK.of_isClosed_subset (hM.isClosed.preimage hf.continuous) hK'

/-- a covering of a connected space by a nonempty one, with finite fibers, is onto -/
theorem cov_onto {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PreconnectedSpace Y] [Nonempty X] {f : X → Y} (hf : IsCoveringMap f) : Surjective f :=
  by
  have h1 : IsClopen (range f) :=
    by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun y hy => ?_⟩, hf.isOpenMap.isOpen_range⟩
    obtain ⟨-, W, w1, w2, -, H, w3⟩ := hf y
    filter_upwards [w2.mem_nhds w1] with w hw
    rintro ⟨x, rfl⟩
    refine hy ⟨H.symm (⟨y, w1⟩, (H ⟨x, hw⟩).2), ?_⟩
    rw [← w3]; simp
  exact range_eq_univ.1 (h1.eq_univ (range_nonempty f))

section
variable {U' U C : Set ℂ} {F : ℂ → ℂ}

theorem cov_compact_on (hU : IsOpen U) (hC : IsCompact C)
    (hcov : ∃ hm : MapsTo F (U' \ F ⁻¹' C) (U \ C), IsCoveringMap hm.restrict)
    (hfin : ∀ w, {z ∈ U' | F z = w}.Finite) {M : Set ℂ} (hM : IsCompact M)
    (hMU : M ⊆ U \ C) : IsCompact (U' ∩ F ⁻¹' M) :=
  by
  obtain ⟨hm, cov⟩ := hcov
  have : LocallyCompactSpace ↥(U \ C) := (hU.sdiff hC.isClosed).locallyCompactSpace
  have h1 : IsCompact ((Subtype.val : ↥(U \ C) → ℂ) ⁻¹' M) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 hMU];
    exact hM
  have h2 := (cov_compact cov (fun y => ?_) h1).image continuous_subtypeVal
  · convert h2 using 1
    ext z; constructor
    · rintro ⟨hz, hz'⟩; exact ⟨⟨z, hz, fun h => (hMU hz').2 h⟩, hz', rfl⟩
    · rintro ⟨⟨z, hz⟩, hz', rfl⟩; exact ⟨hz.1, hz'⟩
  · refine Finite.of_finite_image ((hfin y).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨⟨z, hz⟩, hz', rfl⟩; exact ⟨hz.1, congrArg Subtype.val hz'⟩

theorem cov_onto_on (hc : IsPreconnected (U \ C))
    (hcov : ∃ hm : MapsTo F (U' \ F ⁻¹' C) (U \ C), IsCoveringMap hm.restrict)
    (hne : (U' \ F ⁻¹' C).Nonempty) : ∀ w ∈ U \ C, ∃ z ∈ U', F z = w :=
  by
  obtain ⟨hm, cov⟩ := hcov
  have := isPreconnected_iff_preconnectedSpace.1 hc
  have := hne.to_subtype
  intro w hw
  obtain ⟨z, hz⟩ := cov_onto cov ⟨w, hw⟩
  exact ⟨z, z.property.1, congrArg Subtype.val hz⟩

/-- **A map of a disk that is a finite covering off a compact set is proper.** -/
theorem proper_of_cover (hU' : ∃ ψ a, Unif ψ U' a) (hU : IsOpen U) (hUn : U.Nonempty)
    (hF : ContinuousOn F U') (hFm : MapsTo F U' U) (hC : IsCompact C)
    (hCU : C ⊆ U) (hc : IsPreconnected (U \ C)) (hcov : ∃ hm : MapsTo F (U' \ F ⁻¹' C)
        (U \ C), IsCoveringMap hm.restrict) (hfin : ∀ w, {z ∈ U' | F z = w}.Finite)
        (hne : (U' \ F ⁻¹' C).Nonempty)
    {A : Set ℂ} (hA : IsCompact A) (hAU : A ⊆ U) : IsCompact (U' ∩ F ⁻¹' A) := by
  obtain ⟨ψ, a, hψ⟩ := hU'
  obtain ⟨M, m1, m2, m3⟩ := exists_compact_between hC hU hCU
  have hN : IsCompact (U' ∩ F ⁻¹' (M \ interior M)) := cov_compact_on hU hC hcov hfin (m1.diff
      isOpen_interior) fun x hx => ⟨m3 hx.1, fun h => hx.2 (m2 h)⟩
  -- the compact part of the disk
  obtain ⟨σ, -, s2, s3, s4, s5⟩ := exists_inv isOpen_ball hψ.diff hψ.inj
  rw [hψ.image] at s2 s3 s4
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ σ '' (U' ∩ F ⁻¹' (M \ interior M))
      ⊆ ball 0 r := by
    obtain ⟨r, h1, h2⟩ := exists_lt_subset_ball (hN.image_of_continuousOn
        (s2.continuousOn.mono inter_subset_left)).isClosed (by rintro _ ⟨x, hx, rfl⟩; exact s3 hx.1)
    exact ⟨max r (1 / 2), by positivity, max_lt h1 (by norm_num), h2.trans (ball_subset_ball
        (le_max_left _ _))⟩
  have hs : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hQ : IsCompact (ψ '' closedBall 0 r) := (isCompact_closedBall _
      _).image_of_continuousOn (hψ.diff.continuousOn.mono hs)
  have hQU : ψ '' closedBall 0 r ⊆ U' := by rw [← hψ.image]; exact image_mono hs
  -- the ring at the edge
  have hR : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} ⊆ ball 0 1 := fun z hz => mem_ball_zero_iff.2 hz.2
  have hRU : ψ '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} ⊆ U' := by rw [← hψ.image]; exact image_mono hR
  have hcover : U' ⊆ ψ '' closedBall 0 r ∪ ψ '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := fun x hx => by
    have h1 := mem_ball_zero_iff.1 (s3 hx)
    rcases le_or_gt ‖σ x‖ r with h | h
    · exact .inl ⟨σ x, mem_closedBall_zero_iff.2 h, s4 x hx⟩
    · exact .inr ⟨σ x, ⟨h, h1⟩, s4 x hx⟩
  have hFR : IsPreconnected (F '' (ψ '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})) := ((PBw.ring_connected
      hr0 hr1).isPreconnected.image _ (hψ.diff.continuousOn.mono hR)).image _ (hF.mono hRU)
  have hsplit : F '' (ψ '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}) ⊆ interior M ∪ Mᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra h
    have h1 : F x ∈ M \ interior M := ⟨by_contra fun h' => h (.inr h'), fun h' => h (.inl h')⟩
    obtain ⟨z, hz, rfl⟩ := hx
    have h2 := hr ⟨_, ⟨hRU ⟨z, hz, rfl⟩, h1⟩, rfl⟩
    rw [s5 z (hR hz), mem_ball_zero_iff] at h2
    exact absurd hz.1 (not_lt.2 h2.le)
  have hout : F '' (ψ '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}) ⊆ Mᶜ := by
    rcases (hFR.subset_or_subset isOpen_interior m1.isClosed.isOpen_compl (disjoint_left.2 fun
        x hx h => h (interior_subset hx)) hsplit) with h | h
    · exfalso
      have h1 : U ⊆ F '' (ψ '' closedBall 0 r) ∪ M := fun w hw => by
        by_cases hwM : w ∈ M
        · exact .inr hwM
        · obtain ⟨z, hz, rfl⟩ := cov_onto_on hc hcov hne w ⟨hw, fun h' => hwM (interior_subset
            (m2 h'))⟩
          rcases hcover hz with h' | h'
          · exact .inl ⟨z, h', rfl⟩
          · exact absurd (interior_subset (h ⟨z, h', rfl⟩)) hwM
      have h2 : U = F '' (ψ '' closedBall 0 r) ∪ M := Subset.antisymm h1 (union_subset (by
          rintro _ ⟨x, hx, rfl⟩; exact hFm (hQU hx)) m3)
      have h3 : IsCompact U := by rw [h2]; exact (hQ.image_of_continuousOn (hF.mono hQU)).union m1
      have h4 : U = univ := IsClopen.eq_univ ⟨h3.isClosed, hU⟩ hUn
      exact noncompact_univ ℂ (h4 ▸ h3)
    · exact h
  -- the two parts of `A`
  have h1 : IsCompact (U' ∩ F ⁻¹' (A \ interior M)) := cov_compact_on hU hC hcov hfin (hA.diff
      isOpen_interior) fun x hx => ⟨hAU hx.1, fun h => hx.2 (m2 h)⟩
  have h2 : IsCompact (ψ '' closedBall 0 r ∩ F ⁻¹' (A ∩ M)) := hQ.of_isClosed_subset ((hF.mono
      hQU).preimage_isClosed_of_isClosed hQ.isClosed (hA.inter m1).isClosed) inter_subset_left
  convert h1.union h2 using 1
  ext z; constructor
  · rintro ⟨hz, hz'⟩
    by_cases h : F z ∈ interior M
    · refine .inr ⟨?_, hz', interior_subset h⟩
      rcases hcover hz with h' | h'
      · exact h'
      · exact absurd (interior_subset h) (hout ⟨z, h', rfl⟩)
    · exact .inl ⟨hz, hz', h⟩
  · rintro (⟨hz, hz'⟩ | ⟨hz, hz'⟩)
    exacts [⟨hz, hz'.1⟩, ⟨hQU hz, hz'.1⟩]
end

/-! ## The tower -/

section
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  (T : Tower p U C fs is)
include T

lemma tw_conn (k : ℕ) : IsConnected (U k) :=
  by
  obtain ⟨ψ, a, h1⟩ := (T.holes k).unif
  rw [← h1.image];
  exact
    ⟨⟨_, 0, mem_ball_self one_pos, rfl⟩,
      (convex_ball _ _).isPreconnected.image _ h1.diff.continuousOn⟩

lemma tw_cpt (k : ℕ) : IsCompact (⋃ i, C k i) := isCompact_iUnion (T.holes k).compact

/-- not everything is mapped into the flowers -/
lemma tw_ne (k : ℕ) : (U (k + 1) \ fs k ⁻¹' ⋃ i, C k i).Nonempty :=
  by
  by_contra h
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
  have : Fact (1 < p) := ⟨(T.holes k).two_le⟩
  have h1 : IsPreconnected (fs k '' U (k + 1)) :=
    (tw_conn T _).isPreconnected.image _ (T.f_holo k).continuousOn
  have h2 : ∀ i, C k (i + 1) ⊆ fs k '' U (k + 1) := fun i => by
    rw [← T.f_cyc]
    exact image_mono ((T.holes _).sub i)
  obtain ⟨x, hx⟩ := ((T.holes k).conn (0 + 1)).nonempty
  obtain ⟨y, hy⟩ := ((T.holes k).conn (1 + 1)).nonempty
  obtain ⟨z, hz, hz1, hz2⟩ :=
    isPreconnected_closed_iff.1 h1 (C k (0 + 1)) (⋃ i ∈ {i | i ≠ 0 + 1}, C k i)
      ((T.holes k).compact _).isClosed
      ((toFinite _).isClosed_biUnion fun i _ => ((T.holes k).compact i).isClosed)
      (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 (h hz)
        by_cases h0 : i = 0 + 1
        · exact .inl (h0 ▸ hi)
        · exact .inr (mem_biUnion (s := {i | i ≠ (0 + 1 : ZMod p)}) h0 hi))
      ⟨x, h2 0 hx, hx⟩
      ⟨y, h2 1 hy, mem_biUnion (s := {i | i ≠ (0 + 1 : ZMod p)}) (by simp) hy⟩
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 hz2
  exact disjoint_left.1 ((T.holes k).disj _ _ hi) hi' hz1

/-- **`fs k` is proper** -/
theorem tw_proper (k : ℕ) {A : Set ℂ} (hA : IsCompact A) (hAU : A ⊆ U k) :
    IsCompact (U (k + 1) ∩ fs k ⁻¹' A) :=
  proper_of_cover (T.holes _).unif (T.opn k) (tw_conn T k).nonempty
    (T.f_holo k).continuousOn (T.f_maps k) (tw_cpt T k) (iUnion_subset (T.holes k).sub)
    ((T.holes k).preconn (extRiemann (Unif.riemannMapping Uz.planeUnif schoenflies)))
    (T.f_cover k)
    (fun w => finite_of_encard_le_coe (k := 2) (by exact_mod_cast T.f_two k w)) (tw_ne T k)
    hA hAU

/-- `𝐟^t` is proper -/
theorem tw_proper_t (k t : ℕ) {A : Set ℂ} (hA : IsCompact A) (hAU : A ⊆ U k) :
    IsCompact (U (k + t) ∩ ft fs k t ⁻¹' A) := by
  induction t with
  | zero => convert hA using 1; exact inter_eq_right.2 hAU
  | succ t ih =>
    convert tw_proper T (k + t) ih inter_subset_left using 1
    ext z; exact ⟨fun h => ⟨h.1, T.f_maps _ h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
end

end MLC.Fl
