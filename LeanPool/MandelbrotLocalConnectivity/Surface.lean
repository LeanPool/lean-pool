/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FunnelHeight
public import LeanPool.MandelbrotLocalConnectivity.WalksB
public import LeanPool.MandelbrotLocalConnectivity.PlanarPairs
public import LeanPool.MandelbrotLocalConnectivity.PrimitiveSize
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # The surfaces of [Jas26a, Sections 2 and 3] for an actual planar pair

`MLC/AmpFinal.lean` proves the linear amplification theorem from the structures `Walks.Base`,
`Walks.Cover` and `AmpFinal.Align`. This file constructs the part of
`Base` and `Cover` that is covering theory, the arcs, and the flow along the leaves, from the
hypotheses of `Height.Amplification`.

Everything takes place in the plane: `U_n = F^{-n}(U)`, `ι` is the inclusion and `g = F^{8p}`.

* Sections 1 to 4: branched double covers, coverings and disks. `level`: every component of
  `(F^n)⁻¹(B_i)` is a disk that contains exactly one component of
  `(F^n)⁻¹(𝒦)`. `tower`, `card_fiber`: the tower of Lemma 2.1 and its degrees (Lemma 3.3).
* Sections 5, 6: monodromy of a covering of the plane without a finite set `P`, by sections over
  the plane slit along the vertical rays below the points of `P`.
  `Slit.stays`, `Slit.joined`: components of preimages are orbits.
* Section 7: `normal_form`, a homeomorphism of the plane that puts the `K i` in squares and
  separates the real parts of the critical values.
* Section 8: `Frame`: `Sheet`, `loop`, `Disk`, `dk_eq`, `comp_deg`, `trans`, ... of `Base`.
  `Frame.disk_indep`: the disks may be replaced by thinner ones.
* Sections 9, 10, 12: the Galois closure, as a component of a fiber power of `g`; islands are
  cosets (`Frame.isl_eq`), `G` is Galois (`Frame.G_trans`), its area.
* Section 11: `exists_frame`: all this exists for every planar pair with a primitive cycle.
* Sections 13 to 15: `Canon`, the canonical rectangles as holomorphic maps; `Canon.vert`, the
  first claim of Lemma 2.4; `Canon.arcs`; `exists_flow`.
* Section 16: `Trimmed` lists what is NOT constructed (trimmed lifts and segments).
  `Trimmed.base`, `exists_base`, `cover_part`.

Hypotheses of `exists_base`. ACCEPTED: `Pseudo.CollapseFact`, `Funnel.QCFacts`, the annular covers
and their pullbacks (`Funnel.Funnels`, `Funnel.Pull`, `hχ`, `hcov`), as in
`PlanarPairs.lemma_2_2`. ACCEPTED and PREPRINT: `CanonicalDiagram`. NEW: the fields of `Trimmed`.

Not constructed at all: the segments, paths, classes and rectangles in `Walks.Cover` (`USeg` to
`crossing`), and `AmpFinal.Align`. -/

@[expose] public section

section
open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Surf

/-! ## 1. Coverings over an open set, and sections -/

section Cov
variable {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A]
  {G : E → X} {S : Set X}

/-- Two lifts of one map on a connected set agree if they agree at a point. -/
lemma lift_unique (h : IsCoveringMapOn G S) {s : Set A} (hs : IsPreconnected s)
    {g₁ g₂ : A → E} (h₁ : ContinuousOn g₁ s) (h₂ : ContinuousOn g₂ s)
    (he : ∀ a ∈ s, G (g₁ a) = G (g₂ a)) (hS : ∀ a ∈ s, G (g₁ a) ∈ S) {a : A} (ha : a ∈ s)
    (h0 : g₁ a = g₂ a) : EqOn g₁ g₂ s :=
  by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  have h3 :=
    h.isCoveringMap_restrictPreimage.eq_of_comp_eq (A := s) (g₁ := fun x =>
      ⟨g₁ x, hS x x.property⟩) (g₂ := fun x =>
      ⟨g₂ x, by rw [mem_preimage, ← he x x.property]; exact hS x x.property⟩)
      (by exact (continuousOn_iff_continuous_domRestrict.1 h₁).subtype_mk _)
      (by exact (continuousOn_iff_continuous_domRestrict.1 h₂).subtype_mk _)
      (by funext x; exact Subtype.ext (he x x.property)) ⟨a, ha⟩ (Subtype.ext h0)
  exact fun x hx => congrArg Subtype.val (congrFun h3 ⟨x, hx⟩)

/-- The image of a section over an open set is open. -/
lemma isOpen_section (h : IsCoveringMapOn G S) {W : Set X} (hW : IsOpen W) (hWS : W ⊆ S)
    {t : X → E} (ht : ContinuousOn t W) (h1 : ∀ w ∈ W, G (t w) = w) : IsOpen (t '' W) :=
  by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  have hmem : t w ∈ G ⁻¹' S := by rw [mem_preimage, h1 w hw]; exact hWS hw
  obtain ⟨e, he, rfl⟩ := h.isLocalHomeomorphOn (t w) hmem
  have hc : ContinuousAt e (t w) := e.continuousAt he
  have h2 : ∀ᶠ x in 𝓝 (t w), e x ∈ W := hc.eventually_mem (hW.mem_nhds (by rwa [h1 w hw]))
  have h3 : ∀ᶠ x in 𝓝 (t w), t (e x) ∈ e.source :=
    by
    have h4 : ContinuousAt (fun x => t (e x)) (t w) :=
      by
      refine ContinuousAt.comp (g := t) ?_ hc
      rw [h1 w hw]; exact ht.continuousAt (hW.mem_nhds hw)
    exact h4.eventually_mem (by rw [h1 w hw]; exact e.open_source.mem_nhds he)
  filter_upwards [h2, h3, e.open_source.mem_nhds he] with x a b c
  exact ⟨e x, a, e.injOn b c (h1 _ a)⟩

/-- A connected set that is open and closed in `B` is a component of `B`. -/
lemma comp_eq {A B : Set E} (hA : IsPreconnected A) (ho : IsOpen A) (hAB : A ⊆ B)
    (hc : IsOpen (B \ A)) {z : E} (hz : z ∈ A) : connectedComponentIn B z = A :=
  by
  refine Subset.antisymm ?_ (hA.subset_connectedComponentIn hz hAB)
  refine
    isPreconnected_connectedComponentIn.subset_left_of_subset_union ho hc
      disjoint_sdiff_right ?_ ⟨z, mem_connectedComponentIn (hAB hz), hz⟩
  intro x hx
  by_cases h : x ∈ A
  · exact .inl h
  · exact .inr ⟨connectedComponentIn_subset _ _ hx, h⟩

/-- The same, for closed sets. -/
lemma comp_eq' {A B D : Set E} (hA : IsPreconnected A) (hB : IsClosed A) (hD : IsOpen D)
    (h : D ∩ B = A) {z : E} (hz : z ∈ A) : connectedComponentIn B z = A :=
  by
  classical
  have hAB : A ⊆ B := h ▸ inter_subset_right
  refine Subset.antisymm ?_ (hA.subset_connectedComponentIn hz hAB)
  have h1 :=
    (isPreconnected_connectedComponentIn (F := B) (x := z)).subset_left_of_subset_union hD
      hB.isOpen_compl
  intro x hx
  by_contra hxA
  have h2 : ((connectedComponentIn B z) ∩ (D ∩ Aᶜ)).Nonempty :=
    by
    refine
      isPreconnected_connectedComponentIn D Aᶜ hD hB.isOpen_compl (fun y hy => ?_)
        ⟨z, mem_connectedComponentIn (hAB hz), ?_⟩ ⟨x, hx, hxA⟩
    · by_cases hy' : y ∈ A
      · exact .inl ((h ▸ hy' : y ∈ D ∩ B).1)
      · exact .inr hy'
    · exact (h ▸ hz : z ∈ D ∩ B).1
  obtain ⟨y, hy, hy1, hy2⟩ := h2
  exact hy2 (h ▸ ⟨hy1, connectedComponentIn_subset _ _ hy⟩)

end Cov

/-! ## 2. Open topological disks, and connected sets minus finite sets -/

lemma isPreconnected_punct (a : ℂ) {r : ℝ} (_hr : 0 < r) :
    IsPreconnected (ball a r \ { a }) :=
  by
  have h :
    ball a r \ { a } =
      (fun q : ℝ × ℝ => a + (q.1 : ℂ) * exp (q.2 * I)) '' (Ioo 0 r ×ˢ univ) :=
    by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine
        ⟨(‖z - a‖, arg (z - a)),
          ⟨⟨norm_pos_iff.2 (sub_ne_zero.2 h2), by simpa [dist_eq_norm] using h1⟩,
            mem_univ _⟩,
          ?_⟩
      simp only [norm_mul_exp_arg_mul_I]; ring
    · rintro ⟨⟨s, t⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have h1' : 0 < s := h1
      have h2' : s < r := h2
      refine ⟨?_, ?_⟩
      · simp [norm_exp_ofReal_mul_I, abs_of_pos h1', h2']
      · simp [h1'.ne']
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- A connected open set of the plane stays connected when a point is removed. -/
lemma isPreconnected_sdiff_point {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (a : ℂ) : IsPreconnected (U \ { a }) :=
  by
  classical
  by_cases ha : a ∈ U
  swap
  · rwa [sdiff_singleton_eq_self ha]
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU a ha
  have hB := isPreconnected_punct a hr
  have hne : (ball a r \ { a }).Nonempty :=
    by
    refine ⟨a + (r / 2 : ℝ), ?_, ?_⟩
    · simp [abs_of_pos hr]; linarith
    · simp [hr.ne']
  intro P Q hP hQ hPQ hUP hUQ
  by_contra hno
  have hd : ∀ x ∈ U, x ≠ a → x ∈ P → x ∉ Q := fun x hx hxa h1 h2 =>
    hno ⟨x, ⟨hx, hxa⟩, h1, h2⟩
  have key :
    ∀ P Q : Set ℂ,
      IsOpen P →
        IsOpen Q →
          (∀ x ∈ U, x ≠ a → x ∈ P → x ∉ Q) →
            U \ { a } ⊆ P ∪ Q → ((U \ { a }) ∩ Q).Nonempty → ball a r \ { a } ⊆ P → False :=
    by
    intro P Q hP hQ hd hPQ hUQ hs
    have hP' : IsOpen (P ∪ ball a r) := hP.union isOpen_ball
    have hQ' : IsOpen (Q \ { a }) := hQ.sdiff isClosed_singleton
    obtain ⟨x, hx, hx1, hx2, hx3⟩ :=
      hc _ _ hP' hQ'
        (fun x hx => by
          by_cases h : x = a
          · subst h; exact .inl (.inr (mem_ball_self hr))
          · rcases hPQ ⟨hx, h⟩ with h' | h'
            exacts [.inl (.inl h'), .inr ⟨h', h⟩])
        ⟨a, ha, .inr (mem_ball_self hr)⟩
        (by obtain ⟨x, hx, hxQ⟩ := hUQ; exact ⟨x, hx.1, hxQ, hx.2⟩)
    rcases hx1 with h | h
    · exact hd x hx hx3 h hx2
    · exact hd x hx hx3 (hs ⟨h, hx3⟩) hx2
  have hsub : ball a r \ { a } ⊆ P ∪ Q := (sdiff_subset_sdiff_left hb).trans hPQ
  by_cases h : ((ball a r \ { a }) ∩ P).Nonempty
  · refine key P Q hP hQ hd hPQ hUQ fun x hx => ?_
    by_contra hxP
    obtain ⟨y, hy, h1, h2⟩ := hB P Q hP hQ hsub h ⟨x, hx, (hsub hx).resolve_left hxP⟩
    exact hd y (hb hy.1) hy.2 h1 h2
  · refine
      key Q P hQ hP (fun x hx hxa h1 h2 => hd x hx hxa h2 h1) (by rwa [union_comm]) hUP
        fun x hx => ?_
    exact (hsub hx).resolve_left fun h' => h ⟨x, hx, h'⟩

lemma isPreconnected_sdiff_finite {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {S : Set ℂ} (hS : S.Finite) : IsPreconnected (U \ S) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simpa
  | @insert a S _ hS
    ih =>
    have : U \ insert a S = (U \ S) \ {a} := by ext x; simp only
      [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
    rw [this]; exact isPreconnected_sdiff_point (hU.sdiff hS.isClosed) ih a

/-- `D` is an open topological disk: the image of the plane under an open embedding. -/
def Cell (D : Set ℂ) : Prop := ∃ β : ℂ → ℂ, IsOpenEmbedding β ∧ range β = D

lemma Cell.isOpen {D : Set ℂ} (h : Cell D) : IsOpen D := by
  obtain ⟨β, h1, rfl⟩ := h; exact h1.isOpen_range

lemma Cell.conn {D : Set ℂ} (h : Cell D) : IsConnected D := by
  obtain ⟨β, h1, rfl⟩ := h; exact isConnected_range h1.continuous

/-- The parametrization can start at a given point. -/
lemma Cell.based {D : Set ℂ} (h : Cell D) {v : ℂ} (hv : v ∈ D) :
    ∃ β : ℂ → ℂ, IsOpenEmbedding β ∧ range β = D ∧ β 0 = v :=
  by
  obtain ⟨β, h1, rfl⟩ := h
  obtain ⟨w, rfl⟩ := hv
  refine
    ⟨β ∘ (Homeomorph.addRight w), h1.comp (Homeomorph.addRight w).isOpenEmbedding, ?_, by
      simp⟩
  rw [range_comp, (Homeomorph.addRight w).surjective.range_eq, image_univ]

/-! ## 3. Double covers of the plane branched over one point -/

/--
`F` is a double cover of the plane, branched over `F x₀` only: `PlanarPairs.Double`, which
`PlanarPairs.double_of_planarPair` proves for planar pairs. The new
name only collects the lemmas of this file. -/
structure Dbl (F : ℂ → ℂ) (x₀ : ℂ) : Prop extends PlanarPairs.Double F x₀

namespace Dbl
variable {F : ℂ → ℂ} {x₀ : ℂ} (B : Dbl F x₀)
include B

lemma cont : Continuous F := B.proper.continuous

lemma surj : Surjective F := fun w => by
  by_cases h : w = F x₀
  · exact ⟨x₀, h.symm⟩
  · have : (F ⁻¹' {w}).Nonempty := nonempty_of_ncard_ne_zero (by rw [B.two w h]; norm_num)
    exact this

lemma locHomeo : IsLocalHomeomorphOn F {x₀}ᶜ :=
  B.cov.isLocalHomeomorphOn.mono fun z hz h => hz (B.single z h)

/-- Small neighborhoods of the critical value have small preimages. -/
lemma small {N : Set ℂ} (hN : N ∈ 𝓝 x₀) : ∃ O, IsOpen O ∧ F x₀ ∈ O ∧ F ⁻¹' O ⊆ N :=
  by
  obtain ⟨N', h1, h2, h3⟩ := _root_.mem_nhds_iff.1 hN
  refine
    ⟨(F '' N'ᶜ)ᶜ, (B.proper.isClosedMap _ h2.isClosed_compl).isOpen_compl, ?_, fun z hz =>
      h1 ?_⟩
  · rintro ⟨z, hz, h⟩; exact hz (B.single z h ▸ h3)
  · by_contra h; exact hz ⟨z, h, rfl⟩

lemma isOpenMap : IsOpenMap F := by
  rw [isOpenMap_iff_nhds_le]
  intro z
  by_cases h : z = x₀
  · subst h
    intro N hN
    obtain ⟨O, h1, h2, h3⟩ := B.small (mem_map.1 hN)
    filter_upwards [h1.mem_nhds h2] with w hw
    obtain ⟨y, rfl⟩ := B.surj w
    exact h3 hw
  · exact (B.locHomeo.map_nhds_eq h).ge

/-- Three points of one fiber are not distinct. -/
lemma eq_or {a b c : ℂ} (h1 : F a ≠ F x₀) (h2 : F b = F a) (h3 : F c = F a) (hab : a ≠ b) :
    c = a ∨ c = b := by
  by_contra! h
  have hf : (F ⁻¹' {F a}).Finite := finite_of_ncard_ne_zero (by rw [B.two _ h1]; norm_num)
  have h4 : ({c, a, b} : Set ℂ) ⊆ F ⁻¹' {F a} := by rintro _ (rfl | rfl | rfl); exacts [h3, rfl, h2]
  have h5 := ncard_le_ncard h4 hf
  rw [B.two _ h1, ncard_eq_three.2 ⟨c, a, b, h.1, h.2, hab, rfl⟩] at h5
  omega

lemma other {a : ℂ} (h1 : F a ≠ F x₀) : ∃ b, b ≠ a ∧ F b = F a := by
  obtain ⟨x, y, hxy, h⟩ := ncard_eq_two.1 (B.two _ h1)
  have hx : F x = F a := (h ▸ mem_insert x {y} : x ∈ F ⁻¹' {F a})
  have hy : F y = F a := (h ▸ mem_insert_of_mem x rfl : y ∈ F ⁻¹' {F a})
  by_cases h2 : x = a
  · exact ⟨y, fun h3 => hxy (h2.trans h3.symm), hy⟩
  · exact ⟨x, h2, hx⟩

/-- **Unbranched pullback of a disk.** -/
theorem pull_unbranched {D : Set ℂ} (hD : Cell D) (hv : F x₀ ∉ D) {z : ℂ} (hz : F z ∈ D) :
    ∃ s : ℂ → ℂ,
      ContinuousOn s D ∧
        (∀ w ∈ D, F (s w) = w) ∧
          s '' D = connectedComponentIn (F ⁻¹' D) z ∧
            Cell (connectedComponentIn (F ⁻¹' D) z) :=
  by
  obtain ⟨β, hβ, rfl, hβ0⟩ := hD.based hz
  obtain ⟨S, ⟨h1, h2⟩, -⟩ :=
    B.cov.existsUnique_continuousMap_lifts (⟨β, hβ.continuous⟩ : C(ℂ, ℂ)) (a₀ := 0) (e₀ :=
      z) (by simp [hβ0]) (fun a h => hv (h ▸ mem_range_self a))
  have h2' : ∀ w, F (S w) = β w := fun w => congrFun h2 w
  have hr : ∀ w, S w ≠ x₀ := fun w h => hv ⟨w, by rw [← h2', h]⟩
  have hSl : IsLocalHomeomorph S :=
    by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    refine
      IsLocalHomeomorphOn.of_comp_left (g := F) ?_ (B.locHomeo.mono ?_) fun x _ =>
        S.continuous.continuousAt
    · have : F ∘ S = β := h2
      rw [this]; exact hβ.isLocalHomeomorph.isLocalHomeomorphOn
    · rintro _ ⟨w, -, rfl⟩; exact hr w
  have hSi : Injective S := fun a b h => hβ.injective (by rw [← h2', ← h2', h])
  have hSe : IsOpenEmbedding S := hSl.isOpenEmbedding_of_injective hSi
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℂ → ℂ, ContinuousOn σ (range β) ∧ ∀ w, σ (β w) = w :=
    by
    refine ⟨(hβ.toOpenPartialHomeomorph β).symm, ?_, fun w => ?_⟩
    · simpa using (hβ.toOpenPartialHomeomorph β).continuousOn_symm
    · exact (hβ.toOpenPartialHomeomorph β).left_inv (by simp)
  have hsub : range S ⊆ F ⁻¹' range β := by rintro _ ⟨w, rfl⟩; exact ⟨w, (h2' w).symm⟩
  have hcomp : connectedComponentIn (F ⁻¹' range β) z = range S :=
    by
    refine comp_eq (isPreconnected_range S.continuous) hSe.isOpen_range hsub ?_ ⟨0, h1⟩
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨⟨w, hw⟩, hy2⟩
    have ho : IsOpen (F ⁻¹' range β) := hβ.isOpen_range.preimage B.cont
    have hc : ContinuousAt (fun y => S (σ (F y))) y :=
      by
      refine
        S.continuous.continuousAt.comp (ContinuousAt.comp (g := σ) ?_ B.cont.continuousAt)
      exact hσ.continuousAt (hβ.isOpen_range.mem_nhds ⟨w, hw⟩)
    have hne : S (σ (F y)) ≠ y := fun h => hy2 ⟨_, h⟩
    filter_upwards [ho.mem_nhds ⟨w, hw⟩,
      hc.eventually_ne hne |>.and (eventually_ne_nhds hne.symm),
      (hc.prodMk continuousAt_id).eventually_mem
        (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hne)] with
      x hx _ hx'
    refine ⟨hx, ?_⟩
    rintro ⟨u, rfl⟩
    exact hx' (by simp only [id, h2', hσ'])
  refine ⟨S ∘ σ, S.continuous.comp_continuousOn hσ, ?_, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩; simp only [comp, hσ', h2']
  · rw [hcomp]; ext y; constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact mem_range_self _
    · rintro ⟨w, rfl⟩; exact ⟨β w, mem_range_self _, by simp only [comp, hσ']⟩
  · rw [hcomp]; exact ⟨S, hSe, rfl⟩

/-- **Branched pullback of a disk.** -/
theorem pull_branched {D : Set ℂ} (hD : Cell D) (hv : F x₀ ∈ D) : Cell (F ⁻¹' D) := by
  obtain ⟨β, hβ, rfl, hβ0⟩ := hD.based hv
  have hβc := hβ.continuous
  have hne : ∀ w, β (exp w) ≠ F x₀ := fun w h => exp_ne_zero w (hβ.injective (h.trans hβ0.symm))
  obtain ⟨z₀, hz₀⟩ := B.surj (β (exp 0))
  -- lifts of `β ∘ exp`
  have lift : ∀ z w, F z = β (exp w) → ∃ S : C(ℂ, ℂ), S w = z ∧ ∀ u, F (S u) = β (exp u) :=
      fun z w h => by
    obtain ⟨S, ⟨h1, h2⟩, -⟩ := B.cov.existsUnique_continuousMap_lifts (⟨fun w => β (exp w),
        hβc.comp continuous_exp⟩ : C(ℂ, ℂ))
      (a₀ := w) (e₀ := z) h fun a h => hne a h
    exact ⟨S, h1, fun u => congrFun h2 u⟩
  have uniq : ∀ {S T : ℂ → ℂ}, Continuous S → Continuous T → (∀ u, F (S u) = β (exp u)) → (∀ u,
      F (T u) = β (exp u)) →
      ∀ w, S w = T w → ∀ u, S u = T u := fun {S T} hS hT h1 h2 w hw u =>
    lift_unique B.cov isPreconnected_univ hS.continuousOn hT.continuousOn (fun a _ => (h1 a).trans
        (h2 a).symm)
      (fun a _ h => hne a (by rw [← h1]; exact h)) (mem_univ w) hw (mem_univ u)
  obtain ⟨S, hS0, hS⟩ := lift z₀ 0 hz₀
  have hSne : ∀ w, S w ≠ x₀ := fun w h => hne w (by rw [← hS, h])
  have e2 : ∀ (w : ℂ) (k : ℤ), exp (w + k * (2 * π * I)) = exp w := fun w k =>
      exp_eq_exp_iff_exists_int.2 ⟨k, rfl⟩
  have e2' : ∀ w : ℂ, exp (w + 2 * π * I) = exp w := fun w => by simpa using e2 w 1
  have lochomeo : ∀ {T : ℂ → ℂ}, Continuous T → (∀ u, F (T u) = β (exp u)) → IsOpenMap T :=
      fun {T} hT h => by
    have : IsLocalHomeomorph T := by
      rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
      refine IsLocalHomeomorphOn.of_comp_left (g := F) ?_ (B.locHomeo.mono ?_) fun x _ =>
          hT.continuousAt
      · have h1 : F ∘ T = β ∘ exp := funext h
        rw [h1]
        refine (hβ.isLocalHomeomorph.comp ?_).isLocalHomeomorphOn
        intro w
        have h2 := (Complex.hasStrictDerivAt_exp w).hasStrictFDerivAt_equiv (exp_ne_zero w)
        exact ⟨h2.toOpenPartialHomeomorph exp, h2.mem_toOpenPartialHomeomorph_source, rfl⟩
      · rintro _ ⟨w, -, rfl⟩ h2; exact hne w (by rw [← h, h2])
    exact this.isOpenMap
  -- points of the lifts near `x₀`
  have near : ∀ {T : ℂ → ℂ}, (∀ u, F (T u) = β (exp u)) → ∀ N ∈ 𝓝 x₀, ∃ w, T w ∈ N := fun {T}
      h N hN => by
    obtain ⟨O, h1, h2, h3⟩ := B.small hN
    have h4 : Tendsto (fun t : ℝ => β (exp (-t : ℝ))) atTop (𝓝 (F x₀)) := by
      rw [← hβ0]
      refine (hβc.tendsto 0).comp ?_
      have := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_neg_atTop_nhds_zero)
      simpa [Function.comp_def] using this
    obtain ⟨t, ht⟩ := (h4.eventually_mem (h1.mem_nhds h2)).exists
    exact ⟨_, h3 (by rw [mem_preimage, h]; exact ht)⟩
  -- the sheets are exchanged by `2πi`
  have hswap : ∀ w, S (w + 2 * π * I) ≠ S w := by
    intro w hw
    have hper : ∀ u, S (u + 2 * π * I) = S u := uniq (by fun_prop) S.continuous (fun u => by rw
        [hS, e2']) hS w hw
    have hperk : ∀ u (k : ℤ), S (u + k * (2 * π * I)) = S u := fun u k => by
      have h1 : Function.Periodic S (2 * π * I) := hper
      simpa using h1.int_mul k u
    obtain ⟨z₁, h1, h2⟩ := B.other (a := z₀) (by rw [hz₀]; exact hne 0)
    obtain ⟨T, hT0, hT⟩ := lift z₁ 0 (h2.trans hz₀)
    have hTper : ∀ u, T u ∉ range S := by
      rintro u ⟨u', hu'⟩
      have h3 : exp u' = exp u := hβ.injective (by rw [← hS, ← hT, hu'])
      obtain ⟨k, rfl⟩ := exp_eq_exp_iff_exists_int.1 h3
      rw [hperk] at hu'
      have := uniq S.continuous T.continuous hS hT u hu' 0
      exact h1 (by rw [← hT0, ← this, hS0])
    have hcov : ∀ z, F z ∈ range β → z ≠ x₀ → z ∈ range S ∪ range T := by
      rintro z ⟨y, hy⟩ hz
      have hy0 : y ≠ 0 := by rintro rfl; exact hz (B.single z (hy.symm.trans hβ0))
      have h4 : F z = β (exp (log y)) := by rw [exp_log hy0, hy]
      have h5 := B.eq_or (a := S (log y)) (b := T (log y)) (c := z) (by rw [hS]; exact hne _)
          (by rw [hS, hT]) (by rw [hS, h4])
        fun h => hTper _ ⟨_, h⟩
      rcases h5 with rfl | rfl
      exacts [.inl (mem_range_self _), .inr (mem_range_self _)]
    have ho : F ⁻¹' range β ∈ 𝓝 x₀ := (hβ.isOpen_range.preimage B.cont).mem_nhds hv
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 ho
    obtain ⟨a, ha⟩ := near hS _ (ball_mem_nhds x₀ hr)
    obtain ⟨b, hb'⟩ := near hT _ (ball_mem_nhds x₀ hr)
    obtain ⟨y, -, h6, h7⟩ := isPreconnected_punct x₀ hr (range S) (range T)
        (by simpa using lochomeo S.continuous hS univ isOpen_univ)
      (by simpa using lochomeo T.continuous hT univ isOpen_univ) (fun z hz => hcov z (hb hz.1) hz.2)
      ⟨S a, ⟨ha, hSne a⟩, mem_range_self _⟩ ⟨T b, ⟨hb', fun h => hne b (by rw [← hT, h])⟩,
          mem_range_self _⟩
    obtain ⟨u, rfl⟩ := h7
    exact hTper u h6
  have hback : ∀ w, S (w + 2 * π * I + 2 * π * I) = S w := fun w => by
    have h1 := B.eq_or (a := S w) (b := S (w + 2 * π * I)) (c := S (w + 2 * π * I + 2 * π * I))
        (by rw [hS]; exact hne _)
      (by rw [hS, hS, e2']) (by rw [hS, hS, e2', e2']) (hswap w).symm
    exact h1.resolve_right (hswap _)
  have hper : ∀ w (k : ℤ), S (w + k * (4 * π * I)) = S w := fun w k => by
    have h1 : Function.Periodic S (4 * π * I) := fun u => by
      rw [← hback u]; congr 1; ring
    simpa using h1.int_mul k w
  -- the parametrization
  let L : ℂ → ℂ := fun ζ => if ζ = 0 then x₀ else S (2 * log ζ)
  have hL : ∀ w, L (exp w) = S (2 * w) := fun w => by
    simp only [L, exp_ne_zero, ite_false]
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero w))
    rw [hk, ← hper (2 * w) k]; congr 1; ring
  have hL0 : L 0 = x₀ := ite_eq_left rfl
  have hFL : ∀ ζ, F (L ζ) = β (ζ ^ 2) := fun ζ => by
    by_cases h : ζ = 0
    · subst h; rw [hL0, ← hβ0]; simp
    · obtain ⟨w, rfl⟩ : ∃ w, exp w = ζ := ⟨log ζ, exp_log h⟩
      rw [hL, hS, ← exp_natCast_mul]; norm_num
  have hLat : ∀ w, map L (𝓝 (exp w)) = 𝓝 (L (exp w)) := fun w => by
    have h1 : map exp (𝓝 w) = 𝓝 (exp w) := (Complex.hasStrictDerivAt_exp w).map_nhds_eq
        (exp_ne_zero w)
    have h2 : L ∘ exp = fun w => S (2 * w) := funext hL
    have h3 : IsOpenMap fun w => S (2 * w) := (lochomeo S.continuous hS).comp (Homeomorph.mulLeft₀
        (2 : ℂ) two_ne_zero).isOpenMap
    have h4 : Continuous fun w => S (2 * w) := by fun_prop
    rw [← h1, map_map, h2, hL]
    exact le_antisymm (h4.tendsto w) (h3.nhds_le w)
  have hLinj : Injective L := by
    intro a b h
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · rw [ha, hb]
    · exfalso; subst ha
      have h1 := hFL b
      rw [← h, hFL] at h1
      have := hβ.injective h1
      rw [zero_pow two_ne_zero] at this; exact hb (pow_eq_zero_iff two_ne_zero |>.1 this.symm)
    · exfalso; subst hb
      have h1 := hFL a
      rw [h, hFL] at h1
      have := hβ.injective h1
      rw [zero_pow two_ne_zero] at this; exact ha (pow_eq_zero_iff two_ne_zero |>.1 this.symm)
    · obtain ⟨u, rfl⟩ : ∃ w, exp w = a := ⟨log a, exp_log ha⟩
      obtain ⟨v, rfl⟩ : ∃ w, exp w = b := ⟨log b, exp_log hb⟩
      have h1 := hFL (exp u)
      rw [h, hFL] at h1
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hβ.injective h1) with h2 | h2
      · exact h2.symm
      · exfalso
        have h3 : exp v = exp (u + π * I) := by rw [exp_add, exp_pi_mul_I, h2]; ring
        rw [h3, hL, hL, mul_add] at h
        exact hswap (2 * u) (by rw [h]; congr 1; ring)
  have hLr : range L = F ⁻¹' range β := by
    ext z; constructor
    · rintro ⟨ζ, rfl⟩; exact ⟨_, (hFL ζ).symm⟩
    · rintro ⟨y, hy⟩
      by_cases hz : z = x₀
      · exact ⟨0, hL0.trans hz.symm⟩
      have hy0 : y ≠ 0 := by rintro rfl; exact hz (B.single z (hy.symm.trans hβ0))
      have h4 : F z = β (exp (log y)) := by rw [exp_log hy0, hy]
      rcases B.eq_or (a := S (log y)) (b := S (log y + 2 * π * I)) (c := z)
          (by rw [hS]; exact hne _) (by rw [hS, hS, e2'])
        (by rw [hS, h4]) (hswap _).symm with h | h
      · exact ⟨exp (log y / 2), by rw [hL, h]; congr 1; ring⟩
      · exact ⟨exp ((log y + 2 * π * I) / 2), by rw [hL, h]; congr 1; ring⟩
  have hL0at : map L (𝓝 0) = 𝓝 (L 0) := by
    refine le_antisymm (fun N hN => ?_) fun N hN => ?_
    · rw [hL0] at hN
      obtain ⟨O, h1, h2, h3⟩ := B.small hN
      have h4 : ContinuousAt (fun ζ : ℂ => β (ζ ^ 2)) 0 := by fun_prop
      have h5 := h4.eventually_mem (h1.mem_nhds (by simpa [hβ0] using h2))
      rw [mem_map]
      filter_upwards [h5] with ζ hζ
      exact h3 (by rw [mem_preimage, hFL]; exact hζ)
    · obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (mem_map.1 hN)
      have h1 : IsOpen (F ⁻¹' (β '' ball 0 (r ^ 2))) := (hβ.isOpenMap _ isOpen_ball).preimage B.cont
      rw [hL0]
      filter_upwards [h1.mem_nhds ⟨0, mem_ball_self (by positivity), hβ0⟩] with z hz
      obtain ⟨y, hy, hyz⟩ := hz
      obtain ⟨ζ, rfl⟩ : z ∈ range L := by rw [hLr]; exact ⟨y, hyz⟩
      rw [hFL] at hyz
      have h2 := hβ.injective hyz
      subst h2
      refine hb ?_
      rw [mem_ball_zero_iff] at hy ⊢
      rw [norm_pow] at hy
      exact lt_of_pow_lt_pow_left₀ 2 hr.le hy
  have hLall : ∀ ζ, map L (𝓝 ζ) = 𝓝 (L ζ) := fun ζ => by
    by_cases h : ζ = 0
    · rw [h, hL0at]
    · obtain ⟨w, rfl⟩ : ∃ w, exp w = ζ := ⟨log ζ, exp_log h⟩
      exact hLat w
  refine ⟨L, .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun ζ => (hLall
      ζ).le) hLinj ?_, hLr⟩
  exact isOpenMap_iff_nhds_le.2 fun ζ => (hLall ζ).ge

end Dbl
end MLC.Surf

end

section
open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Surf

/-! ## 4. The components of the pullbacks: [Jas26a, Lemma 2.1] and Lemma 3.3 -/

/--
the component of `z` in the preimage is the component in the preimage of the component of the image
-/
lemma cc_pre {F : ℂ → ℂ} (hF : Continuous F) {W : Set ℂ} {z : ℂ} (hz : F z ∈ W) :
    connectedComponentIn (F ⁻¹' W) z =
      connectedComponentIn (F ⁻¹' connectedComponentIn W (F z)) z :=
  by
  refine
    Subset.antisymm ?_
      (connectedComponentIn_mono _ (preimage_mono (connectedComponentIn_subset _ _)))
  refine
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz) ?_
  rw [← image_subset_iff]
  refine
    (isPreconnected_connectedComponentIn.image F
          hF.continuousOn).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hz, rfl⟩ ?_
  rw [image_subset_iff]; exact connectedComponentIn_subset _ _

namespace Dbl
variable {F : ℂ → ℂ} {x₀ : ℂ} (B : Dbl F x₀)
include B

/-- The preimage of a connected set that contains the critical value is connected. -/
lemma pre_conn {Y : Set ℂ} (hY : IsPreconnected Y) (hv : F x₀ ∈ Y) :
    IsPreconnected (F ⁻¹' Y) :=
  by
  classical
  rw [isPreconnected_closed_iff]
  have key :
    ∀ t t',
      IsClosed t →
        IsClosed t' →
          F ⁻¹' Y ⊆ t ∪ t' →
            (F ⁻¹' Y ∩ t').Nonempty → x₀ ∈ t → (F ⁻¹' Y ∩ (t ∩ t')).Nonempty :=
    by
    rintro t t' ht ht' hs ⟨z, hz, hzt'⟩ hx
    by_contra hno
    have hd : ∀ x, F x ∈ Y → x ∈ t → x ∉ t' := fun x h1 h2 h3 => hno ⟨x, h1, h2, h3⟩
    have h1 : IsOpen (F '' tᶜ) := B.isOpenMap _ ht.isOpen_compl
    have h2 : IsClosed (F '' t') := B.proper.isClosedMap _ ht'
    have h3 : Y ∩ F '' tᶜ = Y ∩ F '' t' := by
      ext y; constructor
      · rintro ⟨hy, x, hx1, rfl⟩; exact ⟨hy, x, (hs hy).resolve_left hx1, rfl⟩
      · rintro ⟨hy, x, hx1, rfl⟩; exact ⟨hy, x, fun h => hd x hy h hx1, rfl⟩
    have h4 : ¬F x₀ ∈ F '' tᶜ := fun ⟨x, hx1, hx2⟩ => hx1 (B.single x hx2 ▸ hx)
    have h5 :=
      hY (F '' tᶜ) (F '' t')ᶜ h1 h2.isOpen_compl
        (fun y hy => by
          by_cases h : y ∈ F '' t'
          · exact .inl (h3.symm ▸ ⟨hy, h⟩ : y ∈ Y ∩ F '' tᶜ).2
          · exact .inr h)
        ⟨F z, hz, (h3.symm ▸ ⟨hz, z, hzt', rfl⟩ : F z ∈ Y ∩ F '' tᶜ).2⟩
        ⟨F x₀, hv, fun h => h4 (h3.symm ▸ ⟨hv, h⟩ : F x₀ ∈ Y ∩ F '' tᶜ).2⟩
    obtain ⟨y, hy, h6, h7⟩ := h5
    exact h7 (h3 ▸ ⟨hy, h6⟩ : y ∈ Y ∩ F '' t').2
  intro t t' ht ht' hs h1 h2
  rcases hs (show F x₀ ∈ Y from hv) with h | h
  · exact key t t' ht ht' hs h2 h
  · rw [inter_comm t t']; exact key t' t ht' ht (by rwa [union_comm]) h1 h

/-- One step of the pullback of a disk. -/
lemma step {D : Set ℂ} (hD : Cell D) {z : ℂ} (hz : F z ∈ D) :
    Cell (connectedComponentIn (F ⁻¹' D) z) ∧
      ((x₀ ∉ connectedComponentIn (F ⁻¹' D) z ∧
          F x₀ ∉ D ∧
            ∃ s : ℂ → ℂ,
              ContinuousOn s D ∧
                (∀ w ∈ D, F (s w) = w) ∧ s '' D = connectedComponentIn (F ⁻¹' D) z) ∨
        (x₀ ∈ connectedComponentIn (F ⁻¹' D) z ∧
          F x₀ ∈ D ∧ connectedComponentIn (F ⁻¹' D) z = F ⁻¹' D)) :=
  by
  classical
  by_cases h : F x₀ ∈ D
  · have h1 := B.pull_branched hD h
    have h2 : connectedComponentIn (F ⁻¹' D) z = F ⁻¹' D :=
      h1.conn.isPreconnected.connectedComponentIn hz
    rw [h2]; exact ⟨h1, .inr ⟨h, h, rfl⟩⟩
  · obtain ⟨s, h1, h2, h3, h4⟩ := B.pull_unbranched hD h hz
    exact
      ⟨h4,
        .inl
          ⟨fun h' => h (connectedComponentIn_subset (F ⁻¹' D) z h' : x₀ ∈ F ⁻¹' D), h, s,
            h1, h2, h3⟩⟩

lemma card_pre {T : Set ℂ} (hT : T.Finite) (h : F x₀ ∉ T) :
    (F ⁻¹' T).Finite ∧ (F ⁻¹' T).ncard = 2 * T.ncard := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert a T ha hT
    ih =>
    have h1 := ih fun h' => h (mem_insert_of_mem _ h')
    have h2 : a ≠ F x₀ := fun h' => h (h' ▸ mem_insert _ _)
    have h3 : (F ⁻¹' { a }).Finite := finite_of_ncard_ne_zero (by rw [B.two _ h2]; norm_num)
    rw [insert_eq, preimage_union]
    refine ⟨h3.union h1.1, ?_⟩
    rw [ncard_union_eq (Disjoint.preimage _ (disjoint_singleton_left.2 ha)) h3 h1.1,
      B.two _ h2, h1.2,
      ncard_union_eq (disjoint_singleton_left.2 ha) (finite_singleton a) hT,
      ncard_singleton]
    ring

end Dbl

/-- A primitive cycle with indices in `ZMod p`. -/
structure Cyc (F : ℂ → ℂ) (x₀ : ℂ) {p : ℕ} (K : ZMod p → Set ℂ) : Prop where
  compact : ∀ i, IsCompact (K i)
  conn : ∀ i, IsConnected (K i)
  disj : ∀ i j, i ≠ j → Disjoint (K i) (K j)
  crit : x₀ ∈ K 0
  pre : F ⁻¹' K 1 = K 0
  onto : ∀ i, F '' K i = K (i + 1)

/-- Disjoint disk neighborhoods of the components of the cycle. -/
structure Nbds {p : ℕ} (K W : ZMod p → Set ℂ) : Prop where
  cell : ∀ i, Cell (W i)
  sub : ∀ i, K i ⊆ W i
  disj : ∀ i j, i ≠ j → Disjoint (W i) (W j)

section Levels
variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K W : ZMod p → Set ℂ}

/-- `(F^n)⁻¹(𝒦)` -/
def Tn (F : ℂ → ℂ) (K : ZMod p → Set ℂ) (n : ℕ) : Set ℂ := F^[n] ⁻¹' ⋃ i, K i

lemma Tn_succ (n : ℕ) : Tn F K (n + 1) = F ⁻¹' Tn F K n := by
  ext z; simp only [Tn, mem_preimage, iterate_succ_apply]

lemma mem_Tn_succ {n : ℕ} {z : ℂ} : z ∈ Tn F K (n + 1) ↔ F z ∈ Tn F K n := by rw [Tn_succ]; rfl

lemma Nbds.inter (N : Nbds K W) (i : ZMod p) : W i ∩ ⋃ j, K j = K i := by
  ext z; constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, h2⟩ := mem_iUnion.1 h2
    by_cases h : i = j
    · rwa [h]
    · exact (disjoint_left.1 (N.disj i j h) h1 (N.sub j h2)).elim
  · exact fun h => ⟨N.sub i h, mem_iUnion.2 ⟨i, h⟩⟩

lemma Cyc.ne (C : Cyc F x₀ K) {i j : ZMod p} {z : ℂ} (h1 : z ∈ K i) (h2 : z ∈ K j) : i = j := by
  by_contra h; exact disjoint_left.1 (C.disj i j h) h1 h2

lemma Cyc.maps (C : Cyc F x₀ K) {i : ZMod p} {z : ℂ} (h : z ∈ K i) : F z ∈ K (i + 1) :=
  C.onto i ▸ ⟨z, h, rfl⟩

lemma Cyc.maps_iter (C : Cyc F x₀ K) {i : ZMod p} {z : ℂ} (h : z ∈ K i) (n : ℕ) :
    F^[n] z ∈ K (i + n) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iterate_succ_apply', Nat.cast_succ, ← add_assoc]; exact C.maps ih

lemma Cyc.sub_Tn (C : Cyc F x₀ K) (n : ℕ) (i : ZMod p) : K i ⊆ Tn F K n := fun _ hz =>
  mem_iUnion.2 ⟨_, C.maps_iter hz n⟩

/-- The critical values of `F^n`. -/
lemma Cyc.cv (C : Cyc F x₀ K) (n : ℕ) : F^[n + 1] x₀ ∈ K ((n + 1 : ℕ) : ZMod p) := by
  have := C.maps_iter C.crit (n + 1); rwa [zero_add] at this

/--
**Lemma 2.1, disks**: every component of `(F^n)⁻¹(W)` is a disk and contains exactly one component
of `(F^n)⁻¹(𝒦)`.
-/
theorem level (B : Dbl F x₀) (C : Cyc F x₀ K) (N : Nbds K W) (i : ZMod p) :
    ∀ (n : ℕ) (z : ℂ),
      F^[n] z ∈ W i →
        Cell (connectedComponentIn (F^[n] ⁻¹' W i) z) ∧
          IsConnected (connectedComponentIn (F^[n] ⁻¹' W i) z ∩ Tn F K n) :=
  by
  intro n
  induction n with
  | zero =>
    intro z hz
    have h1 : connectedComponentIn (F^[0] ⁻¹' W i) z = W i :=
      (N.cell i).conn.isPreconnected.connectedComponentIn hz
    rw [h1]; refine ⟨N.cell i, ?_⟩
    have : W i ∩ Tn F K 0 = K i := N.inter i
    rw [this]; exact C.conn i
  | succ n ih =>
    intro z hz
    rw [iterate_succ_apply] at hz
    obtain ⟨h1, h2⟩ := ih (F z) hz
    have e : F^[n + 1] ⁻¹' W i = F ⁻¹' (F^[n] ⁻¹' W i) := by rw [iterate_succ]; rfl
    rw [e, cc_pre B.cont hz, Tn_succ]
    set D := connectedComponentIn (F^[n] ⁻¹' W i) (F z)
    have hz' : F z ∈ D := mem_connectedComponentIn hz
    obtain ⟨h3, h4⟩ := B.step h1 hz'
    refine ⟨h3, ?_⟩
    rcases h4 with ⟨-, -, s, hs, hs1, hs2⟩ | ⟨-, hv, h5⟩
    · have : connectedComponentIn (F ⁻¹' D) z ∩ F ⁻¹' Tn F K n = s '' (D ∩ Tn F K n) :=
        by
        rw [← hs2]; ext y; constructor
        · rintro ⟨⟨w, hw, rfl⟩, hy⟩
          rw [mem_preimage, hs1 w hw] at hy; exact ⟨w, ⟨hw, hy⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hy⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, by rwa [mem_preimage, hs1 w hw]⟩
      rw [this]; exact h2.image s (hs.mono inter_subset_left)
    · rw [h5, ← preimage_inter]
      have hv' : F x₀ ∈ D ∩ Tn F K n := ⟨hv, C.sub_Tn n _ (C.maps C.crit)⟩
      exact ⟨⟨x₀, hv'⟩, B.pre_conn h2.isPreconnected hv'⟩

lemma prim_aux (B : Dbl F x₀) (C : Cyc F x₀ K) (N : Nbds K W) :
    ∀ (n : ℕ) (j : ZMod p) (z : ℂ),
      z ∈ K j → connectedComponentIn (F^[n] ⁻¹' W (j + n)) z ∩ Tn F K n = K j :=
  by
  intro n
  induction n with
  | zero =>
    intro j z hz
    have hz' : z ∈ W (j + (0 : ℕ)) := by simpa using N.sub j hz
    have h1 : connectedComponentIn (F^[0] ⁻¹' W (j + (0 : ℕ))) z = W (j + (0 : ℕ)) :=
      (N.cell _).conn.isPreconnected.connectedComponentIn hz'
    rw [h1, Nat.cast_zero, add_zero]; exact N.inter j
  | succ n ih =>
    intro j z hz
    have hz1 : F^[n] (F z) ∈ W (j + (n + 1 : ℕ)) :=
      N.sub _ (by rw [← iterate_succ_apply]; exact C.maps_iter hz (n + 1))
    have ih' := ih (j + 1) (F z) (C.maps hz)
    have ej : (j + 1 + n : ZMod p) = j + (n + 1 : ℕ) := by push_cast; ring
    rw [ej] at ih'
    have e : F^[n + 1] ⁻¹' W (j + (n + 1 : ℕ)) = F ⁻¹' (F^[n] ⁻¹' W (j + (n + 1 : ℕ))) := by
      rw [iterate_succ]; rfl
    rw [e, cc_pre B.cont hz1, Tn_succ]
    have hD := (level B C N _ n (F z) hz1).1
    set D := connectedComponentIn (F^[n] ⁻¹' W (j + (n + 1 : ℕ))) (F z)
    have hz' : F z ∈ D := mem_connectedComponentIn hz1
    have hKD : K j ⊆ connectedComponentIn (F ⁻¹' D) z :=
      by
      refine (C.conn j).isPreconnected.subset_connectedComponentIn hz fun w hw => ?_
      exact (ih' ▸ C.maps hw : F w ∈ D ∩ Tn F K n).1
    rcases (B.step hD hz').2 with ⟨hx, -, s, hs, hs1, hs2⟩ | ⟨hx, hv, h5⟩
    · refine
        Subset.antisymm ?_ fun w hw => ⟨hKD hw, by rw [← Tn_succ]; exact C.sub_Tn _ _ hw⟩
      rintro w ⟨hw, hwT⟩
      have h6 : F w ∈ K (j + 1) :=
        ih' ▸ ⟨(connectedComponentIn_subset (F ⁻¹' D) z hw : w ∈ F ⁻¹' D), hwT⟩
      rw [← C.onto j] at h6
      obtain ⟨w', hw', h7⟩ := h6
      have h8 := hKD hw'
      rw [← hs2] at h8 hw
      obtain ⟨u, hu, rfl⟩ := h8
      obtain ⟨u', hu', rfl⟩ := hw
      rw [hs1 u hu, hs1 u' hu'] at h7
      rwa [← h7]
    · have h6 : F x₀ ∈ K (j + 1) := ih' ▸ ⟨hv, C.sub_Tn n _ (C.maps C.crit)⟩
      have h7 : j = 0 := by
        have := C.ne h6 (C.maps C.crit)
        simpa using this
      subst h7
      rw [h5, ← preimage_inter, ih', zero_add, C.pre]

/-- **Lemma 2.1, primary components**: `K_j` is a component of `(F^n)⁻¹(𝒦)`. -/
theorem prim_comp (B : Dbl F x₀) (C : Cyc F x₀ K) (N : Nbds K W) (n : ℕ) {j : ZMod p}
    {z : ℂ} (hz : z ∈ K j) : connectedComponentIn (Tn F K n) z = K j :=
  comp_eq' (C.conn j).isPreconnected (C.compact j).isClosed
    (level B C N _ n z (N.sub _ (C.maps_iter hz n))).1.isOpen (prim_aux B C N n j z hz) hz

/-- Components of `(F^n)⁻¹(𝒦)`. -/
def Cp (F : ℂ → ℂ) (K : ZMod p → Set ℂ) (n : ℕ) : Type :=
  { Y : Set ℂ // ∃ z ∈ Tn F K n, connectedComponentIn (Tn F K n) z = Y }

/-- the component of a point -/
noncomputable def Cp.mk {n : ℕ} (z : ℂ) (hz : z ∈ Tn F K n) : Cp F K n := ⟨_, z, hz, rfl⟩

lemma Cp.nonempty {n : ℕ} (Y : Cp F K n) : Y.val.Nonempty := by
  obtain ⟨Y, w, hw, rfl⟩ := Y; exact ⟨w, mem_connectedComponentIn hw⟩

lemma Cp.mk_eq_iff {n : ℕ} {z w : ℂ} (hz : z ∈ Tn F K n) (hw : w ∈ Tn F K n) :
    Cp.mk z hz = Cp.mk w hw ↔ w ∈ connectedComponentIn (Tn F K n) z :=
  by
  constructor
  · intro h
    have : connectedComponentIn (Tn F K n) z = connectedComponentIn (Tn F K n) w :=
      congrArg Subtype.val h
    rw [this]; exact mem_connectedComponentIn hw
  · exact fun h => Subtype.ext (connectedComponentIn_eq h)

/-- the map induced by `F` on components -/
noncomputable def Cp.map {n : ℕ} (Y : Cp F K (n + 1)) : Cp F K n :=
  Cp.mk (F Y.property.choose) (mem_Tn_succ.1 Y.property.choose_spec.1)

lemma Cp.map_mk (hF : Continuous F) {n : ℕ} {z : ℂ} (hz : z ∈ Tn F K (n + 1))
    (hz' : F z ∈ Tn F K n) : (Cp.mk z hz).map = Cp.mk (F z) hz' :=
  by
  have h := (Cp.mk z hz).property.choose_spec
  refine (Cp.mk_eq_iff _ _).2 ?_
  set w := (Cp.mk z hz).property.choose
  have h1 : z ∈ connectedComponentIn (Tn F K (n + 1)) w :=
    by rw [h.2]; exact mem_connectedComponentIn hz
  refine
    (isPreconnected_connectedComponentIn.image F
          hF.continuousOn).subset_connectedComponentIn
      ⟨w, mem_connectedComponentIn h.1, rfl⟩ ?_ ⟨z, h1, rfl⟩
  rw [image_subset_iff, ← Tn_succ]; exact connectedComponentIn_subset _ _

/--
**Lemma 2.1**: the tower of the components of `(F^n)⁻¹(𝒦)`, with the primary components `K_j`.
-/
noncomputable def tower (B : Dbl F x₀) (C : Cyc F x₀ K) (N : Nbds K W) : Walks.Tower p
    where
  C := Cp F K
  f := fun _ Y => Y.map
  prim := fun n j =>
    ⟨K j, (C.conn j).nonempty.some, C.sub_Tn n j (C.conn j).nonempty.some_mem,
      prim_comp B C N n (C.conn j).nonempty.some_mem⟩
  prim_inj := fun n i j h =>
    by
    have h1 : K i = K j := congrArg Subtype.val h
    obtain ⟨z, hz⟩ := (C.conn i).nonempty
    exact C.ne hz (h1 ▸ hz)
  f_prim := fun n j => by
    obtain ⟨z, hz⟩ := (C.conn j).nonempty
    have h1 :
      ∀ (n : ℕ) (j : ZMod p) (z : ℂ) (hz : z ∈ K j) (P),
        (⟨K j, P⟩ : Cp F K n) = Cp.mk z (C.sub_Tn n j hz) :=
      fun n j z hz P => Subtype.ext (prim_comp B C N n hz).symm
    rw [h1 (n + 1) j z hz, h1 n (j + 1) (F z) (C.maps hz), Cp.map_mk B.cont]

lemma tower_prim (B : Dbl F x₀) (C : Cyc F x₀ K) (N : Nbds K W) {n : ℕ} {j : ZMod p} {z : ℂ}
    (hz : z ∈ K j) : (tower B C N).prim n j = Cp.mk z (C.sub_Tn n j hz) :=
  Subtype.ext (prim_comp B C N n hz).symm

/--
**Lemma 3.3, degrees**: the number of points of `(F^n)⁻¹(y)` in a component of `(F^n)⁻¹(W)` is the
degree of the tower.
-/
theorem card_fiber (B : Dbl F x₀) (C : Cyc F x₀ K) (N : Nbds K W) {i : ZMod p} {y : ℂ}
    (hy : y ∈ W i) :
    ∀ (n : ℕ) (_ : ∀ k < n, F^[k + 1] x₀ ≠ y) (z : ℂ) (hz : z ∈ Tn F K n),
      F^[n] z ∈ W i →
        (connectedComponentIn (F^[n] ⁻¹' W i) z ∩ F^[n] ⁻¹' { y }).Finite ∧
          (connectedComponentIn (F^[n] ⁻¹' W i) z ∩ F^[n] ⁻¹' { y }).ncard =
            (tower B C N).deg n (Cp.mk z hz) :=
  by
  classical
  intro n
  induction n with
  | zero =>
    intro _ z hz hzW
    have h1 : connectedComponentIn (F^[0] ⁻¹' W i) z = W i :=
      (N.cell i).conn.isPreconnected.connectedComponentIn hzW
    have h2 : W i ∩ F^[0] ⁻¹' { y } = { y } := inter_eq_right.2 (singleton_subset_iff.2 hy)
    rw [h1, h2]; exact ⟨finite_singleton y, by rw [ncard_singleton]; rfl⟩
  | succ n ih =>
    intro hcv z hz hzW
    have hzT : F z ∈ Tn F K n := by rwa [Tn_succ] at hz
    have hlev := level B C N i (n + 1) z hzW
    have hzW' : F^[n] (F z) ∈ W i := hzW
    obtain ⟨ih1, ih2⟩ := ih (fun k hk => hcv k (by omega)) (F z) hzT hzW'
    have hD := (level B C N i n (F z) hzW').1
    have e : F^[n + 1] ⁻¹' W i = F ⁻¹' (F^[n] ⁻¹' W i) := by rw [iterate_succ]; rfl
    have e' : F^[n + 1] ⁻¹' { y } = F ⁻¹' (F^[n] ⁻¹' { y }) := by rw [iterate_succ]; rfl
    have hcv' : F^[n] (F x₀) ≠ y := hcv n (by omega)
    have hdeg :
      (tower B C N).deg (n + 1) (Cp.mk z hz) =
        (if (Cp.mk z hz) = (tower B C N).prim (n + 1) 0 then 2 else 1) *
          (tower B C N).deg n (Cp.mk (F z) hzT) :=
      by rw [← Cp.map_mk B.cont hz hzT]; rfl
    have hprim :
      Cp.mk z hz = (tower B C N).prim (n + 1) 0 ↔
        x₀ ∈ connectedComponentIn (F^[n + 1] ⁻¹' W i) z :=
      by
      rw [tower_prim B C N C.crit, Cp.mk_eq_iff]
      constructor
      · intro h
        have h1 : connectedComponentIn (Tn F K (n + 1)) z = K 0 := by
          rw [connectedComponentIn_eq h]; exact prim_comp B C N _ C.crit
        have h2 : z ∈ K 0 := h1 ▸ mem_connectedComponentIn hz
        have h3 : i = 0 + (n + 1 : ℕ) := by
          by_contra hne
          exact disjoint_left.1 (N.disj _ _ hne) hzW (N.sub _ (C.maps_iter h2 (n + 1)))
        have h4 := prim_aux B C N (n + 1) 0 z h2
        rw [← h3] at h4
        exact (h4 ▸ C.crit : x₀ ∈ _ ∩ Tn F K (n + 1)).1
      · intro h
        exact
          hlev.2.isPreconnected.subset_connectedComponentIn
            ⟨mem_connectedComponentIn hzW, hz⟩ inter_subset_right ⟨h, C.sub_Tn _ _ C.crit⟩
    rw [hdeg]
    simp only [hprim]
    rw [e, e', cc_pre B.cont hzW']
    set D := connectedComponentIn (F^[n] ⁻¹' W i) (F z)
    rcases (B.step hD (mem_connectedComponentIn hzW')).2 with ⟨hx, -, s, hs, hs1, hs2⟩ |
      ⟨hx, hv, h5⟩
    · rw [ite_eq_right hx, one_mul, ← ih2]
      have h6 :
        connectedComponentIn (F ⁻¹' D) z ∩ F ⁻¹' (F^[n] ⁻¹' { y }) =
          s '' (D ∩ F^[n] ⁻¹' { y }) :=
        by
        rw [← hs2]; ext y'; constructor
        · rintro ⟨⟨w, hw, rfl⟩, hy'⟩
          rw [mem_preimage, hs1 w hw] at hy'; exact ⟨w, ⟨hw, hy'⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hy'⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, by rwa [mem_preimage, hs1 w hw]⟩
      rw [h6]
      refine ⟨ih1.image s, ?_⟩
      have h7 : InjOn s (D ∩ F^[n] ⁻¹' { y }) := fun a ha b hb h => by
        rw [← hs1 a ha.1, ← hs1 b hb.1, h]
      rw [ncard, h7.encard_image]; rfl
    · rw [ite_eq_left hx, h5, ← preimage_inter, ← ih2]
      exact B.card_pre ih1 fun h => hcv' h.2

end Levels
end MLC.Surf

end

section
open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Surf

/-! ## 5. The slit plane -/

/-- The plane without the closed vertical rays that go down from the points of `P`. -/
def Om (P : Set ℂ) : Set ℂ := {z | ∀ v ∈ P, z.re = v.re → v.im < z.im}

/-- A strip below `v`. -/
def Wd (v : ℂ) (η : ℝ) : Set ℂ := {z | |z.re - v.re| < η ∧ z.im < v.im}

section Slit
variable {P : Set ℂ}

lemma Om_eq : (Om P)ᶜ = ⋃ v ∈ P, {z : ℂ | z.re = v.re ∧ z.im ≤ v.im} := by
  ext z; simp only [Om, mem_compl_iff, mem_ofPred_eq, mem_iUnion]; push Not
  exact ⟨fun ⟨v, h1, h2, h3⟩ => ⟨v, h1, h2, h3⟩, fun ⟨v, h1, h2, h3⟩ => ⟨v, h1, h2, h3⟩⟩

lemma isOpen_Om (hP : P.Finite) : IsOpen (Om P) :=
  by
  rw [← isClosed_compl_iff, Om_eq]
  exact
    hP.isClosed_biUnion fun v _ =>
      (isClosed_eq continuous_re continuous_const).inter
        (isClosed_le continuous_im continuous_const)

lemma Om_sub : Om P ⊆ Pᶜ := fun z hz h => lt_irrefl _ (hz z h rfl)

lemma isOpen_Wd (v : ℂ) (η : ℝ) : IsOpen (Wd v η) :=
  (isOpen_lt (f := fun z : ℂ => |z.re - v.re|) (by fun_prop) continuous_const).inter
    (isOpen_lt continuous_im continuous_const)

lemma convex_im_lt (c : ℝ) : Convex ℝ {z : ℂ | z.im < c} := convex_halfSpace_im_lt c
lemma convex_strip (c η : ℝ) : Convex ℝ {z : ℂ | |z.re - c| < η} :=
  by
  have : {z : ℂ | |z.re - c| < η} = {z | z.re < c + η} ∩ {z | c - η < z.re} := by
    ext z; simp only [mem_ofPred_eq, mem_inter_iff, abs_lt];
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this]; exact (convex_halfSpace_re_lt _).inter (convex_halfSpace_re_gt _)

lemma convex_Wd (v : ℂ) (η : ℝ) : Convex ℝ (Wd v η) := (convex_strip _ _).inter (convex_im_lt _)

/-- the gap between the real parts -/
lemma exists_gap (hP : P.Finite) (hi : InjOn re P) :
    ∃ η > 0, ∀ v ∈ P, ∀ w ∈ P, |w.re - v.re| < η → w = v :=
  by
  have h1 : ((P ×ˢ P) ∩ {q | q.1 ≠ q.2}).Finite := (hP.prod hP).inter_of_left _
  have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ q ∈ (P ×ˢ P) ∩ {q | q.1 ≠ q.2}, η < |q.2.re - q.1.re| :=
    by
    rw [h1.eventually_all]
    rintro ⟨v, w⟩ ⟨⟨hv, hw⟩, hne⟩
    have h3 : 0 < |w.re - v.re| := abs_pos.2 (sub_ne_zero.2 fun h => hne (hi hw hv h).symm)
    exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h3)
  obtain ⟨η, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
  refine ⟨η, h4, fun v hv w hw h => ?_⟩
  by_contra hne
  exact absurd h (h3 (v, w) ⟨⟨hv, hw⟩, Ne.symm hne⟩).le.not_gt

lemma Wd_side {η : ℝ} (hη : ∀ v ∈ P, ∀ w ∈ P, |w.re - v.re| < η → w = v) {v : ℂ}
    (hv : v ∈ P) {z : ℂ} (hz : z ∈ Wd v η) (hne : z.re ≠ v.re) : z ∈ Om P := fun w hw h =>
  by
  have := hη v hv w hw (by rw [← h]; exact hz.1)
  exact absurd (h.trans (by rw [this])) hne

lemma Wd_sub {η : ℝ} (hη : ∀ v ∈ P, ∀ w ∈ P, |w.re - v.re| < η → w = v) {v : ℂ}
    (hv : v ∈ P) : Wd v η ⊆ Pᶜ := fun z hz h =>
  by
  have := hη v hv z h hz.1
  exact lt_irrefl _ (this ▸ hz.2 : v.im < v.im)

lemma cover {η : ℝ} (hη0 : 0 < η) {z : ℂ} (hz : z ∉ P) :
    z ∈ Om P ∨ ∃ v ∈ P, z ∈ Wd v η ∧ z.re = v.re :=
  by
  classical
  by_cases h : z ∈ Om P
  · exact .inl h
  · right
    simp only [Om, mem_ofPred_eq] at h; push Not at h
    obtain ⟨v, hv, h1, h2⟩ := h
    refine
      ⟨v, hv, ⟨by rw [h1, sub_self, abs_zero]; exact hη0, h2.lt_of_ne fun h3 => hz ?_⟩, h1⟩
    rwa [Complex.ext h1 h3]

lemma dense_Om (hP : P.Finite) : Dense (Om P) :=
  by
  intro z
  rw [mem_closure_iff_frequently]
  have h1 : Tendsto (fun x : ℝ => (x : ℂ) + z.im * I) (𝓝[≠] z.re) (𝓝 z) :=
    by
    have h2 : Continuous fun x : ℝ => (x : ℂ) + z.im * I := by fun_prop
    have h3 := h2.tendsto z.re
    rw [Complex.re_add_im] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ x : ℝ in 𝓝[≠] z.re, x ∉ (re '' P) \ { z.re } :=
    mem_nhdsWithin_of_mem_nhds
      (((hP.image _).sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  refine h1.frequently (Eventually.frequently ?_)
  filter_upwards [h2, self_mem_nhdsWithin] with x hx hx' v hv h
  simp at h
  exact absurd ⟨⟨v, hv, h.symm⟩, hx'⟩ hx

lemma exists_top (hP : P.Finite) : ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ P, v.im < M :=
  by
  obtain ⟨M, hM⟩ := (hP.image im).bddAbove
  exact
    ⟨|M| + 1, by positivity, fun v hv => by
      have := hM ⟨v, hv, rfl⟩; have := le_abs_self M
      linarith⟩

lemma up_mem {z : ℂ} (hz : z ∈ Om P) {y : ℝ} (hy : 0 ≤ y) : z + y * I ∈ Om P := fun v hv h => by
  have := hz v hv (by simpa using h); simp; linarith

/-- the plane slit along rays can be pushed up and then contracted -/
lemma nullhomotopic_id {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ v ∈ P, v.im < M) :
    ∃ y, (ContinuousMap.id (Om P)).Homotopic (ContinuousMap.const _ y) :=
  by
  have hi : ∀ z : ℂ, M ≤ z.im → z ∈ Om P := fun z hz v hv _ => (hM v hv).trans_le hz
  let u : Om P → ℝ := fun z => |z.val.im| + M
  have hu : Continuous u := by fun_prop
  have h0 : ∀ z, 0 ≤ u z := fun z => by positivity
  have him : ∀ z : Om P, M ≤ z.val.im + u z := fun z => by
    have := neg_abs_le z.val.im
    simp only [u]; linarith
  clear_value u
  obtain ⟨g, hg⟩ : ∃ g : C(Om P, Om P), ∀ z, (g z : ℂ) = z + (u z : ℂ) * I :=
    ⟨⟨fun z => ⟨_, up_mem z.property (h0 z)⟩, by fun_prop⟩, fun _ => rfl⟩
  have hgi : ∀ z, M ≤ (g z : ℂ).im := fun z => by rw [hg]; simpa using him z
  have hc : ((M : ℂ) * I) ∈ Om P := hi _ (by simp)
  obtain ⟨F1, c1, e1⟩ :
    ∃ F : unitInterval × Om P → ℂ,
      Continuous F ∧ ∀ q, F q = (q.2 : ℂ) + (((q.1 : ℝ) * u q.2 : ℝ) : ℂ) * I :=
    ⟨_, by fun_prop, fun _ => rfl⟩
  have k1 : Continuous fun q : unitInterval × Om P => ((q.1 : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)
  have k2 : Continuous fun q : unitInterval × Om P => (g q.2 : ℂ) :=
    continuous_subtypeVal.comp (g.continuous.comp continuous_snd)
  obtain ⟨F2, c2, e2⟩ :
    ∃ F : unitInterval × Om P → ℂ,
      Continuous F ∧ ∀ q, F q = (1 - ((q.1 : ℝ) : ℂ)) * g q.2 + ((q.1 : ℝ) : ℂ) * (M * I) :=
    ⟨_, ((continuous_const.sub k1).mul k2).add (k1.mul continuous_const), fun _ => rfl⟩
  have m1 : ∀ q, F1 q ∈ Om P := fun q => by
    rw [e1]
    exact up_mem q.2.property (mul_nonneg q.1.property.1 (h0 _))
  have m2 : ∀ q, F2 q ∈ Om P := fun q =>
    hi _
      (by
        have h1 := q.1.property.1
        have h2 := q.1.property.2
        have h3 := hgi q.2
        rw [e2]
        simp
        nlinarith)
  have a1 : ∀ z, F1 (0, z) = z := fun z => by rw [e1]; simp
  have a2 : ∀ z, F1 (1, z) = g z := fun z => by rw [e1, hg]; simp
  have a3 : ∀ z, F2 (0, z) = g z := fun z => by rw [e2]; simp
  have a4 : ∀ z, F2 (1, z) = M * I := fun z => by rw [e2]; simp
  have H1 : (ContinuousMap.id (Om P)).Homotopic g :=
    ⟨⟨⟨fun q => ⟨F1 q, m1 q⟩, c1.subtype_mk _⟩, fun z => Subtype.ext (a1 z), fun z =>
        Subtype.ext (a2 z)⟩⟩
  have H2 : g.Homotopic (ContinuousMap.const _ ⟨_, hc⟩) :=
    ⟨⟨⟨fun q => ⟨F2 q, m2 q⟩, c2.subtype_mk _⟩, fun z => Subtype.ext (a3 z), fun z =>
        Subtype.ext (a4 z)⟩⟩
  exact ⟨_, H1.trans H2⟩

instance simply_Om [hP : Fact P.Finite] : SimplyConnectedSpace (Om P) :=
  by
  obtain ⟨M, hM0, hM⟩ := exists_top hP.out
  have : ContractibleSpace (Om P) :=
    (contractible_iff_id_nullhomotopic _).2 (nullhomotopic_id hM0 hM)
  infer_instance

end Slit

/-! ## 6. Sections over the slit plane, and the monodromy around the points of `P` -/

/--
`G` is a covering off the finite set `P`, whose points have distinct real parts; `b` is a base
point.
-/
structure Slit {E : Type*} [TopologicalSpace E] (G : E → ℂ) (P : Set ℂ) (b : ℂ) : Prop where
  fin : P.Finite
  inj : InjOn re P
  cov : IsCoveringMapOn G Pᶜ
  mem : b ∈ Om P

namespace Slit
variable {E : Type*} [TopologicalSpace E] {G : E → ℂ} {P : Set ℂ} {b : ℂ} (S : Slit G P b)
include S

/-- Sections over simply connected open sets. -/
lemma exists_sec {W : Set ℂ} (hW : IsOpen W) [SimplyConnectedSpace W] (hWP : W ⊆ Pᶜ)
    {e : E} (he : G e ∈ W) :
    ∃ t : ℂ → E, ContinuousOn t W ∧ (∀ w ∈ W, G (t w) = w) ∧ t (G e) = e := by
  classical
  have : LocallyPathConnectedSpace W := hW.locallyPathConnectedSpace
  obtain ⟨T, ⟨h1, h2⟩, -⟩ :=
    S.cov.existsUnique_continuousMap_lifts
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(W, ℂ)) (a₀ := ⟨G e, he⟩) (e₀ := e)
      rfl fun a => hWP a.property
  refine ⟨fun w => if h : w ∈ W then T ⟨w, h⟩ else e, ?_, fun w hw => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (fun w => if h : w ∈ W then T ⟨w, h⟩ else e) = T := by
      funext w; simp [Set.domRestrict]
    rw [this]; exact T.continuous
  · simp only [hw, dite_true]; exact congrFun h2 ⟨w, hw⟩
  · simp only [he, dite_true]; exact h1

lemma uniq {W : Set ℂ} (hW : IsPreconnected W) (hWP : W ⊆ Pᶜ) {t t' : ℂ → E}
    (h : ContinuousOn t W) (h' : ContinuousOn t' W) (h1 : ∀ w ∈ W, G (t w) = w)
    (h1' : ∀ w ∈ W, G (t' w) = w) {c : ℂ} (hc : c ∈ W) (h2 : t c = t' c) : EqOn t t' W :=
  lift_unique S.cov hW h h' (fun a ha => (h1 a ha).trans (h1' a ha).symm)
    (fun a ha => by rw [h1 a ha]; exact hWP ha) hc h2

lemma simply : SimplyConnectedSpace (Om P) := have : Fact P.Finite := ⟨S.fin⟩; inferInstance

lemma conn_Om : IsPreconnected (Om P) :=
  have := S.simply; isPreconnected_iff_preconnectedSpace.2 inferInstance

lemma exists_s (x : G ⁻¹' { b }) :
    ∃ t : ℂ → E, ContinuousOn t (Om P) ∧ (∀ w ∈ Om P, G (t w) = w) ∧ t b = x :=
  by
  have hx : G x = b := x.property
  have := S.simply
  obtain ⟨t, h1, h2, h3⟩ :=
    S.exists_sec (isOpen_Om S.fin) Om_sub (e := x) (by rw [hx]; exact S.mem)
  exact ⟨t, h1, h2, (congrArg t hx).symm.trans h3⟩

/-- The section over the slit plane through the point `x` of the fiber over `b`. -/
noncomputable def s (x : G ⁻¹' {b}) : ℂ → E := (S.exists_s x).choose

lemma s_cont (x) : ContinuousOn (S.s x) (Om P) := (S.exists_s x).choose_spec.1
lemma s_right (x) {w : ℂ} (hw : w ∈ Om P) : G (S.s x w) = w := (S.exists_s x).choose_spec.2.1 w hw
lemma s_base (x) : S.s x b = x := (S.exists_s x).choose_spec.2.2

lemma s_inj {x y} {w : ℂ} (hw : w ∈ Om P) (h : S.s x w = S.s y w) : x = y :=
  by
  have :=
    S.uniq S.conn_Om Om_sub (S.s_cont x) (S.s_cont y) (fun _ => S.s_right x)
      (fun _ => S.s_right y) hw h S.mem
  rw [S.s_base, S.s_base] at this; exact Subtype.ext this

/-- Every point over the slit plane lies on one of the sections. -/
lemma exists_label {e : E} (he : G e ∈ Om P) : ∃ x, S.s x (G e) = e :=
  by
  have := S.simply
  obtain ⟨t, h1, h2, h3⟩ := S.exists_sec (isOpen_Om S.fin) Om_sub he
  refine ⟨⟨t b, h2 b S.mem⟩, ?_⟩
  rw [← h3]
  have h4 : t (G e) = e := h3
  have :=
    S.uniq S.conn_Om Om_sub (S.s_cont ⟨t b, h2 b S.mem⟩) h1 (fun _ => S.s_right _) h2 S.mem
      (S.s_base _) he
  rw [h4]; exact this.trans h3

/-- the gap -/
noncomputable def η : ℝ := (exists_gap S.fin S.inj).choose
lemma η_pos : 0 < S.η := (exists_gap S.fin S.inj).choose_spec.1
lemma gap : ∀ v ∈ P, ∀ w ∈ P, |w.re - v.re| < S.η → w = v := (exists_gap S.fin S.inj).choose_spec.2

/--
`t` is a section over the strip below `v`; to the left of the ray it is on the sheet `x`, to the
right on the sheet `y`.
-/
structure Jump (v : ℂ) (x y : G ⁻¹' { b }) (t : ℂ → E) : Prop where
  cont : ContinuousOn t (Wd v S.η)
  right : ∀ w ∈ Wd v S.η, G (t w) = w
  l : ∀ w ∈ Wd v S.η, w.re < v.re → t w = S.s x w
  r : ∀ w ∈ Wd v S.η, v.re < w.re → t w = S.s y w

lemma simply_Wd {v : ℂ} : SimplyConnectedSpace (Wd v S.η) := by
  have h : (Wd v S.η).Nonempty := ⟨v - I, by simp [Wd, S.η_pos]⟩
  have := (convex_Wd v S.η).contractibleSpace h
  infer_instance

/-- Every section over the strip is a jump. -/
lemma exists_jump {v : ℂ} (hv : v ∈ P) {t : ℂ → E} (h1 : ContinuousOn t (Wd v S.η))
    (h2 : ∀ w ∈ Wd v S.η, G (t w) = w) : ∃ x y, S.Jump v x y t :=
  by
  have hη := S.η_pos
  have side :
    ∀ A : Set ℂ,
      Convex ℝ A →
        (Wd v S.η ∩ A ⊆ Om P) →
          (Wd v S.η ∩ A).Nonempty → ∃ x, ∀ w ∈ Wd v S.η ∩ A, t w = S.s x w :=
    by
    rintro A hA hAO ⟨c, hc⟩
    obtain ⟨x, hx⟩ := S.exists_label (e := t c) (by rw [h2 c hc.1]; exact hAO hc)
    rw [h2 c hc.1] at hx
    exact
      ⟨x,
        S.uniq ((convex_Wd _ _).inter hA).isPreconnected (hAO.trans Om_sub)
          (h1.mono inter_subset_left) ((S.s_cont x).mono hAO) (fun w hw => h2 w hw.1)
          (fun w hw => S.s_right x (hAO hw)) hc hx.symm⟩
  obtain ⟨x, hx⟩ :=
    side {z | z.re < v.re} (convex_halfSpace_re_lt _)
      (fun z hz => Wd_side S.gap hv hz.1 hz.2.ne)
      ⟨v - (S.η / 2 : ℝ) - I, by simp [Wd, abs_of_pos (half_pos hη), hη], by simp [hη]⟩
  obtain ⟨y, hy⟩ :=
    side {z | v.re < z.re} (convex_halfSpace_re_gt _)
      (fun z hz => Wd_side S.gap hv hz.1 (ne_of_gt hz.2))
      ⟨v + (S.η / 2 : ℝ) - I, by simp [Wd, abs_of_pos (half_pos hη), hη], by simp [hη]⟩
  exact ⟨x, y, h1, h2, fun w hw h => hx w ⟨hw, h⟩, fun w hw h => hy w ⟨hw, h⟩⟩

lemma jump_through {v : ℂ} (hv : v ∈ P) {e : E} (he : G e ∈ Wd v S.η) :
    ∃ x y t, S.Jump v x y t ∧ t (G e) = e :=
  by
  have := S.simply_Wd (v := v)
  obtain ⟨t, h1, h2, h3⟩ := S.exists_sec (isOpen_Wd v S.η) (Wd_sub S.gap hv) he
  obtain ⟨x, y, h⟩ := S.exists_jump hv h1 h2
  exact ⟨x, y, t, h, h3⟩

lemma left_mem {v : ℂ} : v - (S.η / 2 : ℝ) - I ∈ Wd v S.η ∧ (v - (S.η / 2 : ℝ) - I).re < v.re := by
  have := S.η_pos
  exact ⟨by simp [Wd, abs_of_pos (half_pos this), this], by simp [this]⟩

lemma right_mem {v : ℂ} : v + (S.η / 2 : ℝ) - I ∈ Wd v S.η ∧ v.re < (v + (S.η / 2 : ℝ) - I).re := by
  have := S.η_pos
  exact ⟨by simp [Wd, abs_of_pos (half_pos this), this], by simp [this]⟩

lemma jump_right {v : ℂ} (hv : v ∈ P) (x) : ∃! y, ∃ t, S.Jump v x y t :=
  by
  obtain ⟨h1, h2⟩ := S.left_mem (v := v)
  have h3 := S.s_right x (Wd_side S.gap hv h1 h2.ne)
  obtain ⟨x', y, t, ht, h4⟩ :=
    S.jump_through hv (e := S.s x (v - (S.η / 2 : ℝ) - I)) (by rw [h3]; exact h1)
  rw [h3, ht.l _ h1 h2] at h4
  obtain rfl := S.s_inj (Wd_side S.gap hv h1 h2.ne) h4
  refine ⟨y, ⟨t, ht⟩, ?_⟩
  rintro y' ⟨t', ht'⟩
  obtain ⟨h5, h6⟩ := S.right_mem (v := v)
  have h7 :=
    S.uniq (convex_Wd _ _).isPreconnected (Wd_sub S.gap hv) ht'.cont ht.cont ht'.right
      ht.right h1 ((ht'.l _ h1 h2).trans (ht.l _ h1 h2).symm) h5
  rw [ht'.r _ h5 h6, ht.r _ h5 h6] at h7
  exact S.s_inj (Wd_side S.gap hv h5 h6.ne') h7

lemma jump_left {v : ℂ} (hv : v ∈ P) (y) : ∃! x, ∃ t, S.Jump v x y t :=
  by
  obtain ⟨h1, h2⟩ := S.right_mem (v := v)
  have h3 := S.s_right y (Wd_side S.gap hv h1 h2.ne')
  obtain ⟨x, y', t, ht, h4⟩ :=
    S.jump_through hv (e := S.s y (v + (S.η / 2 : ℝ) - I)) (by rw [h3]; exact h1)
  rw [h3, ht.r _ h1 h2] at h4
  obtain rfl := S.s_inj (Wd_side S.gap hv h1 h2.ne') h4
  refine ⟨x, ⟨t, ht⟩, ?_⟩
  rintro x' ⟨t', ht'⟩
  obtain ⟨h5, h6⟩ := S.left_mem (v := v)
  have h7 :=
    S.uniq (convex_Wd _ _).isPreconnected (Wd_sub S.gap hv) ht'.cont ht.cont ht'.right
      ht.right h1 ((ht'.r _ h1 h2).trans (ht.r _ h1 h2).symm) h5
  rw [ht'.l _ h5 h6, ht.l _ h5 h6] at h7
  exact S.s_inj (Wd_side S.gap hv h5 h6.ne) h7

open scoped Classical in
/--
The monodromy around `v`: the permutation of the sheets when the ray below `v` is crossed from
left to right.
-/
noncomputable def τ (v : ℂ) : Equiv.Perm (G ⁻¹' { b }) :=
  if hv : v ∈ P then
    { toFun := fun x => (S.jump_right hv x).choose
      invFun := fun y => (S.jump_left hv y).choose
      left_inv := fun x =>
        ((S.jump_left hv _).choose_spec.2 x (S.jump_right hv x).choose_spec.1).symm
      right_inv := fun y =>
        ((S.jump_right hv _).choose_spec.2 y (S.jump_left hv y).choose_spec.1).symm }
  else 1

lemma τ_spec {v : ℂ} (hv : v ∈ P) (x) : ∃ t, S.Jump v x (S.τ v x) t := by
  classical
  have h := (S.jump_right hv x).choose_spec.1
  simp only [τ, hv, dite_true]; exact h

lemma Jump.eq {v : ℂ} (hv : v ∈ P) {x y t} (h : S.Jump v x y t) : y = S.τ v x :=
  (S.jump_right hv x).unique ⟨t, h⟩ (S.τ_spec hv x)

/-- Near `e` all labels lie in `O`. -/
def Near (O : Set (G ⁻¹' { b })) (e : E) : Prop :=
  ∀ᶠ e' in 𝓝 e, ∀ x, G e' ∈ Om P → S.s x (G e') = e' → x ∈ O

lemma near_Om {O : Set (G ⁻¹' { b })} {w : ℂ} (hw : w ∈ Om P) {x} (hx : x ∈ O) :
    S.Near O (S.s x w) :=
  by
  have h1 :=
    isOpen_section S.cov (isOpen_Om S.fin) Om_sub (S.s_cont x) fun w hw => S.s_right x hw
  filter_upwards [h1.mem_nhds ⟨w, hw, rfl⟩]
  rintro _ ⟨u, hu, rfl⟩ y - hy
  rw [S.s_right x hu] at hy
  exact S.s_inj hu hy ▸ hx

lemma near_Wd {O : Set (G ⁻¹' { b })} {v : ℂ} (hv : v ∈ P) {x y t} (h : S.Jump v x y t)
    (hx : x ∈ O) (hy : y ∈ O) {w : ℂ} (hw : w ∈ Wd v S.η) : S.Near O (t w) :=
  by
  have h1 := isOpen_section S.cov (isOpen_Wd v S.η) (Wd_sub S.gap hv) h.cont h.right
  filter_upwards [h1.mem_nhds ⟨w, hw, rfl⟩]
  rintro _ ⟨u, hu, rfl⟩ z hz hz'
  rw [h.right u hu] at hz hz'
  rcases lt_trichotomy u.re v.re with h2 | h2 | h2
  · rw [h.l u hu h2] at hz'; exact S.s_inj hz hz' ▸ hx
  · exact absurd (hz v hv h2) hu.2.not_gt
  · rw [h.r u hu h2] at hz'; exact S.s_inj hz hz' ▸ hy

lemma near_disj {O : Set (G ⁻¹' { b })} {e : E} (he : G e ∉ P) (h1 : S.Near O e)
    (h2 : S.Near Oᶜ e) : False :=
  by
  have h3 : ∃ᶠ w in 𝓝 (G e), w ∈ Om P := mem_closure_iff_frequently.1 (dense_Om S.fin _)
  rw [← S.cov.isLocalHomeomorphOn.map_nhds_eq he, frequently_map] at h3
  obtain ⟨e', h4, h5, h6⟩ := (h3.and_eventually (h1.and h2)).exists
  obtain ⟨x, hx⟩ := S.exists_label h4
  exact h6 x h4 hx (h5 x h4 hx)

/--
**Components lie in orbits.** A connected set over `Pᶜ` that crosses only rays whose monodromy
preserves the set `O` of sheets
does not leave `O`. -/
theorem stays {C : Set E} (hC : IsPreconnected C) (hCP : ∀ e ∈ C, G e ∉ P)
    {O : Set (G ⁻¹' { b })}
    (hO : ∀ v ∈ P, (∃ e ∈ C, G e ∈ Wd v S.η ∧ (G e).re = v.re) → ∀ x, x ∈ O ↔ S.τ v x ∈ O)
    {x y} {w w' : ℂ} (hw : w ∈ Om P) (hw' : w' ∈ Om P) (h1 : S.s x w ∈ C)
    (h2 : S.s y w' ∈ C) (hx : x ∈ O) : y ∈ O :=
  by
  classical
  by_contra hy
  have ho : ∀ O, IsOpen {e | S.Near O e} := fun O => isOpen_setOfPred_eventually_nhds
  have hcov : C ⊆ {e | S.Near O e} ∪ {e | S.Near Oᶜ e} := fun e he =>
    by
    rcases cover S.η_pos (hCP e he) with h | ⟨v, hv, h, h'⟩
    · obtain ⟨z, hz⟩ := S.exists_label h
      by_cases hzO : z ∈ O
      · left; have := S.near_Om h hzO; rwa [hz] at this
      · right; have := S.near_Om (O := Oᶜ) h hzO; rwa [hz] at this
    · obtain ⟨z, z', t, ht, hte⟩ := S.jump_through hv h
      have h5 := hO v hv ⟨e, he, h, h'⟩ z
      rw [← ht.eq S hv] at h5
      by_cases hzO : z ∈ O
      · left; have := S.near_Wd hv ht hzO (h5.1 hzO) h; rwa [hte] at this
      · right; have := S.near_Wd (O := Oᶜ) hv ht hzO (fun h6 => hzO (h5.2 h6)) h;
        rwa [hte] at this
  obtain ⟨e, he, h3, h4⟩ :=
    hC _ _ (ho O) (ho Oᶜ) hcov ⟨_, h1, S.near_Om hw hx⟩ ⟨_, h2, S.near_Om hw' hy⟩
  exact S.near_disj (hCP e he) h3 h4

/-- **Orbits lie in components.** Inside a convex open set `Q` around `v` the sheets `x` and `τ v
x` are joined. -/
theorem joined {Q : Set ℂ} (hQ : IsOpen Q) (hQc : Convex ℝ Q) (hQO : IsPreconnected (Q ∩ Om P))
    {v : ℂ} (hv : v ∈ P) (hvQ : v ∈ Q)
    {c : ℂ} (hc : c ∈ Q ∩ Om P) (x) : ∃ C : Set E, IsPreconnected C ∧ (∀ e ∈ C, G e ∈ Q \ P)
        ∧ S.s x c ∈ C ∧ S.s (S.τ v x) c ∈ C := by
  obtain ⟨t, ht⟩ := S.τ_spec hv x
  have hη := S.η_pos
  obtain ⟨r, hr, hrQ⟩ := Metric.isOpen_iff.1 hQ v hvQ
  set q := min (r / 4) (S.η / 2)
  have hq : 0 < q := by positivity
  have hq1 : q ≤ r / 4 := min_le_left _ _
  have hq2 : q ≤ S.η / 2 := min_le_right _ _
  have hball : ∀ σ : ℝ, |σ| = 1 → v + (σ * q : ℝ) - (q : ℝ) * I ∈ Q := fun σ hσ => hrQ (by
    rw [mem_ball, dist_eq_norm]
    calc ‖v + (σ * q : ℝ) - (q : ℝ) * I - v‖ = ‖((σ * q : ℝ) : ℂ) - (q : ℝ) * I‖ := by congr 1; ring
      _ ≤ ‖((σ * q : ℝ) : ℂ)‖ + ‖((q : ℝ) : ℂ) * I‖ := norm_sub_le _ _
      _ = q + q := by rw [norm_mul, norm_real, norm_real, norm_I, mul_one, norm_mul,
          Real.norm_eq_abs, Real.norm_eq_abs, hσ, abs_of_pos hq, one_mul]
      _ < r := by linarith)
  have hW : ∀ σ : ℝ, |σ| = 1 → v + (σ * q : ℝ) - (q : ℝ) * I ∈ Wd v S.η := fun σ hσ => by
    refine ⟨?_, by simp [hq]⟩
    have : (v + (σ * q : ℝ) - (q : ℝ) * I).re - v.re = σ * q := by simp
    rw [this, abs_mul, hσ, one_mul, abs_of_pos hq]; linarith
  set l := v + ((-1 : ℝ) * q : ℝ) - (q : ℝ) * I
  set u := v + ((1 : ℝ) * q : ℝ) - (q : ℝ) * I
  have hl := hball (-1) (by simp)
  have hl' := hW (-1) (by simp)
  have hu := hball 1 (by simp)
  have hu' := hW 1 (by simp)
  have hlr : l.re < v.re := by simp [l, hq]
  have hur : v.re < u.re := by simp [u, hq]
  have hlO := Wd_side S.gap hv hl' hlr.ne
  have huO := Wd_side S.gap hv hu' hur.ne'
  have c1 : IsPreconnected (S.s x '' (Q ∩ Om P)) := hQO.image _ ((S.s_cont _).mono
      inter_subset_right)
  have c2 : IsPreconnected (S.s (S.τ v x) '' (Q ∩ Om P)) := hQO.image _ ((S.s_cont _).mono
      inter_subset_right)
  have c3 : IsPreconnected (t '' (Q ∩ Wd v S.η)) := (hQc.inter (convex_Wd _
      _)).isPreconnected.image _ (ht.cont.mono inter_subset_right)
  have c4 := IsPreconnected.union (S.s x l) (s := S.s x '' (Q ∩ Om P)) (t := t '' (Q ∩ Wd v S.η))
      ⟨l, ⟨hl, hlO⟩, rfl⟩ ⟨l, ⟨hl, hl'⟩, ht.l l hl' hlr⟩ c1 c3
  have c5 := IsPreconnected.union (S.s (S.τ v x) u) (t := S.s (S.τ v x) '' (Q ∩ Om P))
      (mem_union_right _ (⟨u, ⟨hu, hu'⟩, ht.r u hu' hur⟩ : _ ∈ t '' (Q ∩ Wd v S.η))) ⟨u, ⟨hu,
      huO⟩, rfl⟩ c4 c2
  refine ⟨_, c5, ?_, .inl (.inl ⟨c, hc, rfl⟩), .inr ⟨c, hc, rfl⟩⟩
  rintro e ((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
  · rw [S.s_right _ hw.2]; exact ⟨hw.1, Om_sub hw.2⟩
  · rw [ht.right _ hw.2]; exact ⟨hw.1, Wd_sub S.gap hv hw.2⟩
  · rw [S.s_right _ hw.2]; exact ⟨hw.1, Om_sub hw.2⟩

end Slit

/-- A square. -/
def Sq (a : ℂ) (δ : ℝ) : Set ℂ := {z | |z.re - a.re| < δ ∧ |z.im - a.im| < δ}

lemma isOpen_Sq (a : ℂ) (δ : ℝ) : IsOpen (Sq a δ) :=
  (isOpen_lt (f := fun z : ℂ => |z.re - a.re|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun z : ℂ => |z.im - a.im|) (by fun_prop) continuous_const)

lemma convex_Sq (a : ℂ) (δ : ℝ) : Convex ℝ (Sq a δ) :=
  by
  have h : Convex ℝ {z : ℂ | |z.im - a.im| < δ} :=
    by
    have : {z : ℂ | |z.im - a.im| < δ} = {z | z.im < a.im + δ} ∩ {z | a.im - δ < z.im} := by
      ext z; simp only [mem_ofPred_eq, mem_inter_iff, abs_lt];
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [this]; exact (convex_halfSpace_im_lt _).inter (convex_halfSpace_im_gt _)
  exact (convex_strip _ _).inter h

/--
A square that contains all the points of `P` in its vertical strip is connected in the slit plane.
-/
lemma conn_Sq {P : Set ℂ} (hP : P.Finite) {a : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ v ∈ P, |v.re - a.re| < δ → v ∈ Sq a δ) :
    IsPreconnected (Sq a δ ∩ Om P) ∧ (Sq a δ ∩ Om P).Nonempty :=
  by
  obtain ⟨m, hm1, hm2, hm3⟩ :
    ∃ m : ℝ, m < a.im + δ ∧ a.im - δ < m ∧ ∀ v ∈ P, |v.re - a.re| < δ → v.im ≤ m :=
    by
    have h1 : ∀ᶠ m in 𝓝[<] (a.im + δ), ∀ v ∈ P, |v.re - a.re| < δ → v.im ≤ m :=
      by
      rw [hP.eventually_all]
      intro v hv
      by_cases h2 : |v.re - a.re| < δ
      · have h3 : v.im < a.im + δ := by have := (abs_lt.1 (h v hv h2).2).2; linarith
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h3)] with m hm _ using
          le_of_lt hm
      · exact .of_forall fun _ h' => absurd h' h2
    have h2 : ∀ᶠ m in 𝓝[<] (a.im + δ), a.im - δ < m :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))
    obtain ⟨m, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨m, h5, h4, h3⟩
  set T : Set ℂ := Sq a δ ∩ {z | m < z.im}
  have hT : Convex ℝ T := (convex_Sq a δ).inter (convex_halfSpace_im_gt _)
  have hTO : T ⊆ Sq a δ ∩ Om P := fun z hz =>
    ⟨hz.1, fun v hv h' => (hm3 v hv (h' ▸ hz.1.1)).trans_lt hz.2⟩
  set y₁ : ℝ := (m + (a.im + δ)) / 2
  have hy1 : m < y₁ := by simp only [y₁]; linarith
  have hy2 : y₁ < a.im + δ := by simp only [y₁]; linarith
  set c : ℂ := ⟨a.re, y₁⟩
  have hc : c ∈ T :=
    ⟨⟨by simp [c, hδ], by simp only [c, abs_lt]; constructor <;> linarith⟩, hy1⟩
  refine ⟨isPreconnected_of_forall c fun z hz => ?_, c, hTO hc⟩
  set V : Set ℂ := (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) '' Icc z.im (max z.im y₁)
  have hV : IsPreconnected V :=
    by
    refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
    have : (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) = fun y : ℝ => (z.re : ℂ) + (y : ℂ) * I := by
      funext y; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have hzs := hz.1
  have hz2 := abs_lt.1 hzs.2
  refine
    ⟨V ∪ T, union_subset ?_ hTO, .inr hc, .inl ⟨z.im, ⟨le_rfl, le_max_left _ _⟩, rfl⟩, ?_⟩
  · rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    have h3 : y < a.im + δ := h2.trans_lt (max_lt (by linarith) hy2)
    exact
      ⟨⟨hzs.1, by simp only [abs_lt]; constructor <;> linarith⟩, fun v hv h' =>
        (hz.2 v hv h').trans_le h1⟩
  · refine
      hV.union (⟨z.re, max z.im y₁⟩ : ℂ) ⟨_, ⟨le_max_left _ _, le_rfl⟩, rfl⟩
        ⟨⟨hzs.1, ?_⟩, hy1.trans_le (le_max_right _ _)⟩ hT.isPreconnected
    have h3 : max z.im y₁ < a.im + δ := max_lt (by linarith) hy2
    have h4 := le_max_left z.im y₁
    simp only [abs_lt]; constructor <;> linarith

end MLC.Surf

end

section
open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Surf

/-! ## 7. A normal form for disjoint disks and a finite set -/

/-- the profile of a radial contraction -/
noncomputable def prof (a b R r : ℝ) : ℝ := if r ≤ R then b + (r - a) * ((R - b) / (R - a)) else r

lemma prof_cont {a b R : ℝ} (ha : a < R) : Continuous (prof a b R) := by
  refine Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const fun r hr => ?_
  have : R - a ≠ 0 := by linarith
  subst hr; change b + (r - a) * ((r - b) / (r - a)) = r
  field_simp; ring

lemma prof_ge {a b R r : ℝ} (ha : a < R) (hb : b < R) (hr : a ≤ r) : b ≤ prof a b R r :=
  by
  unfold prof; split_ifs with h
  · have : 0 ≤ (r - a) * ((R - b) / (R - a)) :=
      mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))
    linarith
  · linarith

lemma prof_inv {a b R r : ℝ} (ha : a < R) (hb : b < R) (_ : a ≤ r) :
    prof b a R (prof a b R r) = r :=
  by
  have h1 : R - a ≠ 0 := by linarith
  have h2 : R - b ≠ 0 := by linarith
  by_cases h : r ≤ R
  · have h3 : prof a b R r = b + (r - a) * ((R - b) / (R - a)) := ite_eq_left h
    have h4 : prof a b R r ≤ R := by
      rw [h3]
      have : (r - a) * ((R - b) / (R - a)) ≤ (R - a) * ((R - b) / (R - a)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by linarith) (by linarith))
      rw [mul_div_cancel₀ _ h1] at this; linarith
    rw [show prof b a R (prof a b R r) = a + (prof a b R r - b) * ((R - a) / (R - b)) from
        ite_eq_left h4,
      h3]
    field_simp; ring
  · have h3 : prof a b R r = r := ite_eq_right h
    rw [h3]; exact ite_eq_right h

/-- the radial contraction -/
noncomputable def rad (a b R : ℝ) (z : ℂ) : ℂ := ((prof a b R (max ‖z‖ a) / max ‖z‖ a : ℝ) : ℂ) * z

lemma rad_cont {a b R : ℝ} (ha0 : 0 < a) (ha : a < R) : Continuous (rad a b R) := by
  have h1 : Continuous fun z : ℂ => max ‖z‖ a := by fun_prop
  refine (continuous_ofReal.comp (((prof_cont ha).comp h1).div h1 fun z => ?_)).mul continuous_id
  exact (ha0.trans_le (le_max_right _ _)).ne'

lemma prof_self {a b R : ℝ} (ha : a < R) : prof a b R a = b := by rw [prof, ite_eq_left ha.le]; ring

lemma norm_rad {a b R : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (ha : a < R) (hb : b < R) (z : ℂ) :
    ‖rad a b R z‖ = if ‖z‖ ≤ a then b / a * ‖z‖ else prof a b R ‖z‖ := by
  rw [rad, norm_mul, norm_real, Real.norm_eq_abs]
  split_ifs with h
  · rw [max_eq_right h, prof_self ha, abs_of_pos (by positivity)]
  · push Not at h
    have h1 := prof_ge ha hb h.le
    have h2 : 0 < ‖z‖ := ha0.trans h
    rw [max_eq_left h.le, abs_of_nonneg (by have : 0 ≤ prof a b R ‖z‖ := by linarith
                                            positivity)]
    field_simp

lemma rad_inv {a b R : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (ha : a < R) (hb : b < R) (z : ℂ) :
    rad b a R (rad a b R z) = z :=
  by
  have hn := norm_rad ha0 hb0 ha hb z
  by_cases h : ‖z‖ ≤ a
  · rw [ite_eq_left h] at hn
    have h1 : ‖rad a b R z‖ ≤ b := by
      rw [hn]; calc
        b / a * ‖z‖ ≤ b / a * a := by gcongr
        _ = b := by field_simp
    rw [rad, max_eq_right h1, prof_self hb, rad, max_eq_right h, prof_self ha, ← mul_assoc,
      ← ofReal_mul]
    have : a / b * (b / a) = 1 := by field_simp
    rw [this]; simp
  · rw [ite_eq_right h] at hn
    push Not at h
    have h1 := prof_ge ha hb h.le
    have h2 : 0 < ‖z‖ := ha0.trans h
    have h3 : 0 < prof a b R ‖z‖ := by linarith
    rw [rad, hn, max_eq_left h1, prof_inv ha hb h.le, rad, max_eq_left h.le, ← mul_assoc, ←
      ofReal_mul]
    have : ‖z‖ / prof a b R ‖z‖ * (prof a b R ‖z‖ / ‖z‖) = 1 := by field_simp
    rw [this]; simp

lemma rad_off {a b R : ℝ} (ha0 : 0 < a) (ha : a < R) {z : ℂ} (hz : R < ‖z‖) : rad a b R z = z := by
  have h : a ≤ ‖z‖ := by linarith
  have h1 : prof a b R ‖z‖ = ‖z‖ := ite_eq_right (by linarith)
  have h2 : ‖z‖ ≠ 0 := by linarith
  rw [rad, max_eq_left h, h1, div_self h2]; simp

open scoped Classical in
/-- a map of the plane, transported to the disk `range β` -/
noncomputable def cj (β h : ℂ → ℂ) (z : ℂ) : ℂ := if hz : ∃ w, β w = z then β (h hz.choose) else z

lemma cj_apply {β h : ℂ → ℂ} (hβ : Injective β) (w : ℂ) : cj β h (β w) = β (h w) := by
  classical
  have hz : ∃ w', β w' = β w := ⟨w, rfl⟩
  rw [cj, dite_eq_left hz, hβ hz.choose_spec]

open scoped Classical in
lemma cj_off {β h : ℂ → ℂ} {z : ℂ} (hz : z ∉ range β) : cj β h z = z := dite_eq_right hz

lemma cj_cont {β h : ℂ → ℂ} (hβ : IsOpenEmbedding β) (hh : Continuous h) {R : ℝ}
    (hR : ∀ z, R < ‖z‖ → h z = z) : Continuous (cj β h) :=
  by
  classical
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ range β
  · obtain ⟨w, rfl⟩ := hz
    rw [hβ.continuousAt_iff.symm]
    have : cj β h ∘ β = β ∘ h := funext (cj_apply hβ.injective)
    rw [this]; exact (hβ.continuous.comp hh).continuousAt
  · have hc : IsClosed (β '' closedBall 0 R) :=
      ((isCompact_closedBall _ _).image hβ.continuous).isClosed
    have h1 : cj β h =ᶠ[𝓝 z] id :=
      by
      filter_upwards [hc.isOpen_compl.mem_nhds fun h' =>
          hz (image_subset_range _ _ h')] with
        y hy
      by_cases hy' : y ∈ range β
      · obtain ⟨w, rfl⟩ := hy'
        rw [cj_apply hβ.injective, hR w, id]
        by_contra! h2
        exact hy ⟨w, by simpa using h2, rfl⟩
      · exact cj_off hy'
    exact continuousAt_id.congr h1.symm

/--
A compact subset of a disk can be shrunk inside the disk to a small neighborhood of the center.
-/
lemma exists_shrink {β : ℂ → ℂ} (hβ : IsOpenEmbedding β) {K : Set ℂ} (hK : IsCompact K)
    (hKβ : K ⊆ range β) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c : ℂ ≃ₜ ℂ,
      (∀ z ∈ K, c z ∈ ball (β 0) ρ) ∧
        (∀ z ∉ range β, c z = z) ∧ ∀ z, c z ∈ range β ↔ z ∈ range β :=
  by
  classical
  have hK' : IsCompact (β ⁻¹' K) := hβ.isEmbedding.isInducing.isCompact_preimage' hK hKβ
  obtain ⟨a₀, ha₀⟩ := hK'.isBounded.exists_norm_le
  set a := |a₀| + 1
  have ha0 : 0 < a := by positivity
  obtain ⟨b₀, hb₀, hb₀'⟩ :=
    Metric.isOpen_iff.1 (isOpen_ball.preimage hβ.continuous) 0
      (mem_ball_self hρ : β 0 ∈ ball (β 0) ρ)
  set b := b₀ / 2
  have hb0 : 0 < b := by positivity
  set R := a + b
  have ha : a < R := by simp only [R]; linarith
  have hb : b < R := by simp only [R]; linarith
  have hi :
    ∀ a b,
      0 < a → 0 < b → a < R → b < R → LeftInverse (cj β (rad b a R)) (cj β (rad a b R)) :=
    fun a b ha0 hb0 ha hb z => by
    by_cases hz : z ∈ range β
    · obtain ⟨w, rfl⟩ := hz
      rw [cj_apply hβ.injective, cj_apply hβ.injective, rad_inv ha0 hb0 ha hb]
    · rw [cj_off hz, cj_off hz]
  let c : ℂ ≃ₜ ℂ :=
    { toFun := cj β (rad a b R)
      invFun := cj β (rad b a R)
      left_inv := hi a b ha0 hb0 ha hb
      right_inv := hi b a hb0 ha0 hb ha
      continuous_toFun := cj_cont hβ (rad_cont ha0 ha) fun z hz => rad_off ha0 ha hz
      continuous_invFun := cj_cont hβ (rad_cont hb0 hb) fun z hz => rad_off hb0 hb hz }
  have hc : ∀ z, c z = cj β (rad a b R) z := fun _ => rfl
  refine ⟨c, fun z hz => ?_, fun z hz => by rw [hc, cj_off hz], fun z => ?_⟩
  · obtain ⟨w, rfl⟩ := hKβ hz
    rw [hc, cj_apply hβ.injective]
    refine hb₀' ?_
    have h1 : ‖w‖ ≤ a := (ha₀ w hz).trans (by simp only [a]; linarith [le_abs_self a₀])
    rw [mem_ball_zero_iff, norm_rad ha0 hb0 ha hb, ite_eq_left h1]
    calc
      b / a * ‖w‖ ≤ b / a * a := by gcongr
      _ = b := by field_simp
      _ < b₀ := by simp only [b]; linarith
  · rw [hc]
    by_cases hz : z ∈ range β
    · obtain ⟨w, rfl⟩ := hz
      rw [cj_apply hβ.injective];
      exact ⟨fun _ => mem_range_self _, fun _ => mem_range_self _⟩
    · rw [cj_off hz]

/-- The shear `x + i y ↦ x + t y + i y`. -/
noncomputable def shear (t : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := z + ((t * z.im : ℝ) : ℂ)
  invFun z := z - ((t * z.im : ℝ) : ℂ)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma shear_re (t : ℝ) (z : ℂ) : (shear t z).re = z.re + t * z.im := by
  change (z + ((t * z.im : ℝ) : ℂ)).re = _; rw [add_re, ofReal_re]
lemma shear_im (t : ℝ) (z : ℂ) : (shear t z).im = z.im := by
  change (z + ((t * z.im : ℝ) : ℂ)).im = _; rw [add_im, ofReal_im, add_zero]

/-- Only finitely many shears identify the real parts of two points of a finite set. -/
lemma finite_bad {Q : Set ℂ} (hQ : Q.Finite) :
    {t : ℝ | ∃ u ∈ Q, ∃ w ∈ Q, u ≠ w ∧ (shear t u).re = (shear t w).re}.Finite :=
  by
  refine
    ((hQ.prod hQ).image fun q : ℂ × ℂ => (q.2.re - q.1.re) / (q.1.im - q.2.im)).subset ?_
  rintro t ⟨u, hu, w, hw, hne, h⟩
  rw [shear_re, shear_re] at h
  have h1 : u.im - w.im ≠ 0 := fun h1 =>
    hne (Complex.ext (by rw [sub_eq_zero.1 h1] at h; linarith) (sub_eq_zero.1 h1))
  exact ⟨(u, w), ⟨hu, hw⟩, by simp only; rw [div_eq_iff h1]; linarith⟩

lemma injOn_of_not_bad {Q : Set ℂ} {t : ℝ}
    (h : t ∉ {t : ℝ | ∃ u ∈ Q, ∃ w ∈ Q, u ≠ w ∧ (shear t u).re = (shear t w).re}) :
    InjOn re (shear t '' Q) :=
  by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ he
  by_contra hne
  exact h ⟨u, hu, w, hw, fun h' => hne (by rw [h']), he⟩

variable {ι : Type*}

/-- Shrinking finitely many disjoint disks at once. -/
lemma exists_shrinks {W K : ι → Set ℂ} {β : ι → ℂ → ℂ} (hβ : ∀ i, IsOpenEmbedding (β i))
    (hW : ∀ i, range (β i) = W i) (hd : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hK : ∀ i, IsCompact (K i)) (hKW : ∀ i, K i ⊆ W i) {ρ : ℝ} (hρ : 0 < ρ) (S : Finset ι) :
    ∃ c : ℂ ≃ₜ ℂ,
      (∀ i ∈ S, ∀ z ∈ K i, c z ∈ ball (β i 0) ρ) ∧
        (∀ i ∉ S, ∀ z ∈ W i, c z = z) ∧ ∀ i z, c z ∈ W i ↔ z ∈ W i :=
  by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl ℂ, by simp, fun _ _ _ _ => rfl, fun _ _ => Iff.rfl⟩
  | @insert j S hj ih =>
    obtain ⟨c, h1, h2, h3⟩ := ih
    obtain ⟨d, d1, d2, d3⟩ := exists_shrink (hβ j) (hK j) (hW j ▸ hKW j) hρ
    rw [hW j] at d2 d3
    have hoff : ∀ i ≠ j, ∀ z ∈ W i, d z = z := fun i hi z hz =>
      d2 z fun h => disjoint_left.1 (hd i j hi) hz h
    refine ⟨c.trans d, fun i hi z hz => ?_, fun i hi z hz => ?_, fun i z => ?_⟩
    · change d (c z) ∈ _
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [h2 i hj z (hKW i hz)]; exact d1 z hz
      · have hne : i ≠ j := fun h => hj (h ▸ hi)
        rw [hoff i hne _ ((h3 i z).2 (hKW i hz))]; exact h1 i hi z hz
    · change d (c z) = z
      rw [Finset.mem_insert, not_or] at hi
      rw [h2 i hi.2 z hz, hoff i hi.1 z hz]
    · change d (c z) ∈ W i ↔ _
      by_cases h : i = j
      · subst h; rw [d3, h3]
      · constructor
        · intro h4
          by_cases h5 : c z ∈ W j
          · exact absurd h4 fun h4 => disjoint_left.1 (hd i j h) h4 ((d3 _).2 h5)
          · rwa [d2 _ h5, h3] at h4
        · intro h4
          have h5 := (h3 i z).2 h4
          rwa [hoff i h _ h5]

/-- **Normal form.** Finitely many disjoint disks, with compact subsets `K i`, and a finite set
`P` in the plane are moved by a
homeomorphism so that the `K i` go into squares, over disjoint intervals, whose preimages lie in
the disks, and the points of `P` have
distinct real parts. -/
theorem normal_form [Finite ι] {W K : ι → Set ℂ} (hW : ∀ i, Cell (W i)) (hd : ∀ i j,
    i ≠ j → Disjoint (W i) (W j))
    (hK : ∀ i, IsCompact (K i)) (hKW : ∀ i, K i ⊆ W i) {P : Set ℂ} (hP : P.Finite) :
    ∃ (Ψ : ℂ ≃ₜ ℂ) (a : ι → ℂ) (δ : ℝ), 0 < δ ∧ (∀ i, K i ⊆ Ψ ⁻¹' Sq (a i) δ) ∧ (∀ i,
        Ψ ⁻¹' Sq (a i) δ ⊆ W i) ∧
      (∀ i j, i ≠ j → 2 * δ ≤ |(a i).re - (a j).re|) ∧ InjOn re (Ψ '' P) := by
  classical
  have := Fintype.ofFinite ι
  choose β hβ hβW using hW
  set q : ι → ℂ := fun i => β i 0
  have hqW : ∀ i, q i ∈ W i := fun i => hβW i ▸ mem_range_self _
  have hq : ∀ i j, i ≠ j → q i ≠ q j := fun i j h h' => disjoint_left.1 (hd i j h) (hqW i)
      (h' ▸ hqW j)
  obtain ⟨t₀, ht₀⟩ := (finite_bad (finite_range q)).infinite_compl.nonempty
  have hgap : ∃ δ₀ > 0, ∀ i j, i ≠ j → 2 * δ₀ < |(shear t₀ (q i)).re - (shear t₀ (q j)).re| := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * δ < |(shear t₀ (q i)).re - (shear t₀ (q
        j)).re| := by
      rw [eventually_all]; intro i; rw [eventually_all]; intro j
      by_cases hij : i = j
      · exact .of_forall fun _ h => absurd hij h
      have h1 : 0 < |(shear t₀ (q i)).re - (shear t₀ (q j)).re| := abs_pos.2 (sub_ne_zero.2 fun h =>
        ht₀ ⟨_, mem_range_self i, _, mem_range_self j, hq i j hij, h⟩)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos h1))] with δ hδ _
      have := mem_Iio.1 hδ
      linarith
    obtain ⟨δ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  obtain ⟨δ₀, hδ₀, hgap⟩ := hgap
  have hrad : ∃ r > 0, ∀ i, ball (q i) r ⊆ W i := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ball (q i) r ⊆ W i := by
      rw [eventually_all]; intro i
      obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 (hβW i ▸ (hβ i).isOpen_range) (q i) (hqW i)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with s hs
      exact (ball_subset_ball (le_of_lt hs)).trans h1
    obtain ⟨r, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨r, h2, h1⟩
  obtain ⟨r, hr, hrW⟩ := hrad
  set M := 3 + |t₀|
  have hM : 0 < M := by positivity
  set δ := min δ₀ (r / M)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ δ₀ := min_le_left _ _
  have hδ2 : δ * M ≤ r := (le_div_iff₀ hM).1 (min_le_right _ _)
  obtain ⟨c, c1, -, c3⟩ := exists_shrinks hβ hβW hd hK hKW (ρ := δ / M) (by positivity) Finset.univ
  -- the final shear
  have hev : ∀ᶠ t in 𝓝[≠] t₀, (|t - t₀| < 1 ∧ ∀ i j, i ≠ j → 2 * δ < |(shear t (q i)).re - (shear
      t (q j)).re|) ∧
      t ∉ {t : ℝ | ∃ u ∈ c '' P, ∃ w ∈ c '' P, u ≠ w ∧ (shear t u).re = (shear t w).re} := by
    have h0 : ∀ᶠ t in 𝓝 t₀, |t - t₀| < 1 := by
      have : ContinuousAt (fun t => |t - t₀|) t₀ := by fun_prop
      exact this.eventually_lt_const (by simp)
    have h1 : ∀ᶠ t in 𝓝 t₀, ∀ i j, i ≠ j → 2 * δ < |(shear t (q i)).re - (shear t (q j)).re| := by
      rw [eventually_all]; intro i; rw [eventually_all]; intro j
      by_cases hij : i = j
      · exact .of_forall fun _ h => absurd hij h
      have : ContinuousAt (fun t => |(shear t (q i)).re - (shear t (q j)).re|) t₀ :=
          by simp only [shear_re]; fun_prop
      filter_upwards [this.eventually_const_lt ((mul_le_mul_of_nonneg_left hδ1
          two_pos.le).trans_lt (hgap i j hij))] with t ht _ using ht
    have h2 : ∀ᶠ t in 𝓝[≠] t₀, t ∉ {t : ℝ | ∃ u ∈ c '' P, ∃ w ∈ c '' P, u ≠ w ∧ (shear t u).re =
        (shear t w).re} := by
      have hf := finite_bad (hP.image c)
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hf.sdiff (t :=
          {t₀})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl), self_mem_nhdsWithin]
          with t ht ht' h
      exact ht ⟨h, ht'⟩
    exact Eventually.and (mem_nhdsWithin_of_mem_nhds (h0.and h1)) h2
  obtain ⟨t, ⟨ht0, ht1⟩, ht2⟩ := hev.exists
  have htM : 1 + |t| < M := by
    have := abs_sub_abs_le_abs_sub t t₀
    simp only [M]; linarith
  refine ⟨c.trans (shear t), fun i => shear t (q i), δ, hδ, fun i z hz => ?_, fun i z hz => ?_,
      fun i j hij => (ht1 i j hij).le, ?_⟩
  · have h1 := c1 i (Finset.mem_univ i) z hz
    rw [mem_ball, dist_eq_norm] at h1
    have h2 := (abs_re_le_norm (c z - q i)).trans_lt h1
    have h3 := (abs_im_le_norm (c z - q i)).trans_lt h1
    rw [sub_re] at h2; rw [sub_im] at h3
    have h5 : δ / M * (1 + |t|) ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hM]; gcongr
    have h6 : 0 < δ / M := by positivity
    have h7 := abs_nonneg t
    change |(shear t (c z)).re - _| < δ ∧ |(shear t (c z)).im - _| < δ
    rw [shear_re, shear_im, shear_re, shear_im]
    refine ⟨?_, by nlinarith⟩
    calc |(c z).re + t * (c z).im - ((q i).re + t * (q i).im)| = |((c z).re - (q i).re)
        + t * ((c z).im - (q i).im)| := by congr 1; ring
      _ ≤ |(c z).re - (q i).re| + |t| * |(c z).im - (q i).im| := (abs_add_le _ _).trans (by rw
          [abs_mul])
      _ < δ / M + |t| * (δ / M) := by have := mul_le_mul_of_nonneg_left h3.le h7; linarith
      _ ≤ δ := by linarith
  · obtain ⟨h1, h2⟩ : |(shear t (c z)).re - (shear t (q i)).re| < δ ∧ |(shear t (c z)).im - (shear
      t (q i)).im| < δ := hz
    rw [shear_re, shear_re] at h1; rw [shear_im, shear_im] at h2
    refine (c3 i z).1 (hrW i ?_)
    rw [mem_ball, dist_eq_norm]
    have h7 := abs_nonneg t
    have h3 : |(c z).re - (q i).re| < δ + |t| * δ := by
      calc |(c z).re - (q i).re| = |((c z).re + t * (c z).im - ((q i).re + t * (q i).im))
          - t * ((c z).im - (q i).im)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
        _ < δ + |t| * δ := by rw [abs_mul]; have := mul_le_mul_of_nonneg_left h2.le h7; linarith
    calc ‖c z - q i‖ ≤ |(c z - q i).re| + |(c z - q i).im| := norm_le_abs_re_add_abs_im _
      _ < δ + |t| * δ + δ := by rw [sub_re, sub_im]; linarith
      _ = δ * (2 + |t|) := by ring
      _ ≤ δ * M := by
        have := abs_sub_abs_le_abs_sub t t₀
        gcongr; simp only [M]; linarith
      _ ≤ r := hδ2
  · have : (c.trans (shear t)) '' P = shear t '' (c '' P) := by rw [image_image]; rfl
    rw [this]; exact injOn_of_not_bad ht2

/-- Squares are disks. -/
lemma cell_Sq (a : ℂ) {δ : ℝ} (hδ : 0 < δ) : Cell (Sq a δ) := by
  let u := OpenPartialHomeomorph.univBall (E := ℝ) (P := ℝ) a.re δ
  let v := OpenPartialHomeomorph.univBall (E := ℝ) (P := ℝ) a.im δ
  let e := (Complex.equivRealProdCLM.toHomeomorph)
  let w := (e.toOpenPartialHomeomorph.trans (u.prod v)).trans e.symm.toOpenPartialHomeomorph
  have hs : w.source = univ := by simp [w, u, v]
  have ht : w.target = Sq a δ := by
    ext z
    simp [w, u, v, OpenPartialHomeomorph.univBall_target _ hδ, Sq, e, Real.dist_eq]
  refine ⟨w, w.isOpenEmbedding hs, ?_⟩
  rw [← image_univ, ← hs, w.image_source_eq_target, ht]

lemma Cell.preimage {D : Set ℂ} (h : Cell D) (Ψ : ℂ ≃ₜ ℂ) : Cell (Ψ ⁻¹' D) :=
  by
  obtain ⟨β, h1, rfl⟩ := h
  exact
    ⟨Ψ.symm ∘ β, Ψ.symm.isOpenEmbedding.comp h1, by
      rw [range_comp, Ψ.symm.image_eq_preimage_symm]; rfl⟩

end MLC.Surf

end

section
open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Surf

/-! ## 8. The covering `F^n` and its monodromy -/

/-- The critical values `F^{k+1}(x₀)`, `k < n`, of `F^n`. -/
def CV (F : ℂ → ℂ) (x₀ : ℂ) (n : ℕ) : Set ℂ := (fun k => F^[k + 1] x₀) '' {k | k < n}

lemma finite_CV (F : ℂ → ℂ) (x₀ : ℂ) (n : ℕ) : (CV F x₀ n).Finite := (finite_lt_nat n).image _

namespace Dbl
variable {F : ℂ → ℂ} {x₀ : ℂ} (B : Dbl F x₀)
include B

lemma finite_pre {T : Set ℂ} (hT : T.Finite) (n : ℕ) : (F^[n] ⁻¹' T).Finite := by
  have h1 : ∀ T : Set ℂ, T.Finite → (F ⁻¹' T).Finite := fun T hT => by
    have h2 := (B.card_pre (T := T \ {F x₀}) hT.sdiff fun h => h.2 rfl).1
    refine (h2.union (finite_singleton x₀)).subset fun z hz => ?_
    by_cases h : z = x₀
    · exact .inr h
    · exact .inl ⟨hz, fun h' => h (B.single z h')⟩
  induction n with
  | zero => simpa
  | succ n ih => rw [iterate_succ]; exact h1 _ ih

lemma locHomeo_iter (n : ℕ) : IsLocalHomeomorphOn F^[n] (F^[n] ⁻¹' (CV F x₀ n)ᶜ) := by
  induction n with
  | zero => exact (Homeomorph.refl ℂ).isLocalHomeomorph.isLocalHomeomorphOn
  | succ n ih =>
    rw [iterate_succ]
    refine
      IsLocalHomeomorphOn.comp (g := F^[n]) (t := F^[n] ⁻¹' (CV F x₀ n)ᶜ) ih
        (B.locHomeo.mono ?_) ?_
    · rintro z hz rfl; exact hz ⟨n, Nat.lt_succ_self n, iterate_succ_apply F n z⟩
    · rintro z hz ⟨k, hk, h⟩; exact hz ⟨k, Nat.lt_succ_of_lt hk, h⟩

/-- `F^n` is a covering off its critical values. -/
lemma cov_iter (n : ℕ) : IsCoveringMapOn F^[n] (CV F x₀ n)ᶜ := by
  have hp : IsProperMap F^[n] := by
    induction n with
    | zero => exact isProperMap_id
    | succ n ih => rw [iterate_succ]; exact ih.comp B.proper
  refine hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun w _ => ?_) fun z hz => ?_
  · exact B.finite_pre (finite_singleton w) n
  · obtain ⟨e, h1, h2⟩ := B.locHomeo_iter n z hz
    exact ⟨e, h1, h2⟩

lemma isOpenMap_iter (n : ℕ) : IsOpenMap F^[n] := by
  induction n with
  | zero => exact IsOpenMap.id
  | succ n ih => rw [iterate_succ]; exact ih.comp B.isOpenMap

end Dbl

/--
The normal form of the disks around the cycle and of the critical values of `F^n`, with a base
point.
-/
structure Frame (F : ℂ → ℂ) (x₀ : ℂ) {p : ℕ} (K : ZMod p → Set ℂ) (n : ℕ) where
  dbl : Dbl F x₀
  cyc : Cyc F x₀ K
  /-- The homeomorphism that gives the normal-form coordinates of the disks. -/
  Ψ : ℂ ≃ₜ ℂ
  /-- The centers of the squares containing the cycle sets in those coordinates. -/
  a : ZMod p → ℂ
  /-- The common size parameter for the containing squares. -/
  δ : ℝ
  δ_pos : 0 < δ
  sub : ∀ i, K i ⊆ Ψ ⁻¹' Sq (a i) δ
  sep : ∀ i j, i ≠ j → 2 * δ ≤ |(a i).re - (a j).re|
  inj : InjOn re (Ψ '' CV F x₀ n)
  /-- The base point used in the complement of the critical values in frame coordinates. -/
  b : ℂ
  mem : b ∈ Om (Ψ '' CV F x₀ n)

namespace Frame
variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ} (R : Frame F x₀ K n)

/-- the disk `B_i` around `K_i` -/
def W (i : ZMod p) : Set ℂ := R.Ψ ⁻¹' Sq (R.a i) R.δ

lemma nbds : Nbds K R.W where
  cell := fun i => (cell_Sq _ R.δ_pos).preimage R.Ψ
  sub := R.sub
  disj := fun i j hij => disjoint_left.2 fun z hz hz' => by
    have h1 := R.sep i j hij
    have h2 : |(R.Ψ z).re - (R.a i).re| < R.δ := hz.1
    have h3 : |(R.Ψ z).re - (R.a j).re| < R.δ := hz'.1
    have h4 := abs_sub_le (R.a i).re (R.Ψ z).re (R.a j).re
    rw [abs_sub_comm (R.a i).re (R.Ψ z).re] at h4; linarith

/-- the critical values of `F^n` in the normal form -/
def P : Set ℂ := R.Ψ '' CV F x₀ n

/-- `g = F^n` read in the normal form -/
def G (z : ℂ) : ℂ := R.Ψ (F^[n] z)

lemma slit : Slit R.G R.P R.b where
  fin := (finite_CV F x₀ n).image _
  inj := R.inj
  cov := by
    have := (R.dbl.cov_iter n).homeomorph_comp R.Ψ
    have e1 : R.Pᶜ = R.Ψ '' (CV F x₀ n)ᶜ := (image_compl_eq R.Ψ.bijective).symm
    rw [e1, R.Ψ.image_eq_preimage_symm]; exact this
  mem := R.mem

lemma isOpenMap_G : IsOpenMap R.G := R.Ψ.isOpenMap.comp (R.dbl.isOpenMap_iter n)

lemma cont_G : Continuous R.G := R.Ψ.continuous.comp (R.dbl.cont.iterate n)

/-- the sheets of `g`: its fiber over the base point -/
abbrev Sheet : Type := R.G ⁻¹' {R.b}

instance : Finite R.Sheet :=
  by
  have h : R.G ⁻¹' {R.b} = F^[n] ⁻¹' {R.Ψ.symm R.b} := by
    ext z; simp only [mem_preimage, mem_singleton_iff, G];
    exact ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
  have h2 : (R.G ⁻¹' { R.b }).Finite := h ▸ R.dbl.finite_pre (finite_singleton _) n
  exact h2

/-- the monodromy of `g` around its critical value `F^{k+1}(x₀)` -/
noncomputable def loop (k : ℕ) : Equiv.Perm R.Sheet := R.slit.τ (R.Ψ (F^[k + 1] x₀))

/-- the generators over `B_i` -/
noncomputable def gens (i : ZMod p) : Set (Equiv.Perm R.Sheet) :=
  R.loop '' {k | k < n ∧ ((k : ℕ) + 1 : ZMod p) = i}

lemma cv_mem {k : ℕ} (hk : k < n) : R.Ψ (F^[k + 1] x₀) ∈ R.P := ⟨_, ⟨k, hk, rfl⟩, rfl⟩

lemma cv_Sq (k : ℕ) : R.Ψ (F^[k + 1] x₀) ∈ Sq (R.a ((k : ℕ) + 1)) R.δ := by
  have := R.cyc.cv k; push_cast at this; exact R.sub _ this

lemma index {i j : ZMod p} {u v : ℝ} (h : |u - (R.a i).re| < R.δ)
    (h' : |v - (R.a j).re| < R.δ) (huv : u = v) : i = j :=
  by
  subst huv
  by_contra hij
  have h1 := R.sep i j hij
  have h4 := abs_sub_le (R.a i).re u (R.a j).re
  rw [abs_sub_comm (R.a i).re u] at h4; linarith

lemma strip_Sq (i : ZMod p) : ∀ v ∈ R.P, |v.re - (R.a i).re| < R.δ → v ∈ Sq (R.a i) R.δ := by
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ h
  have h1 := R.cv_Sq k
  rwa [← R.index h h1.1 rfl] at h1

/-- a base point in `B_i` -/
noncomputable def c (i : ZMod p) : ℂ := (conn_Sq R.slit.fin R.δ_pos (R.strip_Sq i)).2.some

lemma c_mem (i : ZMod p) : R.c i ∈ Sq (R.a i) R.δ ∩ Om R.P :=
  (conn_Sq R.slit.fin R.δ_pos (R.strip_Sq i)).2.some_mem

/-- the point of the sheet `x` over the base point of `B_i` -/
noncomputable def pt (i : ZMod p) (x : R.Sheet) : ℂ := R.slit.s x (R.c i)

lemma G_pt (i : ZMod p) (x : R.Sheet) : R.G (R.pt i x) = R.c i := R.slit.s_right x (R.c_mem i).2

lemma mem_W {i : ZMod p} {z : ℂ} : F^[n] z ∈ R.W i ↔ R.G z ∈ Sq (R.a i) R.δ := Iff.rfl

lemma pt_mem (i : ZMod p) (x : R.Sheet) : F^[n] (R.pt i x) ∈ R.W i := by
  rw [mem_W, G_pt]; exact (R.c_mem i).1

/-- the components of `g⁻¹(B_i)` -/
def Disk : Type :=
  { q : ZMod p × Set ℂ //
    ∃ z, F^[n] z ∈ R.W q.1 ∧ connectedComponentIn (F^[n] ⁻¹' R.W q.1) z = q.2 }

/-- the component of `z` -/
noncomputable def disk (i : ZMod p) (z : ℂ) (hz : F^[n] z ∈ R.W i) : R.Disk :=
  ⟨(i, connectedComponentIn (F^[n] ⁻¹' R.W i) z), z, hz, rfl⟩

lemma disk_eq {i : ZMod p} {z w : ℂ} (hz : F^[n] z ∈ R.W i) (hw : F^[n] w ∈ R.W i) :
    R.disk i z hz = R.disk i w hw ↔ w ∈ connectedComponentIn (F^[n] ⁻¹' R.W i) z := by
  constructor
  · intro h
    have h1 : connectedComponentIn (F^[n] ⁻¹' R.W i) z = connectedComponentIn (F^[n] ⁻¹' R.W i) w :=
      congrArg (fun q : R.Disk => q.val.2) h
    rw [h1]; exact mem_connectedComponentIn hw
  · exact fun h => Subtype.ext (congrArg (Prod.mk i) (connectedComponentIn_eq h))

/-- the disk over `B_i` that contains the sheet `x` -/
noncomputable def dk (i : ZMod p) (x : R.Sheet) : R.Disk := R.disk i (R.pt i x) (R.pt_mem i x)

/-- a set of sheets that is preserved by the generators is preserved by the group -/
lemma orbit_iff (T : Set (Equiv.Perm R.Sheet)) (x : R.Sheet) {t : Equiv.Perm R.Sheet}
    (ht : t ∈ T) (y : R.Sheet) :
    y ∈ MulAction.orbit (Subgroup.closure T) x ↔
      t y ∈ MulAction.orbit (Subgroup.closure T) x :=
  by
  have h1 :
    MulAction.orbit (Subgroup.closure T) (t y) = MulAction.orbit (Subgroup.closure T) y :=
    MulAction.orbit_eq_iff.2 ⟨⟨t, Subgroup.subset_closure ht⟩, rfl⟩
  rw [MulAction.mem_orbit_symm, MulAction.mem_orbit_symm (a₂ := x), h1]

/-- **Disks over `B_i` are the orbits of the local monodromy group.** -/
theorem dk_eq (i : ZMod p) (x y : R.Sheet) :
    R.dk i x = R.dk i y ↔ y ∈ MulAction.orbit (Subgroup.closure (R.gens i)) x :=
  by
  constructor
  · intro h
    have h1 := (R.disk_eq _ _).1 h
    set D := connectedComponentIn (F^[n] ⁻¹' R.W i) (R.pt i x)
    have hD := level R.dbl R.cyc R.nbds i n (R.pt i x) (R.pt_mem i x)
    have hf : (R.G ⁻¹' R.P).Finite :=
      by
      have : R.G ⁻¹' R.P = F^[n] ⁻¹' CV F x₀ n := by
        ext z; simp only [mem_preimage, G, P, mem_image, R.Ψ.injective.eq_iff, exists_eq_right]
      rw [this]; exact R.dbl.finite_pre (finite_CV F x₀ n) n
    have hC := isPreconnected_sdiff_finite hD.1.isOpen hD.1.conn.isPreconnected hf
    have hm : ∀ x, R.pt i x ∈ D → R.pt i x ∈ D \ R.G ⁻¹' R.P := fun x hx =>
      ⟨hx, fun h => by rw [mem_preimage, G_pt] at h; exact Om_sub (R.c_mem i).2 h⟩
    refine
      R.slit.stays hC (fun e he => he.2) ?_ (R.c_mem i).2 (R.c_mem i).2
        (hm x (mem_connectedComponentIn (R.pt_mem i x))) (hm y h1)
        (MulAction.mem_orbit_self x)
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ ⟨e, he, -, h2⟩ z
    refine R.orbit_iff (R.gens i) _ (mem_image_of_mem _ ⟨hk, ?_⟩) z
    have h3 : R.G e ∈ Sq (R.a i) R.δ :=
      (connectedComponentIn_subset _ _ he.1 : e ∈ F^[n] ⁻¹' R.W i)
    have h4 := (R.cv_Sq k).1
    rw [← h2] at h4
    exact R.index h4 h3.1 rfl
  · rintro ⟨⟨h, hh⟩, rfl⟩
    change R.dk i x = R.dk i (h x)
    induction hh using Subgroup.closure_induction generalizing x with
    | mem h hh =>
      obtain ⟨k, ⟨hk, rfl⟩, rfl⟩ := hh
      obtain ⟨C, h1, h2, h3, h4⟩ :=
        R.slit.joined (isOpen_Sq _ _) (convex_Sq _ _)
          (conn_Sq R.slit.fin R.δ_pos (R.strip_Sq _)).1 (R.cv_mem hk) (R.cv_Sq k)
          (R.c_mem _) x
      exact
        (R.disk_eq _ _).2 (h1.subset_connectedComponentIn h3 (fun e he => (h2 e he).1) h4)
    | one => rfl
    | mul g h _ _ h1 h2 => rw [h2 x]; exact h1 (h x)
    | inv g _ h1 =>
      have h2 := h1 (g⁻¹ x)
      rw [show g (g⁻¹ x) = x from g.apply_symm_apply x] at h2
      exact h2.symm

/-- Every disk contains a sheet. -/
theorem dk_surj (Y : R.Disk) : ∃ x, R.dk Y.val.1 x = Y :=
  by
  obtain ⟨⟨i, D⟩, z, hz, h⟩ := Y
  simp only at hz h
  subst h
  have hD := (level R.dbl R.cyc R.nbds i n z hz).1
  obtain ⟨w, ⟨e, he, hew⟩, hw⟩ :=
    (dense_Om R.slit.fin).inter_open_nonempty _ (R.isOpenMap_G _ hD.isOpen)
      (hD.conn.nonempty.image _)
  subst hew
  obtain ⟨x, hx⟩ := R.slit.exists_label hw
  have heW : R.G e ∈ Sq (R.a i) R.δ :=
    (connectedComponentIn_subset _ _ he : e ∈ F^[n] ⁻¹' R.W i)
  have h1 : IsPreconnected (R.slit.s x '' (Sq (R.a i) R.δ ∩ Om R.P)) :=
    (conn_Sq R.slit.fin R.δ_pos (R.strip_Sq i)).1.image _
      ((R.slit.s_cont x).mono inter_subset_right)
  have h2 :=
    h1.subset_connectedComponentIn (F := F^[n] ⁻¹' R.W i) (x := e) ⟨R.G e, ⟨heW, hw⟩, hx⟩
      (by
        rintro _ ⟨u, hu, rfl⟩
        change R.G _ ∈ Sq (R.a i) R.δ
        rw [R.slit.s_right x hu.2]; exact hu.1)
      ⟨R.c i, R.c_mem i, rfl⟩
  rw [← connectedComponentIn_eq he] at h2
  exact ⟨x, ((R.disk_eq hz (R.pt_mem i x)).2 h2).symm⟩

/-- **`U_n` is connected**: the monodromy group is transitive. -/
theorem trans (x y : R.Sheet) : ∃ h ∈ Subgroup.closure (R.loop '' {k | k < n}), h x = y :=
  by
  have hf : (R.G ⁻¹' R.P).Finite :=
    by
    have : R.G ⁻¹' R.P = F^[n] ⁻¹' CV F x₀ n := by
      ext z; simp only [mem_preimage, G, P, mem_image, R.Ψ.injective.eq_iff, exists_eq_right]
    rw [this]; exact R.dbl.finite_pre (finite_CV F x₀ n) n
  have hC := isPreconnected_sdiff_finite isOpen_univ isPreconnected_univ hf
  have hm : ∀ x : R.Sheet, R.slit.s x R.b ∈ univ \ R.G ⁻¹' R.P := fun x =>
    ⟨mem_univ _, fun h => by
      rw [mem_preimage, R.slit.s_right x R.mem] at h
      exact Om_sub R.mem h⟩
  have h :=
    R.slit.stays hC (fun e he => he.2) (O :=
      MulAction.orbit (Subgroup.closure (R.loop '' {k | k < n})) x) ?_ R.mem R.mem (hm x)
      (hm y) (MulAction.mem_orbit_self x)
  · obtain ⟨⟨h, hh⟩, h1⟩ := h; exact ⟨h, hh, h1⟩
  · rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ - z
    exact R.orbit_iff (R.loop '' {k | k < n}) _ (mem_image_of_mem _ hk) z

/-- the component of `g⁻¹(𝒦)` in a disk -/
lemma exists_comp (Y : R.Disk) : ∃ z, ∃ _ : z ∈ Tn F K n, z ∈ Y.val.2 := by
  obtain ⟨⟨i, D⟩, z, hz, h⟩ := Y
  simp only at hz h
  subst h
  obtain ⟨w, hw⟩ := (level R.dbl R.cyc R.nbds i n z hz).2.nonempty
  exact ⟨w, hw.2, hw.1⟩

/-- The return-map component associated with a disk of the frame. -/
noncomputable def comp (Y : R.Disk) : Cp F K n :=
  Cp.mk (R.exists_comp Y).choose (R.exists_comp Y).choose_spec.choose

/-- the tower of Lemma 2.1 -/
noncomputable def tow : Walks.Tower p := tower R.dbl R.cyc R.nbds

lemma comp_eq (Y : R.Disk) {z : ℂ} (hz : z ∈ Tn F K n) (hzY : z ∈ Y.val.2) :
    R.comp Y = Cp.mk z hz :=
  by
  have h1 := (R.exists_comp Y).choose_spec.choose
  have h2 := (R.exists_comp Y).choose_spec.choose_spec
  refine (Cp.mk_eq_iff h1 hz).2 ?_
  set w := (R.exists_comp Y).choose
  obtain ⟨⟨i, D⟩, u, hu, h⟩ := Y
  simp only at hu h h2 hzY
  subst h
  exact
    (level R.dbl R.cyc R.nbds i n u hu).2.isPreconnected.subset_connectedComponentIn
      ⟨h2, h1⟩ inter_subset_right ⟨hzY, hz⟩

/-- `comp Y` is all of `g⁻¹(𝒦)` in the disk `Y`. -/
theorem comp_val (Y : R.Disk) : (R.comp Y).val = Y.val.2 ∩ Tn F K n :=
  by
  obtain ⟨z, hz, hzY⟩ := R.exists_comp Y
  rw [R.comp_eq Y hz hzY]
  obtain ⟨⟨i, D⟩, u, hu, h⟩ := Y
  simp only at hu h hzY ⊢
  subst h
  have hl := level R.dbl R.cyc R.nbds i n u hu
  refine
    Subset.antisymm (fun w hw => ⟨?_, connectedComponentIn_subset _ _ hw⟩)
      (hl.2.isPreconnected.subset_connectedComponentIn ⟨hzY, hz⟩ inter_subset_right)
        -- the image of a component of `g⁻¹(𝒦)` is connected in `𝒦`, so it stays in `K_i`
  have hzi : F^[n] z ∈ R.W i := (connectedComponentIn_subset _ _ hzY : z ∈ F^[n] ⁻¹' R.W i)
  have h1 : IsPreconnected (F^[n] '' connectedComponentIn (Tn F K n) z) :=
    isPreconnected_connectedComponentIn.image _ (R.dbl.cont.iterate n).continuousOn
  have hsub : F^[n] '' connectedComponentIn (Tn F K n) z ⊆ ⋃ j, R.W j :=
    by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy : y ∈ Tn F K n)
    exact mem_iUnion.2 ⟨j, R.nbds.sub j hj⟩
  have h2 : F^[n] '' connectedComponentIn (Tn F K n) z ⊆ R.W i :=
    by
    refine
      h1.subset_left_of_subset_union (R.nbds.cell i).isOpen (v := ⋃ j ∈ {j | j ≠ i}, R.W j)
        (isOpen_biUnion fun j _ => (R.nbds.cell j).isOpen)
        (disjoint_iUnion₂_right.2 fun j hj => R.nbds.disj i j (Ne.symm hj)) (fun y hy => ?_)
        ⟨_, ⟨z, mem_connectedComponentIn hz, rfl⟩, hzi⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
    by_cases h : j = i
    · exact .inl (h ▸ hj)
    · exact .inr (mem_iUnion₂.2 ⟨j, h, hj⟩)
  have h3 :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (F := F^[n] ⁻¹' R.W i)
      (mem_connectedComponentIn hz) (image_subset_iff.1 h2)
  rw [connectedComponentIn_eq hzY]; exact h3 hw

/-- **The combinatorics does not depend on the disks.** Let `W' i ⊆ B_i` be other disks around the
`K i`, for instance the thin disks with smooth boundary of
[Jas26a, 3.2]. Then two components of `g⁻¹(W' i)` in the same disk `Y` coincide, and every `Y`
contains one: components of `g⁻¹(W')` correspond to `R.Disk`. -/
theorem disk_indep {W' : ZMod p → Set ℂ} (N : Nbds K W') (hW : ∀ i, W' i ⊆ R.W i) (Y : R.Disk) :
    (∃ z ∈ Y.val.2, F^[n] z ∈ W' Y.val.1) ∧ ∀ z ∈ Y.val.2, ∀ w ∈ Y.val.2, F^[n] z ∈ W' Y.val.1 →
        F^[n]
        w ∈ W' Y.val.1 →
      connectedComponentIn (F^[n] ⁻¹' W' Y.val.1) z =
          connectedComponentIn (F^[n] ⁻¹' W' Y.val.1) w :=
          by
  obtain ⟨⟨i, D⟩, u, hu, h⟩ := Y
  simp only at hu h ⊢
  subst h
  have hl := level R.dbl R.cyc R.nbds i n u hu
  -- over `B_i` the set `g⁻¹(𝒦)` lies over `K i`
  have hK : ∀ z, F^[n] z ∈ R.W i → z ∈ Tn F K n → F^[n] z ∈ W' i := fun z h1 h2 => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h2 : F^[n] z ∈ ⋃ j, K j)
    by_cases h : j = i
    · exact h ▸ N.sub j hj
    · exact absurd h1 fun h1 => disjoint_left.1 (R.nbds.disj j i h) (R.nbds.sub j hj) h1
  have hsub : connectedComponentIn (F^[n] ⁻¹' R.W i) u ∩ Tn F K n ⊆ F^[n] ⁻¹' W' i := fun z hz =>
    hK z (connectedComponentIn_subset _ _ hz.1 : z ∈ F^[n] ⁻¹' R.W i) hz.2
  refine ⟨?_, fun z hz w hw hz' hw' => ?_⟩
  · obtain ⟨z, hz⟩ := hl.2.nonempty; exact ⟨z, hz.1, hsub hz⟩
  · -- each of the two components contains a point of `g⁻¹(𝒦)` in the disk
    have key : ∀ z ∈ connectedComponentIn (F^[n] ⁻¹' R.W i) u, F^[n] z ∈ W' i →
        connectedComponentIn (F^[n] ⁻¹' W' i) z = connectedComponentIn (F^[n] ⁻¹' W' i)
            hl.2.nonempty.some := fun z hz hz' => by
      obtain ⟨v, hv1, hv2⟩ := (level R.dbl R.cyc N i n z hz').2.nonempty
      have h1 : connectedComponentIn (F^[n] ⁻¹' W' i) z ⊆ connectedComponentIn (F^[n] ⁻¹' R.W i)
          u := by
        rw [connectedComponentIn_eq hz]
        exact connectedComponentIn_mono _ (preimage_mono (hW i))
      rw [connectedComponentIn_eq hv1]
      exact connectedComponentIn_eq (hl.2.isPreconnected.subset_connectedComponentIn ⟨h1 hv1, hv2⟩
          hsub hl.2.nonempty.some_mem)
    rw [key z hz hz', key w hw hw']

/-- **The size of an orbit is the degree of `g` on the component.** -/
theorem comp_deg (i : ZMod p) (x : R.Sheet) :
    (MulAction.orbit (Subgroup.closure (R.gens i)) x).ncard =
      R.tow.deg n (R.comp (R.dk i x)) :=
  by
  obtain ⟨z, hz, hzY⟩ := R.exists_comp (R.dk i x)
  rw [R.comp_eq _ hz hzY]
  have hzY' : z ∈ connectedComponentIn (F^[n] ⁻¹' R.W i) (R.pt i x) := hzY
  have hyW : R.Ψ.symm (R.c i) ∈ R.W i := by
    change R.Ψ (R.Ψ.symm (R.c i)) ∈ Sq (R.a i) R.δ; rw [Homeomorph.apply_symm_apply];
    exact (R.c_mem i).1
  have h1 :=
    (card_fiber R.dbl R.cyc R.nbds hyW n
        (fun k hk h =>
          Om_sub (R.c_mem i).2
            (by rw [← R.Ψ.apply_symm_apply (R.c i), ← h]; exact R.cv_mem hk))
        z hz (connectedComponentIn_subset _ _ hzY' : z ∈ F^[n] ⁻¹' R.W i)).2
  rw [← connectedComponentIn_eq hzY'] at h1
  refine Eq.trans ?_ h1
  have h2 :
    connectedComponentIn (F^[n] ⁻¹' R.W i) (R.pt i x) ∩ F^[n] ⁻¹' {R.Ψ.symm (R.c i)} =
      R.pt i '' MulAction.orbit (Subgroup.closure (R.gens i)) x :=
    by
    ext e; constructor
    · rintro ⟨h3, h4⟩
      have h5 : R.G e = R.c i := by
        change R.Ψ _ = _
        rw [show F^[n] e = _ from h4, Homeomorph.apply_symm_apply]
      obtain ⟨y, hy⟩ := R.slit.exists_label (e := e) (by rw [h5]; exact (R.c_mem i).2)
      rw [h5] at hy
      refine ⟨y, (R.dk_eq i x y).1 ((R.disk_eq _ _).2 ?_), hy⟩
      change R.slit.s y (R.c i) ∈ _; rw [hy]; exact h3
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(R.disk_eq _ _).1 ((R.dk_eq i x y).2 hy), ?_⟩
      have h5 := R.G_pt i y
      change F^[n] _ = _
      rw [← h5]; exact (R.Ψ.symm_apply_apply _).symm
  rw [h2]
  have h3 : InjOn (R.pt i) (MulAction.orbit (Subgroup.closure (R.gens i)) x) :=
    fun u _ v _ h => R.slit.s_inj (R.c_mem i).2 h
  rw [ncard, ncard, h3.encard_image]

variable (hn : (n : ZMod p) = 0)
include hn

lemma prim_mem (i : ZMod p) {z : ℂ} (hz : z ∈ K i) : F^[n] z ∈ R.W i := by
  have := R.nbds.sub _ (R.cyc.maps_iter hz n); rwa [hn, add_zero] at this

/-- the primary disk over `B_i`: the component of `g⁻¹(B_i)` that contains `K_i` -/
noncomputable def prim (i : ZMod p) : R.Disk :=
  R.disk i (R.cyc.conn i).nonempty.some (R.prim_mem hn i (R.cyc.conn i).nonempty.some_mem)

/-- it contains the primary component, and no other -/
theorem comp_prim (i : ZMod p) : R.comp (R.prim hn i) = R.tow.prim n i :=
  by
  have h := (R.cyc.conn i).nonempty.some_mem
  rw [R.comp_eq _ (R.cyc.sub_Tn n i h)
      (mem_connectedComponentIn (F := F^[n] ⁻¹' R.W i) (R.prim_mem hn i h))]
  exact (tower_prim R.dbl R.cyc R.nbds h).symm

lemma prim_sub (i : ZMod p) : K i ⊆ (R.prim hn i).val.2 :=
  (R.cyc.conn i).isPreconnected.subset_connectedComponentIn (R.cyc.conn i).nonempty.some_mem
    fun _ hz => R.prim_mem hn i hz

end Frame
end MLC.Surf

end

section
open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Surf

/-! ## 9. Fiber powers -/

/-- Families of points of `E`, indexed by `T`, in one fiber of `G`. -/
structure Pw {E : Type*} (G : E → ℂ) (T : Type*) where
  /-- The family of points in the common fiber. -/
  val : T → E
  eq : ∀ x y, G (val x) = G (val y)

namespace Pw
variable {E : Type*} {T : Type*} {G : E → ℂ} {P : Set ℂ}

lemma val_inj : Injective (Pw.val : Pw G T → T → E) :=
  fun f g h => by cases f; cases g; cases h; rfl

/-- the common image -/
def gp (x₀ : T) (f : Pw G T) : ℂ := G (f.val x₀)

lemma gp_eq (x₀ : T) (f : Pw G T) (x : T) : G (f.val x) = gp x₀ f := f.eq _ _

variable [TopologicalSpace E]

instance : TopologicalSpace (Pw G T) := TopologicalSpace.induced Pw.val inferInstance

lemma isEmb : IsEmbedding (Pw.val : Pw G T → T → E) := ⟨⟨rfl⟩, val_inj⟩

instance [T2Space E] : T2Space (Pw G T) := isEmb.t2Space

lemma cont_val : Continuous (Pw.val : Pw G T → T → E) := isEmb.continuous

lemma cont_apply (x : T) : Continuous fun f : Pw G T => f.val x :=
  (continuous_apply x).comp cont_val

omit [TopologicalSpace E] in
lemma range_val : range (Pw.val : Pw G T → T → E) = {f | ∀ x y, G (f x) = G (f y)} := by
  ext f; exact ⟨fun ⟨g, hg⟩ => hg ▸ g.eq, fun h => ⟨⟨f, h⟩, rfl⟩⟩

lemma isClosedEmb (hG : Continuous G) : IsClosedEmbedding (Pw.val : Pw G T → T → E) :=
  ⟨isEmb,
    by
    rw [range_val,
      show {f : T → E | ∀ x y, G (f x) = G (f y)} = ⋂ x, ⋂ y, {f | G (f x) = G (f y)} by
        ext; simp]
    exact
      isClosed_iInter fun x =>
        isClosed_iInter fun y =>
          isClosed_eq (hG.comp (continuous_apply x)) (hG.comp (continuous_apply y))⟩

lemma cont_gp (hG : Continuous G) (x₀ : T) : Continuous (gp x₀ : Pw G T → ℂ) :=
  hG.comp (cont_apply x₀)

lemma isClosedMap_gp (hG : IsProperMap G) (x₀ : T) : IsClosedMap (gp x₀ : Pw G T → ℂ) :=
  by
  have hc := cont_gp (T := T) hG.continuous x₀
  refine (isProperMap_iff_isCompact_preimage.2 ⟨hc, fun C hC => ?_⟩).isClosedMap
  have h2 : IsCompact (Set.pi univ fun _ : T => G ⁻¹' C) :=
    isCompact_univ_pi fun _ => hG.isCompact_preimage hC
  refine
    ((isClosedEmb hG.continuous).isCompact_preimage h2).of_isClosed_subset
      (hC.isClosed.preimage hc) fun f hf x _ => ?_
  change G (f.val x) ∈ C
  rw [gp_eq x₀ f x]; exact hf

/-- the fiber power is a local homeomorphism where `G` is -/
lemma locHomeo_gp [Finite T] (hG : Continuous G) (hc : IsLocalHomeomorphOn G (G ⁻¹' Pᶜ))
    (x₀ : T) {f : Pw G T} (hf : gp x₀ f ∈ Pᶜ) :
    ∃ ε : OpenPartialHomeomorph (Pw G T) ℂ, f ∈ ε.source ∧ gp x₀ = ε :=
  by
  classical
  have hcont := cont_gp (T := T) hG x₀
  have h1 : ∀ x, ∃ e : OpenPartialHomeomorph E ℂ, f.val x ∈ e.source ∧ G = e := fun x =>
    hc (f.val x) (by change G (f.val x) ∈ Pᶜ; rw [gp_eq x₀ f x]; exact hf)
  choose e he hGe using h1
  set N : Set ℂ := ⋂ x, (e x).target
  have hN : IsOpen N := isOpen_iInter_of_finite fun x => (e x).open_target
  have hsec : ∀ w ∈ N, ∀ x, G ((e x).symm w) = w := fun w hw x => by
    rw [hGe x]
    exact (e x).right_inv (mem_iInter.1 hw x)
  let σ : ℂ → Pw G T := fun w =>
    if hw : w ∈ N then
      ⟨fun x => (e x).symm w, fun x y => (hsec w hw x).trans (hsec w hw y).symm⟩
    else f
  have hσ : ∀ w ∈ N, (σ w).val = fun x => (e x).symm w := fun w hw => by
    simp only [σ, dite_eq_left hw]
  have hσ' : ∀ w ∈ N, gp x₀ (σ w) = w := fun w hw => by rw [gp, hσ w hw]; exact hsec w hw x₀
  let ε : OpenPartialHomeomorph (Pw G T) ℂ :=
    { toFun := gp x₀
      invFun := σ
      source := {g | gp x₀ g ∈ N} ∩ ⋂ x, {g | g.val x ∈ (e x).source}
      target := N
      map_source' := fun g hg => hg.1
      map_target' := fun w hw =>
        ⟨by change gp x₀ (σ w) ∈ N; rw [hσ' w hw]; exact hw,
          mem_iInter.2 fun x => by
            change (σ w).val x ∈ (e x).source
            rw [hσ w hw]
            exact (e x).map_target (mem_iInter.1 hw x)⟩
      left_inv' := fun g hg =>
        val_inj
          (by
            have hg1 : gp x₀ g ∈ N := hg.1
            rw [hσ _ hg1]; funext x
            rw [← gp_eq x₀ g x]
            have := (e x).left_inv (mem_iInter.1 hg.2 x)
            rwa [← hGe x] at this)
      right_inv' := hσ'
      open_source :=
        (hN.preimage hcont).inter
          (isOpen_iInter_of_finite fun x => (e x).open_source.preimage (cont_apply x))
      open_target := hN
      continuousOn_toFun := hcont.continuousOn
      continuousOn_invFun := by
        rw [isEmb.continuousOn_iff]
        refine
          (continuousOn_pi.2 fun x =>
                (e x).continuousOn_symm.mono (iInter_subset _ x)).congr
            fun w hw => hσ w hw }
  refine ⟨ε, ⟨mem_iInter.2 fun x => ?_, mem_iInter.2 he⟩, rfl⟩
  have := (e x).map_source (he x)
  rw [← hGe x] at this; rw [← gp_eq x₀ f x]; exact this

/-- The fiber power of a proper covering with finite fibers is a covering. -/
lemma cov_gp [T2Space E] [Finite T] (hG : IsProperMap G)
    (hf : ∀ w ∈ Pᶜ, (G ⁻¹' { w }).Finite) (hc : IsLocalHomeomorphOn G (G ⁻¹' Pᶜ)) (x₀ : T) :
    IsCoveringMapOn (gp x₀ : Pw G T → ℂ) Pᶜ :=
  by
  refine
    (isClosedMap_gp hG x₀).isCoveringMapOn_of_isLocalHomeomorphOn (fun w hw => ?_)
      fun f hf => ?_
  · have h1 : (Set.pi univ fun _ : T => G ⁻¹' { w }).Finite :=
      Set.Finite.pi fun _ => hf w hw
    refine Set.Finite.of_finite_image (h1.subset ?_) val_inj.injOn
    rintro _ ⟨f, hf, rfl⟩ x -
    change G (f.val x) = w
    rw [gp_eq x₀ f x]; exact hf
  · exact locHomeo_gp hG.continuous hc x₀ hf

/-- the symmetric group of the index set acts -/
def act (σ : Equiv.Perm T) (f : Pw G T) : Pw G T := ⟨fun x => f.val (σ⁻¹ x), fun _ _ => f.eq _ _⟩

lemma cont_act (σ : Equiv.Perm T) : Continuous (act σ : Pw G T → Pw G T) :=
  isEmb.continuous_iff.2 (continuous_pi fun x => cont_apply (σ⁻¹ x))

omit [TopologicalSpace E] in
lemma gp_act (x₀ : T) (σ : Equiv.Perm T) (f : Pw G T) : gp x₀ (act σ f) = gp x₀ f := f.eq _ _

instance : MulAction (Equiv.Perm T) (Pw G T) where
  smul := act
  one_smul f := val_inj rfl
  mul_smul σ τ f := val_inj (funext fun x => by
    change f.val ((σ * τ)⁻¹ x) = f.val (τ⁻¹ (σ⁻¹ x)); rw [mul_inv_rev]; rfl)

omit [TopologicalSpace E] in
lemma smul_val (σ : Equiv.Perm T) (f : Pw G T) (x : T) : (σ • f).val x = f.val (σ⁻¹ x) := rfl

end Pw
end MLC.Surf

end

section
open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Surf

/-! ## 10. The Galois closure -/

namespace Frame
variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ} (R : Frame F x₀ K n)
  (o : R.Sheet)

/-- families of points of one fiber of `g`, one for each sheet -/
abbrev Fam : Type := Pw R.G R.Sheet

lemma finite_fiber (w : ℂ) : (R.G ⁻¹' { w }).Finite :=
  by
  have h : R.G ⁻¹' {w} = F^[n] ⁻¹' {R.Ψ.symm w} := by
    ext z; simp only [mem_preimage, mem_singleton_iff, G];
    exact ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
  exact h ▸ R.dbl.finite_pre (finite_singleton _) n

lemma proper_G : IsProperMap R.G := by
  refine R.Ψ.isProperMap.comp ?_
  have h : ∀ n, IsProperMap F^[n] := fun n => by
    induction n with
    | zero => exact isProperMap_id
    | succ n ih => rw [iterate_succ]; exact ih.comp R.dbl.proper
  exact h n

lemma locHomeo_G : IsLocalHomeomorphOn R.G (R.G ⁻¹' R.Pᶜ) :=
  by
  refine
    IsLocalHomeomorphOn.comp (g := R.Ψ) (t := univ)
      R.Ψ.isLocalHomeomorph.isLocalHomeomorphOn ((R.dbl.locHomeo_iter n).mono ?_)
      (mapsTo_univ _ _)
  intro z hz h; exact hz (mem_image_of_mem R.Ψ h)

lemma gslit : Slit (Pw.gp o : R.Fam → ℂ) R.P R.b where
  fin := R.slit.fin
  inj := R.slit.inj
  cov := Pw.cov_gp R.proper_G (fun w _ => R.finite_fiber w) R.locHomeo_G o
  mem := R.slit.mem

/-- the family `x ↦ g x` over the base point -/
def pf (g : Equiv.Perm R.Sheet) : (Pw.gp o : R.Fam → ℂ) ⁻¹' {R.b} :=
  ⟨⟨fun x => (g x : ℂ), fun x y => (g x).property.trans (g y).property.symm⟩, (g o).property⟩

lemma pf_inj : Injective (R.pf o) := fun _ _ e =>
  Equiv.ext fun x => Subtype.ext (congrFun (congrArg (fun f => f.val.val) e) x)

lemma mem_fib (f : (Pw.gp o : R.Fam → ℂ) ⁻¹' { R.b }) (x : R.Sheet) :
    R.G (f.val.val x) = R.b :=
  (Pw.gp_eq o f.val x).trans f.property

/-- sections of the fiber power are families of sections -/
lemma s_val (f : (Pw.gp o : R.Fam → ℂ) ⁻¹' { R.b }) {w : ℂ} (hw : w ∈ Om R.P)
    (x : R.Sheet) : ((R.gslit o).s f w).val x = R.slit.s ⟨f.val.val x, R.mem_fib o f x⟩ w :=
  by
  refine
    R.slit.uniq R.slit.conn_Om Om_sub (t := fun w => ((R.gslit o).s f w).val x)
      ((Pw.cont_apply x).comp_continuousOn ((R.gslit o).s_cont f)) (R.slit.s_cont _)
      (fun u hu => ?_) (fun u hu => R.slit.s_right _ hu) R.slit.mem ?_ hw
  · exact (Pw.gp_eq o _ x).trans ((R.gslit o).s_right f hu)
  · rw [(R.gslit o).s_base, R.slit.s_base]

/-- the monodromy of the fiber power is multiplication from the left -/
lemma τ_pf {v : ℂ} (hv : v ∈ R.P) (g : Equiv.Perm R.Sheet) :
    (R.gslit o).τ v (R.pf o g) = R.pf o (R.slit.τ v * g) :=
  by
  obtain ⟨t, ht⟩ := (R.gslit o).τ_spec hv (R.pf o g)
  set y := (R.gslit o).τ v (R.pf o g)
  refine Subtype.ext (Pw.val_inj (funext fun x => ?_))
  have hη : (R.gslit o).η = R.slit.η := rfl
  have h1 : R.slit.Jump v (g x) ⟨y.val.val x, R.mem_fib o y x⟩ (fun w => (t w).val x) :=
    { cont := (Pw.cont_apply x).comp_continuousOn ht.cont
      right := fun w hw => (Pw.gp_eq o _ x).trans (ht.right w hw)
      l := fun w hw h => by
        rw [ht.l w hw h, R.s_val o _ (Wd_side R.slit.gap hv hw h.ne)]; rfl
      r := fun w hw h => by
        rw [ht.r w hw h, R.s_val o _ (Wd_side R.slit.gap hv hw h.ne')] }
  exact congrArg Subtype.val (h1.eq R.slit hv)

/-- the monodromy group of `g` -/
noncomputable def Mon : Subgroup (Equiv.Perm R.Sheet) := Subgroup.closure (R.loop '' {k | k < n})

/-- the local monodromy group over `B_i` -/
noncomputable def H (i : ZMod p) : Subgroup (Equiv.Perm R.Sheet) := Subgroup.closure (R.gens i)

lemma H_le (i : ZMod p) : R.H i ≤ R.Mon := Subgroup.closure_mono (image_mono fun _ h => h.1)

/-- the critical values in `Q` -/
def idx (Q : Set ℂ) : Set ℕ := {k | k < n ∧ R.Ψ (F^[k + 1] x₀) ∈ Q}

/--
The components over `Q ∖ P` are the cosets of the group generated by the loops around the points
of `P` in `Q`.
-/
theorem core {Q : Set ℂ} (hQ : IsOpen Q) (hQc : Convex ℝ Q)
    (hQO : IsPreconnected (Q ∩ Om R.P)) (hQs : ∀ v ∈ R.P, ∀ z ∈ Q, z.re = v.re → v ∈ Q)
    {c : ℂ} (hc : c ∈ Q ∩ Om R.P) (g : Equiv.Perm R.Sheet)
    (y : (Pw.gp o : R.Fam → ℂ) ⁻¹' { R.b }) :
    (R.gslit o).s y c ∈
        connectedComponentIn (Pw.gp o ⁻¹' (Q \ R.P)) ((R.gslit o).s (R.pf o g) c) ↔
      ∃ h ∈ Subgroup.closure (R.loop '' R.idx Q), y = R.pf o (h * g) :=
  by
  have hm : ∀ y, (R.gslit o).s y c ∈ (Pw.gp o ⁻¹' (Q \ R.P) : Set R.Fam) := fun y => by
    rw [mem_preimage, (R.gslit o).s_right y hc.2]; exact ⟨hc.1, Om_sub hc.2⟩
  constructor
  · intro h1
    refine
      (R.gslit o).stays isPreconnected_connectedComponentIn
        (fun e he =>
          (connectedComponentIn_subset _ _ he : e ∈ (Pw.gp o ⁻¹' (Q \ R.P) : Set R.Fam)).2)
        (O := {y | ∃ h ∈ Subgroup.closure (R.loop '' R.idx Q), y = R.pf o (h * g)}) ?_ hc.2
        hc.2 (mem_connectedComponentIn (hm _)) h1 ⟨1, one_mem _, by rw [one_mul]⟩
    rintro v hv ⟨e, he, -, h2⟩ x
    have h3 :=
      hQs v hv _
        (connectedComponentIn_subset _ _ he : e ∈ (Pw.gp o ⁻¹' (Q \ R.P) : Set R.Fam)).1 h2
    obtain ⟨_, ⟨k, hk, rfl⟩, rfl⟩ := id hv
    have h4 : R.loop k ∈ Subgroup.closure (R.loop '' R.idx Q) :=
      Subgroup.subset_closure (mem_image_of_mem _ ⟨hk, h3⟩)
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨R.loop k * h, mul_mem h4 hh, by rw [R.τ_pf o hv, mul_assoc]; rfl⟩
    · rintro ⟨h, hh, h5⟩
      refine
        ⟨(R.loop k)⁻¹ * h, mul_mem (inv_mem h4) hh,
          ((R.gslit o).τ (R.Ψ (F^[k + 1] x₀))).injective ?_⟩
      refine h5.trans ?_
      rw [R.τ_pf o hv]; congr 1
      change h * g = R.loop k * ((R.loop k)⁻¹ * h * g); group
  · rintro ⟨h, hh, rfl⟩
    suffices h0 :
      connectedComponentIn (Pw.gp o ⁻¹' (Q \ R.P)) ((R.gslit o).s (R.pf o g) c) =
        connectedComponentIn (Pw.gp o ⁻¹' (Q \ R.P)) ((R.gslit o).s (R.pf o (h * g)) c)
      by rw [h0]; exact mem_connectedComponentIn (hm _)
    induction hh using Subgroup.closure_induction generalizing g with
    | mem h hh =>
      obtain ⟨k, ⟨hk, h3⟩, rfl⟩ := hh
      obtain ⟨C, h1, h2, h4, h5⟩ :=
        (R.gslit o).joined hQ hQc hQO (R.cv_mem hk) h3 hc (R.pf o g)
      rw [R.τ_pf o (R.cv_mem hk)] at h5
      exact
        connectedComponentIn_eq (h1.subset_connectedComponentIn h4 (fun e he => h2 e he) h5)
    | one => rw [one_mul]
    | mul a b _ _ h1 h2 => rw [h2 g, h1 (b * g), mul_assoc]
    | inv a _ h1 => rw [h1 (a⁻¹ * g), mul_inv_cancel_left]

/--
**The Galois closure** `Σ°` of `g`, without the fibers over the critical values: the component of
the identity in the space of families
`Sheet → ℂ` with values in one fiber of `g`. -/
noncomputable def Fr : Set R.Fam :=
  connectedComponentIn (Pw.gp o ⁻¹' (univ \ R.P)) (R.pf o 1).val

lemma core_univ (g : Equiv.Perm R.Sheet) (y : (Pw.gp o : R.Fam → ℂ) ⁻¹' { R.b }) :
    (R.gslit o).s y R.b ∈
        connectedComponentIn (Pw.gp o ⁻¹' (univ \ R.P)) ((R.gslit o).s (R.pf o g) R.b) ↔
      ∃ h ∈ R.Mon, y = R.pf o (h * g) :=
  by
  have :=
    R.core o isOpen_univ convex_univ (by rw [univ_inter]; exact R.slit.conn_Om)
      (fun _ _ _ _ _ => mem_univ _) ⟨mem_univ _, R.mem⟩ g y
  rwa [show R.idx univ = {k | k < n} by ext; simp [idx]] at this

lemma Fr_eq :
    R.Fr o =
      connectedComponentIn (Pw.gp o ⁻¹' (univ \ R.P)) ((R.gslit o).s (R.pf o 1) R.b) :=
  by rw [(R.gslit o).s_base]; rfl

lemma Fr_sub {f : R.Fam} (hf : f ∈ R.Fr o) : Pw.gp o f ∉ R.P :=
  (connectedComponentIn_subset _ _ hf : f ∈ (Pw.gp o ⁻¹' (univ \ R.P) : Set R.Fam)).2

/-- a connected set that meets `Σ°` lies in it -/
lemma Fr_conn {C : Set R.Fam} (hC : IsPreconnected C) (hCP : ∀ f ∈ C, Pw.gp o f ∉ R.P)
    {f : R.Fam} (hf : f ∈ C) (hf' : f ∈ R.Fr o) : C ⊆ R.Fr o :=
  by
  rw [Fr, connectedComponentIn_eq hf']
  exact hC.subset_connectedComponentIn hf fun f hf => ⟨mem_univ _, hCP f hf⟩

lemma sec_conn (y : (Pw.gp o : R.Fam → ℂ) ⁻¹' { R.b }) {w w' : ℂ} (hw : w ∈ Om R.P)
    (hw' : w' ∈ Om R.P) (h : (R.gslit o).s y w ∈ R.Fr o) : (R.gslit o).s y w' ∈ R.Fr o :=
  by
  refine
    R.Fr_conn o (R.slit.conn_Om.image _ ((R.gslit o).s_cont y)) ?_ ⟨w, hw, rfl⟩ h
      ⟨w', hw', rfl⟩
  rintro _ ⟨u, hu, rfl⟩; rw [(R.gslit o).s_right y hu]; exact Om_sub hu

/-- the fiber of `Σ°` is the monodromy group -/
lemma label_Fr {y : (Pw.gp o : R.Fam → ℂ) ⁻¹' { R.b }} {w : ℂ} (hw : w ∈ Om R.P) :
    (R.gslit o).s y w ∈ R.Fr o ↔ ∃ g ∈ R.Mon, y = R.pf o g :=
  by
  have h1 := R.core_univ o 1 y
  rw [← Fr_eq] at h1; simp only [mul_one] at h1
  rw [← h1]; exact ⟨R.sec_conn o y hw R.mem, R.sec_conn o y R.mem hw⟩

/-- the point `g` of the fiber over `w` -/
noncomputable def fp (g : R.Mon) (w : ℂ) : R.Fam := (R.gslit o).s (R.pf o g) w

lemma fp_val (g : R.Mon) {w : ℂ} (hw : w ∈ Om R.P) (x : R.Sheet) :
    (R.fp o g w).val x = R.slit.s ((g : Equiv.Perm R.Sheet) x) w :=
  R.s_val o _ hw x

lemma gp_fp (g : R.Mon) {w : ℂ} (hw : w ∈ Om R.P) : Pw.gp o (R.fp o g w) = w :=
  (R.gslit o).s_right _ hw

lemma fp_mem (g : R.Mon) {w : ℂ} (hw : w ∈ Om R.P) : R.fp o g w ∈ R.Fr o :=
  (R.label_Fr o hw).2 ⟨g, g.property, rfl⟩

lemma exists_fp {f : R.Fam} (hf : f ∈ R.Fr o) (h : Pw.gp o f ∈ Om R.P) :
    ∃ g : R.Mon, R.fp o g (Pw.gp o f) = f :=
  by
  obtain ⟨y, hy⟩ := (R.gslit o).exists_label h
  obtain ⟨g, hg, rfl⟩ := (R.label_Fr o h).1 (hy ▸ hf)
  exact ⟨⟨g, hg⟩, hy⟩

/-- deck transformations act on the fiber from the right -/
lemma smul_fp (σ g : R.Mon) {w : ℂ} (hw : w ∈ Om R.P) :
    (σ : Equiv.Perm R.Sheet) • R.fp o g w = R.fp o (g * σ⁻¹) w :=
  Pw.val_inj (funext fun x => by rw [Pw.smul_val, R.fp_val o _ hw, R.fp_val o _ hw]; rfl)

/-- a deck transformation, as a homeomorphism -/
def deck (σ : Equiv.Perm R.Sheet) : R.Fam ≃ₜ R.Fam where
  toEquiv := MulAction.toPerm σ
  continuous_toFun := Pw.cont_act σ
  continuous_invFun := Pw.cont_act σ⁻¹

lemma deck_comp (Q : Set ℂ) (σ : Equiv.Perm R.Sheet) {f : R.Fam} (hf : Pw.gp o f ∈ Q) :
    (fun f : R.Fam => σ • f) '' connectedComponentIn (Pw.gp o ⁻¹' Q) f =
      connectedComponentIn (Pw.gp o ⁻¹' Q) (σ • f) :=
  by
  have h := (R.deck σ).image_connectedComponentIn (s := Pw.gp o ⁻¹' Q) (x := f) hf
  have h2 : R.deck σ '' (Pw.gp o ⁻¹' Q) = Pw.gp o ⁻¹' Q :=
    by
    ext u; constructor
    · rintro ⟨v, hv, rfl⟩; change Pw.gp o (Pw.act σ v) ∈ Q; rw [Pw.gp_act]; exact hv
    · intro hu
      refine ⟨σ⁻¹ • u, ?_, smul_inv_smul σ u⟩
      change Pw.gp o (Pw.act σ⁻¹ u) ∈ Q; rw [Pw.gp_act]; exact hu
  rw [h2] at h; exact h

lemma smul_mem (σ : R.Mon) {f : R.Fam} (hf : f ∈ R.Fr o) :
    (σ : Equiv.Perm R.Sheet) • f ∈ R.Fr o :=
  by
  have h1 :=
    R.deck_comp o (univ \ R.P) σ (f := R.fp o 1 R.b)
      (by rw [R.gp_fp o _ R.mem]; exact ⟨mem_univ _, Om_sub R.mem⟩)
  have h2 : R.Fr o = connectedComponentIn (Pw.gp o ⁻¹' (univ \ R.P)) (R.fp o 1 R.b) :=
    R.Fr_eq o
  rw [R.smul_fp o _ _ R.mem] at h1
  have h3 := R.fp_mem o (1 * σ⁻¹) R.mem
  rw [h2] at h3
  rw [← connectedComponentIn_eq h3, ← h2] at h1
  rw [← h1]; exact mem_image_of_mem _ hf

/-- **`G` is Galois**: the deck group acts transitively on each fiber of `Σ°`. -/
theorem G_trans {f f' : R.Fam} (hf : f ∈ R.Fr o) (hf' : f' ∈ R.Fr o)
    (h : Pw.gp o f = Pw.gp o f') : ∃ σ : R.Mon, (σ : Equiv.Perm R.Sheet) • f = f' := by
  -- sections through `f` and `f'` over a connected set that meets the slit plane
  have key :
    ∃ W ⊆ R.Pᶜ,
      IsPreconnected W ∧
        Pw.gp o f ∈ W ∧
          (∃ u ∈ W, u ∈ Om R.P) ∧
            ∀ f'' : R.Fam,
              Pw.gp o f'' = Pw.gp o f →
                ∃ t : ℂ → R.Fam,
                  ContinuousOn t W ∧ (∀ w ∈ W, Pw.gp o (t w) = w) ∧ t (Pw.gp o f) = f'' :=
    by
    rcases cover R.slit.η_pos (R.Fr_sub o hf) with h1 | ⟨v, hv, h1, -⟩
    · refine ⟨_, Om_sub, R.slit.conn_Om, h1, ⟨_, h1, h1⟩, fun f'' h2 => ?_⟩
      obtain ⟨y, hy⟩ := (R.gslit o).exists_label (e := f'') (h2 ▸ h1)
      exact ⟨_, (R.gslit o).s_cont y, fun w hw => (R.gslit o).s_right y hw, h2 ▸ hy⟩
    · have h3 := R.slit.left_mem (v := v)
      refine
        ⟨_, Wd_sub R.slit.gap hv, (convex_Wd _ _).isPreconnected, h1,
          ⟨_, h3.1, Wd_side R.slit.gap hv h3.1 h3.2.ne⟩, fun f'' h2 => ?_⟩
      obtain ⟨x, y, t, ht, h4⟩ := (R.gslit o).jump_through hv (e := f'') (h2 ▸ h1)
      exact ⟨t, ht.cont, ht.right, h2 ▸ h4⟩
  obtain ⟨W, hWP, hW, hfW, ⟨u, huW, hu⟩, ht⟩ := key
  obtain ⟨t, t1, t2, t3⟩ := ht f rfl
  obtain ⟨t', t1', t2', t3'⟩ := ht f' h.symm
  have hF :
    ∀ t : ℂ → R.Fam,
      ContinuousOn t W →
        (∀ w ∈ W, Pw.gp o (t w) = w) → t (Pw.gp o f) ∈ R.Fr o → t u ∈ R.Fr o :=
    fun t t1 t2 t3 =>
    R.Fr_conn o (hW.image _ t1) (by rintro _ ⟨w, hw, rfl⟩; rw [t2 w hw]; exact hWP hw)
      ⟨_, hfW, rfl⟩ t3 ⟨u, huW, rfl⟩
  obtain ⟨g, hg⟩ := R.exists_fp o (hF t t1 t2 (t3.symm ▸ hf)) ((t2 u huW).symm ▸ hu)
  obtain ⟨g', hg'⟩ := R.exists_fp o (hF t' t1' t2' (t3'.symm ▸ hf')) ((t2' u huW).symm ▸ hu)
  rw [t2 u huW] at hg; rw [t2' u huW] at hg'
  refine ⟨g'⁻¹ * g, ?_⟩
  have h5 :=
    (R.gslit o).uniq hW hWP (t := fun w => ((g'⁻¹ * g : R.Mon) : Equiv.Perm R.Sheet) • t w)
      (t' := t') ((R.deck _).continuous.comp_continuousOn t1) t1'
      (fun w hw => (Pw.gp_act o _ _).trans (t2 w hw)) t2' huW
      (by
        change _ • t u = t' u
        rw [← hg, ← hg', R.smul_fp o _ _ hu]; congr 1; group)
      hfW
  simp only at h5
  rwa [t3, t3'] at h5

lemma core_Sq (i : ZMod p) (g g' : R.Mon) :
    R.fp o g' (R.c i) ∈
        connectedComponentIn (Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P)) (R.fp o g (R.c i)) ↔
      ∃ h ∈ R.H i, (g' : Equiv.Perm R.Sheet) = h * g :=
  by
  have hs : ∀ v ∈ R.P, ∀ z ∈ Sq (R.a i) R.δ, z.re = v.re → v ∈ Sq (R.a i) R.δ :=
    fun v hv z hz h => R.strip_Sq i v hv (h ▸ hz.1)
  have :=
    R.core o (isOpen_Sq _ _) (convex_Sq _ _) (conn_Sq R.slit.fin R.δ_pos (R.strip_Sq i)).1
      hs (R.c_mem i) g (R.pf o g')
  rw [show R.idx (Sq (R.a i) R.δ) = {k | k < n ∧ ((k : ℕ) + 1 : ZMod p) = i} from
      ?_] at this
  · refine this.trans ?_
    simp only [(R.pf_inj o).eq_iff]; rfl
  · ext k; refine and_congr_right fun hk => ⟨fun h => ?_, fun h => h ▸ R.cv_Sq k⟩
    exact R.index (R.cv_Sq k).1 h.1 rfl

/--
**Islands**: the components of `G⁻¹(B_i)` in `Σ°` (without the fibers over the critical values).
-/
def Isl : Type :=
  { q : ZMod p × Set R.Fam //
    ∃ f ∈ R.Fr o,
      Pw.gp o f ∈ Sq (R.a q.1) R.δ \ R.P ∧
        connectedComponentIn (Pw.gp o ⁻¹' (Sq (R.a q.1) R.δ \ R.P)) f = q.2 }

/-- the island of `f` -/
noncomputable def island (i : ZMod p) (f : R.Fam) (hf : f ∈ R.Fr o)
    (hi : Pw.gp o f ∈ Sq (R.a i) R.δ \ R.P) : R.Isl o :=
  ⟨(i, connectedComponentIn (Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P)) f), f, hf, hi, rfl⟩

lemma island_eq {i : ZMod p} {f f' : R.Fam} (hf : f ∈ R.Fr o)
    (hi : Pw.gp o f ∈ Sq (R.a i) R.δ \ R.P) (hf' : f' ∈ R.Fr o)
    (hi' : Pw.gp o f' ∈ Sq (R.a i) R.δ \ R.P) :
    R.island o i f hf hi = R.island o i f' hf' hi' ↔
      f' ∈ connectedComponentIn (Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P)) f :=
  by
  constructor
  · intro h
    have h1 :
      connectedComponentIn (Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P)) f =
        connectedComponentIn (Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P)) f' :=
      congrArg (fun q : R.Isl o => q.val.2) h
    rw [h1]; exact mem_connectedComponentIn hi'
  · exact fun h => Subtype.ext (congrArg (Prod.mk i) (connectedComponentIn_eq h))

lemma fp_Sq (i : ZMod p) (g : R.Mon) : Pw.gp o (R.fp o g (R.c i)) ∈ Sq (R.a i) R.δ \ R.P := by
  rw [R.gp_fp o _ (R.c_mem i).2]; exact ⟨(R.c_mem i).1, Om_sub (R.c_mem i).2⟩

/-- the island over `B_i` that contains the point `g` of the fiber -/
noncomputable def isl (i : ZMod p) (g : R.Mon) : R.Isl o :=
  R.island o i (R.fp o g (R.c i)) (R.fp_mem o g (R.c_mem i).2) (R.fp_Sq o i g)

/-- **Islands over `B_i` are the cosets of the local monodromy group.** -/
theorem isl_eq (i : ZMod p) (g g' : R.Mon) :
    R.isl o i g = R.isl o i g' ↔ ∃ h ∈ R.H i, (g' : Equiv.Perm R.Sheet) = h * g :=
  (R.island_eq o _ _ _ _).trans (R.core_Sq o i g g')

/-- every island contains a point of the fiber -/
theorem isl_surj (I : R.Isl o) : ∃ i g, R.isl o i g = I :=
  by
  obtain ⟨⟨i, D⟩, f, hf, hi, h⟩ := I
  simp only at hi h
  subst h
  obtain ⟨ε, h1, h2⟩ := Pw.locHomeo_gp R.cont_G R.locHomeo_G o (f := f) hi.2
  have hO : IsOpen (Sq (R.a i) R.δ \ R.P) := (isOpen_Sq _ _).sdiff R.slit.fin.isClosed
  have h3 : ε f ∈ ε.target ∩ (Sq (R.a i) R.δ \ R.P) := ⟨ε.map_source h1, h2 ▸ hi⟩
  obtain ⟨r, hr, h4⟩ := Metric.isOpen_iff.1 (ε.open_target.inter hO) _ h3
  obtain ⟨w, hw, hwO⟩ :=
    (dense_Om R.slit.fin).inter_open_nonempty _ (isOpen_ball (x := ε f) (ε := r))
      ⟨_, mem_ball_self hr⟩
  have h5 : ∀ u ∈ ball (ε f) r, Pw.gp o (ε.symm u) = u := fun u hu => by
    rw [h2]
    exact ε.right_inv (h4 hu).1
  have h6 : IsPreconnected (ε.symm '' ball (ε f) r) :=
    (convex_ball _ _).isPreconnected.image _
      (ε.continuousOn_symm.mono fun u hu => (h4 hu).1)
  have hf0 : f ∈ ε.symm '' ball (ε f) r := ⟨_, mem_ball_self hr, ε.left_inv h1⟩
  have h7 : ε.symm w ∈ R.Fr o :=
    R.Fr_conn o h6 (by rintro _ ⟨u, hu, rfl⟩; rw [h5 u hu]; exact (h4 hu).2.2) hf0 hf
      ⟨w, hw, rfl⟩
  have h8 : ε.symm w ∈ connectedComponentIn (Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P)) f :=
    h6.subset_connectedComponentIn hf0
      (by
        rintro _ ⟨u, hu, rfl⟩
        change Pw.gp o (ε.symm u) ∈ Sq (R.a i) R.δ \ R.P
        rw [h5 u hu]
        exact (h4 hu).2)
      ⟨w, hw, rfl⟩
  obtain ⟨g, hg⟩ := R.exists_fp o h7 ((h5 w hw).symm ▸ hwO)
  rw [h5 w hw] at hg
  have hwQ := (h4 hw).2.1
  have hc1 : IsPreconnected (R.fp o g '' (Sq (R.a i) R.δ ∩ Om R.P)) :=
    (conn_Sq R.slit.fin R.δ_pos (R.strip_Sq i)).1.image _
      (((R.gslit o).s_cont _).mono inter_subset_right)
  have h9 :=
    hc1.subset_connectedComponentIn (F := Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P))
      ⟨w, ⟨hwQ, hwO⟩, hg⟩
      (by
        rintro _ ⟨u, hu, rfl⟩
        change Pw.gp o (R.fp o g u) ∈ Sq (R.a i) R.δ \ R.P
        rw [R.gp_fp o _ hu.2]
        exact ⟨hu.1, Om_sub hu.2⟩)
      ⟨R.c i, R.c_mem i, rfl⟩
  rw [← connectedComponentIn_eq h8] at h9
  exact ⟨i, g, ((R.island_eq o hf hi _ _).2 h9).symm⟩

/-- the deck group acts on the islands -/
noncomputable instance instMulActionIsl : MulAction R.Mon (R.Isl o)
    where
  smul σ
    I :=
    ⟨(I.val.1, (fun f : R.Fam => (σ : Equiv.Perm R.Sheet) • f) '' I.val.2),
      by
      obtain ⟨f, hf, hi, h⟩ := I.property
      exact
        ⟨_, R.smul_mem o σ hf, by change Pw.gp o (Pw.act _ f) ∈ _; rw [Pw.gp_act]; exact hi,
          by rw [← h, R.deck_comp o _ _ hi]⟩⟩
  one_smul
    I :=
    Subtype.ext
      (Prod.ext rfl
        (by change (fun f : R.Fam => (1 : Equiv.Perm R.Sheet) • f) '' _ = _; simp))
  mul_smul σ τ
    I :=
    Subtype.ext
      (Prod.ext rfl
        (by
          change
            (fun f : R.Fam => ((σ : Equiv.Perm R.Sheet) * τ) • f) '' _ =
              (fun f : R.Fam => (σ : Equiv.Perm R.Sheet) • f) ''
                ((fun f : R.Fam => (τ : Equiv.Perm R.Sheet) • f) '' _)
          rw [image_image]; simp only [mul_smul]))

/-- deck transformations act on the fiber from the other side -/
theorem smul_isl (σ : R.Mon) (i : ZMod p) (g : R.Mon) :
    σ • R.isl o i g = R.isl o i (g * σ⁻¹) :=
  by
  refine Subtype.ext (Prod.ext rfl ?_)
  change
    (fun f : R.Fam => (σ : Equiv.Perm R.Sheet) • f) ''
        connectedComponentIn _ (R.fp o g (R.c i)) =
      connectedComponentIn _ (R.fp o (g * σ⁻¹) (R.c i))
  rw [R.deck_comp o _ _ (R.fp_Sq o i g), R.smul_fp o _ _ (R.c_mem i).2]

/-- the disk below an island: `ϖ(f) = f(o)` -/
noncomputable def down (I : R.Isl o) : R.Disk :=
  R.disk I.val.1 (I.property.choose.val o) I.property.choose_spec.2.1.1

lemma down_island {i : ZMod p} {f : R.Fam} (hf : f ∈ R.Fr o)
    (hi : Pw.gp o f ∈ Sq (R.a i) R.δ \ R.P) :
    R.down o (R.island o i f hf hi) = R.disk i (f.val o) hi.1 :=
  by
  set I := R.island o i f hf hi
  obtain ⟨-, h2, h3⟩ := I.property.choose_spec
  refine (R.disk_eq _ _).2 ?_
  have h4 : f ∈ connectedComponentIn (Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P)) I.property.choose :=
    by
    have h5 : f ∈ I.val.2 :=
      mem_connectedComponentIn (F := Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P)) hi
    rw [← h3] at h5; exact h5
  have h6 :
    IsPreconnected
      ((fun f : R.Fam => f.val o) ''
        connectedComponentIn (Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P)) I.property.choose) :=
    isPreconnected_connectedComponentIn.image _ (Pw.cont_apply o).continuousOn
  refine
    h6.subset_connectedComponentIn (F := F^[n] ⁻¹' R.W i)
      ⟨_, mem_connectedComponentIn (F := Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P)) h2, rfl⟩ ?_
      ⟨f, h4, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact
    (connectedComponentIn_subset _ _ hu :
        u ∈ (Pw.gp o ⁻¹' (Sq (R.a i) R.δ \ R.P) : Set R.Fam)).1

/-- **`ϖ` maps islands to disks.** -/
theorem down_isl (i : ZMod p) (g : R.Mon) :
    R.down o (R.isl o i g) = R.dk i ((g : Equiv.Perm R.Sheet) o) :=
  by
  rw [isl, down_island, dk]
  congr 1; exact R.fp_val o g (R.c_mem i).2 o

/-- the degree of `ϖ : Σ → U_n` -/
noncomputable def deg : ℕ := Nat.card (MulAction.stabilizer R.Mon o)

/-- `2^n e = |Mon|` -/
theorem deg_eq : R.deg o * Nat.card R.Sheet = Nat.card R.Mon := by
  have h : MulAction.orbit R.Mon o = univ := eq_univ_of_forall fun y => by
    obtain ⟨h, hh, h1⟩ := R.trans o y; exact ⟨⟨h, hh⟩, h1⟩
  have h2 := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup R.Mon o)
  rw [Nat.card_prod, h, Nat.card_congr (Equiv.Set.univ _)] at h2
  rw [deg, mul_comm]; exact h2

end Frame
end MLC.Surf

end

section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Surf

/-! ## 11. From a planar pair to the covering data -/

/-- the cycle, indexed by residues -/
def KK (K : ℕ → Set ℂ) (p : ℕ) (i : ZMod p) : Set ℂ := K i.val

section
variable {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} {p : ℕ} [NeZero p] {K : ℕ → Set ℂ}

lemma cyc_of_primitive (B : Dbl F x₀) (C : Height.PrimitiveCycle F U x₀ p K) :
    Cyc F x₀ (KK K p) := by
  have h2 := C.two_le
  have : Fact (1 < p) := ⟨h2⟩
  have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  have h0 : (0 : ZMod p).val = 0 := ZMod.val_zero
  refine ⟨fun i => C.compact _ i.val_lt, fun i => C.conn _ i.val_lt, ?_, ?_, ?_, fun i => ?_⟩
  · exact fun i j h => C.disj _ i.val_lt _ j.val_lt fun h' => h (ZMod.val_injective p h')
  · rw [KK, h0]
    exact C.crit
  · rw [KK, KK, h0, h1]
    exact C.pre
  · unfold KK
    rcases Nat.eq_zero_or_pos i.val with h | h
    · obtain rfl : i = 0 := by rwa [ZMod.val_eq_zero] at h
      rw [zero_add, h1, h0, ← C.pre, image_preimage_eq _ B.surj]
    · rw [C.onto _ h i.val_lt]
      rcases Nat.lt_or_ge (i.val + 1) p with h3 | h3
      · rw [ZMod.val_add_of_lt (by rwa [h1]), h1]
      · have h4 : i.val + 1 = p := le_antisymm i.val_lt h3
        have h5 : i + 1 = 0 := by
          rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one, ← Nat.cast_add, h4,
            ZMod.natCast_self]
        rw [h4, C.cyc, h5, h0]

/--
**The disks `B_i` and the normal form exist**, inside any given neighborhood `O'` of the cycle,
for every planar pair with a primitive cycle.
-/
theorem exists_frame (hCF : Pseudo.CollapseFact) (B : Dbl F x₀)
    (C : Height.PrimitiveCycle F U x₀ p K) (n : ℕ) {O' : Set ℂ} (hO' : IsOpen O')
    (hKO : ∀ i < p, K i ⊆ O') : ∃ R : Frame F x₀ (KK K p) n, ∀ i, R.W i ⊆ O' :=
  by
  have hC := cyc_of_primitive B C
  set L := KK K p
  let O : ZMod p → Set ℂ := fun i =>
    O' ∩ ⋂ j ∈ {j | j ≠ i}, {z | infDist z (L i) < infDist z (L j)}
  have hO : ∀ i, IsOpen (O i) := fun i =>
    hO'.inter
      ((toFinite _).isOpen_biInter fun j _ =>
        isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _))
  have hLO : ∀ i, L i ⊆ O i := fun i z hz =>
    ⟨hKO _ i.val_lt hz,
      mem_iInter₂.2 fun j hj =>
        by
        change infDist z (L i) < infDist z (L j)
        rw [infDist_zero_of_mem hz]
        exact
          ((hC.compact j).isClosed.notMem_iff_infDist_pos (hC.conn j).nonempty).1 fun h =>
            disjoint_left.1 (hC.disj j i hj) h hz⟩
  have hdis : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij =>
    disjoint_left.2 fun z h1 h2 =>
      by
      have a1 : infDist z (L i) < infDist z (L j) := mem_iInter₂.1 h1.2 j hij.symm
      have a2 : infDist z (L j) < infDist z (L i) := mem_iInter₂.1 h2.2 i hij
      exact lt_asymm a1 a2
  have h :
    ∀ i,
      ∃ β : OpenPartialHomeomorph ℂ ℂ, β.source = univ ∧ β.target ⊆ O i ∧ L i ⊆ β.target :=
    fun i => by
    obtain ⟨x, hx⟩ := (hC.conn i).nonempty
    obtain ⟨β, r, pr, sg, h⟩ :=
      hCF (L i) (O i) x (hC.compact i) (hC.conn i) (C.full _ i.val_lt) hx (hO i) (hLO i)
    refine ⟨β, h.source, h.target, h.core.trans ?_⟩
    rintro _ ⟨w, -, rfl⟩; exact β.map_source (h.source ▸ mem_univ _)
  choose β h1 h2 h3 using h
  have hr : ∀ i, range (β i) = (β i).target := fun i => by
    rw [← image_univ, ← h1 i, (β i).image_source_eq_target]
  obtain ⟨Ψ, a, δ, hδ, h4, h5, h6, h7⟩ :=
    normal_form (W := fun i => (β i).target) (K := L)
      (fun i => ⟨β i, (β i).isOpenEmbedding (h1 i), hr i⟩)
      (fun i j hij => (hdis i j hij).mono (h2 i) (h2 j)) hC.compact h3 (finite_CV F x₀ n)
  obtain ⟨b, -, hb⟩ :=
    (dense_Om ((finite_CV F x₀ n).image Ψ)).inter_open_nonempty univ isOpen_univ
      univ_nonempty
  exact
    ⟨⟨B, hC, Ψ, a, δ, hδ, h4, h6, h7, b, hb⟩, fun i =>
      (h5 i).trans ((h2 i).trans inter_subset_left)⟩

end

/-! ## 12. The area on the Galois closure -/

section Area
variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

omit [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] in
/--
a countable measurable partition into pieces on which a locally injective map is injective
-/
lemma exists_pieces {G : X → Y} (hG : ∀ x, ∃ V ∈ 𝓝 x, InjOn G V) :
    ∃ A : ℕ → Set X,
      (∀ i, MeasurableSet (A i)) ∧
        Pairwise (Disjoint on A) ∧ ⋃ i, A i = univ ∧ ∀ i, InjOn G (A i) :=
  by
  choose V hV hi using hG
  obtain ⟨s, hs, h1⟩ :=
    TopologicalSpace.countable_cover_nhds (f := fun x => interior (V x)) fun x =>
      interior_mem_nhds.2 (hV x)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have h0 : (univ : Set X) = ∅ := by rw [← h1]; simp
    exact
      ⟨fun _ => ∅, fun _ => .empty, fun _ _ _ => disjoint_bot_left, by
        rw [iUnion_empty, h0], fun _ => injOn_empty _⟩
  obtain ⟨u, hu⟩ := hs.exists_eq_range hne
  refine
    ⟨disjointed fun i => interior (V (u i)), fun i =>
      .disjointed (fun j => isOpen_interior.measurableSet) i, disjoint_disjointed _, ?_,
      fun i => ?_⟩
  · rw [iUnion_disjointed, ← h1, hu, biUnion_range]
  · exact (hi _).mono ((disjointed_subset _ i).trans interior_subset)

omit [SecondCountableTopology Y] [PolishSpace X] [BorelSpace Y] [MeasurableSpace Y] in
lemma encard_eq_tsum {G : X → Y} (hG : Continuous G) {A : ℕ → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) (hU : ⋃ i, A i = univ)
    (hi : ∀ i, InjOn G (A i)) {S : Set X} (hS : MeasurableSet S) (y : Y) :
    ((S ∩ G ⁻¹' { y }).encard : ℝ≥0∞) = ∑' i, (G '' (S ∩ A i)).indicator 1 y :=
  by
  classical
  have hy : MeasurableSet (G ⁻¹' { y }) := (isClosed_singleton.preimage hG).measurableSet
  have h1 : S ∩ G ⁻¹' { y } = ⋃ i, (S ∩ A i ∩ G ⁻¹' { y }) := by
    rw [← iUnion_inter, ← inter_iUnion, hU, inter_univ]
  rw [← Measure.count_apply (hS.inter hy), h1,
    measure_iUnion
      (fun i j hij =>
        (hd hij).mono (inter_subset_left.trans inter_subset_right)
          (inter_subset_left.trans inter_subset_right))
      fun i => (hS.inter (hA i)).inter hy]
  refine tsum_congr fun i => ?_
  rw [Measure.count_apply ((hS.inter (hA i)).inter hy)]
  by_cases h : y ∈ G '' (S ∩ A i)
  · obtain ⟨x, hx, rfl⟩ := id h
    have h2 : S ∩ A i ∩ G ⁻¹' {G x} = { x } :=
      by
      ext z; constructor
      · rintro ⟨h3, h4⟩; exact hi i h3.2 hx.2 h4
      · rintro rfl; exact ⟨hx, rfl⟩
    rw [h2, indicator_of_mem h]; simp
  · have h2 : S ∩ A i ∩ G ⁻¹' { y } = ∅ :=
      eq_empty_of_forall_notMem fun z hz => h ⟨z, hz.1, hz.2⟩
    rw [h2, indicator_of_notMem h]; simp

omit [SecondCountableTopology Y] in
lemma measurable_encard {G : X → Y} (hG : Continuous G) (hl : ∀ x, ∃ V ∈ 𝓝 x, InjOn G V)
    {S : Set X} (hS : MeasurableSet S) :
    Measurable fun y => ((S ∩ G ⁻¹' { y }).encard : ℝ≥0∞) :=
  by
  obtain ⟨A, hA, hd, hU, hi⟩ := exists_pieces hl
  simp only [encard_eq_tsum hG hA hd hU hi hS]
  refine Measurable.tsum fun i => measurable_one.indicator ?_
  exact
    (hS.inter (hA i)).image_of_continuousOn_injOn hG.continuousOn
      ((hi i).mono inter_subset_right)

omit [SecondCountableTopology Y] in
/-- The area pulled back by a locally injective continuous map. -/
theorem exists_area {G : X → Y} (hG : Continuous G) (hl : ∀ x, ∃ V ∈ 𝓝 x, InjOn G V)
    (ν : Measure Y) :
    ∃ m : Measure X,
      ∀ S, MeasurableSet S → m S = ∫⁻ y, ((S ∩ G ⁻¹' { y }).encard : ℝ≥0∞) ∂ν :=
  by
  refine
    ⟨Measure.ofMeasurable (fun S _ => ∫⁻ y, ((S ∩ G ⁻¹' { y }).encard : ℝ≥0∞) ∂ν) (by simp)
        fun f hf hd => ?_,
      fun S hS => Measure.ofMeasurable_apply S hS⟩
  rw [← lintegral_tsum fun i => (measurable_encard hG hl (hf i)).aemeasurable]
  refine lintegral_congr fun y => ?_
  have hy : MeasurableSet (G ⁻¹' { y }) := (isClosed_singleton.preimage hG).measurableSet
  rw [← Measure.count_apply ((MeasurableSet.iUnion hf).inter hy), iUnion_inter,
    measure_iUnion (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
      fun i => (hf i).inter hy]
  exact tsum_congr fun i => Measure.count_apply ((hf i).inter hy)

end Area

namespace Frame
variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ} (R : Frame F x₀ K n)
  (o : R.Sheet)

/-- The surface `Σ`, without the fibers over the critical values. -/
abbrev Sg : Type := {f : R.Fam // f ∈ R.Fr o}

lemma isOpen_Fr : IsOpen (R.Fr o) :=
  by
  rw [isOpen_iff_mem_nhds]
  intro f hf
  obtain ⟨ε, h1, h2⟩ := Pw.locHomeo_gp R.cont_G R.locHomeo_G o (f := f) (R.Fr_sub o hf)
  have h3 : ε f ∈ ε.target ∩ R.Pᶜ := ⟨ε.map_source h1, h2 ▸ R.Fr_sub o hf⟩
  obtain ⟨r, hr, h4⟩ :=
    Metric.isOpen_iff.1 (ε.open_target.inter R.slit.fin.isClosed.isOpen_compl) _ h3
  have h6 : IsPreconnected (ε.symm '' ball (ε f) r) :=
    (convex_ball _ _).isPreconnected.image _
      (ε.continuousOn_symm.mono fun u hu => (h4 hu).1)
  have h7 :=
    R.Fr_conn o h6
      (by rintro _ ⟨u, hu, rfl⟩; rw [h2, ε.right_inv (h4 hu).1]; exact (h4 hu).2)
      ⟨_, mem_ball_self hr, ε.left_inv h1⟩ hf
  exact
    mem_of_superset
      ((ε.symm.isOpen_image_of_subset_source isOpen_ball fun u hu => (h4 hu).1).mem_nhds
        ⟨_, mem_ball_self hr, ε.left_inv h1⟩)
      h7

noncomputable instance : MeasurableSpace R.Fam := borel _
instance : PolishSpace R.Fam := (Pw.isClosedEmb R.cont_G).polishSpace
instance : BorelSpace R.Fam := ⟨rfl⟩
instance : PolishSpace (R.Sg o) := (R.isOpen_Fr o).polishSpace

/-- `ϖ : Σ → U_n` -/
def vp (f : R.Sg o) : ℂ := f.val.val o

/-- the Galois cover `G = g ∘ ϖ : Σ → U` -/
def GS (f : R.Sg o) : ℂ := F^[n] (R.vp o f)

lemma gp_eq_GS (f : R.Sg o) : Pw.gp o f.val = R.Ψ (R.GS o f) := rfl

lemma cont_vp : Continuous (R.vp o) := (Pw.cont_apply o).comp continuous_subtypeVal
lemma cont_GS : Continuous (R.GS o) := (R.dbl.cont.iterate n).comp (R.cont_vp o)

lemma GS_loc (f : R.Sg o) : ∃ V ∈ 𝓝 f, InjOn (R.GS o) V :=
  by
  obtain ⟨ε, h1, h2⟩ := Pw.locHomeo_gp R.cont_G R.locHomeo_G o (f := f.val) (R.Fr_sub o f.property)
  refine
    ⟨Subtype.val ⁻¹' ε.source,
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (ε.open_source.mem_nhds h1),
      fun u hu v hv h => ?_⟩
  refine Subtype.ext (ε.injOn hu hv ?_)
  rw [← h2, R.gp_eq_GS, R.gp_eq_GS, h]

noncomputable instance instMulActionSg : MulAction R.Mon (R.Sg o) where
  smul σ f := ⟨(σ : Equiv.Perm R.Sheet) • f.val, R.smul_mem o σ f.property⟩
  one_smul f := Subtype.ext (one_smul _ f.val)
  mul_smul σ τ f := Subtype.ext (mul_smul (σ : Equiv.Perm R.Sheet) (τ : Equiv.Perm R.Sheet) f.val)

lemma cont_smul (σ : R.Mon) : Continuous fun f : R.Sg o => σ • f :=
  ((Pw.cont_act (σ : Equiv.Perm R.Sheet)).comp continuous_subtypeVal).subtype_mk _

lemma GS_smul (σ : R.Mon) (f : R.Sg o) : R.GS o (σ • f) = R.GS o f :=
  R.Ψ.injective (Pw.gp_act o (σ : Equiv.Perm R.Sheet) f.val)

lemma GS_trans (f f' : R.Sg o) (h : R.GS o f = R.GS o f') : ∃ σ : R.Mon, σ • f = f' := by
  obtain ⟨σ, h⟩ := R.G_trans o f.property f'.property (congrArg R.Ψ h)
  exact ⟨σ, Subtype.ext h⟩

/-- the area on `Σ` pulled back by `G` from the area on `U` -/
noncomputable def AS (ν : Measure ℂ) : Measure (R.Sg o) :=
  (exists_area (R.cont_GS o) (R.GS_loc o) ν).choose

lemma AS_eq (ν : Measure ℂ) (S : Set (R.Sg o)) (hS : MeasurableSet S) :
    R.AS o ν S = ∫⁻ y, ((S ∩ R.GS o ⁻¹' { y }).encard : ℝ≥0∞) ∂ν :=
  (exists_area (R.cont_GS o) (R.GS_loc o) ν).choose_spec S hS

end Frame
end MLC.Surf

end

section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Surf

/-! ## 13. The first claim of Lemma 2.4 -/

open MLC.Funnel (S Emb lvl Sep ModGE isOpen_S)

/-- the period rectangle, with one vertical side -/
def Rh (μ : ℝ) : Set ℂ := Ico 0 1 ×ℂ Ioo 0 μ

lemma vol_Rh {μ : ℝ} : volume (Rh μ) = ENNReal.ofReal μ :=
  by
  have h1 : Rh μ = Complex.measurableEquivRealProd ⁻¹' (Ico 0 1 ×ˢ Ioo 0 μ) := by ext z; rfl
  rw [h1,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma image_Rh {E : ℂ → ℂ} {μ : ℝ} {A : Set ℂ} (h : Emb E μ A) : E '' Rh μ = E '' S μ := by
  refine Subset.antisymm (image_mono fun z hz => hz.2) ?_
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z + ((-⌊z.re⌋ : ℤ) : ℂ), ⟨?_, by simpa [S] using hz⟩, ?_⟩
  · have h1 := Int.floor_le z.re; have h2 := Int.lt_floor_add_one z.re
    constructor <;> simp <;> linarith
  · exact Funnel.per_eq h.period hz _

lemma injOn_Rh {E : ℂ → ℂ} {μ : ℝ} {A : Set ℂ} (h : Emb E μ A) : InjOn E (Rh μ) := by
  intro z hz w hw hzw
  obtain ⟨n, hn⟩ := h.inj z hz.2 w hw.2 hzw
  have h1 := congrArg Complex.re hn
  simp at h1
  have h2 := hz.1; have h3 := hw.1
  simp only [mem_preimage, mem_Ico] at h2 h3
  have a1 : (n : ℝ) < 1 := by linarith
  have a2 : (-1 : ℝ) < n := by linarith
  have a3 : n < 1 := by exact_mod_cast a1
  have a4 : -1 < n := by exact_mod_cast a2
  obtain rfl : n = 0 := by omega
  simpa using hn.symm

lemma deriv_ne {E : ℂ → ℂ} {μ : ℝ} {A : Set ℂ} (h : Emb E μ A) {z : ℂ} (hz : z ∈ S μ) :
    deriv E z ≠ 0 :=
  by
  have h1 : IsOpen (S μ ∩ ball z (1 / 2)) := (isOpen_S μ).inter isOpen_ball
  refine
    Koebe.deriv_ne_zero_of_injOn h1 (h.diff.mono inter_subset_left)
      (fun u hu v hv huv => ?_) ⟨hz, mem_ball_self (by norm_num)⟩
  obtain ⟨n, hn⟩ := h.inj u hu.1 v hv.1 huv
  have h2 : dist u v < 1 := by
    have a1 := hu.2; have a2 := hv.2
    rw [mem_ball] at a1 a2
    linarith [dist_triangle_right u v z]
  rw [hn, dist_self_add_right] at h2
  have h3 : |(n : ℝ)| < 1 := by simpa using h2
  have h4 : |n| < 1 := by exact_mod_cast h3
  rw [hn, Int.abs_lt_one_iff.1 h4]; simp

/-- the height function on a ring domain -/
lemma exists_height {E : ℂ → ℂ} {μ : ℝ} {A : Set ℂ} (h : Emb E μ A) :
    ∃ H : ℂ → ℝ,
      (∀ z ∈ S μ, H (E z) = z.im) ∧
        ∀ z ∈ S μ, ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt H L (E z) ∧ ‖L‖ * ‖deriv E z‖ ≤ 1 :=
  by
  classical
  let H : ℂ → ℝ := fun w => if hw : ∃ z ∈ S μ, E z = w then hw.choose.im else 0
  have hH : ∀ z ∈ S μ, H (E z) = z.im := fun z hz =>
    by
    have hw : ∃ z' ∈ S μ, E z' = E z := ⟨z, hz, rfl⟩
    simp only [H, dite_eq_left hw]
    obtain ⟨n, hn⟩ := h.inj z hz _ hw.choose_spec.1 hw.choose_spec.2.symm
    rw [hn]; simp
  refine ⟨H, hH, fun z hz => ?_⟩
  have hd : HasStrictDerivAt E (deriv E z) z :=
    (h.diff.analyticAt ((isOpen_S μ).mem_nhds hz)).hasStrictDerivAt
  have h0 := deriv_ne h hz
  set e := hd.localInverse E _ z h0
  have h1 : HasDerivAt e (deriv E z)⁻¹ (E z) := (hd.to_localInverse h0).hasDerivAt
  have h2 : H =ᶠ[𝓝 (E z)] fun w => (e w).im :=
    by
    have h3 : e (E z) = z := (hd.eventually_left_inverse h0).self_of_nhds
    filter_upwards [hd.eventually_right_inverse h0,
      h1.continuousAt.preimage_mem_nhds (by rw [h3]; exact (isOpen_S μ).mem_nhds hz)] with w
      hw hw'
    rw [← hH (e w) hw', hw]
  refine
    ⟨_,
      ((Complex.imCLM.hasFDerivAt.comp (E z)
            (h1.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq
        h2),
      ?_⟩
  have h4 :
    ‖Complex.imCLM.comp
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv E z)⁻¹).restrictScalars ℝ)‖ ≤
      ‖deriv E z‖⁻¹ :=
    by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (abs_im_le_norm _).trans ?_
    simp [mul_comm]
  calc
    _ ≤ ‖deriv E z‖⁻¹ * ‖deriv E z‖ := by gcongr
    _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)

/--
**The extremal metric of a ring domain** of modulus `μ`: it has area at most `1/μ`, and every
curve that meets all the level circles has length at
least 1. -/
theorem exists_ring_metric {E : ℂ → ℂ} {μ : ℝ} (hμ : 0 < μ) {A : Set ℂ} (h : Emb E μ A) :
    ∃ ρ : ℂ → ℝ≥0∞,
      Measurable ρ ∧
        ∫⁻ w, ρ w ^ 2 ≤ ENNReal.ofReal (1 / μ) ∧
          (∀ w ∉ A, ρ w = 0) ∧
            ∀ (γ γ' : ℝ → ℂ) (J : Set ℝ),
              MeasurableSet J →
                (∀ t ∈ J, HasDerivAt γ (γ' t) t) →
                  (∀ y ∈ Ioo 0 μ, ∃ t ∈ J, γ t ∈ lvl E y) →
                    1 ≤ ∫⁻ t in J, ρ (γ t) * ENNReal.ofReal ‖γ' t‖ :=
  by
  classical
  obtain ⟨H, h1, h2⟩ := exists_height h
  have hO : IsOpen (E '' S μ) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have hd : HasStrictDerivAt E (deriv E z) z :=
      (h.diff.analyticAt ((isOpen_S μ).mem_nhds hz)).hasStrictDerivAt
    rw [← hd.map_nhds_eq (deriv_ne h hz)]
    exact image_mem_map ((isOpen_S μ).mem_nhds hz)
  have hRm : MeasurableSet (Rh μ) :=
    (measurable_re measurableSet_Ico).inter (measurable_im measurableSet_Ioo)
  let ρ : ℂ → ℝ≥0∞ := (E '' S μ).indicator fun w => ENNReal.ofReal (‖fderiv ℝ H w‖ / μ)
  have hρ : ∀ z ∈ S μ, ρ (E z) = ENNReal.ofReal (‖fderiv ℝ H (E z)‖ / μ) := fun z hz =>
    indicator_of_mem (mem_image_of_mem E hz) _
  refine
    ⟨ρ,
      (((measurable_fderiv ℝ H).norm.div_const μ).ennreal_ofReal).indicator
        hO.measurableSet,
      ?_, fun w hw => indicator_of_notMem (fun h' => hw ?_) _, fun γ γ' J hJ hγ hc => ?_⟩
  · have e1 : ∫⁻ w, ρ w ^ 2 = ∫⁻ w in E '' Rh μ, ρ w ^ 2 :=
      by
      rw [image_Rh h, ← lintegral_indicator hO.measurableSet]
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ E '' S μ
      · rw [indicator_of_mem hw]
      · rw [indicator_of_notMem hw]; simp only [ρ, indicator_of_notMem hw]; simp
    rw [e1,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hRm (f := E) (f' := fun s =>
        (ContinuousLinearMap.toSpanSingleton ℂ (deriv E s)).restrictScalars ℝ)
        (fun s hs =>
          (((h.diff.differentiableAt
                    ((isOpen_S μ).mem_nhds hs.2)).hasDerivAt.hasFDerivAt).restrictScalars
              ℝ).hasFDerivWithinAt)
        (injOn_Rh h)]
    calc
      _ ≤ ∫⁻ _ in Rh μ, ENNReal.ofReal (1 / μ ^ 2) :=
        by
        refine setLIntegral_mono' hRm fun z hz => ?_
        rw [Cyl.abs_det_smulRight, hρ z hz.2, ← ENNReal.ofReal_pow (by positivity), ←
          ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        obtain ⟨L, hL, hL'⟩ := h2 z hz.2
        rw [hL.fderiv]
        calc
          ‖deriv E z‖ ^ 2 * (‖L‖ / μ) ^ 2 = (‖L‖ * ‖deriv E z‖) ^ 2 / μ ^ 2 := by ring
          _ ≤ 1 ^ 2 / μ ^ 2 := by gcongr
          _ = 1 / μ ^ 2 := by ring
      _ = ENNReal.ofReal (1 / μ) := by
        rw [setLIntegral_const, vol_Rh, ← ENNReal.ofReal_mul (by positivity)]; congr 1;
        field_simp
  · obtain ⟨z, hz, rfl⟩ := h'; exact h.maps hz
  · have hγc : ContinuousOn γ J := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
    obtain ⟨u, hu, hu'⟩ := continuousOn_iff'.1 hγc _ hO
    set T := J ∩ γ ⁻¹' (E '' S μ)
    have hT : MeasurableSet T :=
      by
      have : T = u ∩ J := by rw [← hu', inter_comm]
      rw [this]; exact hu.measurableSet.inter hJ
    have hf : ∀ t ∈ T, HasDerivAt (fun t => H (γ t)) (fderiv ℝ H (γ t) (γ' t)) t :=
      by
      rintro t ⟨ht, z, hz, hzt⟩
      obtain ⟨L, hL, -⟩ := h2 z hz
      rw [hzt] at hL
      have := hL.comp_hasDerivAt t (hγ t ht)
      rwa [← hL.fderiv] at this
    have himg :=
      addHaar_image_le_lintegral_abs_det_fderiv volume hT (f := fun t => H (γ t)) (f' :=
        fun t => ContinuousLinearMap.toSpanSingleton ℝ (fderiv ℝ H (γ t) (γ' t)))
        (fun t ht => (hf t ht).hasFDerivAt.hasFDerivWithinAt)
    have hsub : Ioo 0 μ ⊆ (fun t => H (γ t)) '' T :=
      by
      intro y hy
      obtain ⟨t, ht, z, hz, hzt⟩ := hc y hy
      have hz' : z ∈ S μ := by rw [S, mem_ofPred_eq, show z.im = y from hz]; exact hy
      exact ⟨t, ⟨ht, z, hz', hzt⟩, by change H (γ t) = y; rw [← hzt, h1 z hz']; exact hz⟩
    have h3 := (measure_mono hsub).trans himg
    rw [Real.volume_Ioo, sub_zero] at h3
    have h4 :
      ENNReal.ofReal μ ≤ ENNReal.ofReal μ * ∫⁻ t in J, ρ (γ t) * ENNReal.ofReal ‖γ' t‖ :=
      by
      refine
        h3.trans
          (le_trans ?_
            (mul_le_mul_right (lintegral_mono_set (inter_subset_left : T ⊆ J)) _))
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hT fun t ht => ?_
      obtain ⟨z, hz, hzt⟩ := ht.2
      rw [← hzt, hρ z hz, ← mul_assoc, ← ENNReal.ofReal_mul hμ.le, ←
        ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdet : ∀ x : ℝ, |(ContinuousLinearMap.toSpanSingleton ℝ x).det| = |x| := fun x =>
        by simp
      rw [hdet, mul_div_cancel₀ _ hμ.ne']
      exact (fderiv ℝ H (E z)).le_opNorm _
    have h5 : ENNReal.ofReal μ ≠ 0 := by simpa using hμ
    by_contra! h6
    have := ENNReal.mul_lt_mul_right h5 ENNReal.ofReal_ne_top h6
    rw [mul_one] at this
    exact absurd h4 (not_le.2 this)

/-- A conformal disk has no hole: its complement is not bounded. -/
lemma exists_far {U : Set ℂ} (hU : ∃ ψ a, Unif ψ U a) (r : ℝ) : ∃ b ∉ U, r ≤ ‖b‖ := by
  classical
  obtain ⟨ψ, a, hψ⟩ := hU
  have hUo : IsOpen U := PlanarPairs.isOpen_of_unif ⟨ψ, a, hψ⟩
  obtain ⟨φ, h1, h2, -, h4⟩ := hψ.exists_inv
  have h0 : ∃ b₀, b₀ ∉ U := by
    by_contra! hall
    have hd : Differentiable ℂ φ :=
      fun z => (h1 z (hall z)).differentiableAt (hUo.mem_nhds (hall z))
    have hbounded := isBounded_ball.subset (range_subset_iff.2 fun z => h2 (hall z))
    have h5 := hd.apply_eq_apply_of_bounded hbounded 0 1
    have h6 := h4 0 (hall 0)
    rw [h5, h4 1 (hall 1)] at h6
    exact one_ne_zero h6
  obtain ⟨b₀, hb₀⟩ := h0
  by_contra! hno
  set r' := max r (‖b₀‖ + 1)
  have hr0 : 0 < r' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hout : ∀ z, r' ≤ ‖z‖ → z ∈ U := fun z hz => by
    by_contra h; exact absurd (hno z h) (not_lt.2 ((le_max_left _ _).trans hz))
  have hne : ∀ z ∈ ball (0 : ℂ) 1, ψ z - b₀ ≠ 0 := fun z hz h => hb₀ (by
    rw [← hψ.image]
    exact ⟨z, hz, sub_eq_zero.1 h⟩)
  obtain ⟨Λ, hΛ⟩ := ((hψ.diff.deriv isOpen_ball).div (hψ.diff.sub_const b₀) hne).isExactOn_ball
  have key : ∀ z ∈ U, HasDerivAt (fun z => Λ (φ z)) (z - b₀)⁻¹ z := fun z hz => by
    have k1 := (h1.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
    have k2 := (hψ.diff.differentiableAt (isOpen_ball.mem_nhds (h2 hz))).hasDerivAt
    have k3 : deriv ψ (φ z) * deriv φ z = 1 := by
      have k4 : (fun z => ψ (φ z)) =ᶠ[𝓝 z] id := by
        filter_upwards [hUo.mem_nhds hz] with w hw using h4 w hw
      exact (k2.comp z k1).unique ((hasDerivAt_id z).congr_of_eventuallyEq k4)
    have k5 := (hΛ _ (h2 hz)).comp z k1
    refine k5.congr_deriv ?_
    simp only [Pi.div_apply]
    rw [h4 z hz, div_mul_eq_mul_div, k3, one_div]
  have i1 : (∮ z in C(0, r'), (z - b₀)⁻¹) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr0.le fun z hz =>
      (key z (hout z (by rw [mem_sphere_zero_iff_norm] at hz; exact hz.ge))).hasDerivWithinAt
  rw [circleIntegral.integral_sub_inv_of_mem_ball (by
    rw [mem_ball_zero_iff]
    exact (lt_add_one _).trans_le (le_max_right _ _))] at i1
  simp [Real.pi_ne_zero] at i1

/--
A curve in `U \ 𝒦` from `𝒦` to the ideal boundary of the disk `U` meets each curve that separates
`𝒦` from the complement of `U`.
-/
lemma crosses {U L Γ : Set ℂ} (hU : ∃ ψ a, Unif ψ U a) (hΓ : IsCompact Γ) (hΓU : Γ ⊆ U \ L)
    (hs : Sep L U Γ) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioo 0 1))
    (h0 : ∃ a ∈ L, a ∈ closure (γ '' Ioo 0 1))
    (h1 : ∀ C ⊆ U, IsCompact C → ∀ᶠ t in 𝓝[<] (1 : ℝ), γ t ∉ C) :
    ∃ t ∈ Ioo (0 : ℝ) 1, γ t ∈ Γ := by
  classical
  by_contra! hno
  obtain ⟨a, haL, ha⟩ := h0
  set T := γ '' Ioo 0 1
  have hT : IsPreconnected T := isPreconnected_Ioo.image _ hγ
  have hTΓ : T ⊆ Γᶜ := by rintro _ ⟨t, ht, rfl⟩; exact hno t ht
  have ham : a ∈ Γᶜ := fun h => (hΓU h).2 haL
  have hsub : ∀ M, T ⊆ M → M ⊆ closure T → M ⊆ Γᶜ → a ∈ M → M ⊆ connectedComponentIn Γᶜ a :=
    fun M k1 k2 k3 k4 => (hT.subset_closure k1 k2).subset_connectedComponentIn k4 k3
  have hTc : T ⊆ connectedComponentIn Γᶜ a :=
    (subset_insert a T).trans
      (hsub _ (subset_insert _ _) (insert_subset ha subset_closure) (insert_subset ham hTΓ)
        (mem_insert _ _))
  by_cases hc : closure T ⊆ U
  · -- the curve is not bounded
    have hnb : ¬Bornology.IsBounded T := fun hb =>
      by
      have h2 := h1 _ hc hb.isCompact_closure
      obtain ⟨t, h3, h4⟩ := (h2.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
      exact h3 (subset_closure ⟨t, h4, rfl⟩)
    obtain ⟨r, hr⟩ := hΓ.isBounded.subset_ball 0
    set r' := max r 1
    have hr' : 0 < r' := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨z, hz, hzr⟩ : ∃ z ∈ T, r' ≤ ‖z‖ := by
      by_contra! h; exact
        hnb
          (isBounded_ball.subset fun z hz =>
            (by rw [mem_ball_zero_iff]; exact h z hz : z ∈ ball (0 : ℂ) r'))
    obtain ⟨b, hb, hbr⟩ := exists_far hU r'
    have h5 : (ball (0 : ℂ) r')ᶜ ⊆ connectedComponentIn Γᶜ a :=
      by
      rw [connectedComponentIn_eq (hTc hz)]
      exact
        (Sides.compl_ball 0 hr').subset_connectedComponentIn (by simpa using hzr)
          (compl_subset_compl.2 (hr.trans (ball_subset_ball (le_max_left _ _))))
    exact hs a haL b hb (h5 (by simpa using hbr))
  · obtain ⟨b, hbT, hbU⟩ := not_subset.1 hc
    refine
      hs a haL b hbU
        (hsub (insert a (insert b T)) ((subset_insert _ _).trans (subset_insert _ _))
          (insert_subset ha (insert_subset hbT subset_closure))
          (insert_subset ham (insert_subset (fun h => hbU (hΓU h).1) hTΓ)) (mem_insert _ _)
          (mem_insert_of_mem _ (mem_insert _ _)))

lemma compact_lvl {E : ℂ → ℂ} {μ : ℝ} {A : Set ℂ} (h : Emb E μ A) {y : ℝ}
    (hy : y ∈ Ioo 0 μ) : IsCompact (lvl E y) :=
  by
  have h1 : lvl E y = E '' ((fun x : ℝ => (x : ℂ) + y * I) '' Icc 0 1) :=
    by
    refine Subset.antisymm ?_ (image_mono ?_)
    · rintro _ ⟨z, hz, rfl⟩
      have hz' : z.im = y := hz
      have hzS : z ∈ S μ := by rw [S, mem_ofPred_eq, hz']; exact hy
      obtain ⟨n, h2, h3⟩ := Funnel.exists_rect (z := z)
      exact
        ⟨z + n, ⟨_, h2, Complex.ext (by simp) (by rw [h3, hz']; simp)⟩,
          Funnel.per_eq h.period hzS n⟩
    · rintro _ ⟨x, -, rfl⟩; change (_ : ℂ).im = y; simp
  rw [h1]
  refine
    (isCompact_Icc.image (by fun_prop)).image_of_continuousOn (h.diff.continuousOn.mono ?_)
  rintro _ ⟨x, -, rfl⟩; simpa [S] using hy

end MLC.Surf

end

section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Surf

/-! ## 14. Foliated rectangles and their leaves -/

/-- the rectangle `(0, x) × (0, 1)`; its leaves are vertical -/
def Bx (x : ℝ) : Set ℂ := Ioo 0 x ×ℂ Ioo 0 1

lemma isOpen_Bx (x : ℝ) : IsOpen (Bx x) := isOpen_Ioo.reProdIm isOpen_Ioo

/-- Finitely many foliated rectangles, embedded holomorphically and disjointly in `V`. -/
structure Rects (V : Set ℂ) {m : ℕ} (X : Fin m → ℝ) (q : Fin m → ℂ → ℂ) : Prop where
  nonneg : ∀ a, 0 ≤ X a
  hol : ∀ a, DifferentiableOn ℂ (q a) (Bx (X a))
  inj : ∀ a, InjOn (q a) (Bx (X a))
  maps : ∀ a, MapsTo (q a) (Bx (X a)) V
  disj : ∀ a b, a ≠ b → Disjoint (q a '' Bx (X a)) (q b '' Bx (X b))

/-- The transverse measure `dx` on the set of leaves `(a, x)`. -/
noncomputable def lm {m : ℕ} (X : Fin m → ℝ) : Measure (Fin m × ℝ) :=
  ∑ a, (volume.restrict (Ioo 0 (X a))).map (Prod.mk a)

section
variable {m : ℕ} {X : Fin m → ℝ}

lemma lint_lm {f : Fin m × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ℓ, f ℓ ∂(lm X) = ∑ a, ∫⁻ x in Ioo 0 (X a), f (a, x) :=
  by
  rw [lm, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun a _ => lintegral_map hf measurable_prodMk_left

lemma lm_apply {T : Set (Fin m × ℝ)} (hT : MeasurableSet T) :
    lm X T = ∑ a, volume ({x | (a, x) ∈ T} ∩ Ioo 0 (X a)) :=
  by
  rw [lm, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.map_apply measurable_prodMk_left hT,
    Measure.restrict_apply (measurable_prodMk_left hT)];
  rfl

/-- the set of leaves -/
def Lv (X : Fin m → ℝ) : Set (Fin m × ℝ) := {ℓ | ℓ.2 ∈ Ioo 0 (X ℓ.1)}

lemma meas_Lv : MeasurableSet (Lv X) := by
  have : Lv X = ⋃ a, {a} ×ˢ Ioo 0 (X a) := by ext ⟨a, x⟩; simp [Lv]
  rw [this]; exact .iUnion fun a => (measurableSet_singleton a).prod measurableSet_Ioo

lemma lm_Lv (hX : ∀ a, 0 ≤ X a) : lm X (Lv X) = ENNReal.ofReal (∑ a, X a) := by
  rw [lm_apply meas_Lv, ENNReal.ofReal_sum_of_nonneg fun a _ => hX a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show {x | (a, x) ∈ Lv X} = Ioo 0 (X a) from rfl, inter_self, Real.volume_Ioo, sub_zero]

lemma lm_univ (hX : ∀ a, 0 ≤ X a) : lm X univ = ENNReal.ofReal (∑ a, X a) := by
  rw [← lm_Lv hX, lm_apply .univ, lm_apply meas_Lv]
  exact Finset.sum_congr rfl fun a _ => congrArg _ (by ext x; simp [Lv])

instance : IsFiniteMeasure (lm X) := ⟨by
  rw [lm_apply .univ];
    exact
      ENNReal.sum_lt_top.2 fun a _ => (measure_mono inter_subset_right).trans_lt (by simp)⟩

lemma lm_noatom (ℓ : Fin m × ℝ) : lm X { ℓ } = 0 :=
  by
  rw [lm_apply (measurableSet_singleton ℓ)]
  refine
    Finset.sum_eq_zero fun a _ =>
      measure_mono_null (inter_subset_left.trans fun x hx => ?_) (measure_singleton ℓ.2)
  exact congrArg Prod.snd (hx : (a, x) = ℓ)

lemma box_int {x : ℝ} {h : ℂ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ s in Ioo 0 x, ∫⁻ y in Ioo (0 : ℝ) 1, h (s + y * I) = ∫⁻ z in Bx x, h z :=
  by
  have e : Measurable fun z : ℝ × ℝ => h (z.1 + z.2 * I) := hh.comp (by fun_prop)
  have h1 : Bx x = Complex.measurableEquivRealProd ⁻¹' (Ioo 0 x ×ˢ Ioo 0 1) := by ext z; rfl
  have h2 :=
    Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo) (s := Ioo 0 x ×ˢ Ioo (0 : ℝ) 1) e
  rw [← h1] at h2
  have h3 :
    ∀ z : ℂ,
      h
          ((Complex.measurableEquivRealProd z).1 +
            (Complex.measurableEquivRealProd z).2 * I) =
        h z :=
    fun z => congrArg h (Complex.re_add_im z)
  simp only [h3] at h2
  rw [h2, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ e.aemeasurable]

/-- the point of the leaf `ℓ` at the height `y` -/
def lp (q : Fin m → ℂ → ℂ) (z : (Fin m × ℝ) × ℝ) : ℂ := q z.1.1 (z.1.2 + z.2 * I)

/-- The area of the metric pulled back by `g`. -/
noncomputable def AN (g : ℂ → ℂ) (V : Set ℂ) : Measure ℂ :=
  (volume.restrict V).withDensity fun w => ENNReal.ofReal (fderiv ℝ g w).det

lemma meas_app (g : ℂ → ℂ) : Measurable fun v : ℂ × ℂ => fderiv ℝ g v.1 v.2 := by
  have h1 : Continuous fun u : (ℂ →L[ℝ] ℂ) × ℂ => u.1 u.2 := continuous_fst.clm_apply continuous_snd
  exact h1.measurable.comp (((measurable_fderiv ℝ g).comp measurable_fst).prodMk measurable_snd)

/-- **The flow along the leaves**, on open parts `O a` of the rectangles. -/
theorem exists_flowO {O : Fin m → Set ℂ} {V : Set ℂ} {q : Fin m → ℂ → ℂ}
    (hO : ∀ a, IsOpen (O a)) (hOX : ∀ a, O a ⊆ Bx (X a))
    (hol : ∀ a, DifferentiableOn ℂ (q a) (O a)) (hinj : ∀ a, InjOn (q a) (O a))
    (hdisj : ∀ a b, a ≠ b → Disjoint (q a '' O a) (q b '' O b)) {g : ℂ → ℂ} {κ : ℝ}
    (hκ : 0 ≤ κ) (hdil : ∀ z ∈ V, ‖fderiv ℝ g z‖ ^ 2 ≤ κ * (fderiv ℝ g z).det)
    {D : Set ((Fin m × ℝ) × ℝ)} (hD : MeasurableSet D)
    (hDB : ∀ z ∈ D, (z.1.2 + z.2 * I : ℂ) ∈ O z.1.1) (hDV : ∀ z ∈ D, lp q z ∈ V) :
    ∃ Fl : Walks.Flow (lm X) (AN g V) (ENNReal.ofReal κ),
      (∀ z ∈ D, Fl.pos z = lp q z) ∧
        (∀ z ∈ D,
            Fl.speed z =
              ENNReal.ofReal
                ‖fderiv ℝ g (lp q z) (deriv (q z.1.1) (z.1.2 + z.2 * I) * I)‖) ∧
          ∀ z ∉ D, Fl.speed z = 0 :=
  by
  classical
  -- measurable versions
  let Q : Fin m × ℂ → ℂ := fun u => (O u.1).piecewise (q u.1) 0 u.2
  have hQ : Measurable Q :=
    measurable_from_prod_countable_right fun a =>
      (hol a).continuousOn.measurable_piecewise continuousOn_const (hO a).measurableSet
  have hQ' : Measurable fun u : Fin m × ℂ => deriv (q u.1) u.2 :=
    measurable_from_prod_countable_right fun a => measurable_deriv (q a)
  let c : (Fin m × ℝ) × ℝ → Fin m × ℂ := fun z => (z.1.1, z.1.2 + z.2 * I)
  have hc : Measurable c := by fun_prop
  let sp : Fin m × ℂ → ℝ≥0∞ := fun u =>
    ENNReal.ofReal ‖fderiv ℝ g (Q u) (deriv (q u.1) u.2 * I)‖
  have hsp : Measurable sp := by
    exact ((meas_app g).comp (hQ.prodMk (hQ'.mul_const I))).norm.ennreal_ofReal
  have hQq : ∀ z ∈ D, Q (c z) = lp q z := fun z hz => piecewise_eq_of_mem _ _ _ (hDB z hz)
  refine
    ⟨⟨D.piecewise (fun z => Q (c z)) 0, D.indicator fun z => sp (c z),
        (hQ.comp hc).piecewise hD measurable_const, (hsp.comp hc).indicator hD, fun T hT =>
        ?_⟩,
      fun z hz => (piecewise_eq_of_mem D (fun z => Q (c z)) 0 hz).trans (hQq z hz),
      fun z hz => (indicator_of_mem hz (fun z => sp (c z))).trans (by rw [← hQq z hz]),
      fun z hz => (indicator_of_notMem hz _ : D.indicator (fun z => sp (c z)) z = 0)⟩
      -- the part of `D` over `T`, as a set in the rectangles
  let D' : Set (Fin m × ℂ) := {u | ((u.1, u.2.re), u.2.im) ∈ D ∧ Q u ∈ T}
  have hD' : MeasurableSet D' :=
    MeasurableSet.inter
      (hD.preimage (by fun_prop : Measurable fun u : Fin m × ℂ => ((u.1, u.2.re), u.2.im)))
      (hQ hT)
  have hcD : ∀ z, c z ∈ D' ↔ z ∈ D ∧ Q (c z) ∈ T := fun z =>
    by
    have : (((c z).1, (c z).2.re), (c z).2.im) = z := by simp [c]
    simp only [D', mem_ofPred_eq, this]
  let Ta : Fin m → Set ℂ := fun a => {w | (a, w) ∈ D'}
  have hTa : ∀ a, MeasurableSet (Ta a) := fun a => hD'.preimage measurable_prodMk_left
  have hre : ∀ w : ℂ, ((w.re : ℂ) + w.im * I) = w := Complex.re_add_im
  have hTB : ∀ a, Ta a ⊆ O a := fun a w hw => by have := hDB _ hw.1; simpa only [hre] using this
  have hQa : ∀ a, ∀ w ∈ Ta a, Q (a, w) = q a w := fun a w hw =>
    piecewise_eq_of_mem _ _ _ (hTB a hw)
  have hTV : ∀ a, ∀ w ∈ Ta a, q a w ∈ V := fun a w hw => by
    have := hDV _ hw.1
    simpa only [Surf.lp, hre] using this
  have hpos : MeasurableSet (D.piecewise (fun z => Q (c z)) 0 ⁻¹' T) :=
    ((hQ.comp hc).piecewise hD measurable_const) hT
  have e1 :
    ∫⁻ z in D.piecewise (fun z => Q (c z)) 0 ⁻¹' T,
        D.indicator (fun z => sp (c z)) z ^ 2 ∂((lm X).prod (volume.restrict (Ioo 0 1))) =
      ∫⁻ z,
        D'.indicator (fun u => sp u ^ 2) (c z) ∂((lm X).prod (volume.restrict (Ioo 0 1))) :=
    by
    rw [← lintegral_indicator hpos]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ D
    · by_cases hz' : Q (c z) ∈ T
      · rw [indicator_of_mem
            (show z ∈ _ from by rw [mem_preimage, piecewise_eq_of_mem _ _ _ hz]; exact hz'),
          indicator_of_mem hz, indicator_of_mem ((hcD z).2 ⟨hz, hz'⟩)]
      · rw [indicator_of_notMem
            (show z ∉ _ from by rw [mem_preimage, piecewise_eq_of_mem _ _ _ hz]; exact hz'),
          indicator_of_notMem fun h => hz' ((hcD z).1 h).2]
    · rw [indicator_of_notMem fun h => hz ((hcD z).1 h).1]
      by_cases h : z ∈ D.piecewise (fun z => Q (c z)) 0 ⁻¹' T
      · rw [indicator_of_mem h, indicator_of_notMem hz]; simp
      · rw [indicator_of_notMem h]
  have hm1 : Measurable (D'.indicator fun u => sp u ^ 2) := (hsp.pow_const 2).indicator hD'
  have e2 :
    ∫⁻ z,
        D'.indicator (fun u => sp u ^ 2) (c z) ∂((lm X).prod (volume.restrict (Ioo 0 1))) =
      ∑ a, ∫⁻ w in Ta a, sp (a, w) ^ 2 :=
    by
    have hm2 : Measurable fun z => D'.indicator (fun u => sp u ^ 2) (c z) := hm1.comp hc
    rw [lintegral_prod _ hm2.aemeasurable, lint_lm hm2.lintegral_prod_right']
    refine Finset.sum_congr rfl fun a _ => ?_
    have :=
      box_int (x := X a) (h := fun w => D'.indicator (fun u => sp u ^ 2) (a, w))
        (hm1.comp measurable_prodMk_left)
    refine this.trans ?_
    rw [← lintegral_indicator (hTa a), ← lintegral_indicator (isOpen_Bx _).measurableSet]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ Ta a
    · rw [indicator_of_mem (hOX a (hTB a hw)), indicator_of_mem hw,
        indicator_of_mem (show (a, w) ∈ D' from hw)]
    · rw [indicator_of_notMem hw]
      by_cases hw' : w ∈ Bx (X a)
      · rw [indicator_of_mem hw', indicator_of_notMem (show (a, w) ∉ D' from hw)]
      · rw [indicator_of_notMem hw']
  have him : ∀ a, MeasurableSet (q a '' Ta a) := fun a =>
    (hTa a).image_of_continuousOn_injOn ((hol a).continuousOn.mono (hTB a))
      ((hinj a).mono (hTB a))
  have e3 : ∀ a, ∫⁻ w in Ta a, sp (a, w) ^ 2 ≤ ENNReal.ofReal κ * AN g V (q a '' Ta a) :=
    fun a =>
    by
    have h1 :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hTa a) (f := q a) (f' :=
        fun s => (ContinuousLinearMap.toSpanSingleton ℂ (deriv (q a) s)).restrictScalars ℝ)
        (fun s hs =>
          (((hol a).differentiableAt
                  ((hO a).mem_nhds (hTB a hs))).hasDerivAt.hasFDerivAt.restrictScalars
              ℝ).hasFDerivWithinAt)
        ((hinj a).mono (hTB a)) fun w =>
        ENNReal.ofReal κ * ENNReal.ofReal (fderiv ℝ g w).det
    have h2 :
      ENNReal.ofReal κ * AN g V (q a '' Ta a) =
        ∫⁻ w in q a '' Ta a, ENNReal.ofReal κ * ENNReal.ofReal (fderiv ℝ g w).det :=
      by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, AN, withDensity_apply _ (him a),
        Measure.restrict_restrict (him a),
        inter_eq_left.2 (by rintro _ ⟨w, hw, rfl⟩; exact hTV a w hw)]
    rw [h2, h1]
    refine setLIntegral_mono' (hTa a) fun w hw => ?_
    simp only [sp]
    rw [Cyl.abs_det_smulRight, hQa a w hw, ← ENNReal.ofReal_mul hκ, ←
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := (fderiv ℝ g (q a w)).le_opNorm (deriv (q a) w * I)
    rw [norm_mul, norm_I, mul_one] at h3
    calc
      _ ≤ (‖fderiv ℝ g (q a w)‖ * ‖deriv (q a) w‖) ^ 2 := by gcongr
      _ = ‖deriv (q a) w‖ ^ 2 * ‖fderiv ℝ g (q a w)‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact hdil _ (hTV a w hw)
  change ∫⁻ z in _, _ ^ 2 ∂_ ≤ _
  rw [e1, e2]
  refine (Finset.sum_le_sum fun a _ => e3 a).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  rw [←
    measure_biUnion_finset
      (fun a _ b _ hab => (hdisj a b hab).mono (image_mono (hTB a)) (image_mono (hTB b)))
      fun a _ => him a]
  refine measure_mono (iUnion₂_subset fun a _ => ?_)
  rintro _ ⟨w, hw, rfl⟩
  rw [← hQa a w hw]; exact hw.2

/--
**The flow along the leaves.** Let `D` be a measurable set of points of leaves, inside a set `V`
on which `g` is `κ`-quasiregular. In the metric pulled back by
`g`, the flow along the leaves satisfies the length-area inequality of [Jas26a, Lemma 2.3].
-/
theorem exists_flow {V₀ V : Set ℂ} {q : Fin m → ℂ → ℂ} (R : Rects V₀ X q) {g : ℂ → ℂ}
    {κ : ℝ} (hκ : 0 ≤ κ) (hdil : ∀ z ∈ V, ‖fderiv ℝ g z‖ ^ 2 ≤ κ * (fderiv ℝ g z).det)
    {D : Set ((Fin m × ℝ) × ℝ)} (hD : MeasurableSet D)
    (hDB : ∀ z ∈ D, (z.1.2 + z.2 * I : ℂ) ∈ Bx (X z.1.1)) (hDV : ∀ z ∈ D, lp q z ∈ V) :
    ∃ Fl : Walks.Flow (lm X) (AN g V) (ENNReal.ofReal κ),
      (∀ z ∈ D, Fl.pos z = lp q z) ∧
        (∀ z ∈ D,
            Fl.speed z =
              ENNReal.ofReal
                ‖fderiv ℝ g (lp q z) (deriv (q z.1.1) (z.1.2 + z.2 * I) * I)‖) ∧
          ∀ z ∉ D, Fl.speed z = 0 :=
  exists_flowO (O := fun a => Bx (X a)) (fun _ => isOpen_Bx _) (fun _ => subset_rfl) R.hol
    R.inj R.disj hκ hdil hD hDB hDV

end
end MLC.Surf

end

section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Surf
open MLC.Funnel (S Emb lvl Sep ModGE isOpen_S)

/-! ## 15. The canonical arc diagram and Lemma 2.4 -/

lemma leaf_deriv {q : ℂ → ℂ} {x t : ℝ} (h : DifferentiableAt ℂ q (x + t * I)) :
    HasDerivAt (fun t : ℝ => q (x + t * I)) (deriv q (x + t * I) * I) t :=
  by
  have h2 : HasDerivAt (fun t : ℝ => (x : ℂ) + t * I) (1 * I) t :=
    ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add _
  rw [one_mul] at h2
  exact HasDerivAt.comp t h.hasDerivAt h2

/-- The leaf `(a, x)` starts at `L`: it enters every neighborhood of `L` at small heights.
-/
def Starts (q : ℂ → ℂ) (x : ℝ) (L : Set ℂ) : Prop :=
  ∀ O, IsOpen O → L ⊆ O → ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), q (x + y * I) ∈ O

/-- The leaf `(a, x)` ends at `L`. -/
def Ends (q : ℂ → ℂ) (x : ℝ) (L : Set ℂ) : Prop :=
  ∀ O, IsOpen O → L ⊆ O → ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), q (x + y * I) ∈ O

/-- The leaf `(a, x)` ends at the ideal boundary of `U`. -/
def Escapes (q : ℂ → ℂ) (x : ℝ) (U : Set ℂ) : Prop :=
  ∀ C ⊆ U, IsCompact C → ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), q (x + y * I) ∉ C

/--
The canonical weighted arc diagram of `U \ ⋃ K i` with its canonical rectangles [Jas26a, 2.3]:
concrete holomorphic rectangles in the plane. `lw i` are the local
widths of the ends `K i`. Every arc is listed once, with one of its two orientations. -/
structure Canon (U : Set ℂ) {p : ℕ} [NeZero p] (K : ZMod p → Set ℂ) (lw : ZMod p → ℝ)
    (Cerr : ℝ) where
  /-- number of horizontal arcs -/
  m : ℕ
  /-- number of vertical arcs -/
  n : ℕ
  /-- widths of the horizontal rectangles, the canonical weights -/
  XH : Fin m → ℝ
  /-- widths of the vertical rectangles -/
  XV : Fin n → ℝ
  /-- the horizontal rectangles, whose leaves join two of the `K i` -/
  qh : Fin m → ℂ → ℂ
  /-- the vertical rectangles, whose leaves join a `K i` to the boundary of `U` -/
  qv : Fin n → ℂ → ℂ
  rh : Rects (U \ ⋃ i, K i) XH qh
  rv : Rects (U \ ⋃ i, K i) XV qv
  /-- horizontal and vertical rectangles are disjoint too -/
  hv : ∀ a b, Disjoint (qh a '' Bx (XH a)) (qv b '' Bx (XV b))
  /-- initial end -/
  hs : Fin m → ZMod p
  /-- final end -/
  ht : Fin m → ZMod p
  /-- the end of a vertical arc -/
  vs : Fin n → ZMod p
  h_start : ∀ a, ∀ x ∈ Ioo 0 (XH a), Starts (qh a) x (K (hs a))
  h_end : ∀ a, ∀ x ∈ Ioo 0 (XH a), Ends (qh a) x (K (ht a))
  v_start : ∀ a, ∀ x ∈ Ioo 0 (XV a), Starts (qv a) x (K (vs a))
  v_end : ∀ a, ∀ x ∈ Ioo 0 (XV a), Escapes (qv a) x U
  /--
  ACCEPTED [Kah06, 2.2]: a set of disjoint arcs of `U \ 𝒦` has at most `3 |χ| ≤ 3 p` elements
  -/
  card : m ≤ 3 * p
  /--
  PREPRINT [KL26, Theorem 3.9], 2.3(d): `X|K_i ≤ w_i`, an arc with both ends at `K_i` counted twice
  -/
  inc :
    ∀ i,
      (∑ a with hs a = i, XH a) + (∑ a with ht a = i, XH a) + ∑ a with vs a = i, XV a ≤ lw i
  /-- PREPRINT [KL26, Theorem 3.9; KKL26, Theorem A.3], 2.3(d) -/
  err :
    ∑ i,
        (lw i -
          ((∑ a with hs a = i, XH a) + (∑ a with ht a = i, XH a) +
            ∑ a with vs a = i, XV a)) ≤
      Cerr * p

namespace Canon
variable {U : Set ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {lw : ZMod p → ℝ} {Cerr : ℝ}
  (D : Canon U K lw Cerr)
include D

/-- **The first claim of [Jas26a, Lemma 2.4]**: `‖X^v‖ ≤ 1/mod(A)`. -/
theorem vert (hU : ∃ ψ a, Unif ψ U a) {μ : ℝ} (hμ : 0 < μ) (hA : ModGE U (⋃ i, K i) μ) :
    ∑ a, D.XV a ≤ 1 / μ := by
  classical
  obtain ⟨E, hE, hs⟩ := hA
  have hUo : IsOpen U := PlanarPairs.isOpen_of_unif hU
  have hid : ∀ z : ℂ, fderiv ℝ (id : ℂ → ℂ) z = ContinuousLinearMap.id ℝ ℂ := fun z => fderiv_id
  have hdet : (ContinuousLinearMap.id ℝ ℂ).det = 1 := by simp [ContinuousLinearMap.det]
  obtain ⟨ρ, r1, r2, -, r4⟩ := exists_ring_metric hμ hE
  -- all points of all leaves
  let T : Set ((Fin D.n × ℝ) × ℝ) := {z | z.1 ∈ Lv D.XV ∧ z.2 ∈ Ioo 0 1}
  have hT : MeasurableSet T := (meas_Lv.preimage measurable_fst).inter (measurableSet_Ioo.preimage
      measurable_snd)
  have hTB : ∀ z ∈ T, (z.1.2 + z.2 * I : ℂ) ∈ Bx (D.XV z.1.1) := fun z hz => ⟨by simpa [Lv]
      using hz.1, by simpa using hz.2⟩
  obtain ⟨Fl, f1, f2, -⟩ := exists_flow (V := U) D.rv (g := id) zero_le_one
    (fun z _ => by rw [hid, hdet]; simp) hT hTB fun z hz => (D.rv.maps _ (hTB z hz)).1
  have hlen : ∀ ℓ ∈ Lv D.XV, 1 ≤ Fl.len ρ ℓ (Ioo 0 1) := fun ℓ hℓ => by
    have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ => D.qv ℓ.1 (ℓ.2 + t * I))
        (deriv (D.qv ℓ.1) (ℓ.2 + t * I) * I) t := fun t ht =>
      leaf_deriv ((D.rv.hol ℓ.1).differentiableAt ((isOpen_Bx _).mem_nhds (hTB (ℓ, t) ⟨hℓ, ht⟩)))
    refine (r4 _ _ _ measurableSet_Ioo hd fun y hy => ?_).trans (le_of_eq ?_)
    · refine crosses hU (compact_lvl hE hy) ?_ (hs y hy) (fun t ht => (hd t
        ht).continuousAt.continuousWithinAt) ?_ (D.v_end ℓ.1 ℓ.2 hℓ)
      · rintro _ ⟨z, hz, rfl⟩; exact hE.maps (by rw [S, mem_ofPred_eq, show z.im = y from hz]; exact
        hy)
      · -- the leaf accumulates at the compact set `K i`
        by_contra! hno
        obtain ⟨y, h1, h2⟩ := ((D.v_start ℓ.1 ℓ.2 hℓ (closure ((fun t : ℝ => D.qv ℓ.1 (ℓ.2 + t *
            I)) '' Ioo 0 1))ᶜ isClosed_closure.isOpen_compl
          fun a ha => hno a (mem_iUnion.2 ⟨_, ha⟩)).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
        exact h1 (subset_closure ⟨y, h2, rfl⟩)
    · refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hz : ((ℓ, t) : (Fin D.n × ℝ) × ℝ) ∈ T := ⟨hℓ, ht⟩
      rw [f1 _ hz, f2 _ hz, hid]; rfl
  have h1 := Fl.length_area r1 hlen
  rw [one_pow, one_mul, lm_Lv D.rv.nonneg, ENNReal.ofReal_one, one_mul] at h1
  have h2 : AN id U ≤ volume := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [AN, withDensity_apply _ hB]
    simp only [hid, hdet, ENNReal.ofReal_one, setLIntegral_const, one_mul]
    exact Measure.restrict_apply_le _ _
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans ((lintegral_mono' h2
      le_rfl).trans r2))

/--
**[Jas26a, Lemma 2.4]**: the arcs of the base. The bounds for the local widths are Lemma 2.2,
`PlanarPairs.lemma_2_2`.
-/
noncomputable def arcs {κ w Wout : ℝ} (hκ : 1 ≤ κ) (hκ' : κ ≤ 1.05) (hw : 0 < w)
    (h1 : ∀ i, lw i ≤ κ * w) (h2 : ∀ i, w / (2 * κ) ≤ lw i) (hv : ∑ a, D.XV a ≤ Wout) :
    Walks.Arcs p κ w Wout Cerr where
  Arc := Fin D.m × Bool
  rev α := (α.1, !α.2)
  asrc α := if α.2 then D.hs α.1 else D.ht α.1
  atgt α := if α.2 then D.ht α.1 else D.hs α.1
  X α := D.XH α.1
  V i := ∑ a with D.vs a = i, D.XV a
  lw := lw
  rev_rev α := by simp
  asrc_rev α := by rcases α with ⟨a, _ | _⟩ <;> simp
  X_rev α := rfl
  X_nonneg α := D.rh.nonneg _
  V_nonneg i := Finset.sum_nonneg fun a _ => D.rv.nonneg a
  card_arc := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; have := D.card; omega
  w_pos := hw
  κ_ge := hκ
  κ_le := hκ'
  inc_le
    i := by
    have := D.inc i
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rwa [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  lw_le := h1
  lw_ge := h2
  err := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) D.err
    congr 2
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  vert := by rwa [Finset.sum_fiberwise]

/-- the total mass of the leaves of the horizontal rectangles is `‖X^h‖` -/
lemma mass_eq {κ w Wout : ℝ} (hκ : 1 ≤ κ) (hκ' : κ ≤ 1.05) (hw : 0 < w)
    (h1 : ∀ i, lw i ≤ κ * w) (h2 : ∀ i, w / (2 * κ) ≤ lw i) (hv : ∑ a, D.XV a ≤ Wout) :
    (∑ α, (D.arcs hκ hκ' hw h1 h2 hv).X α) / 2 = (lm D.XH).real univ :=
  by
  rw [Measure.real, lm_univ D.rh.nonneg,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ => D.rh.nonneg a)]
  have : ∑ α, (D.arcs hκ hκ' hw h1 h2 hv).X α = ∑ α : Fin D.m × Bool, D.XH α.1 := rfl
  rw [this, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib]; ring

end Canon

/-- the dilatation bound of `Amplification` forces `1 ≤ κ` -/
lemma one_le_of_dil {F : ℂ → ℂ} {U : Set ℂ} {N : ℕ} {κ : ℝ} (hU : U.Nonempty)
    (h : Height.DilLE F U N κ) : 1 ≤ κ :=
  by
  obtain ⟨z, hz⟩ := hU
  have := h 0 (Nat.zero_le _) z hz
  rw [iterate_zero, fderiv_id] at this
  simpa [ContinuousLinearMap.det] using this

end MLC.Surf

end

section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Surf

/-! ## 16. Assembly -/

lemma finite_comap {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsFiniteMeasure μ]
    {L : Set Λ} (hL : MeasurableSet L) : IsFiniteMeasure (μ.comap ((↑) : L → Λ)) :=
  ⟨by rw [(MeasurableEmbedding.subtypeVal hL).comap_apply]; exact measure_lt_top _ _⟩

/-- a flow along a measurable set of leaves -/
noncomputable def flowOn {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y]
    {μ : Measure Λ} [IsFiniteMeasure μ] {A : Measure Y} {κ : ℝ≥0∞} (Fl : Walks.Flow μ A κ)
    (L : Set Λ) (hL : MeasurableSet L) : Walks.Flow (μ.comap ((↑) : L → Λ)) A κ
    where
  pos z := Fl.pos (z.1, z.2)
  speed z := Fl.speed (z.1, z.2)
  pos_meas := Fl.pos_meas.comp (by fun_prop)
  speed_meas := Fl.speed_meas.comp (by fun_prop)
  area_le T
    hT := by
    have he := MeasurableEmbedding.subtypeVal hL
    have hs := finite_comap (μ := μ) hL
    let ι : L × ℝ → Λ × ℝ := Prod.map (↑) id
    have hι : Measurable ι := by fun_prop
    have h1 :
      ((μ.comap ((↑) : L → Λ)).prod (volume.restrict (Ioo (0 : ℝ) 1))).map ι =
        (μ.restrict L).prod (volume.restrict (Ioo 0 1)) :=
      by
      rw [← Measure.map_prod_map _ _ measurable_subtypeVal measurable_id, he.map_comap,
        Subtype.range_coe, Measure.map_id]
    have h2 :=
      setLIntegral_map (μ := (μ.comap ((↑) : L → Λ)).prod (volume.restrict (Ioo (0 : ℝ) 1)))
        (g := ι) (f := fun z => Fl.speed z ^ 2) (Fl.pos_meas hT) (Fl.speed_meas.pow_const 2)
        hι
    refine (le_of_eq h2.symm).trans ?_
    rw [h1]
    refine
      (lintegral_mono'
            (Measure.restrict_mono subset_rfl
              (Measure.prod_mono Measure.restrict_le_self le_rfl))
            le_rfl).trans
        (Fl.area_le T hT)

variable {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ}

lemma contDiff_iter {F : ℂ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) F^[n] := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => rw [iterate_succ]; exact ih.comp hF

/-- the speed of the leaf `ℓ` at the height `y`, in the metric pulled back by `g = F^{8p}`
-/
noncomputable def spd (F : ℂ → ℂ) (p : ℕ) {m : ℕ} (q : Fin m → ℂ → ℂ)
    (z : (Fin m × ℝ) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖fderiv ℝ F^[8 * p] (lp q z) (deriv (q z.1.1) (z.1.2 + z.2 * I) * I)‖

/-- **The part of `Base` that is NOT constructed here**: the trimmed lifts and their segments
[Jas26a, 3.1, 3.2, Lemma 3.4(a)]. All disks are the actual components
`R.Disk` of `g⁻¹(B_i)`, all leaves are leaves of the canonical rectangles, all lengths are lengths
of actual curves in `U_N = F^{-8p}(U)` in the metric pulled back by `g`.

To construct it one takes disks `B'_i` around the `K i` as in Section 3.2: inside the `R.W i`,
with smooth boundary, and thin. `Frame.disk_indep` says that the components of `g⁻¹(B'_i)`
correspond to `R.Disk`, so `sSrc` and `sTgt` make sense for them. For the disks `R.W i`
themselves, whose boundary is only a topological curve, transversality has no
meaning, and the errors `+ 1`, `+ 2`, `+ 3` below need thin disks.

Labels: `mass`, `slen_pos`, `trim`, `ends`, `end_metric` are NEW (Section 3.2, Lemma 3.2);
`lift_card` is NEW (Lemma 3.4(a)), by path lifting; `test_metric` is ACCEPTED [Kah06, Lemmas
2.4, 2.5] for the smoothed arcs. The other fields are definitions and bookkeeping. -/
structure Trimmed (R : Frame F x₀ K (8 * p)) (D : Canon U K lw Cerr) where
  /-- the leaves that are kept -/
  L : Set (Fin D.m × ℝ)
  meas_L : MeasurableSet L
  L_sub : L ⊆ Lv D.XH
  /-- NEW (Section 3.2, choice of `ε`) -/
  mass : (lm D.XH).real Lᶜ ≤ 1
  /-- the points of the trimmed lifts -/
  T : Set ((Fin D.m × ℝ) × ℝ)
  meas_T : MeasurableSet T
  T_sub : ∀ z ∈ T, z.1 ∈ Lv D.XH ∧ z.2 ∈ Ioo 0 1 ∧ F^[8 * p] (lp D.qh z) ∈ U
  /-- oriented classes of non-trivial segments -/
  Seg : Type
  /-- initial disk -/
  sSrc : Seg → R.Disk
  /-- final disk; `none` if the lift escapes -/
  sTgt : Seg → Option R.Disk
  /-- image under `g`, if it is an oriented horizontal arc -/
  proj : Seg → Option (Fin D.m × Bool)
  proj_src : ∀ s α, proj s = some α → (if α.2 then D.hs α.1 else D.ht α.1) = (sSrc s).val.1
  proj_tgt : ∀ s α, proj s = some α → ∃ Y, sTgt s = some Y ∧ Y.val.1 = if α.2 then D.ht α.1 else
      D.hs α.1
  /-- Lemma 3.4(a), path lifting -/
  lift_card : ∀ Y α, {s | sSrc s = Y ∧ proj s = some α}.encard ≤ R.tow.deg (8 * p) (R.comp Y)
  /-- first disk: the primary disk over this index -/
  start : L → ZMod p
  /-- number of non-trivial segments -/
  slen : L → ℕ
  /-- NEW (Section 3.2) -/
  slen_pos : ∀ ℓ, 0 < slen ℓ
  /-- the non-trivial segments in order -/
  seg : L → ℕ → Seg
  seg_start : ∀ ℓ, sSrc (seg ℓ 0) = R.prim (by simp) (start ℓ)
  chain : ∀ ℓ n, n + 1 < slen ℓ → sTgt (seg ℓ n) = some (sSrc (seg ℓ (n + 1)))
  /-- NEW (Section 3.2) -/
  trim : ∀ ℓ n, 1 ≤ n → n < slen ℓ → ∀ i, sSrc (seg ℓ n) ≠ R.prim (by simp) i
  /-- NEW (Section 3.2) -/
  ends : ∀ ℓ Y, sTgt (seg ℓ (slen ℓ - 1)) = some Y → ∃ i, Y = R.prim (by simp) i
  /-- heights over which the `n`-th segment runs -/
  piece : L → ℕ → Set ℝ
  piece_meas : ∀ ℓ n, MeasurableSet (piece ℓ n)
  piece_sub : ∀ ℓ n, piece ℓ n ⊆ {y | ((ℓ : Fin D.m × ℝ), y) ∈ T}
  piece_disj : ∀ ℓ n n', n < slen ℓ → n' < slen ℓ → n ≠ n' → Disjoint (piece ℓ n) (piece ℓ n')
  /-- NEW (Lemma 3.2 and the smoothing) -/
  end_metric : ∀ (Y : R.Disk) (A : Finset (Fin D.m × Bool)), (∀ α ∈ A, (if α.2 then D.hs α.1 else
      D.ht α.1) = Y.val.1) →
    ∃ ρ : ℂ → ℝ≥0∞, Measurable ρ ∧ ∫⁻ y, ρ y ^ 2 ∂(AN F^[8 * p] (F^[8 * p] ⁻¹' U)) ≤
        ENNReal.ofReal (R.tow.deg (8 * p) (R.comp Y) * (lw Y.val.1 - ∑ α ∈ A, D.XH α.1 + 2 * A.card
            + 2)) ∧
      ∀ ℓ n, n < slen ℓ → sSrc (seg ℓ n) = Y → (∀ α ∈ A, proj (seg ℓ n) ≠ some α) →
        1 ≤ ∫⁻ y in piece ℓ n, ρ (lp D.qh (ℓ, y)) * spd F p D.qh (ℓ, y)
  /-- 2.3(a), (b) for the arcs of `Z_N`, ACCEPTED [Kah06, Lemmas 2.4, 2.5] once the segments are
  constructed -/
  test_metric : ∀ s α, proj s = some α → ∃ ρ : ℂ → ℝ≥0∞, Measurable ρ ∧
      ∫⁻ y, ρ y ^ 2 ∂(AN F^[8 * p] (F^[8 * p] ⁻¹' U)) ≤ ENNReal.ofReal (D.XH α.1 + 3) ∧
      ∀ ℓ n, n < slen ℓ → seg ℓ n = s → 1 ≤ ∫⁻ y in piece ℓ n, ρ (lp D.qh (ℓ, y))
          * spd F p D.qh (ℓ, y)

namespace Trimmed
variable {R : Frame F x₀ K (8 * p)} {D : Canon U K lw Cerr} (W : Trimmed R D) {κ w Wout : ℝ}

/-- the flow of the trimmed lifts exists: this is proved, from the dilatation bound -/
lemma flow_ex (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hκ : 1 ≤ κ) (hd : Height.DilLE F U (8 * p) κ) :
    ∃ Fl : Walks.Flow (lm D.XH) (AN F^[8 * p] (F^[8 * p] ⁻¹' U)) (ENNReal.ofReal κ),
      ∀ z ∈ W.T, Fl.pos z = lp D.qh z ∧ Fl.speed z = spd F p D.qh z :=
  by
  have hs : ContDiff ℝ (⊤ : ℕ∞) F^[8 * p] := contDiff_iter hF _
  obtain ⟨Fl, h1, h2, -⟩ :=
    exists_flow (V := F^[8 * p] ⁻¹' U) D.rh (zero_le_one.trans hκ)
      (fun z hz => hd _ le_rfl z hz) W.meas_T
      (fun z hz =>
        ⟨by simpa [Lv] using (W.T_sub z hz).1, by simpa using (W.T_sub z hz).2.1⟩)
      fun z hz => (W.T_sub z hz).2.2
  exact ⟨Fl, fun z hz => ⟨h1 z hz, h2 z hz⟩⟩

/--
**`Base` for an actual planar pair**, given the trimmed lifts. All fields on the covering `g =
F^{8p}` and its monodromy, the tower, the disks, the arcs and
the flow are proved. -/
noncomputable def base (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hd : Height.DilLE F U (8 * p) κ)
    (hκ : 1 ≤ κ) (hκ' : κ ≤ 1.05) (hw : 0 < w) (h1 : ∀ i, lw i ≤ κ * w)
    (h2 : ∀ i, w / (2 * κ) ≤ lw i) (hv : ∑ a, D.XV a ≤ Wout) : Walks.Base p κ w Wout Cerr
    where
  toArcs := D.arcs hκ hκ' hw h1 h2 hv
  tower := R.tow
  Sheet := R.Sheet
  loop := R.loop
  trans := R.trans
  Disk := R.Disk
  ov Y := Y.val.1
  dk := R.dk
  over_dk _ _ := rfl
  dk_surj := R.dk_surj
  dk_eq := R.dk_eq
  comp := R.comp
  comp_deg := R.comp_deg
  prim := R.prim (by simp)
  over_prim _ := rfl
  comp_prim := R.comp_prim (by simp)
  Seg := W.Seg
  sSrc := W.sSrc
  sTgt := W.sTgt
  proj := W.proj
  proj_src := W.proj_src
  proj_tgt := W.proj_tgt
  lift_card := W.lift_card
  Leaf := W.L
  μ := (lm D.XH).comap (↑)
  finμ := finite_comap W.meas_L
  noatom
    ℓ := by
    rw [(MeasurableEmbedding.subtypeVal W.meas_L).comap_apply]
    exact measure_mono_null (by simp) (lm_noatom (X := D.XH) (ℓ : Fin D.m × ℝ))
  mass_ge := by
    have h3 := D.mass_eq hκ hκ' hw h1 h2 hv
    have h4 : ((lm D.XH).comap ((↑) : W.L → Fin D.m × ℝ)).real univ = (lm D.XH).real W.L :=
      by
      rw [Measure.real, (MeasurableEmbedding.subtypeVal W.meas_L).comap_apply, image_univ,
        Subtype.range_coe];
      rfl
    rw [h4, h3, ← measureReal_add_measureReal_compl W.meas_L]
    linarith [W.mass]
  start := W.start
  slen := W.slen
  slen_pos := W.slen_pos
  seg := W.seg
  seg_start := W.seg_start
  chain := W.chain
  trim := W.trim
  ends := W.ends
  piece := W.piece
  piece_meas := W.piece_meas
  piece_sub ℓ n y hy := (W.T_sub _ (W.piece_sub ℓ n hy)).2.1
  piece_disj := W.piece_disj
  UN := ℂ
  AN := AN F^[8 * p] (F^[8 * p] ⁻¹' U)
  flow := flowOn (W.flow_ex hF hκ hd).choose W.L W.meas_L
  end_metric Y A
    hA := by
    obtain ⟨ρ, r1, r2, r3⟩ := W.end_metric Y A hA
    refine
      ⟨ρ, r1, r2, fun ℓ n h3 h4 h5 =>
        (r3 ℓ n h3 h4 h5).trans
          (le_of_eq (setLIntegral_congr_fun (W.piece_meas ℓ n) fun y hy => ?_))⟩
    have := (W.flow_ex hF hκ hd).choose_spec _ (W.piece_sub ℓ n hy)
    change
      _ =
        ρ ((W.flow_ex hF hκ hd).choose.pos (ℓ, y)) *
          (W.flow_ex hF hκ hd).choose.speed (ℓ, y)
    rw [this.1, this.2]
  test_metric s α
    h := by
    obtain ⟨ρ, r1, r2, r3⟩ := W.test_metric s α h
    refine
      ⟨ρ, r1, r2, fun ℓ n h3 h4 =>
        (r3 ℓ n h3 h4).trans
          (le_of_eq (setLIntegral_congr_fun (W.piece_meas ℓ n) fun y hy => ?_))⟩
    have := (W.flow_ex hF hκ hd).choose_spec _ (W.piece_sub ℓ n hy)
    change
      _ =
        ρ ((W.flow_ex hF hκ hd).choose.pos (ℓ, y)) *
          (W.flow_ex hF hκ hd).choose.speed (ℓ, y)
    rw [this.1, this.2]

end Trimmed
end MLC.Surf

end

section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Surf

variable {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ}

end MLC.Surf

end
