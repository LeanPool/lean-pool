/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Surface

/-! ## 5. Lifts -/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)

section Lift
variable {E X E' : Type*} [TopologicalSpace E] [TopologicalSpace X] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

lemma exists_lift₀ {q : E → X} (hq : IsCoveringMap q) {C : Set E'} (hC : Convex ℝ C)
    (hCo : IsOpen C) (f : C(C, X)) (a : C) {e : E} (he : q e = f a) :
    ∃ F : C(C, E), F a = e ∧ ∀ x, q (F x) = f x :=
  by
  have : ContractibleSpace C := hC.contractibleSpace ⟨a, a.property⟩
  have : LocallyPathConnectedSpace C := hCo.locallyPathConnectedSpace
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := hq.existsUnique_continuousMap_lifts f a e he
  exact ⟨F, h1, fun x => congrFun h2 x⟩

/-- Lifts over convex open sets. -/
lemma exists_lift {G : E → X} {T : Set X} (h : IsCoveringMapOn G T) {C : Set E'}
    (hC : Convex ℝ C) (hCo : IsOpen C) {f : E' → X} (hf : ContinuousOn f C)
    (hfT : MapsTo f C T) {a : E'} (ha : a ∈ C) {e : E} (he : G e = f a) :
    ∃ F : E' → E, ContinuousOn F C ∧ F a = e ∧ ∀ x ∈ C, G (F x) = f x :=
  by
  classical
  obtain ⟨F, h1, h2⟩ :=
    exists_lift₀ h.isCoveringMap_restrictPreimage hC hCo
      ⟨fun x : C => (⟨f x, hfT x.property⟩ : T),
        (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _⟩
      ⟨a, ha⟩ (e := ⟨e, by rw [mem_preimage, he]; exact hfT ha⟩) (Subtype.ext he)
  refine ⟨fun x => if hx : x ∈ C then (F ⟨x, hx⟩).val else e, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtypeVal.comp F.continuous).congr fun x => ?_
    simp [Set.domRestrict]
  · simp [ha, h1]
  · intro x hx; simp only [hx, dite_true]; exact congrArg Subtype.val (h2 ⟨x, hx⟩)

/-- A lift of an open map through a local homeomorphism is open. -/
lemma isOpen_lift {Z : Type*} [TopologicalSpace Z] {G : E → X} {T : Set E}
    (hG : IsLocalHomeomorphOn G T) {O : Set Z} (hO : IsOpen O) {Q : Z → E}
    (hQ : ContinuousOn Q O) (hQT : MapsTo Q O T)
    (hP : ∀ O' ⊆ O, IsOpen O' → IsOpen ((fun z => G (Q z)) '' O')) : IsOpen (Q '' O) :=
  by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨e, he, rfl⟩ := hG (Q z) (hQT hz)
  let O' := O ∩ Q ⁻¹' e.source
  have hO' : IsOpen O' := hQ.isOpen_inter_preimage hO e.open_source
  have h1 := hP O' inter_subset_left hO'
  have h2 : IsOpen (e.source ∩ e ⁻¹' ((fun z => e (Q z)) '' O')) :=
    e.isOpen_inter_preimage h1
  refine mem_of_superset (h2.mem_nhds ⟨he, z, ⟨hz, he⟩, rfl⟩) ?_
  rintro x ⟨hx, w, ⟨hw, hw'⟩, h3⟩
  exact ⟨w, hw, e.injOn hw' hx h3⟩

end Lift

/-- A lift of a differentiable curve through a holomorphic map is differentiable. -/
lemma hasDerivAt_lift {P : ℂ → ℂ} {φ μ : ℝ → ℂ} {y : ℝ} {m : ℂ} (hP : AnalyticAt ℂ P (φ y))
    (hP' : deriv P (φ y) ≠ 0) (hφ : ContinuousAt φ y) (hμ : HasDerivAt μ m y)
    (h : ∀ᶠ s in 𝓝 y, P (φ s) = μ s) : HasDerivAt φ (m / deriv P (φ y)) y :=
  by
  have h1 := hP.hasStrictDerivAt.hasStrictFDerivAt_equiv hP'
  let e := h1.toOpenPartialHomeomorph P
  have h2 : HasDerivAt e.symm (deriv P (φ y))⁻¹ (P (φ y)) :=
    (hP.hasStrictDerivAt.to_localInverse hP').hasDerivAt
  rw [h.self_of_nhds] at h2
  have h3 := h2.comp y hμ
  rw [div_eq_inv_mul]
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [h,
    hφ.eventually_mem (e.open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source)] with s
    h4 h5
  change φ s = e.symm (μ s)
  rw [← h4]; exact (e.left_inv h5).symm

/-! ## 6. A full continuum does not separate a disk -/

open scoped Classical in
lemma frontier_comp_sub {L : Set ℂ} (hL : IsClosed L) (x : ℂ) :
    frontier (connectedComponentIn Lᶜ x) ⊆ L := fun y hy =>
  by
  by_contra hyL
  have ho : IsOpen (connectedComponentIn Lᶜ x) := hL.isOpen_compl.connectedComponentIn
  rw [ho.frontier_eq] at hy
  have h1 : IsOpen (connectedComponentIn Lᶜ y) := hL.isOpen_compl.connectedComponentIn
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hy.1 _ h1 (mem_connectedComponentIn hyL)
  apply hy.2
  rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1];
  exact mem_connectedComponentIn hyL

lemma isClosed_comp {L : Set ℂ} (hL : IsClosed L) (x : ℂ) :
    IsClosed (connectedComponentIn L x) :=
  by
  classical
  by_cases h : x ∈ L
  · refine isClosed_of_closure_subset ?_
    exact
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn h))
        (closure_minimal (connectedComponentIn_subset _ _) hL)
  · rw [connectedComponentIn_eq_empty h]; exact isClosed_empty

/-- A compact plane set without bounded complementary components has a connected complement.
-/
lemma compl_conn {L : Set ℂ} (hL : IsCompact L)
    (h :
      ∀ O : Set ℂ,
        IsOpen O →
          O.Nonempty → Bornology.IsBounded O → Disjoint O L → frontier O ⊆ L → False) :
    IsPreconnected Lᶜ :=
  by
  classical
  obtain ⟨r, hr⟩ := hL.isBounded.subset_closedBall 0
  have hr' : L ⊆ closedBall (0 : ℂ) (max r 1) :=
    hr.trans (closedBall_subset_closedBall (le_max_left _ _))
  have h1 := Pseudo.conn_ext (R := max r 1) (by positivity)
  obtain ⟨u, hu⟩ := h1.nonempty
  have h2 : ∀ x ∈ Lᶜ, connectedComponentIn Lᶜ x = connectedComponentIn Lᶜ u :=
    by
    intro x hx
    by_contra hne
    refine
      h (connectedComponentIn Lᶜ x) hL.isClosed.isOpen_compl.connectedComponentIn
        ⟨x, mem_connectedComponentIn hx⟩ ?_
        (disjoint_left.2 fun y hy => connectedComponentIn_subset _ _ hy)
        (frontier_comp_sub hL.isClosed x)
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := max r 1)).subset fun y hy => ?_
    by_contra hy'
    have h3 :=
      h1.isPreconnected.subset_connectedComponentIn hu (compl_subset_compl.2 hr') hy'
    exact hne ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq h3).symm)
  have h3 : Lᶜ = connectedComponentIn Lᶜ u :=
    Subset.antisymm (fun x hx => by rw [← h2 x hx]; exact mem_connectedComponentIn hx)
      (connectedComponentIn_subset _ _)
  rw [h3]; exact isPreconnected_connectedComponentIn

section Thin
variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ}

lemma isClosed_un [NeZero p] (C : Cyc F x₀ K) : IsClosed (⋃ i, K i) :=
  isClosed_iUnion_of_finite fun i => (C.compact i).isClosed

lemma Dbl.proper_iter (B : Dbl F x₀) (n : ℕ) : IsProperMap F^[n] := by
  induction n with
  | zero => exact isProperMap_id
  | succ n ih => rw [iterate_succ]; exact ih.comp B.proper

lemma cov_off (B : Dbl F x₀) (C : Cyc F x₀ K) (n : ℕ) : IsCoveringMapOn F^[n] (⋃ i, K i)ᶜ :=
  (B.cov_iter n).mono
    (compl_subset_compl.2 (by rintro _ ⟨k, -, rfl⟩; exact mem_iUnion.2 ⟨_, C.cv k⟩))

/--
**An annulus around `K_i` has annular preimages**: the full continuum `g⁻¹(𝒦) ∩ Y` does not
separate the disk `Y`. (In [Jas26a, 3.2] the argument is used to show that the
components of `g⁻¹(B)` are disks.) -/
theorem conn_diff [NeZero p] (B : Dbl F x₀) (C : Cyc F x₀ K) {W : ZMod p → Set ℂ}
    (N : Nbds K W) (hWb : ∀ i, Bornology.IsBounded (W i))
    (full : ∀ i, IsPreconnected (K i)ᶜ) {i : ZMod p} {z : ℂ} (hz : F^[n] z ∈ W i) :
    IsPreconnected (connectedComponentIn (F^[n] ⁻¹' W i) z \ Tn F K n) :=
  by
  classical
  obtain ⟨⟨β, hβ, hr⟩, hc⟩ := level B C N i n z hz
  set Y := connectedComponentIn (F^[n] ⁻¹' W i) z
  have hg : Continuous F^[n] := B.cont.iterate n
  have hTn : IsClosed (Tn F K n) := (isClosed_un C).preimage hg
  have hYW : ∀ y ∈ Y, F^[n] y ∈ W i := fun y hy =>
    (connectedComponentIn_subset _ _ hy : y ∈ F^[n] ⁻¹' W i)
  have hYT : ∀ y ∈ Y, y ∈ Tn F K n → F^[n] y ∈ K i := fun y hy h =>
    (N.inter i).subset
      ⟨hYW y hy, h⟩
        -- the continuum is compact
  have hcpt : IsCompact (Y ∩ Tn F K n) :=
    by
    obtain ⟨w, hw⟩ := hc.nonempty
    have h1 : Y ∩ Tn F K n = connectedComponentIn (F^[n] ⁻¹' K i) w :=
      by
      refine
        Subset.antisymm
          (hc.isPreconnected.subset_connectedComponentIn hw fun y hy => hYT y hy.1 hy.2)
          fun y hy => ⟨?_, ?_⟩
      · have h2 :
          connectedComponentIn (F^[n] ⁻¹' K i) w ⊆ connectedComponentIn (F^[n] ⁻¹' W i) w :=
          connectedComponentIn_mono _ (preimage_mono (N.sub i))
        rw [show Y = _ from connectedComponentIn_eq hw.1]; exact h2 hy
      · exact mem_iUnion.2 ⟨i, (connectedComponentIn_subset _ _ hy : y ∈ F^[n] ⁻¹' K i)⟩
    rw [h1]
    exact
      ((B.proper_iter n).isCompact_preimage (C.compact i)).of_isClosed_subset
        (isClosed_comp ((C.compact i).isClosed.preimage hg) w)
        (connectedComponentIn_subset _ _)
  set L := β ⁻¹' (Tn F K n)
  have hβY : ∀ x, β x ∈ Y := fun x => hr ▸ mem_range_self x
  have hLi : β '' L = Y ∩ Tn F K n := by rw [image_preimage_eq_inter_range, hr, inter_comm]
  have hL : IsCompact L := by rw [hβ.isInducing.isCompact_iff, hLi]; exact hcpt
  have key : IsPreconnected Lᶜ :=
    by
    refine
      compl_conn hL fun O hO hOne hOb hOL hOf =>
        ?_
          -- `g (β O)` covers the complement of `K i`
    set f : ℂ → ℂ := F^[n] ∘ β
    have hf : Continuous f := hg.comp hβ.continuous
    have hfo : IsOpen (f '' O) := by rw [image_comp]; exact B.isOpenMap_iter n _ (hβ.isOpenMap _ hO)
    have hcl : IsClosed (f '' closure O) := (hOb.isCompact_closure.image hf).isClosed
    have hcl' : f '' closure O ∩ (K i)ᶜ ⊆ f '' O :=
      by
      rintro _ ⟨⟨x, hx, rfl⟩, hxK⟩
      by_cases h : x ∈ O
      · exact ⟨x, h, rfl⟩
      · exact absurd (hYT _ (hβY x) (hOf (by rw [hO.frontier_eq]; exact ⟨hx, h⟩))) hxK
    have h1 : ((K i)ᶜ ∩ f '' O).Nonempty :=
      by
      obtain ⟨x, hx⟩ := hOne
      exact ⟨f x, fun h => disjoint_left.1 hOL hx (mem_iUnion.2 ⟨i, h⟩), x, hx, rfl⟩
    have h2 : (K i)ᶜ ⊆ f '' O :=
      (full i).subset_left_of_subset_union hfo hcl.isOpen_compl
        (disjoint_left.2 fun y hy hy' => hy' (image_mono subset_closure hy))
        (fun y hy => by
          by_cases h : y ∈ f '' closure O
          · exact .inl (hcl' ⟨h, hy⟩)
          · exact .inr h)
        h1
    have h3 : Bornology.IsBounded (univ : Set ℂ) :=
      ((hWb i).union (C.compact i).isBounded).subset fun y _ =>
        by
        by_cases h : y ∈ K i
        · exact .inr h
        · obtain ⟨x, -, rfl⟩ := h2 h; exact .inl (hYW _ (hβY x))
    exact NormedSpace.unbounded_univ ℝ ℂ h3
  have h4 : Y \ Tn F K n = β '' Lᶜ := by
    ext y; constructor
    · rintro ⟨h1, h2⟩; rw [← hr] at h1; obtain ⟨x, rfl⟩ := h1; exact ⟨x, h2, rfl⟩
    · rintro ⟨x, h1, rfl⟩; exact ⟨hβY x, h1⟩
  rw [h4]; exact key.image _ hβ.continuous.continuousOn

end Thin

/-! ## 7. Thin disks and the annular covers of their preimages -/

section Strips
variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ}

/--
The annular covers of `U \ 𝒦` at the `K i`, for a frame. ACCEPTED (uniformization of annular
covers), as `hcov` in `exists_base`; the other fields are hypotheses on `U` and `K`.
-/
structure Strips (R : Frame F x₀ K n) (U : Set ℂ) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) :
    Prop where
  hU : IsOpen U
  KU : ∀ i, K i ⊆ U
  full : ∀ i, IsPreconnected (K i)ᶜ
  cov : ∀ i, Height.AnnularCover U (⋃ j, K j) (K i) (h i) (P i)
  sub : F^[n] ⁻¹' U ⊆ U

/--
the thin disk `B'_i`, cut out by the horizontal circle of height `t` in the annular cover; its
boundary is an analytic curve
-/
def Vt (K : ZMod p → Set ℂ) (P : ZMod p → ℂ → ℂ) (t : ℝ) (i : ZMod p) : Set ℂ :=
  Funnel.D (K i) (P i) t

/-- the closed thin disk -/
def Vc (K : ZMod p → Set ℂ) (P : ZMod p → ℂ → ℂ) (t : ℝ) (i : ZMod p) : Set ℂ :=
  Funnel.Dc (K i) (P i) t

/-- `t₀` is small: the disks of height `t₀` lie in the disks of the frame. -/
structure ThinAt (R : Frame F x₀ K n) (U : Set ℂ) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ)
    (t₀ : ℝ) : Prop where
  pos : 0 < t₀
  lt : ∀ i, t₀ < h i / 2
  sub : ∀ i, Vt K P t₀ i ⊆ R.W i ∩ U

namespace Strips
variable {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} (T : Strips R U h P)
include T

omit T in
lemma exists_min [NeZero p] {f : ZMod p → ℝ} (hf : ∀ i, 0 < f i) : ∃ t > 0, ∀ i, t ≤ f i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ f ⟨0, Finset.mem_univ _⟩
  exact ⟨f i, hf i, fun j => hi j (Finset.mem_univ _)⟩

lemma exists_thin [NeZero p] : ∃ t₀, ThinAt R U h P t₀ :=
  by
  have h1 : ∀ i, ∃ ε > 0, ∀ z ∈ S (h i / 2), z.im < ε → P i z ∈ R.W i ∩ U := fun i =>
    (T.cov i).collar.low _ (((R.nbds.cell i).isOpen).inter T.hU)
      (subset_inter (R.nbds.sub i) (T.KU i))
  choose ε hε h2 using h1
  obtain ⟨t, ht, h3⟩ :=
    exists_min (f := fun i => min (ε i) (h i / 4)) fun i =>
      lt_min (hε i) (by have := (T.cov i).pos; positivity)
  have h4 : ∀ i, t < h i / 2 := fun i => by
    have := (T.cov i).pos
    have := (h3 i).trans (min_le_right _ _)
    linarith
  refine ⟨t, ht, h4, fun i => union_subset (subset_inter (R.nbds.sub i) (T.KU i)) ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact h2 i z ⟨hz.1, hz.2.trans (h4 i)⟩ (hz.2.trans_le ((h3 i).trans (min_le_left _ _)))

omit T in
lemma Vt_mono {t t' : ℝ} (ht : t ≤ t') (i : ZMod p) : Vt K P t i ⊆ Vt K P t' i := Funnel.D_mono ht

omit T in
lemma Vt_sub_Vc {t : ℝ} (i : ZMod p) : Vt K P t i ⊆ Vc K P t i := Funnel.D_subset_Dc

omit T in
lemma Vc_sub_Vt {t t' : ℝ} (ht : t < t') (i : ZMod p) : Vc K P t i ⊆ Vt K P t' i :=
  Funnel.Dc_subset_D ht

lemma compact_Vc {t₀ t : ℝ} (H : ThinAt R U h P t₀) (ht : 0 < t) (ht' : t ≤ t₀)
    (i : ZMod p) : IsCompact (Vc K P t i) :=
  (T.cov i).collar.isCompact_Dc ht (ht'.trans_lt (H.lt i))

lemma bdd_Vt {t₀ t : ℝ} (H : ThinAt R U h P t₀) (ht : 0 < t) (ht' : t ≤ t₀) (i : ZMod p) :
    Bornology.IsBounded (Vt K P t i) :=
  (T.compact_Vc H ht ht' i).isBounded.subset (Vt_sub_Vc i)

omit T in
lemma disj_Vt {t₀ : ℝ} (H : ThinAt R U h P t₀) {i j : ZMod p} (hij : i ≠ j) :
    Disjoint (Vt K P t₀ i) (Vt K P t₀ j) :=
  (R.nbds.disj i j hij).mono ((H.sub i).trans inter_subset_left)
    ((H.sub j).trans inter_subset_left)

/-- The thin disks are disks. -/
lemma nb (hDC : Pseudo.DiskChart) {t₀ t : ℝ} (H : ThinAt R U h P t₀) (ht : 0 < t)
    (ht' : t ≤ t₀) : Nbds K (Vt K P t)
    where
  cell := fun i => by
    obtain ⟨z, hz⟩ := (R.cyc.conn i).nonempty
    obtain ⟨β, h1, h2, -⟩ :=
      hDC (Vt K P t i)
        ⟨(T.cov i).collar.nhd t ht (ht'.trans_lt (H.lt i)),
          (T.cov i).collar.isConnected_D ht (ht'.trans (H.lt i).le),
          (T.cov i).collar.isPreconnected_compl ht (ht'.trans_lt (H.lt i))⟩
        (T.bdd_Vt H ht ht' i) z (.inl hz)
    exact
      ⟨β, β.isOpenEmbedding h1, by rw [← image_univ, ← h1, β.image_source_eq_target, h2]⟩
  sub := fun i => subset_union_left
  disj := fun i j hij => (disj_Vt H hij).mono (Vt_mono ht' i) (Vt_mono ht' j)

/-- Low points of the strip over the thin disks. -/
lemma low {t₀ t : ℝ} (H : ThinAt R U h P t₀) (ht' : t ≤ t₀) {i j : ZMod p} {z : ℂ}
    (hz : z ∈ S t₀) : P i z ∈ Vt K P t j ↔ j = i ∧ z.im < t :=
  by
  have hz' : z ∈ S (h i / 2) := S_mono (H.lt i).le hz
  constructor
  · intro h1
    have h2 : j = i := by
      by_contra hne
      exact disjoint_left.1 (disj_Vt H hne) (Vt_mono ht' j h1) (.inr ⟨z, hz, rfl⟩)
    subst h2
    exact ⟨rfl, ((T.cov j).collar.mem_D hz' (ht'.trans (H.lt j).le)).1 h1⟩
  · rintro ⟨rfl, h2⟩; exact .inr ⟨z, ⟨hz.1, h2⟩, rfl⟩

lemma low_c {t₀ t : ℝ} (H : ThinAt R U h P t₀) (ht' : t < t₀) {i j : ZMod p} {z : ℂ}
    (hz : z ∈ S t₀) : P i z ∈ Vc K P t j ↔ j = i ∧ z.im ≤ t :=
  by
  have hz' : z ∈ S (h i / 2) := S_mono (H.lt i).le hz
  constructor
  · intro h1
    have h2 : j = i := ((T.low H le_rfl hz).1 (Vc_sub_Vt ht' j h1)).1
    subst h2
    exact ⟨rfl, ((T.cov j).collar.mem_Dc hz' (ht'.trans (H.lt j))).1 h1⟩
  · rintro ⟨rfl, h2⟩; exact .inr ⟨z, ⟨hz.1, h2⟩, rfl⟩

lemma maps (i : ZMod p) {z : ℂ} (hz : z ∈ S (h i)) : P i z ∈ U \ ⋃ j, K j :=
  (T.cov i).cover.choose hz

lemma pos (i : ZMod p) : 0 < h i := (T.cov i).pos

lemma P_int (i : ZMod p) {z : ℂ} (hz : z ∈ S (h i)) (m : ℤ) : P i (z + m) = P i z := by
  have h1 : ∀ m : ℕ, ∀ z ∈ S (h i), P i (z + m) = P i z := fun m => by
    induction m with
    | zero => intro z _; simp
    | succ m ih =>
      intro z hz
      have : z + m ∈ S (h i) := by simpa [S] using hz
      rw [Nat.cast_succ, ← add_assoc, (T.cov i).period _ this, ih z hz]
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using h1 m z hz
  · have h2 : z + ((-(m : ℤ) : ℤ) : ℂ) ∈ S (h i) := by simpa [S] using hz
    rw [← h1 m _ h2]; congr 1; push_cast; ring

/-- For thin disks the preimages in the strip avoid the middle. -/
lemma sep [NeZero p] {η : ℝ} (hη : 0 < η) :
    ∃ t > 0, ∀ i j, ∀ z ∈ S (h i), P i z ∈ Vt K P t j → z.im < η ∨ h i - η < z.im := by
  -- the image of the middle part is compact
  have h1 : ∀ i, IsCompact (P i '' (Icc 0 1 ×ℂ Icc η (h i - η))) := fun i =>
    by
    refine
      (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
        ((T.cov i).holo.continuousOn.mono fun z hz => ?_)
    exact ⟨hη.trans_le hz.2.1, by linarith [hz.2.2]⟩
  have h2 : IsCompact (⋃ i, P i '' (Icc 0 1 ×ℂ Icc η (h i - η))) := isCompact_iUnion h1
  have h3 :
    ∀ j,
      ∃ ε > 0,
        ∀ z ∈ S (h j / 2), z.im < ε → P j z ∈ (⋃ i, P i '' (Icc 0 1 ×ℂ Icc η (h i - η)))ᶜ :=
    fun j =>
    (T.cov j).collar.low _ h2.isClosed.isOpen_compl fun x hx hx' =>
      by
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx'
      exact
        (T.maps i (z := z) ⟨hη.trans_le hz.2.1, by linarith [hz.2.2]⟩).2
          (mem_iUnion.2 ⟨j, hx⟩)
  choose ε hε h4 using h3
  obtain ⟨t, ht, h5⟩ :=
    exists_min (f := fun i => min (ε i) (h i / 2)) fun i =>
      lt_min (hε i) (by have := T.pos i; positivity)
  refine ⟨t, ht, fun i j z hz h6 => ?_⟩
  by_contra hcon
  push Not at hcon
  have h7 : P i z ∈ ⋃ i, P i '' (Icc 0 1 ×ℂ Icc η (h i - η)) :=
    by
    refine mem_iUnion.2 ⟨i, z + ((-⌊z.re⌋ : ℤ) : ℂ), ⟨?_, ?_⟩, T.P_int i hz _⟩
    · constructor
      · simpa using Int.floor_le z.re
      · have := (Int.lt_floor_add_one z.re).le; simp; linarith
    · simpa using hcon
  rcases h6 with h6 | ⟨w, hw, h6⟩
  · exact (T.maps i hz).2 (mem_iUnion.2 ⟨j, h6⟩)
  · exact
      h4 j w ⟨hw.1, hw.2.trans_le ((h5 j).trans (min_le_right _ _))⟩
        (hw.2.trans_le ((h5 j).trans (min_le_left _ _))) (h6 ▸ h7)

omit T in
lemma cov' (R : Frame F x₀ K n) : IsCoveringMapOn F^[n] (⋃ i, K i)ᶜ := cov_off R.dbl R.cyc n

lemma isOpen_base [NeZero p] : IsOpen (U \ ⋃ j, K j) := T.hU.sdiff (isClosed_un R.cyc)

lemma P_open [NeZero p] (i : ZMod p) {O : Set ℂ} (hO : IsOpen O) (hOS : O ⊆ S (h i)) :
    IsOpen (P i '' O) := by
  obtain ⟨hm, hc⟩ := (T.cov i).cover
  have h1 : IsOpen (hm.restrict '' (Subtype.val ⁻¹' O)) :=
    hc.isOpenMap _ (hO.preimage continuous_subtypeVal)
  have h2 : P i '' O = Subtype.val '' (hm.restrict '' (Subtype.val ⁻¹' O)) :=
    by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨⟨z, hOS hz⟩, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
  rw [h2]; exact T.isOpen_base.isOpenMap_subtypeVal _ h1

lemma P_deriv (i : ZMod p) {z : ℂ} (hz : z ∈ S (h i)) : deriv (P i) z ≠ 0 :=
  by
  obtain ⟨hm, hc⟩ := (T.cov i).cover
  obtain ⟨e, he, h1⟩ := hc.isLocalHomeomorph ⟨z, hz⟩
  have h2 : IsOpen (Subtype.val '' e.source) :=
    (isOpen_S _).isOpenMap_subtypeVal _ e.open_source
  refine
    Koebe.deriv_ne_zero_of_injOn h2
      ((T.cov i).holo.mono (by rintro _ ⟨w, -, rfl⟩; exact w.property)) ?_ ⟨_, he, rfl⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact congrArg _ (e.injOn ha hb (by rw [← h1]; exact Subtype.ext hab))

omit T in
lemma convex_S (r : ℝ) : Convex ℝ (S r) := (convex_Ioo 0 r).linear_preimage imLm

/-- **The annular cover at a disk `Y`** ([Jas26a, end of 3.1]: "the end `E'` has local width `δ
a`"). The universal covering `P i` lifts through `g` to `Q`, with the low part of the strip going
to
the annulus in `Y` around the continuum, and `Q` has a period `k` at most the degree of `g` on
`Y`. -/
theorem exists_Q [NeZero p] (hDC : Pseudo.DiskChart) {t₀ : ℝ} (H : ThinAt R U h P t₀) (Y : R.Disk) :
    ∃ Q : ℂ → ℂ, ContinuousOn Q (S (h Y.val.1)) ∧ (∀ z ∈ S (h Y.val.1), F^[n] (Q z) = P Y.val.1 z) ∧
      (∀ t, 0 < t → t ≤ t₀ → Q '' S t = (Y.val.2 ∩ F^[n] ⁻¹' Vt K P t Y.val.1) \ Tn F K n) ∧
      ∃ k : ℕ, 0 < k ∧ k ≤ R.tow.deg n (R.comp Y) ∧ (∀ (m : ℤ), ∀ z ∈ S (h Y.val.1), Q (z + k * m) =
          Q z) ∧
        ∀ z ∈ S t₀, ∀ w ∈ S t₀, Q z = Q w → ∃ m : ℤ, w = z + k * m := by
  classical
  set i := Y.val.1 with hi
  have hS0 : S t₀ ⊆ S (h i) := S_mono (by have := T.pos i; linarith [H.lt i])
  have hg : Continuous F^[n] := R.dbl.cont.iterate n
  have N := T.nb hDC H H.pos le_rfl
  have hW : ∀ j, Vt K P t₀ j ⊆ R.W j := fun j => (H.sub j).trans inter_subset_left
  have hYc : ∀ y ∈ Y.val.2, F^[n] y ∈ R.W i := fun y hy => by
    obtain ⟨u, hu, h1⟩ :=
        Y.property; rw [← h1] at hy; exact (connectedComponentIn_subset _ _ hy : y ∈
        F^[n] ⁻¹' R.W i)
  have hYcomp : ∀ y ∈ Y.val.2, connectedComponentIn (F^[n] ⁻¹' R.W i) y = Y.val.2 := fun y hy => by
    obtain ⟨u, hu, h1⟩ := Y.property; rw [← h1] at hy ⊢; exact (connectedComponentIn_eq hy).symm
  set Yt := Y.val.2 ∩ F^[n] ⁻¹' Vt K P t₀ i with hYt
  obtain ⟨⟨z₀, hz₀, hz₀'⟩, huniq⟩ := R.disk_indep N hW Y
  have hYtc : Yt = connectedComponentIn (F^[n] ⁻¹' Vt K P t₀ i) z₀ := by
    ext y; constructor
    · rintro ⟨h1, h2⟩; rw [huniq z₀ hz₀ y h1 hz₀' h2]; exact mem_connectedComponentIn h2
    · intro h1
      refine ⟨?_, connectedComponentIn_subset _ _ h1⟩
      rw [← hYcomp z₀ hz₀]; exact connectedComponentIn_mono _ (preimage_mono (hW i)) h1
  have hl := level R.dbl R.cyc N i n z₀ hz₀'
  rw [← hYtc] at hl
  have hconn : IsPreconnected (Yt \ Tn F K n) := by
    rw [hYtc]; exact conn_diff R.dbl R.cyc N (fun j => T.bdd_Vt H H.pos le_rfl j) T.full hz₀'
  have hTn : IsClosed (Tn F K n) := (isClosed_un R.cyc).preimage hg
  have hYto : IsOpen (Yt \ Tn F K n) := hl.1.isOpen.sdiff hTn
  -- points over the annulus come from the strip
  have hann : ∀ x ∈ Yt \ Tn F K n, ∃ z ∈ S t₀, P i z = F^[n] x := fun x hx => by
    rcases hx.1.2 with h1 | ⟨z, hz, h1⟩
    · exact absurd (mem_iUnion.2 ⟨i, h1⟩) hx.2
    · exact ⟨z, hz, h1⟩
  -- lifts with a given value
  have hlift : ∀ x ∈ Yt \ Tn F K n, ∀ z ∈ S t₀, P i z = F^[n] x → ∃ Q : ℂ → ℂ, ContinuousOn Q (S
      (h i)) ∧ Q z = x ∧ ∀ w ∈ S (h i), F^[n] (Q w) = P i w :=
    fun x hx z hz h1 => exists_lift (cov' R) (convex_S _) (isOpen_S _) (T.cov i).holo.continuousOn
        (fun w hw => (T.maps i hw).2) (hS0 hz) h1.symm
  have himg : ∀ Q : ℂ → ℂ, ContinuousOn Q (S (h i)) → (∀ w ∈ S (h i), F^[n] (Q w) = P i w)
      → (∃ z ∈ S t₀, Q z ∈ Y.val.2) → Q '' S t₀ ⊆ Yt \ Tn F K n := by
    intro Q hQ hQP ⟨z, hz, hzY⟩
    have h1 : ∀ w ∈ S t₀, F^[n] (Q w) ∈ Vt K P t₀ i :=
      fun w hw => by rw [hQP w (hS0 hw)]; exact .inr ⟨w, hw, rfl⟩
    have h2 : Q '' S t₀ ⊆ Y.val.2 := by
      rw [← hYcomp _ hzY]
      refine ((convex_S t₀).isPreconnected.image Q (hQ.mono hS0)).subset_connectedComponentIn ⟨z,
          hz, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩; exact hW i (h1 w hw)
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨⟨h2 ⟨w, hw, rfl⟩, h1 w hw⟩, fun h3 => (T.maps i (hS0 hw)).2 ?_⟩
    rw [← hQP w (hS0 hw)]; exact h3
  have hopen : ∀ Q : ℂ → ℂ, ContinuousOn Q (S (h i)) → (∀ w ∈ S (h i), F^[n] (Q w) = P i w)
      → IsOpen (Q '' S t₀) := by
    intro Q hQ hQP
    refine isOpen_lift (G := F^[n]) (T := F^[n] ⁻¹' (⋃ i, K i)ᶜ) (cov' R).isLocalHomeomorphOn
        (isOpen_S _) (hQ.mono hS0) (fun w hw => ?_) fun O' hO' hO'o => ?_
    · rw [mem_preimage, hQP w (hS0 hw)]; exact (T.maps i (hS0 hw)).2
    · rw [image_congr fun w hw => hQP w (hS0 (hO' hw))]; exact T.P_open i hO'o (hO'.trans hS0)
  -- two lifts with a common value on the low part have the same image there
  have hsame : ∀ Q Q' : ℂ → ℂ, ContinuousOn Q (S (h i)) → (∀ w ∈ S (h i), F^[n] (Q w) = P i w)
      → ContinuousOn Q' (S (h i)) → (∀ w ∈ S (h i), F^[n] (Q' w) = P i w) →
      ∀ z ∈ S (h i), ∀ m : ℤ, Q' z = Q (z + m) → ∀ w ∈ S (h i), Q' w = Q (w + m) := by
    intro Q Q' hQ hQP hQ' hQP' z hz m h1
    have hadd : ∀ w ∈ S (h i), w + m ∈ S (h i) := fun w hw => by simpa [S] using hw
    refine lift_unique (cov' R) (convex_S _).isPreconnected hQ' (hQ.comp (by fun_prop) hadd)
        (fun w hw => ?_) (fun w hw => ?_) hz h1
    · rw [hQP' w hw]; exact ((hQP _ (hadd w hw)).trans (T.P_int i hw m)).symm
    · rw [hQP' w hw]; exact (T.maps i hw).2
  -- the disk is not contained in the continuum
  obtain ⟨x₁, hx₁⟩ : (Yt \ Tn F K n).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hcon
    have hcp : IsCompact Yt := by
      have h2 : Yt ⊆ F^[n] ⁻¹' K i := fun y hy => (N.inter i).subset ⟨hy.2, hcon hy⟩
      have h3 : Yt = connectedComponentIn (F^[n] ⁻¹' K i) z₀ := by
        have h4 : z₀ ∈ Yt := ⟨hz₀, hz₀'⟩
        refine Subset.antisymm (hl.1.conn.isPreconnected.subset_connectedComponentIn h4 h2) ?_
        rw [hYtc]; exact connectedComponentIn_mono _ (preimage_mono subset_union_left)
      rw [h3]
      exact ((R.dbl.proper_iter n).isCompact_preimage (R.cyc.compact i)).of_isClosed_subset
          (isClosed_comp ((R.cyc.compact i).isClosed.preimage hg) z₀) (connectedComponentIn_subset
          _ _)
    have h1 := isClopen_iff.1 ⟨hcp.isClosed, hl.1.isOpen⟩
    rcases h1 with h1 | h1
    · exact (h1 ▸ (⟨hz₀, hz₀'⟩ : z₀ ∈ Yt) : z₀ ∈ (∅ : Set ℂ))
    · exact NormedSpace.unbounded_univ ℝ ℂ (h1 ▸ hcp.isBounded)
  obtain ⟨z₁, hz₁, hPz₁⟩ := hann x₁ hx₁
  obtain ⟨Q, hQ, hQz, hQP⟩ := hlift x₁ hx₁ z₁ hz₁ hPz₁
  have hsub := himg Q hQ hQP ⟨z₁, hz₁, hQz ▸ hx₁.1.1⟩
  have hfull : Q '' S t₀ = Yt \ Tn F K n := by
    refine Subset.antisymm hsub ?_
    -- the rest is open too
    have h1 : IsOpen ((Yt \ Tn F K n) \ Q '' S t₀) := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨hx, hxQ⟩
      obtain ⟨z, hz, hPz⟩ := hann x hx
      obtain ⟨Q', hQ', hQz', hQP'⟩ := hlift x hx z hz hPz
      refine mem_of_superset ((hopen Q' hQ' hQP').mem_nhds ⟨z, hz, hQz'⟩) ?_
      intro y hy
      refine ⟨himg Q' hQ' hQP' ⟨z, hz, hQz' ▸ hx.1.1⟩ hy, ?_⟩
      rintro ⟨w', hw', h3⟩
      obtain ⟨w, hw, rfl⟩ := hy
      have h4 : P i w = P i w' := by rw [← hQP w' (hS0 hw'), h3, hQP' w (hS0 hw)]
      obtain ⟨m, rfl⟩ := (T.cov i).collar.inj w (S_mono (H.lt i).le hw) w' (S_mono (H.lt i).le
          hw') h4
      have h5 := hsame Q Q' hQ hQP hQ' hQP' w (hS0 hw) m h3.symm z (hS0 hz)
      refine hxQ ⟨z + m, by simpa [S] using hz, ?_⟩
      rw [← h5, hQz']
    exact hconn.subset_left_of_subset_union (hopen Q hQ hQP) h1 disjoint_sdiff_right (fun y hy => by
      by_cases h2 : y ∈ Q '' S t₀
      · exact .inl h2
      · exact .inr ⟨hy, h2⟩) ⟨x₁, hx₁, z₁, hz₁, hQz⟩
  refine ⟨Q, hQ, hQP, fun t ht ht' => ?_, ?_⟩
  · ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 := hsub ⟨z, S_mono ht' hz, rfl⟩
      refine ⟨⟨h1.1.1, ?_⟩, h1.2⟩
      rw [mem_preimage, hQP z (hS0 (S_mono ht' hz))]; exact .inr ⟨z, hz, rfl⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨z, hz, rfl⟩ := hfull.symm.subset ⟨⟨h1, Vt_mono ht' i h2⟩, h3⟩
      rw [mem_preimage, hQP z (hS0 hz)] at h2
      exact ⟨z, ⟨hz.1, ((T.low H ht' hz).1 h2).2⟩, rfl⟩
  · -- the period
    have hyW : P i z₁ ∈ R.W i := hW i (.inr ⟨z₁, hz₁, rfl⟩)
    have hncv : ∀ l < n, F^[l + 1] x₀ ≠ P i z₁ := fun l _ h1 => (T.maps i (hS0 hz₁)).2 (h1 ▸
        mem_iUnion.2 ⟨_, R.cyc.cv l⟩)
    obtain ⟨u, huT, huY⟩ := R.exists_comp Y
    obtain ⟨hfin, hcard⟩ := card_fiber R.dbl R.cyc R.nbds hyW n hncv u huT (hYc u huY)
    rw [hYcomp u huY] at hfin hcard
    have hcard' : R.tow.deg n (R.comp Y) = (Y.val.2 ∩ F^[n] ⁻¹' {P i z₁}).ncard :=
        by rw [hcard, R.comp_eq Y huT huY]; rfl
    have hz₁m : ∀ m : ℤ, z₁ + m ∈ S t₀ := fun m => by simpa [S] using hz₁
    have hmem : ∀ m : ℤ, Q (z₁ + m) ∈ Y.val.2 ∩ F^[n] ⁻¹' {P i z₁} := fun m =>
      ⟨(hsub ⟨_, hz₁m m, rfl⟩).1.1, by rw [mem_preimage,
        hQP _ (hS0 (hz₁m m)), T.P_int i (hS0 hz₁)]; rfl⟩
    have hex : ∃ k : ℕ, 0 < k ∧ Q (z₁ + k) = Q z₁ := by
      have h1 : ¬ InjOn (fun m : ℕ => Q (z₁ + ((m : ℤ) : ℂ))) univ := fun h2 =>
        infinite_univ (hfin.of_injOn (f := fun m : ℕ => Q (z₁ + ((m : ℤ) : ℂ))) (fun m _ => hmem
            m) h2)
      simp only [InjOn, mem_univ, true_implies, not_forall] at h1
      obtain ⟨a, b, h2, h3⟩ := h1
      wlog hab : a < b generalizing a b
      · exact this b a h2.symm (Ne.symm h3) (by omega)
      refine ⟨b - a, by omega, ?_⟩
      have h4 := hsame Q Q hQ hQP hQ hQP (z₁ + ((a : ℤ) : ℂ)) (hS0 (hz₁m a)) (b - a)
          (by rw [h2]; congr 1; push_cast; ring) z₁ (hS0 hz₁)
      rw [h4]; congr 1; push_cast [Nat.cast_sub hab.le]; ring
    let k := Nat.find hex
    obtain ⟨hk0, hk⟩ := Nat.find_spec hex
    have hper : ∀ z ∈ S (h i), Q z = Q (z + ((k : ℤ) : ℂ)) := hsame Q Q hQ hQP hQ hQP z₁ (hS0 hz₁)
        k (by simpa using hk.symm)
    refine ⟨k, hk0, ?_, (fun h => ⟨h.1, h.2 h.1⟩ : (_ ∧ (_ → _)) → _ ∧ _) ⟨?_, ?_⟩⟩
    · rw [hcard', ← Finset.card_range k, ← Set.ncard_coe_finset]
      refine ncard_le_ncard_of_injOn (fun m : ℕ => Q (z₁ + ((m : ℤ) : ℂ))) (fun m _ => hmem m)
          (fun a ha b hb h2 => ?_) hfin
      simp only [Finset.coe_range, mem_Iio] at ha hb
      by_contra h3
      wlog hab : a < b generalizing a b
      · exact this b a h2.symm hb ha (Ne.symm h3) (by omega)
      have h4 := hsame Q Q hQ hQP hQ hQP (z₁ + ((a : ℤ) : ℂ)) (hS0 (hz₁m a)) (b - a)
          (by simp only at h2; rw [h2]; congr 1; push_cast; ring) z₁ (hS0 hz₁)
      exact Nat.find_min hex (m := b - a) (by omega) ⟨by omega,
          by rw [h4]; congr 1; push_cast [Nat.cast_sub hab.le]; ring⟩
    · have hnat : ∀ m : ℕ, ∀ z ∈ S (h i), Q (z + k * (m : ℤ)) = Q z := fun m => by
        induction m with
        | zero => intro z _; simp
        | succ m ih =>
          intro z hz
          have h5 : z + k * ((m : ℤ) : ℂ) ∈ S (h i) := by simpa [S] using hz
          rw [← ih z hz, hper _ h5]; congr 1; push_cast; ring
      intro m z hz
      obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
      · exact hnat m z hz
      · have h5 : z + k * ((-(m : ℤ) : ℤ) : ℂ) ∈ S (h i) := by simpa [S] using hz
        rw [← hnat m _ h5]; congr 1; push_cast; ring
    · intro hpr z hz w hw h1
      have h2 : P i z = P i w := by rw [← hQP z (hS0 hz), h1, hQP w (hS0 hw)]
      obtain ⟨m, rfl⟩ := (T.cov i).collar.inj z (S_mono (H.lt i).le hz) w (S_mono (H.lt i).le hw) h2
      have h3 := hsame Q Q hQ hQP hQ hQP z (hS0 hz) m h1 z₁ (hS0 hz₁)
      have hk' : (0 : ℤ) < k := by exact_mod_cast hk0
      have h4 : m % k = 0 := by
        by_contra h5
        have h6 := Int.emod_nonneg m hk'.ne'
        have h7 := Int.emod_lt_of_pos m hk'
        have h8 : (((m % k).toNat : ℕ) : ℤ) = m % k := Int.toNat_of_nonneg h6
        refine Nat.find_min hex (m := (m % k).toNat) (by
          have : ((m % k).toNat : ℤ) < k := by rw [h8]; exact h7
          exact_mod_cast this) ⟨by omega, ?_⟩
        have h9 : (((m % k).toNat : ℕ) : ℂ) = ((m % k : ℤ) : ℂ) := by rw [← h8]; push_cast; rfl
        have h10 : z₁ + ((m % k : ℤ) : ℂ) + k * ((m / k : ℤ) : ℂ) = z₁ + m := by
          have : (m : ℂ) = ((m % k + k * (m / k) : ℤ) : ℂ) := by rw [Int.emod_add_mul_ediv]
          rw [this]; push_cast; ring
        rw [h9, ← hpr (m / k) _ (hS0 (hz₁m _)), h10, ← h3]
      exact ⟨m / k, by
        have : (m : ℂ) = ((k * (m / k) : ℤ) : ℂ) := by rw [Int.mul_ediv_cancel'
            (Int.dvd_of_emod_eq_zero h4)]
        rw [this]; push_cast; ring⟩

end Strips
end Strips

end MLC.Surf
