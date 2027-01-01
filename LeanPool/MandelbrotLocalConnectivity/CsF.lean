/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CsA
public import LeanPool.MandelbrotLocalConnectivity.CtE

/-!
# Thin disks and annular covers for the frame of a tower

GENERATED from sections 6 and 7 of `MLC/SurfaceTrimC.lean` by `notes-review/tests/count/gen_cs.py`
(except the first four lemmas and the last theorem).
`conn_diffS`: a full island does not separate the disks of its preimage. `StripsS`, `ThinS`:
`Surf.Strips`, `Surf.ThinAt` for `Ct.FrameS`; the field `sub` is not needed.
`StripsS.exists_Q`: the annular cover at a disk; its period is at most `FrameS.deg`.
**`StripsS.covers`: `CoversS` exists.**
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw
open Funnel (S isOpen_S S_mono)
open MLC.Surf.Strips (exists_min Vt_mono Vt_sub_Vc Vc_sub_Vt convex_S)

variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ}

/-- the preimage of the islands of the base -/
def TnS (F : ℕ → ℂ → ℂ) (K : ℕ → ZMod p → Set ℂ) (n : ℕ) : Set ℂ := ft F 0 n ⁻¹' ⋃ i, K 0 i

lemma isClosed_unS [NeZero p] (R : FrameS F x₀ K n) : IsClosed (⋃ i, K 0 i) :=
  isClosed_iUnion_of_finite fun i => (R.cyc.compact 0 i).isClosed

lemma cov_offS (R : FrameS F x₀ K n) : IsCoveringMapOn (ft F 0 n) (⋃ i, K 0 i)ᶜ :=
  (ft_cov R.dbl n).mono
    (compl_subset_compl.2 (by rintro _ ⟨k, -, rfl⟩; exact mem_iUnion.2 ⟨_, R.crit_ft k⟩))

lemma FrameS.lev_Tn (R : FrameS F x₀ K n) {W : ZMod p → Set ℂ} (N : Nbds (K 0) W)
    (i : ZMod p) (z : ℂ) (hz : ft F 0 n z ∈ W i) :
    Cell (connectedComponentIn (ft F 0 n ⁻¹' W i) z) ∧
      IsConnected (connectedComponentIn (ft F 0 n ⁻¹' W i) z ∩ TnS F K n) :=
  by
  have h := R.lev N i n z hz
  have e :
    connectedComponentIn (ft F 0 n ⁻¹' W i) z ∩ TnS F K n =
      connectedComponentIn (ft F 0 n ⁻¹' W i) z ∩ ft F 0 n ⁻¹' K 0 i :=
    by
    ext y; refine and_congr_right fun hy => ⟨fun h1 => ?_, fun h1 => mem_iUnion.2 ⟨i, h1⟩⟩
    exact
      (N.inter i).subset ⟨(connectedComponentIn_subset _ _ hy : y ∈ ft F 0 n ⁻¹' W i), h1⟩
  rw [e]; exact h

/--
**An annulus around `K_i` has annular preimages**: the full continuum `g⁻¹(𝒦) ∩ Y` does not
separate the disk `Y`. (In [Jas26a, 3.2] the argument is used to show that the
components of `g⁻¹(B)` are disks.) -/
theorem conn_diffS [NeZero p] (R : FrameS F x₀ K n) {W : ZMod p → Set ℂ} (N : Nbds (K 0) W)
    (hWb : ∀ i, Bornology.IsBounded (W i)) (full : ∀ i, IsPreconnected (K 0 i)ᶜ)
    {i : ZMod p} {z : ℂ} (hz : ft F 0 n z ∈ W i) :
    IsPreconnected (connectedComponentIn (ft F 0 n ⁻¹' W i) z \ TnS F K n) :=
  by
  classical
  obtain ⟨⟨β, hβ, hr⟩, hc⟩ := R.lev_Tn N i z hz
  set Y := connectedComponentIn (ft F 0 n ⁻¹' W i) z
  have hg : Continuous (ft F 0 n) := ft_cont' R.dbl 0 n
  have hTn : IsClosed (TnS F K n) := (isClosed_unS R).preimage hg
  have hYW : ∀ y ∈ Y, ft F 0 n y ∈ W i := fun y hy =>
    (connectedComponentIn_subset _ _ hy : y ∈ ft F 0 n ⁻¹' W i)
  have hYT : ∀ y ∈ Y, y ∈ TnS F K n → ft F 0 n y ∈ K 0 i := fun y hy h =>
    (N.inter i).subset
      ⟨hYW y hy, h⟩
        -- the continuum is compact
  have hcpt : IsCompact (Y ∩ TnS F K n) :=
    by
    obtain ⟨w, hw⟩ := hc.nonempty
    have h1 : Y ∩ TnS F K n = connectedComponentIn (ft F 0 n ⁻¹' K 0 i) w :=
      by
      refine
        Subset.antisymm
          (hc.isPreconnected.subset_connectedComponentIn hw fun y hy => hYT y hy.1 hy.2)
          fun y hy => ⟨?_, ?_⟩
      · have h2 :
          connectedComponentIn (ft F 0 n ⁻¹' K 0 i) w ⊆
            connectedComponentIn (ft F 0 n ⁻¹' W i) w :=
          connectedComponentIn_mono _ (preimage_mono (N.sub i))
        rw [show Y = _ from connectedComponentIn_eq hw.1]; exact h2 hy
      · exact
          mem_iUnion.2 ⟨i, (connectedComponentIn_subset _ _ hy : y ∈ ft F 0 n ⁻¹' K 0 i)⟩
    rw [h1]
    exact
      ((ft_proper R.dbl 0 n).isCompact_preimage (R.cyc.compact 0 i)).of_isClosed_subset
        (isClosed_comp ((R.cyc.compact 0 i).isClosed.preimage hg) w)
        (connectedComponentIn_subset _ _)
  set L := β ⁻¹' (TnS F K n)
  have hβY : ∀ x, β x ∈ Y := fun x => hr ▸ mem_range_self x
  have hLi : β '' L = Y ∩ TnS F K n := by rw [image_preimage_eq_inter_range, hr, inter_comm]
  have hL : IsCompact L := by rw [hβ.isInducing.isCompact_iff, hLi]; exact hcpt
  have key : IsPreconnected Lᶜ :=
    by
    refine
      compl_conn hL fun O hO hOne hOb hOL hOf =>
        ?_
          -- `g (β O)` covers the complement of `K 0 i`
    set f : ℂ → ℂ := ft F 0 n ∘ β
    have hf : Continuous f := hg.comp hβ.continuous
    have hfo : IsOpen (f '' O) := by rw [image_comp]; exact ft_isOpenMap R.dbl n _ (hβ.isOpenMap _
        hO)
    have hcl : IsClosed (f '' closure O) := (hOb.isCompact_closure.image hf).isClosed
    have hcl' : f '' closure O ∩ (K 0 i)ᶜ ⊆ f '' O :=
      by
      rintro _ ⟨⟨x, hx, rfl⟩, hxK⟩
      by_cases h : x ∈ O
      · exact ⟨x, h, rfl⟩
      · exact absurd (hYT _ (hβY x) (hOf (by rw [hO.frontier_eq]; exact ⟨hx, h⟩))) hxK
    have h1 : ((K 0 i)ᶜ ∩ f '' O).Nonempty :=
      by
      obtain ⟨x, hx⟩ := hOne
      exact ⟨f x, fun h => disjoint_left.1 hOL hx (mem_iUnion.2 ⟨i, h⟩), x, hx, rfl⟩
    have h2 : (K 0 i)ᶜ ⊆ f '' O :=
      (full i).subset_left_of_subset_union hfo hcl.isOpen_compl
        (disjoint_left.2 fun y hy hy' => hy' (image_mono subset_closure hy))
        (fun y hy => by
          by_cases h : y ∈ f '' closure O
          · exact .inl (hcl' ⟨h, hy⟩)
          · exact .inr h)
        h1
    have h3 : Bornology.IsBounded (univ : Set ℂ) :=
      ((hWb i).union (R.cyc.compact 0 i).isBounded).subset fun y _ =>
        by
        by_cases h : y ∈ K 0 i
        · exact .inr h
        · obtain ⟨x, -, rfl⟩ := h2 h; exact .inl (hYW _ (hβY x))
    exact NormedSpace.unbounded_univ ℝ ℂ h3
  have h4 : Y \ TnS F K n = β '' Lᶜ := by
    ext y; constructor
    · rintro ⟨h1, h2⟩; rw [← hr] at h1; obtain ⟨x, rfl⟩ := h1; exact ⟨x, h2, rfl⟩
    · rintro ⟨x, h1, rfl⟩; exact ⟨hβY x, h1⟩
  rw [h4]; exact key.image _ hβ.continuous.continuousOn

/--
The annular covers of `U \ 𝒦` at the `K 0 i`, for a frame. ACCEPTED (uniformization of annular
covers), as `hcov` in `exists_base`; the other fields are hypotheses on `U` and `K`.
-/
structure StripsS (R : FrameS F x₀ K n) (U : Set ℂ) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) :
    Prop where
  hU : IsOpen U
  KU : ∀ i, K 0 i ⊆ U
  full : ∀ i, IsPreconnected (K 0 i)ᶜ
  cov : ∀ i, Height.AnnularCover U (⋃ j, K 0 j) (K 0 i) (h i) (P i)

/-- `t₀` is small: the disks of height `t₀` lie in the disks of the frame. -/
structure ThinS (R : FrameS F x₀ K n) (U : Set ℂ) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ)
    (t₀ : ℝ) : Prop where
  pos : 0 < t₀
  lt : ∀ i, t₀ < h i / 2
  sub : ∀ i, Vt (K 0) P t₀ i ⊆ R.W i ∩ U

namespace StripsS
variable {R : FrameS F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  (T : StripsS R U h P)
include T

lemma exists_thin [NeZero p] : ∃ t₀, ThinS R U h P t₀ :=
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

lemma compact_Vc {t₀ t : ℝ} (H : ThinS R U h P t₀) (ht : 0 < t) (ht' : t ≤ t₀)
    (i : ZMod p) : IsCompact (Vc (K 0) P t i) :=
  (T.cov i).collar.isCompact_Dc ht (ht'.trans_lt (H.lt i))

lemma bdd_Vt {t₀ t : ℝ} (H : ThinS R U h P t₀) (ht : 0 < t) (ht' : t ≤ t₀) (i : ZMod p) :
    Bornology.IsBounded (Vt (K 0) P t i) :=
  (T.compact_Vc H ht ht' i).isBounded.subset (Vt_sub_Vc i)

omit T in
lemma disj_Vt {t₀ : ℝ} (H : ThinS R U h P t₀) {i j : ZMod p} (hij : i ≠ j) :
    Disjoint (Vt (K 0) P t₀ i) (Vt (K 0) P t₀ j) :=
  (R.nbds.disj i j hij).mono ((H.sub i).trans inter_subset_left)
    ((H.sub j).trans inter_subset_left)

/-- The thin disks are disks. -/
lemma nb (hDC : Pseudo.DiskChart) {t₀ t : ℝ} (H : ThinS R U h P t₀) (ht : 0 < t)
    (ht' : t ≤ t₀) : Nbds (K 0) (Vt (K 0) P t)
    where
  cell := fun i => by
    obtain ⟨z, hz⟩ := (R.cyc.conn 0 i).nonempty
    obtain ⟨β, h1, h2, -⟩ :=
      hDC (Vt (K 0) P t i)
        ⟨(T.cov i).collar.nhd t ht (ht'.trans_lt (H.lt i)),
          (T.cov i).collar.isConnected_D ht (ht'.trans (H.lt i).le),
          (T.cov i).collar.isPreconnected_compl ht (ht'.trans_lt (H.lt i))⟩
        (T.bdd_Vt H ht ht' i) z (.inl hz)
    exact
      ⟨β, β.isOpenEmbedding h1, by rw [← image_univ, ← h1, β.image_source_eq_target, h2]⟩
  sub := fun i => subset_union_left
  disj := fun i j hij => (disj_Vt H hij).mono (Vt_mono ht' i) (Vt_mono ht' j)

/-- Low points of the strip over the thin disks. -/
lemma low {t₀ t : ℝ} (H : ThinS R U h P t₀) (ht' : t ≤ t₀) {i j : ZMod p} {z : ℂ}
    (hz : z ∈ S t₀) : P i z ∈ Vt (K 0) P t j ↔ j = i ∧ z.im < t :=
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

lemma low_c {t₀ t : ℝ} (H : ThinS R U h P t₀) (ht' : t < t₀) {i j : ZMod p} {z : ℂ}
    (hz : z ∈ S t₀) : P i z ∈ Vc (K 0) P t j ↔ j = i ∧ z.im ≤ t :=
  by
  have hz' : z ∈ S (h i / 2) := S_mono (H.lt i).le hz
  constructor
  · intro h1
    have h2 : j = i := ((T.low H le_rfl hz).1 (Vc_sub_Vt ht' j h1)).1
    subst h2
    exact ⟨rfl, ((T.cov j).collar.mem_Dc hz' (ht'.trans (H.lt j))).1 h1⟩
  · rintro ⟨rfl, h2⟩; exact .inr ⟨z, ⟨hz.1, h2⟩, rfl⟩

lemma maps (i : ZMod p) {z : ℂ} (hz : z ∈ S (h i)) : P i z ∈ U \ ⋃ j, K 0 j :=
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
    ∃ t > 0, ∀ i j, ∀ z ∈ S (h i), P i z ∈ Vt (K 0) P t j → z.im < η ∨ h i - η < z.im := by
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
lemma cov' (R : FrameS F x₀ K n) : IsCoveringMapOn (ft F 0 n) (⋃ i, K 0 i)ᶜ := cov_offS R

lemma isOpen_base [NeZero p] : IsOpen (U \ ⋃ j, K 0 j) := T.hU.sdiff (isClosed_unS R)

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

/-- **The annular cover at a disk `Y`** ([Jas26a, end of 3.1]: "the end `E'` has local width `δ
a`"). The universal covering `P i` lifts through `g` to `Q`, with the low part of the strip going
to
the annulus in `Y` around the continuum, and `Q` has a period `k` at most the degree of `g` on
`Y`. -/
theorem exists_Q [NeZero p] (hDC : Pseudo.DiskChart) {t₀ : ℝ} (H : ThinS R U h P t₀) (Y : R.Disk) :
    ∃ Q : ℂ → ℂ, ContinuousOn Q (S (h Y.val.1)) ∧ (∀ z ∈ S (h Y.val.1), ft F 0 n (Q z) =
        P Y.val.1 z) ∧
      (∀ t, 0 < t → t ≤ t₀ → Q '' S t = (Y.val.2 ∩ ft F 0 n ⁻¹' Vt (K 0) P t Y.val.1) \ TnS F K n) ∧
      ∃ k : ℕ, 0 < k ∧ k ≤ R.deg Y ∧ (∀ (m : ℤ), ∀ z ∈ S (h Y.val.1), Q (z + k * m) = Q z) ∧
        ∀ z ∈ S t₀, ∀ w ∈ S t₀, Q z = Q w → ∃ m : ℤ, w = z + k * m := by
  classical
  set i := Y.val.1 with hi
  have hS0 : S t₀ ⊆ S (h i) := S_mono (by have := T.pos i; linarith [H.lt i])
  have hg : Continuous (ft F 0 n) := ft_cont' R.dbl 0 n
  have N := T.nb hDC H H.pos le_rfl
  have hW : ∀ j, Vt (K 0) P t₀ j ⊆ R.W j := fun j => (H.sub j).trans inter_subset_left
  have hYc : ∀ y ∈ Y.val.2, ft F 0 n y ∈ R.W i := fun y hy => by
    obtain ⟨u, hu, h1⟩ :=
        Y.property; rw [← h1] at hy; exact (connectedComponentIn_subset _ _ hy : y ∈ ft
        F 0 n ⁻¹' R.W i)
  have hYcomp : ∀ y ∈ Y.val.2, connectedComponentIn (ft F 0 n ⁻¹' R.W i) y = Y.val.2 :=
      fun y hy => by
    obtain ⟨u, hu, h1⟩ := Y.property; rw [← h1] at hy ⊢; exact (connectedComponentIn_eq hy).symm
  set Yt := Y.val.2 ∩ ft F 0 n ⁻¹' Vt (K 0) P t₀ i with hYt
  obtain ⟨⟨z₀, hz₀, hz₀'⟩, huniq⟩ := R.disk_indep N hW Y
  have hYtc : Yt = connectedComponentIn (ft F 0 n ⁻¹' Vt (K 0) P t₀ i) z₀ := by
    ext y; constructor
    · rintro ⟨h1, h2⟩; rw [huniq z₀ hz₀ y h1 hz₀' h2]; exact mem_connectedComponentIn h2
    · intro h1
      refine ⟨?_, connectedComponentIn_subset _ _ h1⟩
      rw [← hYcomp z₀ hz₀]; exact connectedComponentIn_mono _ (preimage_mono (hW i)) h1
  have hl := R.lev_Tn N i z₀ hz₀'
  rw [← hYtc] at hl
  have hconn : IsPreconnected (Yt \ TnS F K n) := by
    rw [hYtc]; exact conn_diffS R N (fun j => T.bdd_Vt H H.pos le_rfl j) T.full hz₀'
  have hTn : IsClosed (TnS F K n) := (isClosed_unS R).preimage hg
  have hYto : IsOpen (Yt \ TnS F K n) := hl.1.isOpen.sdiff hTn
  -- points over the annulus come from the strip
  have hann : ∀ x ∈ Yt \ TnS F K n, ∃ z ∈ S t₀, P i z = ft F 0 n x := fun x hx => by
    rcases hx.1.2 with h1 | ⟨z, hz, h1⟩
    · exact absurd (mem_iUnion.2 ⟨i, h1⟩) hx.2
    · exact ⟨z, hz, h1⟩
  -- lifts with a given value
  have hlift : ∀ x ∈ Yt \ TnS F K n, ∀ z ∈ S t₀, P i z = ft F 0 n x → ∃ Q : ℂ → ℂ,
      ContinuousOn Q (S (h i)) ∧ Q z = x ∧ ∀ w ∈ S (h i), ft F 0 n (Q w) = P i w :=
    fun x hx z hz h1 => exists_lift (cov' R) (convex_S _) (isOpen_S _) (T.cov i).holo.continuousOn
        (fun w hw => (T.maps i hw).2) (hS0 hz) h1.symm
  have himg : ∀ Q : ℂ → ℂ, ContinuousOn Q (S (h i)) → (∀ w ∈ S (h i), ft F 0 n (Q w) = P i w)
      → (∃ z ∈ S t₀, Q z ∈ Y.val.2) → Q '' S t₀ ⊆ Yt \ TnS F K n := by
    intro Q hQ hQP ⟨z, hz, hzY⟩
    have h1 : ∀ w ∈ S t₀, ft F 0 n (Q w) ∈ Vt (K 0) P t₀ i :=
        fun w hw => by rw [hQP w (hS0 hw)]; exact .inr ⟨w, hw, rfl⟩
    have h2 : Q '' S t₀ ⊆ Y.val.2 := by
      rw [← hYcomp _ hzY]
      refine ((convex_S t₀).isPreconnected.image Q (hQ.mono hS0)).subset_connectedComponentIn ⟨z,
          hz, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩; exact hW i (h1 w hw)
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨⟨h2 ⟨w, hw, rfl⟩, h1 w hw⟩, fun h3 => (T.maps i (hS0 hw)).2 ?_⟩
    rw [← hQP w (hS0 hw)]; exact h3
  have hopen : ∀ Q : ℂ → ℂ, ContinuousOn Q (S (h i)) → (∀ w ∈ S (h i), ft F 0 n (Q w) = P i w)
      → IsOpen (Q '' S t₀) := by
    intro Q hQ hQP
    refine isOpen_lift (G := ft F 0 n) (T := ft F 0 n ⁻¹' (⋃ i, K 0 i)ᶜ) (cov'
        R).isLocalHomeomorphOn (isOpen_S _) (hQ.mono hS0) (fun w hw => ?_) fun O' hO' hO'o => ?_
    · rw [mem_preimage, hQP w (hS0 hw)]; exact (T.maps i (hS0 hw)).2
    · rw [image_congr fun w hw => hQP w (hS0 (hO' hw))]; exact T.P_open i hO'o (hO'.trans hS0)
  -- two lifts with a common value on the low part have the same image there
  have hsame : ∀ Q Q' : ℂ → ℂ, ContinuousOn Q (S (h i)) → (∀ w ∈ S (h i), ft F 0 n (Q w) = P i w)
      → ContinuousOn Q' (S (h i)) → (∀ w ∈ S (h i), ft F 0 n (Q' w) = P i w) →
      ∀ z ∈ S (h i), ∀ m : ℤ, Q' z = Q (z + m) → ∀ w ∈ S (h i), Q' w = Q (w + m) := by
    intro Q Q' hQ hQP hQ' hQP' z hz m h1
    have hadd : ∀ w ∈ S (h i), w + m ∈ S (h i) := fun w hw => by simpa [S] using hw
    refine lift_unique (cov' R) (convex_S _).isPreconnected hQ' (hQ.comp (by fun_prop) hadd)
        (fun w hw => ?_) (fun w hw => ?_) hz h1
    · rw [hQP' w hw]; exact ((hQP _ (hadd w hw)).trans (T.P_int i hw m)).symm
    · rw [hQP' w hw]; exact (T.maps i hw).2
  -- the disk is not contained in the continuum
  obtain ⟨x₁, hx₁⟩ : (Yt \ TnS F K n).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hcon
    have hcp : IsCompact Yt := by
      have h2 : Yt ⊆ ft F 0 n ⁻¹' K 0 i := fun y hy => (N.inter i).subset ⟨hy.2, hcon hy⟩
      have h3 : Yt = connectedComponentIn (ft F 0 n ⁻¹' K 0 i) z₀ := by
        have h4 : z₀ ∈ Yt := ⟨hz₀, hz₀'⟩
        refine Subset.antisymm (hl.1.conn.isPreconnected.subset_connectedComponentIn h4 h2) ?_
        rw [hYtc]; exact connectedComponentIn_mono _ (preimage_mono subset_union_left)
      rw [h3]
      exact ((ft_proper R.dbl 0 n).isCompact_preimage (R.cyc.compact 0 i)).of_isClosed_subset
          (isClosed_comp ((R.cyc.compact 0 i).isClosed.preimage hg) z₀)
          (connectedComponentIn_subset _ _)
    have h1 := isClopen_iff.1 ⟨hcp.isClosed, hl.1.isOpen⟩
    rcases h1 with h1 | h1
    · exact (h1 ▸ (⟨hz₀, hz₀'⟩ : z₀ ∈ Yt) : z₀ ∈ (∅ : Set ℂ))
    · exact NormedSpace.unbounded_univ ℝ ℂ (h1 ▸ hcp.isBounded)
  obtain ⟨z₁, hz₁, hPz₁⟩ := hann x₁ hx₁
  obtain ⟨Q, hQ, hQz, hQP⟩ := hlift x₁ hx₁ z₁ hz₁ hPz₁
  have hsub := himg Q hQ hQP ⟨z₁, hz₁, hQz ▸ hx₁.1.1⟩
  have hfull : Q '' S t₀ = Yt \ TnS F K n := by
    refine Subset.antisymm hsub ?_
    -- the rest is open too
    have h1 : IsOpen ((Yt \ TnS F K n) \ Q '' S t₀) := by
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
    have hfin := (Y.fib R (P i z₁)).1
    have hz₁m : ∀ m : ℤ, z₁ + m ∈ S t₀ := fun m => by simpa [S] using hz₁
    have hmem : ∀ m : ℤ, Q (z₁ + m) ∈ Y.val.2 ∩ ft F 0 n ⁻¹' {P i z₁} := fun m =>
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
    · refine le_trans ?_ (R.fib_le_deg Y (P i z₁))
      rw [← Finset.card_range k, ← Set.ncard_coe_finset]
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
        have hmk : (m % k).toNat < k := by
          have : ((m % k).toNat : ℤ) < k := by rwa [h8]
          exact_mod_cast this
        refine Nat.find_min hex (m := (m % k).toNat) hmk ⟨by omega, ?_⟩
        have h9 : (((m % k).toNat : ℕ) : ℂ) = ((m % k : ℤ) : ℂ) := by rw [← h8]; push_cast; rfl
        have h10 : z₁ + ((m % k : ℤ) : ℂ) + k * ((m / k : ℤ) : ℂ) = z₁ + m := by
          have : (m : ℂ) = ((m % k + k * (m / k) : ℤ) : ℂ) := by rw [Int.emod_add_mul_ediv]
          rw [this]; push_cast; ring
        rw [h9, ← hpr (m / k) _ (hS0 (hz₁m _)), h10, ← h3]
      exact ⟨m / k, by
        have : (m : ℂ) = ((k * (m / k) : ℤ) : ℂ) := by rw [Int.mul_ediv_cancel'
            (Int.dvd_of_emod_eq_zero h4)]
        rw [this]; push_cast; ring⟩

/-- **The annular covers at all disks exist.** -/
theorem covers [NeZero p] {t₀ : ℝ} (H : ThinS R U h P t₀) : Nonempty (CoversS R h P t₀) := by
  choose Q h1 h2 h3 k h4 h5 h6 h7 using fun Y => T.exists_Q diskChart H Y
  exact ⟨⟨Q, k, h1, h2, h3, h4, h5, fun Y m => h6 Y m, h7⟩⟩

end StripsS

end MLC.Ct
