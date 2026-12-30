/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SfK
public import LeanPool.MandelbrotLocalConnectivity.ArcCntB

/-!
# Simply connected faces with one or two sides

Let `X` be a system of strips in a surface `T` with a universal covering `P : ℂ → T`, and `v` a
simply connected face.

* **`Strips.one_side`**: if `v` has one side only, then the center line of this strip is trivial
  (`PTriv`);
* **`Strips.two_sides`**: if `v` has two sides only, on different strips, then their center lines
  are properly homotopic, up to orientation (`PHom`).
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sf
open MLC.Uz MLC.ArcCnt

/-- van Kampen for two open subsets -/
lemma sc_union {T : Type} [TopologicalSpace T] {A B : Set T} (hA : IsOpen A) (hB : IsOpen B)
    (h1 : SimplyConnectedSpace A) (h2 : SimplyConnectedSpace B)
    (h : IsPathConnected (A ∩ B)) : SimplyConnectedSpace ↥(A ∪ B) :=
  by
  let c : ↥(A ∪ B) → T := Subtype.val
  have e : ∀ {D : Set T}, D ⊆ A ∪ B → Nonempty (↥(c ⁻¹' D) ≃ₜ D) := fun {D} hD =>
    ⟨{  toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun x => ⟨⟨x.val, hD x.property⟩, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }⟩
  obtain ⟨eA⟩ := e (subset_union_left (s := A) (t := B))
  obtain ⟨eB⟩ := e (subset_union_right (s := A) (t := B))
  have : SimplyConnectedSpace ↥(c ⁻¹' A) := eA.toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace ↥(c ⁻¹' B) := eB.toHomotopyEquiv.simplyConnectedSpace
  refine TauCeti.simplyConnectedSpace_of_interior_union (A := c ⁻¹' A) (B := c ⁻¹' B) ?_ ?_
  · rw [(hA.preimage continuous_subtypeVal).interior_eq,
      (hB.preimage continuous_subtypeVal).interior_eq]
    exact eq_univ_of_forall fun x => x.property
  · obtain ⟨x, hx, hx'⟩ := h
    refine ⟨⟨x, .inl hx.1⟩, hx, fun {y} hy => ?_⟩
    obtain ⟨q, hq⟩ := hx' (y := y) hy
    exact
      ⟨⟨⟨fun t => ⟨q t, .inl (hq t).1⟩, q.continuous.subtype_mk _⟩, Subtype.ext q.source,
          Subtype.ext q.target⟩,
        hq⟩

/-! ## Sections over simply connected sets -/

/-- a section of the covering over an open set -/
structure Sec {T : Type} [TopologicalSpace T] (P : ℂ → T) (W : Set T) (s : T → ℂ) : Prop where
  op : IsOpen W
  cov : IsCoveringMap P
  cont : ContinuousOn s W
  sec : ∀ x ∈ W, P (s x) = x

namespace Sec
variable {T : Type} [TopologicalSpace T] {P : ℂ → T} {W : Set T} {s : T → ℂ} (Z : Sec P W s)
include Z

lemma open_image {A : Set T} (hA : IsOpen A) (hAW : A ⊆ W) : IsOpen (s '' A) :=
  by
  have h1 : IsOpenEmbedding (W.domRestrict s) :=
    by
    refine
      Z.cov.isLocalHomeomorph.isOpenEmbedding_of_comp ?_
        (continuousOn_iff_continuous_domRestrict.1 Z.cont)
    have : P ∘ W.domRestrict s = Subtype.val := funext fun x => Z.sec x x.property
    rw [this]; exact Z.op.isOpenEmbedding_subtypeVal
  have h2 : s '' A = W.domRestrict s '' (Subtype.val ⁻¹' A) :=
    by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hAW hx⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [h2]; exact h1.isOpenMap _ (hA.preimage continuous_subtypeVal)

lemma closed_image {F : Set T} (hF : IsClosed F) (hFW : F ⊆ W) : IsClosed (s '' F) :=
  by
  have h1 : s '' F = P ⁻¹' F ∩ (fun z => s (P z) - z) ⁻¹' {0} :=
    by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by rw [mem_preimage, Z.sec x (hFW hx)]; exact hx, by simp [Z.sec x (hFW hx)]⟩
    · rintro ⟨h1, h2⟩; exact ⟨P z, h1, sub_eq_zero.1 h2⟩
  rw [h1]
  refine
    ContinuousOn.preimage_isClosed_of_isClosed ?_ (hF.preimage Z.cov.continuous)
      isClosed_singleton
  exact (Z.cont.comp Z.cov.continuous.continuousOn fun z hz => hFW hz).sub continuousOn_id

lemma line {ℓ : ℝ → T} (hℓ : IsClosedEmbedding ℓ) (h : range ℓ ⊆ W) :
    IsClosedEmbedding (s ∘ ℓ) :=
  by
  have h1 : Continuous (s ∘ ℓ) := Z.cont.comp_continuous hℓ.continuous fun x => h ⟨x, rfl⟩
  have h2 : P ∘ (s ∘ ℓ) = ℓ := funext fun x => Z.sec _ (h ⟨x, rfl⟩)
  have h3 : IsProperMap (s ∘ ℓ) :=
    isProperMap_of_comp_of_t2 h1 Z.cov.continuous (by rw [h2]; exact hℓ.isProperMap)
  exact
    .of_continuous_injective_isClosedMap h1
      (Injective.of_comp (f := P) (by rw [h2]; exact hℓ.injective)) h3.isClosedMap

/-- proper maps to the image of a closed set are proper as maps to `T` -/
lemma push [T2Space T] [LocallyCompactSpace T] {F : Set T} (hF : IsClosed F) (hFW : F ⊆ W)
    {Y : Type} [TopologicalSpace Y] {H : Y → ℂ} (hH : IsProperMap H)
    (h : ∀ y, H y ∈ s '' F) : IsProperMap (P ∘ H) :=
  by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨Z.cov.continuous.comp hH.continuous, fun K hK => ?_⟩
  have h1 : (P ∘ H) ⁻¹' K = H ⁻¹' (s '' (K ∩ F)) :=
    by
    ext y
    obtain ⟨x, hx, e⟩ := h y
    have e1 : P (H y) = x := by rw [← e, Z.sec x (hFW hx)]
    constructor
    · intro hy; exact ⟨x, ⟨e1 ▸ hy, hx⟩, e⟩
    · rintro ⟨x', ⟨hx', hx2⟩, e'⟩
      change P (H y) ∈ K
      rw [← e', Z.sec x' (hFW hx2)]; exact hx'
  rw [h1]
  exact
    hH.isCompact_preimage
      ((hK.inter_right hF).image_of_continuousOn
        (Z.cont.mono (inter_subset_right.trans hFW)))

end Sec

namespace Strips
variable {T : Type} [TopologicalSpace T] {N : ℕ} (X : Strips T N)

/-- the center line of a strip -/
def ln (i : Fin N) (x : ℝ) : T := X.B (i, x, 0)

/-- a strip -/
def str (i : Fin N) : Set T := X.B '' {z | z.1 = i}

lemma ln_L (i : Fin N) (x : ℝ) : X.ln i x ∈ X.L := ⟨_, rfl, rfl⟩
lemma ln_str (i : Fin N) (x : ℝ) : X.ln i x ∈ X.str i := ⟨_, rfl, rfl⟩
lemma S_str (i : Fin N) (s : Bool) : X.S i s ⊆ X.str i := image_mono fun _ h => h.1

lemma str_open (i : Fin N) : IsOpen (X.str i) :=
  X.emb.isOpenMap _ ((isOpen_discrete { i }).preimage continuous_fst)

lemma ln_emb (i : Fin N) : IsClosedEmbedding (X.ln i) := by
  refine ⟨X.emb.isEmbedding.comp ((isEmbedding_prodMkRight i).comp (isEmbedding_prodMkLeft 0)), ?_⟩
  have h1 : range (X.ln i) = X.L ∩ (⋃ j : {j // j ≠ i}, X.str j)ᶜ := by
    ext t; constructor
    · rintro ⟨x, rfl⟩
      refine ⟨X.ln_L i x, fun h => ?_⟩
      obtain ⟨⟨j, hj⟩, z, hz, e⟩ := mem_iUnion.1 h
      exact hj (hz.symm.trans (congrArg Prod.fst (X.emb.injective e)))
    · rintro ⟨⟨⟨j, x, y⟩, rfl, rfl⟩, h⟩
      by_cases hj : j = i
      · subst hj; exact ⟨x, rfl⟩
      · exact absurd (mem_iUnion.2 ⟨⟨j, hj⟩, X.ln_str j x⟩) h
  rw [h1]
  exact X.closed.inter (isOpen_iUnion fun j : {j // j ≠ i} => X.str_open j.val).isClosed_compl

lemma ln_disj {i j : Fin N} (h : i ≠ j) : Disjoint (range (X.ln i)) (range (X.ln j)) := by
  rw [disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  exact h (congrArg Prod.fst (X.emb.injective e)).symm

lemma str_sc (i : Fin N) : SimplyConnectedSpace (X.str i) :=
  by
  have e1 : IsEmbedding fun w : ℝ × ℝ => X.B (i, w) :=
    X.emb.isEmbedding.comp (isEmbedding_prodMkRight i)
  have h1 : range (fun w : ℝ × ℝ => X.B (i, w)) = X.str i :=
    by
    ext t; constructor
    · rintro ⟨w, rfl⟩; exact ⟨_, rfl, rfl⟩
    · rintro ⟨⟨_, w⟩, rfl, rfl⟩; exact ⟨w, rfl⟩
  rw [← h1]
  exact e1.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

lemma str_disj {i j : Fin N} (h : i ≠ j) : Disjoint (X.str i) (X.str j) := by
  rw [disjoint_left]; rintro _ ⟨z, rfl, rfl⟩ ⟨z', h', e⟩
  exact h ((congrArg Prod.fst (X.emb.injective e)).symm.trans h')

/-- the face in a strip -/
lemma face_str (v : X.Face) (i : Fin N) {t : T} (ht : t ∈ v.val) (h : t ∈ X.str i) :
    ∃ s, X.S i s ⊆ v.val ∧ t ∈ X.S i s :=
  by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨s, hs⟩ := exists_sg (y := z.2.2) fun h0 => v.sub ht ⟨z, h0, rfl⟩
  exact ⟨s, X.S_face ⟨z, ⟨hz, hs⟩, rfl⟩ ht, z, ⟨hz, hs⟩, rfl⟩

lemma ln_cl {v : X.Face} {i : Fin N} {s : Bool} (h : X.S i s ⊆ v.val) (x : ℝ) :
    X.ln i x ∈ closure v.val := by
  refine closure_mono h ?_
  have h1 :
    Tendsto (fun y : ℝ => X.B (i, x, pm s * y)) (𝓝[>] 0) (𝓝 (X.B (i, x, pm s * 0))) :=
    ((X.emb.continuous.comp
              (by fun_prop : Continuous fun y : ℝ => (i, x, pm s * y))).tendsto
          0).mono_left
      nhdsWithin_le_nhds
  rw [mul_zero] at h1
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy : 0 < y := hy
  refine ⟨_, ⟨rfl, ?_⟩, rfl⟩
  cases s <;> simp [Sg, pm, hy]

lemma cl_face [LocallyPathConnectedSpace T] (v : X.Face) {t : T} (ht : t ∈ closure v.val) :
    t ∈ v.val ∨ ∃ i s x, X.S i s ⊆ v.val ∧ t = X.ln i x :=
  by
  by_cases hL : t ∈ X.L
  · obtain ⟨⟨i, x, y⟩, rfl, rfl⟩ := hL
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 ht _ (X.str_open i) (X.ln_str i x)
    obtain ⟨s, hs, -⟩ := X.face_str v i hq' hq
    exact .inr ⟨i, s, x, hs, rfl⟩
  · obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 ht _ (X.face hL).isOpen (X.mem_face hL)
    left; rw [← Face.uniq X hq hq']; exact X.mem_face hL

/-- adding the strip of a side to a set -/
lemma sc_add {A : Set T} (hA : IsOpen A) (h : SimplyConnectedSpace A) {i : Fin N} {s : Bool}
    (hi : A ∩ X.str i = X.S i s) : SimplyConnectedSpace ↥(A ∪ X.str i) :=
  sc_union hA (X.str_open i) h (X.str_sc i) (hi ▸ X.S_pc i s)

/-- **Faces with one side.** -/
theorem one_side [T2Space T] [LocallyCompactSpace T] [LocallyPathConnectedSpace T]
    {P : ℂ → T} (hP : IsCoveringMap P) (hs : Surjective P) {v : X.Face}
    (hv : SimplyConnectedSpace v.val) {i : Fin N} {s : Bool} (h : X.S i s ⊆ v.val)
    (hu : ∀ j s', X.S j s' ⊆ v.val → j = i ∧ s' = s) : PTriv fun t => X.ln i (lg t) :=
  by
  let W := v.val ∪ X.str i
  have hW : IsOpen W := v.isOpen.union (X.str_open i)
  have hi : v.val ∩ X.str i = X.S i s :=
    by
    refine Subset.antisymm (fun t ht => ?_) (subset_inter h (X.S_str i s))
    obtain ⟨s', h1, h2⟩ := X.face_str v i ht.1 ht.2
    rw [← (hu _ _ h1).2]; exact h2
  have : SimplyConnectedSpace W := X.sc_add v.isOpen hv hi
  have : LocallyPathConnectedSpace W := hW.locallyPathConnectedSpace
  have h0 : X.ln i 0 ∈ W := .inr (X.ln_str i 0)
  obtain ⟨e, he⟩ := hs (X.ln i 0)
  obtain ⟨σ, σ1, σ2, -⟩ := lift_on hP (f := id) (U := W) continuousOn_id h0 he
  have Z : Sec P W σ := ⟨hW, hP, σ1, σ2⟩
  let F := v.val ∪ range (X.ln i)
  have hF : IsClosed F :=
    by
    refine isClosed_of_closure_subset fun t ht => ?_
    rw [closure_union, (X.ln_emb i).isClosed_range.closure_eq] at ht
    rcases ht with ht | ht
    · rcases X.cl_face v ht with h1 | ⟨j, s', x, h1, rfl⟩
      · exact .inl h1
      · obtain ⟨rfl, -⟩ := hu _ _ h1; exact .inr ⟨x, rfl⟩
    · exact .inr ht
  have hlW : range (X.ln i) ⊆ W := by rintro _ ⟨x, rfl⟩; exact .inr (X.ln_str i x)
  have hFW : F ⊆ W := union_subset subset_union_left hlW
  have hℓ := Z.line (X.ln_emb i) hlW
  have hinj : InjOn σ W := fun x hx y hy e => by rw [← Z.sec x hx, ← Z.sec y hy, e]
  obtain ⟨k, hk, hkV⟩ :=
    half_plane hℓ (Z.open_image v.isOpen subset_union_left)
      (v.pc.isConnected.image _ (σ1.mono subset_union_left))
      (by
        rw [range_comp]
        exact
          disjoint_image_image fun x hx y hy e =>
            by
            rw [hinj (.inl hx) (hlW hy) e] at hx
            obtain ⟨x, rfl⟩ := hy; exact v.sub hx (X.ln_L i x))
      (by rw [range_comp, ← image_union]; exact Z.closed_image hF hFW)
        -- the homotopy
  have hH :
    ∀ R : ℝ,
      0 ≤ R →
        IsProperMap
          (P ∘ fun z : unitInterval × Ioo (0 : ℝ) 1 => k (lg z.2 + (z.1 * R : ℝ) * I)) :=
    fun R hR => by
    refine Z.push hF hFW ?_ fun z => ?_
    · have h1 : IsProperMap fun z : unitInterval × ℝ => (z.2 + (z.1 * R : ℝ) * I : ℂ) :=
        proper_growth (by fun_prop) fun M =>
          ⟨M, fun s x hx => by
            refine le_trans ?_ hx
            have := abs_re_le_norm (x + (s * R : ℝ) * I : ℂ)
            simpa using this⟩
      exact
        k.isClosedEmbedding.isProperMap.comp
          (h1.comp ((Homeomorph.refl _).prodCongr lg).isClosedEmbedding.isProperMap)
    · have h2 : (lg z.2 + (z.1 * R : ℝ) * I : ℂ).im = z.1 * R := by simp
      rcases (mul_nonneg z.1.property.1 hR).eq_or_lt with h1 | h1
      · refine ⟨X.ln i (lg z.2), .inr ⟨_, rfl⟩, ?_⟩
        have h3 := hk (lg z.2)
        rw [comp_apply] at h3
        rw [← h3]; congr 1; rw [← h1]; simp
      · have h3 : k (lg z.2 + (z.1 * R : ℝ) * I) ∈ σ '' v.val := by
          rw [← hkV]
          exact ⟨_, show 0 < (lg z.2 + (z.1 * R : ℝ) * I : ℂ).im by rw [h2]; exact h1, rfl⟩
        exact image_mono subset_union_left h3
  intro K hK
  have h1 : IsCompact (k ⁻¹' (σ '' (K ∩ F))) :=
    (k.isCompact_preimage).2
      ((hK.inter_right hF).image_of_continuousOn (σ1.mono (inter_subset_right.trans hFW)))
  obtain ⟨M, hM⟩ := h1.isBounded.exists_norm_le
  let R := |M| + 1
  have hR : 0 < R := by positivity
  refine
    ⟨fun t => P (k (lg t + (1 * R : ℝ) * I)), ⟨_, hH R hR.le, fun t => ?_, fun t => ?_⟩,
      fun t ht => ?_⟩
  · change P (k (lg t + (((0 : unitInterval) : ℝ) * R : ℝ) * I)) = X.ln i (lg t)
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [h0, zero_mul, ofReal_zero, zero_mul, add_zero, hk, comp_apply];
    exact σ2 _ (hlW ⟨_, rfl⟩)
  · rfl
  · have h2 : k (lg t + (1 * R : ℝ) * I) ∈ σ '' v.val := by rw [← hkV]; exact ⟨_, show 0 < (lg t +
      (1 * R : ℝ) * I : ℂ).im by simpa using hR, rfl⟩
    obtain ⟨x, hx, e⟩ := h2
    have h3 : P (k (lg t + (1 * R : ℝ) * I)) = x := by rw [← e]; exact σ2 x (.inl hx)
    have h4 := hM (lg t + (1 * R : ℝ) * I) ⟨x, ⟨h3 ▸ ht, .inl hx⟩, e⟩
    have h5 := (abs_im_le_norm _).trans h4
    have h6 : (lg t + (1 * R : ℝ) * I : ℂ).im = R := by simp
    rw [h6, abs_of_pos hR] at h5
    linarith [le_abs_self M]

/-- **Faces with two sides.** -/
theorem two_sides [T2Space T] [LocallyCompactSpace T] [LocallyPathConnectedSpace T]
    {P : ℂ → T} (hP : IsCoveringMap P) (hs : Surjective P) {v : X.Face}
    (hv : SimplyConnectedSpace v.val) {i j : Fin N} (hij : i ≠ j) {s s' : Bool}
    (h : X.S i s ⊆ v.val) (h' : X.S j s' ⊆ v.val)
    (hu : ∀ l s₁, X.S l s₁ ⊆ v.val → l = i ∧ s₁ = s ∨ l = j ∧ s₁ = s') :
    PHom (fun t => X.ln i (lg t)) (fun t => X.ln j (lg t)) ∨
      PHom (fun t => X.ln i (lg t)) ((fun t => X.ln j (lg t)) ∘ rev) :=
  by
  let W := (v.val ∪ X.str i) ∪ X.str j
  have hW₁ : IsOpen (v.val ∪ X.str i) := v.isOpen.union (X.str_open i)
  have hW : IsOpen W := hW₁.union (X.str_open j)
  have hi : v.val ∩ X.str i = X.S i s :=
    by
    refine Subset.antisymm (fun t ht => ?_) (subset_inter h (X.S_str i s))
    obtain ⟨s₁, h1, h2⟩ := X.face_str v i ht.1 ht.2
    rcases hu _ _ h1 with ⟨-, h3⟩ | ⟨h3, -⟩
    exacts [h3 ▸ h2, absurd h3 hij]
  have hj : (v.val ∪ X.str i) ∩ X.str j = X.S j s' :=
    by
    refine
      Subset.antisymm (fun t ht => ?_)
        (subset_inter (h'.trans subset_union_left) (X.S_str j s'))
    rcases ht.1 with h0 | h0
    · obtain ⟨s₁, h1, h2⟩ := X.face_str v j h0 ht.2
      rcases hu _ _ h1 with ⟨h3, -⟩ | ⟨-, h3⟩
      exacts [absurd h3.symm hij, h3 ▸ h2]
    · exact absurd ht.2 (disjoint_left.1 (X.str_disj hij) h0)
  have : SimplyConnectedSpace W := X.sc_add hW₁ (X.sc_add v.isOpen hv hi) hj
  have : LocallyPathConnectedSpace W := hW.locallyPathConnectedSpace
  have h0 : X.ln i 0 ∈ W := .inl (.inr (X.ln_str i 0))
  obtain ⟨e, he⟩ := hs (X.ln i 0)
  obtain ⟨σ, σ1, σ2, -⟩ := lift_on hP (f := id) (U := W) continuousOn_id h0 he
  have Z : Sec P W σ := ⟨hW, hP, σ1, σ2⟩
  let F := v.val ∪ (range (X.ln i) ∪ range (X.ln j))
  have hF : IsClosed F :=
    by
    refine isClosed_of_closure_subset fun t ht => ?_
    rw [closure_union,
      ((X.ln_emb i).isClosed_range.union (X.ln_emb j).isClosed_range).closure_eq] at ht
    rcases ht with ht | ht
    · rcases X.cl_face v ht with h1 | ⟨l, s₁, x, h1, rfl⟩
      · exact .inl h1
      · rcases hu _ _ h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [.inr (.inl ⟨x, rfl⟩), .inr (.inr ⟨x, rfl⟩)]
    · exact .inr ht
  have hvW : v.val ⊆ W := subset_union_left.trans subset_union_left
  have hlW : range (X.ln i) ⊆ W := by rintro _ ⟨x, rfl⟩; exact .inl (.inr (X.ln_str i x))
  have hlW' : range (X.ln j) ⊆ W := by rintro _ ⟨x, rfl⟩; exact .inr (X.ln_str j x)
  have hFW : F ⊆ W := union_subset hvW (union_subset hlW hlW')
  have hinj : InjOn σ W := fun x hx y hy e => by rw [← Z.sec x hx, ← Z.sec y hy, e]
  have hoff : ∀ {l : Fin N}, range (X.ln l) ⊆ W → ∀ x, (σ ∘ X.ln l) x ∉ σ '' v.val :=
    fun {l} hl x => by
    rintro ⟨y, hy, e⟩
    rw [hinj (hvW hy) (hl ⟨x, rfl⟩) e] at hy
    exact v.sub hy (X.ln_L l x)
  have hcl :
    ∀ {l : Fin N} {s₁},
      range (X.ln l) ⊆ W → X.S l s₁ ⊆ v.val → ∀ x, (σ ∘ X.ln l) x ∈ closure (σ '' v.val) :=
    fun {l s₁} hl h1 x => ((σ1 _ (hl ⟨x, rfl⟩)).mono hvW).mem_closure_image (X.ln_cl h1 x)
  obtain ⟨x₀, y₀, ε, G, hε, h1, h2, h3, h4⟩ :=
    between (Z.line (X.ln_emb i) hlW) (Z.line (X.ln_emb j) hlW')
      (by
        rw [range_comp, range_comp]
        exact
          disjoint_image_image fun x hx y hy e =>
            disjoint_left.1 (X.ln_disj hij) hx (hinj (hlW hx) (hlW' hy) e ▸ hy))
      (Z.open_image v.isOpen hvW) (v.pc.isConnected.image _ (σ1.mono hvW)) (hoff hlW) (hoff hlW')
          (by
        rw [range_comp, range_comp, ← image_union, ← image_union];
        exact Z.closed_image hF hFW)
      (hcl hlW h)
      (hcl hlW' h')
        -- the parameters
  let c : unitInterval → ℝ := fun u => (1 - u) * x₀ + u * (ε * y₀)
  have hc : Continuous c := by fun_prop
  let Λ : unitInterval × Ioo (0 : ℝ) 1 ≃ₜ unitInterval × ℝ :=
    ((Homeomorph.refl _).prodCongr lg).trans
      { toFun := fun z => (z.1, z.2 - c z.1)
        invFun := fun z => (z.1, z.2 + c z.1)
        left_inv := fun z => by simp
        right_inv := fun z => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  have hΛ : ∀ u t, Λ (u, t) = (u, lg t - c u) := fun _ _ => rfl
  have h5 : IsProperMap (P ∘ (G ∘ Λ)) :=
    Z.push hF hFW (h1.comp Λ.isClosedEmbedding.isProperMap) fun z =>
      by
      have := h4 (Λ z)
      rwa [range_comp, range_comp, ← image_union, ← image_union] at this
  have c0 : c 0 = x₀ := by
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    simp only [c, h0]; ring
  have c1 : c 1 = ε * y₀ :=
    by
    have h0 : ((1 : unitInterval) : ℝ) = 1 := rfl
    simp only [c, h0]; ring
  have e0 : ∀ t, (P ∘ (G ∘ Λ)) (0, t) = X.ln i (lg t) := fun t => by
    rw [comp_apply, comp_apply, hΛ, h2, c0, comp_apply, add_sub_cancel];
    exact Z.sec _ (hlW ⟨_, rfl⟩)
  have e1 : ∀ t, (P ∘ (G ∘ Λ)) (1, t) = X.ln j (ε * lg t) := fun t =>
    by
    rw [comp_apply, comp_apply, hΛ, h3, c1, comp_apply]
    have : y₀ + ε * (lg t - ε * y₀) = ε * lg t := by rcases hε with rfl | rfl <;> ring
    rw [this]; exact Z.sec _ (hlW' ⟨_, rfl⟩)
  rcases hε with rfl | rfl
  · exact .inl ⟨_, h5, e0, fun t => by rw [e1, one_mul]⟩
  · refine .inr ⟨_, h5, e0, fun t => ?_⟩
    rw [e1, comp_apply];
    congr 1
      -- `lg (rev t) = - lg t`
    have h6 : lg.symm (-lg t) = rev t :=
      Subtype.ext
        (by
          change Real.sigmoid (-lg t) = 1 - t
          rw [Real.sigmoid_neg]; congr 1
          exact congrArg Subtype.val (lg.symm_apply_apply t))
    rw [← h6, lg.apply_symm_apply]; ring

end Strips
end MLC.Sf
