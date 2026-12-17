/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.OhbaNRW.MinCex

/-!
# Colour classes and Claim 2.4 (Noel–Reed–Wu, §2)

For a colouring `f`, the colour class of `c` is `cls S f c = {v ∈ S | f v = c}`, and its common
list `common S L f c` is the set of colours available for every vertex of the class (the
neighbourhood of the class in the bipartite graph `B_f`).

* `MinCex.false_of_claim24` (**Claim 2.4**): let `f` be proper and surjective onto the colours,
  acceptable on every vertex whose colour class is not a singleton, and let `T` be a set of
  classes (indexed by colours) such that the classes outside `T` can be matched injectively
  into colours outside `N_{B_f}(T)` (2.2), and at least `θ = |V| - |C|` singletons of `G` have
  their class outside `T` (2.3). Then the minimal counterexample is colourable — contradiction.
-/

@[expose] public section

open Finset

namespace OhbaNRW

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- The colour class of `c` under `f`, inside `S`. -/
def cls (S : Finset V) (f : V → C) (c : C) : Finset V := S.filter (fun v => f v = c)

/-- The colours available for every vertex of the class of `c` (neighbourhood in `B_f`). -/
def common (S : Finset V) (L : V → Finset C) (f : V → C) (c : C) : Finset C :=
  (cols S L).filter (fun d => ∀ v ∈ cls S f c, d ∈ L v)

/-- `f` is a proper colouring of the complete multipartite graph `(p, S)`. -/
def IsProper (p : V → ℕ) (S : Finset V) (f : V → C) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, p u ≠ p v → f u ≠ f v

/-- `v` is a singleton of `G`: `{v}` is a part. -/
def IsSingleton (p : V → ℕ) (S : Finset V) (v : V) : Prop :=
  v ∈ S ∧ ∀ w ∈ S, p w = p v → w = v

instance (p : V → ℕ) (S : Finset V) : DecidablePred (IsSingleton p S) := fun v => by
  unfold IsSingleton
  infer_instance

omit [DecidableEq V] in
theorem mem_cls {S : Finset V} {f : V → C} {c : C} {v : V} :
    v ∈ cls S f c ↔ v ∈ S ∧ f v = c := by
  classical
  exact mem_filter

omit [DecidableEq V] in
/-- Partition of `S` into colour classes: `#S = Σ_c #(cls c)` over the colours used. -/
theorem card_eq_sum_cls (S : Finset V) (f : V → C) :
    #S = ∑ c ∈ S.image f, #(cls S f c) := by
  classical
  exact card_eq_sum_card_image f S

omit [DecidableEq V] in
/-- `#S ≥ #(image) + #(multi-classes)`. -/
theorem card_ge_image_add_multi (S : Finset V) (f : V → C) :
    #(S.image f) + #((S.image f).filter (fun c => 1 < #(cls S f c))) ≤ #S := by
  classical
  rw [card_eq_sum_cls S f, card_eq_sum_ones, card_filter]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro c hc
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hc
  have : 1 ≤ #(cls S f (f v)) := card_pos.2 ⟨v, mem_cls.2 ⟨hv, rfl⟩⟩
  split_ifs with h1 <;> omega

omit [DecidableEq V] in
/-- The vertices lying in multi-classes number at least twice the multi-classes. -/
theorem two_mul_multi_le (S : Finset V) (f : V → C) :
    2 * #((S.image f).filter (fun c => 1 < #(cls S f c))) ≤
      #(S.filter (fun v => 1 < #(cls S f (f v)))) := by
  classical
  set M := (S.image f).filter (fun c => 1 < #(cls S f c))
  have hsub : M.biUnion (cls S f) ⊆ S.filter (fun v => 1 < #(cls S f (f v))) := by
    intro v hv
    obtain ⟨c, hc, hvc⟩ := mem_biUnion.1 hv
    obtain ⟨hvS, rfl⟩ := mem_cls.1 hvc
    exact mem_filter.2 ⟨hvS, (mem_filter.1 hc).2⟩
  refine le_trans ?_ (card_le_card hsub)
  rw [card_biUnion]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun c hc => (mem_filter.1 hc).2)
  · intro c _ d _ hcd
    rw [Function.onFun, disjoint_left]
    intro v hv hv'
    exact hcd ((mem_cls.1 hv).2.symm.trans (mem_cls.1 hv').2)

namespace MinCex

variable {p : V → ℕ} {S : Finset V} {L : V → Finset C} {k : ℕ}

omit [DecidableEq V] in
theorem list_subset_cols {v : V} (hv : v ∈ S) : L v ⊆ cols S L := by
  classical
  exact subset_biUnion_of_mem L hv

/-- **Claim 2.4 (Noel–Reed–Wu, §2).** The hypothesis `hfa` states explicitly the
acceptability of every vertex in a nonsingleton colour class, used in the printed proof. -/
theorem false_of_claim24 [Nonempty C] (h : MinCex p S L k) {f : V → C} (hf : IsProper p S f)
    (hsurj : S.image f = cols S L)
    (hfa : ∀ v ∈ S, f v ∉ L v → ∀ w ∈ S, f w = f v → w = v)
    (T : Finset C) {m : C → C} (hm : Set.InjOn m ↑(cols S L \ T))
    (hmI : ∀ c ∈ cols S L \ T, m c ∈ common S L f c ∧ m c ∉ T.biUnion (common S L f))
    (hsing : #S - #(cols S L) ≤ #(S.filter (fun x => IsSingleton p S x ∧ f x ∉ T))) :
    False := by
  obtain ⟨M, hMdef⟩ : ∃ M : Finset C, M = (S.image f).filter (fun c => 1 < #(cls S f c)) :=
    ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = #M := ⟨_, rfl⟩
  set A := S.filter (fun v => f v ∉ T ∨ 1 < #(cls S f (f v))) with hAdef
  set X := S.filter (fun x => IsSingleton p S x ∧ f x ∉ T) with hXdef
  set g : V → C := fun v => if f v ∈ T then f v else m (f v) with hgdef
  have hθ := h.card_cols_lt
  have hF1 := card_ge_image_add_multi S f
  have hF2 := two_mul_multi_le S f
  rw [← hMdef, ← hβ] at hF1 hF2
  have hIc : #(S.image f) = #(cols S L) := by rw [hsurj]
  have hAS : A ⊆ S := filter_subset _ _
  have hXA : X ⊆ A := by
    intro x hx
    obtain ⟨hxS, -, hxT⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨hxS, Or.inl hxT⟩
  have hmultiA : S.filter (fun v => 1 < #(cls S f (f v))) ⊆ A := by
    intro v hv
    obtain ⟨hvS, hv1⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨hvS, Or.inr hv1⟩
  have hfcols : ∀ v ∈ S, f v ∈ cols S L := fun v hv => hsurj ▸ mem_image_of_mem f hv
  -- vertices in multi-classes are acceptably coloured by `f`
  have hmulti_acc : ∀ v ∈ S, 1 < #(cls S f (f v)) → f v ∈ L v := by
    intro v hv h1
    by_contra hcon
    have hone : cls S f (f v) ⊆ {v} := by
      intro w hw
      exact mem_singleton.2 (hfa v hv hcon w (mem_cls.1 hw).1 (mem_cls.1 hw).2)
    have := card_le_card hone
    rw [card_singleton] at this
    omega
  have hcommon_T : ∀ v ∈ S, f v ∈ T → 1 < #(cls S f (f v)) →
      f v ∈ T.biUnion (common S L f) := by
    intro v hv hT h1
    refine mem_biUnion.2 ⟨f v, hT, mem_filter.2 ⟨hfcols v hv, ?_⟩⟩
    intro w hw
    obtain ⟨hwS, hwv⟩ := mem_cls.1 hw
    have := hmulti_acc w hwS (by rw [hwv]; exact h1)
    rwa [hwv] at this
  -- `#X ≥ θ ≥ 1`, so `A` is nonempty
  have hXne : X.Nonempty := card_pos.1 (by omega)
  have hAne : A.Nonempty := hXne.mono hXA
  apply h.false_of_partial hAS hAne (g := g) ?_ β ?_ ?_ ?_
  · -- `g` is acceptable on `A`
    constructor
    · intro v hv
      obtain ⟨hvS, hvA⟩ := mem_filter.1 hv
      by_cases hT : f v ∈ T
      · simp only [g, hT, ite_true]
        exact hmulti_acc v hvS (hvA.resolve_left (not_not.2 hT))
      · simp only [g, hT, ite_false]
        have := (hmI (f v) (mem_sdiff.2 ⟨hfcols v hvS, hT⟩)).1
        exact (mem_filter.1 this).2 v (mem_cls.2 ⟨hvS, rfl⟩)
    · intro u hu v hv hp
      have huS := hAS hu
      have hvS := hAS hv
      have hfuv := hf u huS v hvS hp
      by_cases hTu : f u ∈ T <;> by_cases hTv : f v ∈ T
      · simp only [g, hTu, hTv, ite_true]
        exact hfuv
      · simp only [g, hTu, hTv, ite_true, ite_false]
        intro he
        apply (hmI (f v) (mem_sdiff.2 ⟨hfcols v hvS, hTv⟩)).2
        rw [← he]
        exact hcommon_T u huS hTu ((mem_filter.1 hu).2.resolve_left (not_not.2 hTu))
      · simp only [g, hTu, hTv, ite_true, ite_false]
        intro he
        apply (hmI (f u) (mem_sdiff.2 ⟨hfcols u huS, hTu⟩)).2
        rw [he]
        exact hcommon_T v hvS hTv ((mem_filter.1 hv).2.resolve_left (not_not.2 hTv))
      · simp only [g, hTu, hTv, ite_false]
        intro he
        exact hfuv (hm (mem_coe.2 (mem_sdiff.2 ⟨hfcols u huS, hTu⟩))
          (mem_coe.2 (mem_sdiff.2 ⟨hfcols v hvS, hTv⟩)) he)
  · -- (1.1)
    have h1 := card_le_card hmultiA
    rw [card_sdiff_of_subset hAS]
    have := h.card_le
    omega
  · -- (1.2): the singletons of `X` are whole parts removed
    have hXinj : Set.InjOn p ↑X := by
      intro x hx y hy hxy
      exact ((mem_filter.1 (mem_coe.1 hy)).2.1.2 x (mem_filter.1 (mem_coe.1 hx)).1 hxy)
    have hsub : (S \ A).image p ⊆ S.image p \ X.image p := by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
      obtain ⟨hvS, hvA⟩ := mem_sdiff.1 hv
      refine mem_sdiff.2 ⟨mem_image_of_mem p hvS, fun hX => ?_⟩
      obtain ⟨x, hx, hpx⟩ := mem_image.1 hX
      have hvx : v = x := (mem_filter.1 hx).2.1.2 v hvS hpx.symm
      exact hvA (hvx ▸ hXA hx)
    have h1 := card_le_card hsub
    rw [card_sdiff_of_subset (image_subset_image (hXA.trans hAS)),
      card_image_of_injOn hXinj] at h1
    have hp := h.parts
    unfold numParts at hp ⊢
    omega
  · -- (1.3)
    intro w hw
    obtain ⟨hwS, hwA⟩ := mem_sdiff.1 hw
    simp only [hAdef, mem_filter, not_and, not_or, not_not, not_lt] at hwA
    obtain ⟨hwT, hw1⟩ := hwA hwS
    have hclsw : cls S f (f w) = {w} := by
      apply eq_singleton_iff_unique_mem.2 ⟨mem_cls.2 ⟨hwS, rfl⟩, ?_⟩
      intro u hu
      exact card_le_one.1 hw1 u hu w (mem_cls.2 ⟨hwS, rfl⟩)
    have hLw : L w ⊆ T.biUnion (common S L f) := by
      intro d hd
      refine mem_biUnion.2 ⟨f w, hwT, mem_filter.2 ⟨list_subset_cols hwS hd, ?_⟩⟩
      intro u hu
      rw [hclsw, mem_singleton] at hu
      rw [hu]
      exact hd
    have hsub : L w \ M ⊆ L w \ A.image g := by
      intro d hd
      obtain ⟨hdL, hdM⟩ := mem_sdiff.1 hd
      refine mem_sdiff.2 ⟨hdL, fun hdg => ?_⟩
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hdg
      have hvS := hAS hv
      by_cases hTv : f v ∈ T
      · simp only [g, hTv, ite_true] at hdL hdM
        rw [hMdef] at hdM
        exact hdM (mem_filter.2 ⟨mem_image_of_mem f hvS,
          (mem_filter.1 hv).2.resolve_left (not_not.2 hTv)⟩)
      · simp only [g, hTv, ite_false] at hdL
        exact (hmI (f v) (mem_sdiff.2 ⟨hfcols v hvS, hTv⟩)).2 (hLw hdL)
    have h1 := card_le_card hsub
    have h2 := le_card_sdiff M (L w)
    have h3 := h.list_card w hwS
    omega

end MinCex

end OhbaNRW
