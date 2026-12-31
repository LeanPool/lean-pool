/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Models

/-!
# Balogh's spaces: the control triple of the non-refinement argument (Proposition 3.1)

Given the closure sets `MI, MC, NI, NC` of `Balogh.Models`, we build the control triple
`(A, D, u)` of Proposition 3.1 of Z. Balogh, *Nonshrinking open covers and K. Morita's duality
conjectures*, Topology Appl. 115 (2001) 333–341:

* `A = NC × ω₁`;
* `R`: the stages of `MI` used by a neighbourhood of a point of `A`, and `D` the traces on `A` of
  the covers requested at the stages of `R`;
* `u`: by recursion along an injection of the family `VP` of admissible parameters into the
  initial ordinal of `κ`, one point `xs p` is chosen for each parameter `p`, among the points of
  height `μ_p` over the columns `kset p`, distinct from the earlier points and with new stages
  disjoint from theirs; `u (xs p)` lists the traces of the requests at the stages, outside `MI`,
  used by the `γ_p`th neighbourhood of `xs p`.

`valid_ctrlT` proves (C1)–(C5). As in Balogh's proof, the disjointness conditions (C5) come
from the fact that two stages of `NI` whose requests have the same trace on `A` are equal (trace
separation, the field `no4` of `Models`). We state Proposition 3.1 for the explicit family `VP` of
parameters instead of all partial functions in an elementary submodel: this family is the only
one to which it is applied (Lemma 3.2). The recursion runs over all indices below `κ`. The
proof follows the paper, with elementary submodels replaced by explicit closure sets (our
device); nothing here is claimed as new.

## References

* Z. Balogh, Nonshrinking open covers and K. Morita's duality conjectures, Topology Appl. 115
  (2001) 333–341, Proposition 3.1.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set
open scoped Cardinal

namespace TopologyByExample.Morita.Balogh

namespace MainArg

variable {κ : Cardinal.{0}} {ξs : Kap κ → Stage κ} {S : NbhdSystem κ ξs}

/-! ## Items of a neighbourhood datum -/

/-- The cover requested at `ξ` (empty pair if a set of columns is requested). -/
def reqCover (ξ : Stage κ) : Cover κ := Sum.elim (fun _ ↦ (∅, ∅)) id (req κ ξ)

/-- The set of columns requested at `ξ` (empty if a cover is requested). -/
def reqCols (ξ : Stage κ) : Set (Col κ) := Sum.elim id (fun _ ↦ ∅) (req κ ξ)

theorem reqCover_of_req {ξ : Stage κ} {c : Cover κ} (h : req κ ξ = .inr c) : reqCover ξ = c := by
  simp [reqCover, h]

theorem reqCols_of_req {ξ : Stage κ} {Y : Set (Col κ)} (h : req κ ξ = .inl Y) :
    reqCols ξ = Y := by
  simp [reqCols, h]

variable (S) in
open Classical in
/-- The items of `u` at a point `y` for the index `γ`: the traces on `NC` of the requests at the
stages outside `MI` used by the `γ`th neighbourhood datum of `y`. -/
def items (MI : Set (Stage κ)) (NC : Set (Col κ)) (γ : Kap κ) (y : Pt κ) : Finset (Item κ) :=
  ((S.d γ y).t1.filter (· ∉ MI)).image (fun ξ ↦ Sum.inl (traceCover NC (reqCover ξ))) ∪
    ((S.d γ y).t2.filter (·.1 ∉ MI)).image (fun q ↦ Sum.inr (reqCols q.1 ∩ NC, q.2))

theorem mem_items_t1 {MI : Set (Stage κ)} {NC : Set (Col κ)} {γ : Kap κ} {y : Pt κ}
    {ξ : Stage κ} {c : Cover κ} (hξ : ξ ∈ (S.d γ y).t1) (hM : ξ ∉ MI) (hc : req κ ξ = .inr c) :
    Sum.inl (traceCover NC c) ∈ items S MI NC γ y := by
  classical
  simp only [items, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  exact Or.inl ⟨ξ, ⟨hξ, hM⟩, by rw [reqCover_of_req hc]⟩

theorem mem_items_t2 {MI : Set (Stage κ)} {NC : Set (Col κ)} {γ : Kap κ} {y : Pt κ}
    {q : Stage κ × ℕ} {Y : Set (Col κ)} (hq : q ∈ (S.d γ y).t2) (hM : q.1 ∉ MI)
    (hY : req κ q.1 = .inl Y) : Sum.inr (Y ∩ NC, q.2) ∈ items S MI NC γ y := by
  classical
  simp only [items, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  exact Or.inr ⟨q, ⟨hq, hM⟩, by rw [reqCols_of_req hY]⟩

/-- Stages whose requests are determined by their traces: served stages and set-of-columns
stages. -/
def Good (ξ : Stage κ) : Prop := Served ξ ∨ ∃ Y, req κ ξ = .inl Y

theorem good_of_t1 {γ : Kap κ} {y : Pt κ} {ξ : Stage κ} (h : ξ ∈ (S.d γ y).t1) : Good ξ :=
  Or.inl ((S.valid γ y).t1_served ξ h)

theorem good_of_stg {γ : Kap κ} {y : Pt κ} {ξ : Stage κ} (h : ξ ∈ stg S γ y) : Good ξ := by
  rcases (mem_stg S).1 h with h | ⟨n, h⟩
  · exact good_of_t1 h
  · obtain ⟨Y, hY, -⟩ := (S.valid γ y).t2_mem (ξ, n) h
    exact Or.inr ⟨Y, hY⟩

theorem kernel_items {MI : Set (Stage κ)} {NC : Set (Col κ)} {γ : Kap κ} {y : Pt κ}
    {k : Request κ} (hk : k ∈ Item.kernel '' (↑(items S MI NC γ y) : Set (Item κ))) :
    ∃ ξ ∈ stg S γ y, ξ ∉ MI ∧ k = reqTrace NC (req κ ξ) := by
  classical
  obtain ⟨it, hit, rfl⟩ := hk
  simp only [items, Finset.coe_union, Finset.coe_image, Finset.coe_filter, mem_union,
    mem_image, mem_ofPred_eq] at hit
  rcases hit with ⟨ξ, ⟨hξ, hM⟩, rfl⟩ | ⟨q, ⟨hq, hM⟩, rfl⟩
  · refine ⟨ξ, mem_stg_of_t1 S hξ, hM, ?_⟩
    obtain ⟨c, hc, -⟩ := (served_iff ξ).1 ((S.valid γ y).t1_served ξ hξ)
    simp [Item.kernel, reqTrace, hc, reqCover_of_req hc]
  · refine ⟨q.1, mem_stg_of_t2 S hq, hM, ?_⟩
    obtain ⟨Y, hY, -⟩ := (S.valid γ y).t2_mem q hq
    simp [Item.kernel, reqTrace, hY, reqCols_of_req hY]

variable (Mo : Models S)

/-- **Stage separation.** Two good stages of `NI` whose requests have the same trace on `NC` are
equal. -/
theorem good_inj (hκ : ℵ₁ ≤ κ) {ξ η : Stage κ} (hξ : ξ ∈ Mo.NI) (hη : η ∈ Mo.NI) (gξ : Good ξ)
    (gη : Good η) (β₀ : Col κ) (h : reqTrace Mo.NC (req κ ξ) = reqTrace Mo.NC (req κ η)) :
    ξ = η := by
  have he := req_eq_of_reqTrace_eq β₀ (Mo.no4 ξ hξ η hη) h
  rcases gξ with sξ | ⟨Y, hY⟩
  · rcases gη with sη | ⟨Y', hY'⟩
    · exact served_unique sξ sη he
    · obtain ⟨c, hc, -⟩ := (served_iff ξ).1 sξ
      rw [he, hY'] at hc
      cases hc
  · exact (req_inl_existsUnique hκ Y).unique hY (he.symm.trans hY)

/-! ## The admissible parameters and the recursion -/

/-- The admissible parameters: stages in `MI`, and at least `κ` members of `E₁`. -/
def VP : Type := {p : Param κ // p.stages ⊆ Mo.MI ∧ κ ≤ #(E1 S Mo.MI p)}

theorem mk_VP_le (hκ : ℵ₁ ≤ κ) : #(VP Mo) ≤ κ :=
  (Cardinal.mk_le_of_injective (f := fun p : VP Mo ↦
    (⟨p.val, p.property.1⟩ : {p : Param κ // p.stages ⊆ Mo.MI}))
    fun _ _ h ↦ Subtype.ext (by have := congrArg Subtype.val h; exact this)).trans
    (mk_paramsOver_le hκ Mo.card_MI)

/-- A fixed injection of the admissible parameters into the initial ordinal of `κ`. -/
def enc (hκ : ℵ₁ ≤ κ) : VP Mo ↪ Kap κ :=
  Classical.choice ((Cardinal.le_def _ _).1 ((mk_VP_le Mo hκ).trans mk_kap.symm.le))

/-- The candidate points for a parameter: height `μ_p`, column in `kset p`. -/
def cand (p : VP Mo) : Set (Pt κ) := (fun δ ↦ (δ, p.val.μ)) '' kset S Mo.MI p.val

/-- The stages outside `MI` used by the `γ_p`th neighbourhood of `y`. -/
def newSt (p : Param κ) (y : Pt κ) : Set (Stage κ) := ↑(stg S p.γ y) \ Mo.MI

theorem mk_cand (p : VP Mo) : #(cand Mo p) = κ := by
  rw [cand, Cardinal.mk_image_eq (fun a b h ↦ (Prod.mk.inj h).1)]
  exact mk_kset S p.property.2

theorem newSt_finite (p : Param κ) (y : Pt κ) : (newSt Mo p y).Finite :=
  (Finset.finite_toSet _).sdiff

theorem newSt_disjoint {p : VP Mo} {y y' : Pt κ} (hy : y ∈ cand Mo p) (hy' : y' ∈ cand Mo p)
    (hne : y ≠ y') : Disjoint (newSt Mo p.val y) (newSt Mo p.val y') := by
  obtain ⟨δ, hδ, rfl⟩ := hy
  obtain ⟨δ', hδ', rfl⟩ := hy'
  have hδδ : δ ≠ δ' := fun h ↦ hne (by rw [h])
  have hd := (psi_bigE S p.val).2 (kset_subset S _ _ hδ).1 (kset_subset S _ _ hδ').1 hδδ
  have hsub : ∀ δ₀, newSt Mo p.val (δ₀, p.val.μ) ⊆ off S p.val δ₀ := by
    intro δ₀ ξ hξ
    refine ⟨hξ.1, fun h0 ↦ hξ.2 (p.property.1 ?_)⟩
    rcases h0 with h0 | h0
    · exact Param.mem_stages.2 (Or.inl h0)
    · exact Param.mem_stages.2 (Or.inr (Or.inl h0))
  exact hd.mono (hsub δ) (hsub δ')

theorem exists_step (hκ : ℵ₁ ≤ κ) (p : VP Mo)
    (prev : ∀ q : VP Mo, enc Mo hκ q < enc Mo hκ p → Pt κ) :
    ∃ y, y ∈ cand Mo p ∧ ∀ q h, prev q h ≠ y ∧
      Disjoint (newSt Mo q.val (prev q h)) (newSt Mo p.val y) := by
  have hκ0 : ℵ₀ ≤ κ := aleph0_le_of_aleph_one_le hκ
  have hκ1 : ℵ₀ < κ := Cardinal.aleph0_lt_aleph_one.trans_le hκ
  let P := {q : VP Mo // enc Mo hκ q < enc Mo hκ p}
  have hP : #P < κ := by
    have : #P ≤ #(Iio (enc Mo hκ p)) :=
      Cardinal.mk_le_of_injective (f := fun q : P ↦ (⟨enc Mo hκ q.val, q.property⟩ :
        Iio (enc Mo hκ p))) fun a b h ↦ Subtype.ext ((enc Mo hκ).injective
          (congrArg Subtype.val h))
    exact this.trans_lt (mk_Iio_ord_toType_lt κ _)
  let F : Set (Stage κ) := ⋃ q : P, newSt Mo q.val.val (prev q.val q.property)
  have hF : #F < κ := by
    refine (Cardinal.mk_iUnion_le _).trans_lt (Cardinal.mul_lt_of_lt hκ0 hP ?_)
    refine lt_of_le_of_lt (ciSup_le' fun q ↦ ?_) hκ1
    exact (newSt_finite Mo _ _).mk_lt_aleph0.le
  let X1 : Set (Pt κ) := range fun q : P ↦ prev q.val q.property
  let X2 : Set (Pt κ) := {y ∈ cand Mo p | ¬ Disjoint F (newSt Mo p.val y)}
  have h1 : #X1 < κ := Cardinal.mk_range_le.trans_lt hP
  have h2 : #X2 < κ := by
    have key : ∀ y : X2, ∃ ξ, ξ ∈ F ∧ ξ ∈ newSt Mo p.val y.val :=
      fun y ↦ not_disjoint_iff.1 y.property.2
    refine (Cardinal.mk_le_of_injective (f := fun y : X2 ↦
      (⟨(key y).choose, (key y).choose_spec.1⟩ : F)) ?_).trans_lt hF
    intro y y' h
    by_contra hne
    have hd := newSt_disjoint Mo y.property.1 y'.property.1 fun e ↦ hne (Subtype.ext e)
    have hy := (key y).choose_spec.2
    have hy' := (key y').choose_spec.2
    have hc : (key y).choose = (key y').choose := congrArg Subtype.val h
    rw [hc] at hy
    exact disjoint_left.1 hd hy hy'
  have hsub : ¬ cand Mo p ⊆ X1 ∪ X2 := fun h ↦
    ((Cardinal.mk_le_mk_of_subset h).trans (Cardinal.mk_union_le _ _)).not_gt
      (by rw [mk_cand]; exact Cardinal.add_lt_of_lt hκ0 h1 h2)
  obtain ⟨y, hy, hy'⟩ := not_subset.1 hsub
  refine ⟨y, hy, fun q h ↦ ⟨fun e ↦ hy' (Or.inl ⟨⟨q, h⟩, e⟩), ?_⟩⟩
  have hdis : Disjoint F (newSt Mo p.val y) := by
    by_contra hc
    exact hy' (Or.inr ⟨hy, hc⟩)
  exact hdis.mono_left (subset_iUnion (fun q : P ↦ newSt Mo q.val.val
    (prev q.val q.property)) ⟨q, h⟩)

/-- One step of the recursion choosing the points `xs p`. -/
def stepX (hκ : ℵ₁ ≤ κ) (p : VP Mo) (prev : ∀ q : VP Mo, enc Mo hκ q < enc Mo hκ p → Pt κ) :
    Pt κ :=
  (exists_step Mo hκ p prev).choose

/-- The points chosen for the admissible parameters (the points `x_j` of Proposition 3.1). -/
def xs (hκ : ℵ₁ ≤ κ) : VP Mo → Pt κ :=
  (InvImage.wf (enc Mo hκ) wellFounded_lt).fix (stepX Mo hκ)

theorem xs_eq (hκ : ℵ₁ ≤ κ) (p : VP Mo) :
    xs Mo hκ p = stepX Mo hκ p (fun q _ ↦ xs Mo hκ q) :=
  WellFounded.fix_eq _ _ _

theorem xs_spec (hκ : ℵ₁ ≤ κ) (p : VP Mo) :
    xs Mo hκ p ∈ cand Mo p ∧ ∀ q, enc Mo hκ q < enc Mo hκ p → xs Mo hκ q ≠ xs Mo hκ p ∧
      Disjoint (newSt Mo q.val (xs Mo hκ q)) (newSt Mo p.val (xs Mo hκ p)) := by
  rw [xs_eq Mo hκ p]
  exact (exists_step Mo hκ p _).choose_spec

theorem xs_mem (hκ : ℵ₁ ≤ κ) (p : VP Mo) : xs Mo hκ p ∈ cand Mo p := (xs_spec Mo hκ p).1

theorem xs_ne_and_disjoint (hκ : ℵ₁ ≤ κ) {p q : VP Mo} (hpq : p ≠ q) :
    xs Mo hκ p ≠ xs Mo hκ q ∧
      Disjoint (newSt Mo p.val (xs Mo hκ p)) (newSt Mo q.val (xs Mo hκ q)) := by
  have hne : enc Mo hκ p ≠ enc Mo hκ q := fun h ↦ hpq ((enc Mo hκ).injective h)
  rcases hne.lt_or_gt with h | h
  · exact (xs_spec Mo hκ q).2 p h
  · obtain ⟨h1, h2⟩ := (xs_spec Mo hκ p).2 q h
    exact ⟨h1.symm, h2.symm⟩

theorem xs_injective (hκ : ℵ₁ ≤ κ) : Function.Injective (xs Mo hκ) := fun p q h ↦ by
  by_contra hpq
  exact (xs_ne_and_disjoint Mo hκ hpq).1 h

theorem cand_subset (p : VP Mo) : cand Mo p ⊆ cyl Mo.NC := by
  rintro _ ⟨δ, hδ, rfl⟩
  exact ⟨Mo.no3 p.val p.property.1 p.property.2 hδ, mem_univ _⟩

/-! ## The control triple -/

open Classical in
/-- The function `u` of Proposition 3.1. -/
def uFun (hκ : ℵ₁ ≤ κ) (y : Pt κ) : Set (Item κ) :=
  if h : ∃ p, xs Mo hκ p = y then ↑(items S Mo.MI Mo.NC h.choose.val.γ y) else ∅

theorem uFun_xs (hκ : ℵ₁ ≤ κ) (p : VP Mo) :
    uFun Mo hκ (xs Mo hκ p) = ↑(items S Mo.MI Mo.NC p.val.γ (xs Mo hκ p)) := by
  have h : ∃ q, xs Mo hκ q = xs Mo hκ p := ⟨p, rfl⟩
  rw [uFun, dite_eq_left_of_eq_true (eq_true h), xs_injective Mo hκ h.choose_spec]

theorem uFun_of_not (hκ : ℵ₁ ≤ κ) {y : Pt κ} (h : ¬ ∃ p, xs Mo hκ p = y) : uFun Mo hκ y = ∅ := by
  rw [uFun, dite_eq_right_of_eq_false (eq_false h)]

/-- The stages `R`: stages of `MI` used by a neighbourhood of a point of `A`. -/
def R : Set (Stage κ) := {ξ | ξ ∈ Mo.MI ∧ ∃ x ∈ cyl Mo.NC, ∃ γ, ξ ∈ (S.d γ x).t1}

/-- The set `D`: the traces on `A` of the covers requested at the stages of `R`. -/
def Dset : Set (Cover κ) := (fun ξ ↦ traceCover Mo.NC (reqCover ξ)) '' R Mo

/-- The control triple `(A, D, u)` of Proposition 3.1. -/
def ctrlT (hκ : ℵ₁ ≤ κ) : CtrlData κ := ⟨Mo.NC, Dset Mo, uFun Mo hκ⟩

theorem served_of_R {ξ : Stage κ} (h : ξ ∈ R Mo) : Served ξ := by
  obtain ⟨-, x, -, γ, hγ⟩ := h
  exact (S.valid γ x).t1_served ξ hγ

theorem isCoverOf_trace {ξ : Stage κ} (h : Served ξ) :
    IsCoverOf (cyl Mo.NC) (traceCover Mo.NC (reqCover ξ)) := by
  obtain ⟨c, hc, hcov, -⟩ := (served_iff ξ).1 h
  rw [reqCover_of_req hc]
  refine ⟨inter_subset_right, inter_subset_right, ?_⟩
  simp only [traceCover]
  rw [← union_inter_distrib_right, hcov, univ_inter]

theorem kernel_uFun (hκ : ℵ₁ ≤ κ) {y : Pt κ} {k : Request κ}
    (hk : k ∈ (ctrlT Mo hκ).u0 y) :
    ∃ p : VP Mo, y = xs Mo hκ p ∧ ∃ ξ ∈ newSt Mo p.val y, k = reqTrace Mo.NC (req κ ξ) := by
  by_cases h : ∃ p, xs Mo hκ p = y
  · obtain ⟨p, rfl⟩ := h
    have hk' : k ∈ Item.kernel '' (↑(items S Mo.MI Mo.NC p.val.γ (xs Mo hκ p)) :
        Set (Item κ)) := by
      have := hk
      simp only [CtrlData.u0, ctrlT, uFun_xs] at this
      exact this
    obtain ⟨ξ, hξ, hM, rfl⟩ := kernel_items hk'
    exact ⟨p, rfl, ξ, ⟨hξ, hM⟩, rfl⟩
  · have := hk
    simp only [CtrlData.u0, ctrlT, uFun_of_not Mo hκ h, image_empty] at this
    exact absurd this (notMem_empty _)

theorem newSt_subset_NI (hκ : ℵ₁ ≤ κ) (p : VP Mo) :
    newSt Mo p.val (xs Mo hκ p) ⊆ Mo.NI := fun _ hξ ↦
  Mo.no1 _ (cand_subset Mo p (xs_mem Mo hκ p)).1 _ _ (by
    have := hξ.1
    rwa [← Prod.mk.eta (p := xs Mo hκ p)] at this)

theorem good_of_newSt {p : Param κ} {y : Pt κ} {ξ : Stage κ} (h : ξ ∈ newSt Mo p y) : Good ξ :=
  good_of_stg h.1

/-- **Proposition 3.1** (Balogh): the control triple built from the closure sets satisfies
(C1)–(C5). -/
theorem valid_ctrlT (hκ : ℵ₁ ≤ κ) : (ctrlT Mo hκ).Valid where
  card_A0 := Mo.card_NC
  card_D := Cardinal.mk_image_le.trans ((Cardinal.mk_le_mk_of_subset
    fun ξ (h : ξ ∈ R Mo) ↦ h.1).trans Mo.card_MI)
  D_cover := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact isCoverOf_trace Mo (served_of_R Mo hξ)
  u_supp := by
    intro x hx
    by_contra hne
    by_cases h : ∃ p, xs Mo hκ p = x
    · obtain ⟨p, rfl⟩ := h
      exact hx (cand_subset Mo p (xs_mem Mo hκ p))
    · exact hne (uFun_of_not Mo hκ h)
  u_finite := by
    intro x
    change (uFun Mo hκ x).Finite
    by_cases h : ∃ p, xs Mo hκ p = x
    · obtain ⟨p, rfl⟩ := h
      rw [uFun_xs]
      exact Finset.finite_toSet _
    · rw [uFun_of_not Mo hκ h]
      exact finite_empty
  item_cover := by
    intro x c hc
    change Sum.inl c ∈ uFun Mo hκ x at hc
    by_cases h : ∃ p, xs Mo hκ p = x
    · obtain ⟨p, rfl⟩ := h
      rw [uFun_xs] at hc
      classical
      simp only [items, Finset.coe_union, Finset.coe_image, Finset.coe_filter, mem_union,
        mem_image, mem_ofPred_eq, Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
        or_false] at hc
      obtain ⟨ξ, ⟨hξ, -⟩, rfl⟩ := hc
      exact isCoverOf_trace Mo ((S.valid _ _).t1_served ξ hξ)
    · rw [uFun_of_not Mo hκ h] at hc
      exact absurd hc (notMem_empty _)
  item_cols := by
    intro x E n hE
    change Sum.inr (E, n) ∈ uFun Mo hκ x at hE
    by_cases h : ∃ p, xs Mo hκ p = x
    · obtain ⟨p, rfl⟩ := h
      rw [uFun_xs] at hE
      classical
      simp only [items, Finset.coe_union, Finset.coe_image, Finset.coe_filter, mem_union,
        mem_image, mem_ofPred_eq, reduceCtorEq, and_false, exists_false, false_or,
        Sum.inr.injEq, Prod.mk.injEq] at hE
      obtain ⟨q, -, rfl, -⟩ := hE
      exact inter_subset_right
    · rw [uFun_of_not Mo hκ h] at hE
      exact absurd hE (notMem_empty _)
  u0_disjoint := by
    intro x y hxy
    refine disjoint_left.2 fun k hkx hky ↦ ?_
    obtain ⟨p, rfl, ξ, hξ, rfl⟩ := kernel_uFun Mo hκ hkx
    obtain ⟨q, rfl, η, hη, he⟩ := kernel_uFun Mo hκ hky
    have hpq : p ≠ q := fun h ↦ hxy (by rw [h])
    have := good_inj Mo hκ (newSt_subset_NI Mo hκ p hξ) (newSt_subset_NI Mo hκ q hη)
      (good_of_newSt Mo hξ) (good_of_newSt Mo hη) (xs Mo hκ p).1 he
    subst this
    exact disjoint_left.1 (xs_ne_and_disjoint Mo hκ hpq).2 hξ hη
  u0_disjoint_D := by
    intro x
    refine disjoint_left.2 fun k hkx hkD ↦ ?_
    obtain ⟨p, rfl, ξ, hξ, rfl⟩ := kernel_uFun Mo hκ hkx
    obtain ⟨_, ⟨η, hη, rfl⟩, he⟩ := hkD
    have hser := served_of_R Mo hη
    obtain ⟨c, hc, -⟩ := (served_iff η).1 hser
    have he' : reqTrace Mo.NC (req κ ξ) = reqTrace Mo.NC (req κ η) := by
      rw [← he, hc]
      change Sum.inr (traceCover Mo.NC (reqCover η)) = _
      rw [reqCover_of_req hc]
      rfl
    have := good_inj Mo hκ (newSt_subset_NI Mo hκ p hξ) (Mo.MI_sub hη.1) (good_of_newSt Mo hξ)
      (Or.inl hser) (xs Mo hκ p).1 he'
    exact hξ.2 (this ▸ hη.1)

end MainArg

end TopologyByExample.Morita.Balogh
