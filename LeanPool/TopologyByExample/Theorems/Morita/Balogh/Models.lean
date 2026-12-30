/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Basic
public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.ChoiceDefs
public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.KappaClosure

/-!
# Balogh's spaces: the closure sets replacing elementary submodels

In §3 of Z. Balogh, *Nonshrinking open covers and K. Morita's duality conjectures*, Topology
Appl. 115 (2001) 333–341, the proof that the cover by the sets `W_{μ_γ}`, `X \ Z_γ` has no closed
shrinking passes to two elementary submodels `M ∈ N` of size `κ`. We replace them by explicit
sets of size `κ` of stages and columns, closed under the operations that the argument actually
uses (`exists_kappa_closed`). This replacement is our device; the argument itself is Balogh's.

* `stg S γ y`: the stages used by the `γ`th neighbourhood datum of `y`.
* `Param κ`: the parameters `(γ, μ, r¹, r², f¹, T)` of the reflection argument of Balogh's
  Lemma 3.2, the formula `phi`, the families `psi` and a fixed maximal family `bigE S p`, chosen
  once by Zorn's lemma.
* `E1 S MI p`, `kset S MI p`: the members of `bigE S p` whose new stages avoid `MI`, and a fixed
  subset of size `κ` of them.
* `traceWit ξ η`: a column on which the requests at `ξ` and `η` differ.
* `Models S`: the four sets `MI`, `MC` (stages and columns of `M`) and `NI`, `NC` (of `N`) with
  the closure properties recorded in its fields, and `exists_models`.

## References

* Z. Balogh, Nonshrinking open covers and K. Morita's duality conjectures, Topology Appl. 115
  (2001) 333–341, §3.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set
open scoped Cardinal

namespace TopologyByExample.Morita.Balogh

namespace MainArg

variable {κ : Cardinal.{0}} {ξs : Kap κ → Stage κ} (S : NbhdSystem κ ξs)

theorem mk_finite_le (hκ : ℵ₀ ≤ κ) {α : Type} {s : Set α} (hs : s.Finite) : #s ≤ κ :=
  hs.mk_lt_aleph0.le.trans hκ

theorem mk_kap : #(Kap κ) = κ := Cardinal.mk_ord_toType κ

/-! ## Stages used by a neighbourhood datum -/

open Classical in
/-- The stages used by the `γ`th neighbourhood datum of `y`: those of `t¹` and of `t²`. -/
def stg (γ : Kap κ) (y : Pt κ) : Finset (Stage κ) :=
  (S.d γ y).t1 ∪ (S.d γ y).t2.image Prod.fst

theorem mem_stg {γ : Kap κ} {y : Pt κ} {ξ : Stage κ} :
    ξ ∈ stg S γ y ↔ ξ ∈ (S.d γ y).t1 ∨ ∃ n, (ξ, n) ∈ (S.d γ y).t2 := by
  classical
  simp [stg]

theorem mem_stg_of_t1 {γ : Kap κ} {y : Pt κ} {ξ : Stage κ} (h : ξ ∈ (S.d γ y).t1) :
    ξ ∈ stg S γ y := (mem_stg S).2 (Or.inl h)

theorem mem_stg_of_t2 {γ : Kap κ} {y : Pt κ} {q : Stage κ × ℕ} (h : q ∈ (S.d γ y).t2) :
    q.1 ∈ stg S γ y := (mem_stg S).2 (Or.inr ⟨q.2, h⟩)

/-! ## Parameters of the reflection argument -/

variable (κ) in
/-- A parameter `(γ, μ, r¹, r², f¹, T)` of the reflection argument (Balogh's Lemma 3.2): `f¹` is
the set of stages of `r¹` at which the side is `true`. -/
structure Param where
  /-- The index of the neighbourhood. -/
  γ : Kap κ
  /-- The height. -/
  μ : Omega1
  /-- The stages `r¹`. -/
  r1 : Finset (Stage κ)
  /-- The stages `r²`. -/
  r2 : Finset (Stage κ)
  /-- The stages of `r¹` with side `true`. -/
  f1 : Finset (Stage κ)
  /-- The pairs `T`. -/
  T : Finset (Stage κ × ℕ)

namespace Param

open Classical in
/-- The stages occurring in a parameter. -/
def stagesF (p : Param κ) : Finset (Stage κ) := p.r1 ∪ p.r2 ∪ p.f1 ∪ p.T.image Prod.fst

/-- The stages occurring in a parameter, as a set. -/
def stages (p : Param κ) : Set (Stage κ) := ↑p.stagesF

theorem mem_stages {p : Param κ} {ξ : Stage κ} :
    ξ ∈ p.stages ↔ ξ ∈ p.r1 ∨ ξ ∈ p.r2 ∨ ξ ∈ p.f1 ∨ ∃ n, (ξ, n) ∈ p.T := by
  classical
  simp [stages, stagesF]

/-- The stages `r⁰ = r¹ ∪ r²`. -/
def r0 (p : Param κ) : Set (Stage κ) := ↑p.r1 ∪ ↑p.r2

end Param

/-- The formula `φ` of Lemma 3.2 for the column `δ`. -/
def phi (p : Param κ) (δ : Col κ) : Prop :=
  (∀ ξ ∈ p.r1, ξ ∈ (S.d p.γ (δ, p.μ)).t1 ∧ (sideAt ξ (δ, p.μ) = true ↔ ξ ∈ p.f1)) ∧
    ∀ q : Stage κ × ℕ, q.1 ∈ p.r2 → (q ∈ (S.d p.γ (δ, p.μ)).t2 ↔ q ∈ p.T)

/-- The new stages `t⁰_γ(⟨δ, μ⟩) \ r⁰` of the column `δ`. -/
def off (p : Param κ) (δ : Col κ) : Set (Stage κ) := ↑(stg S p.γ (δ, p.μ)) \ p.r0

/-- The property `ψ` of Lemma 3.2: `φ` for every member, and pairwise disjoint new stages. -/
def psi (p : Param κ) (E : Set (Col κ)) : Prop :=
  (∀ δ ∈ E, phi S p δ) ∧ E.Pairwise fun δ δ' ↦ Disjoint (off S p δ) (off S p δ')

theorem exists_maximal_psi (p : Param κ) : ∃ E, Maximal (· ∈ {E | psi S p E}) E := by
  refine zorn_subset _ fun c hc hch ↦ ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
  · rintro δ ⟨s, hs, hδ⟩
    exact (hc hs).1 δ hδ
  · rintro δ ⟨s, hs, hδ⟩ δ' ⟨s', hs', hδ'⟩ hne
    rcases hch.total hs hs' with h | h
    · exact (hc hs').2 (h hδ) hδ' hne
    · exact (hc hs).2 hδ (h hδ') hne

/-- The maximal family `E_p` of Lemma 3.2, fixed once and for all. -/
def bigE (p : Param κ) : Set (Col κ) := (exists_maximal_psi S p).choose

theorem bigE_maximal (p : Param κ) : Maximal (· ∈ {E | psi S p E}) (bigE S p) :=
  (exists_maximal_psi S p).choose_spec

theorem psi_bigE (p : Param κ) : psi S p (bigE S p) := (bigE_maximal S p).1

theorem mem_bigE_of_psi {p : Param κ} {β : Col κ} (h : psi S p (insert β (bigE S p))) :
    β ∈ bigE S p :=
  (bigE_maximal S p).2 h (subset_insert _ _) (mem_insert β _)

/-- The members of `E_p` whose new stages avoid `MI` (the set `E₁` of Lemma 3.2). -/
def E1 (MI : Set (Stage κ)) (p : Param κ) : Set (Col κ) :=
  {δ ∈ bigE S p | Disjoint (off S p δ) MI}

open Classical in
/-- A fixed subset of `E₁` of size `κ`, when there is one. -/
def kset (MI : Set (Stage κ)) (p : Param κ) : Set (Col κ) :=
  if h : κ ≤ #(E1 S MI p) then (Cardinal.le_mk_iff_exists_subset.1 h).choose else ∅

theorem kset_subset (MI : Set (Stage κ)) (p : Param κ) : kset S MI p ⊆ E1 S MI p := by
  unfold kset
  split_ifs with h
  · exact (Cardinal.le_mk_iff_exists_subset.1 h).choose_spec.1
  · exact empty_subset _

theorem mk_kset {MI : Set (Stage κ)} {p : Param κ} (h : κ ≤ #(E1 S MI p)) :
    #(kset S MI p) = κ := by
  unfold kset
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (Cardinal.le_mk_iff_exists_subset.1 h).choose_spec.2

/-! ## Counting parameters -/

theorem mk_finset_prod_le (hκ : ℵ₀ ≤ κ) {s : Set (Stage κ)} (hs : #s ≤ κ) :
    #{F : Finset (Stage κ × ℕ) // (F : Set (Stage κ × ℕ)) ⊆ s ×ˢ univ} ≤ κ := by
  refine mk_finset_subset_le hκ ?_
  rw [Cardinal.mk_congr (Equiv.Set.prod s univ), Cardinal.mk_prod, Cardinal.lift_id,
    Cardinal.lift_id]
  exact Cardinal.mul_le_of_le hκ hs ((Cardinal.mk_le_aleph0).trans hκ)

/-- There are at most `κ` parameters whose stages lie in a set of size at most `κ`. -/
theorem mk_paramsOver_le (hκ : ℵ₁ ≤ κ) {s : Set (Stage κ)} (hs : #s ≤ κ) :
    #{p : Param κ // p.stages ⊆ s} ≤ κ := by
  have hκ0 : ℵ₀ ≤ κ := aleph0_le_of_aleph_one_le hκ
  let FS := {F : Finset (Stage κ) // (F : Set (Stage κ)) ⊆ s}
  let FT := {F : Finset (Stage κ × ℕ) // (F : Set (Stage κ × ℕ)) ⊆ s ×ˢ univ}
  have hsub : ∀ p : {p : Param κ // p.stages ⊆ s}, ∀ ξ, ξ ∈ p.val.stages → ξ ∈ s :=
    fun p ξ h ↦ p.property h
  let g : {p : Param κ // p.stages ⊆ s} → Kap κ × Omega1 × FS × FS × FS × FT := fun p ↦
    (p.val.γ, p.val.μ,
      ⟨p.val.r1, fun ξ h ↦ hsub p ξ (Param.mem_stages.2 (Or.inl h))⟩,
      ⟨p.val.r2, fun ξ h ↦ hsub p ξ (Param.mem_stages.2 (Or.inr (Or.inl h)))⟩,
      ⟨p.val.f1, fun ξ h ↦ hsub p ξ (Param.mem_stages.2 (Or.inr (Or.inr (Or.inl h))))⟩,
      ⟨p.val.T, fun q h ↦ ⟨hsub p q.1 (Param.mem_stages.2 (Or.inr (Or.inr (Or.inr
        ⟨q.2, h⟩)))), mem_univ _⟩⟩)
  have hg : Function.Injective g := by
    rintro ⟨⟨γ, μ, r1, r2, f1, T⟩, _⟩ ⟨⟨γ', μ', r1', r2', f1', T'⟩, _⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h1, h2, h3, h4⟩ := h
    cases h1; cases h2; cases h3; cases h4
    rfl
  refine (Cardinal.mk_le_of_injective hg).trans ?_
  have hFS : #FS ≤ κ := mk_finset_subset_le hκ0 hs
  have hFT : #FT ≤ κ := mk_finset_prod_le hκ0 hs
  have hΩ : #Omega1 ≤ κ := by rw [mk_omega1]; exact hκ
  simp only [Cardinal.mk_prod, Cardinal.lift_id]
  exact Cardinal.mul_le_of_le hκ0 mk_kap.le (Cardinal.mul_le_of_le hκ0 hΩ
    (Cardinal.mul_le_of_le hκ0 hFS (Cardinal.mul_le_of_le hκ0 hFS
      (Cardinal.mul_le_of_le hκ0 hFS hFT))))

/-! ## Trace witnesses -/

open Classical in
/-- A column on which the requests at `ξ` and `η` have different traces, if there is one. -/
def traceWit (ξ η : Stage κ) : Set (Col κ) :=
  if h : ∃ β, reqTrace {β} (req κ ξ) ≠ reqTrace {β} (req κ η) then {h.choose} else ∅

theorem reqTrace_reqTrace {B A : Set (Col κ)} (h : B ⊆ A) (r : Request κ) :
    reqTrace B (reqTrace A r) = reqTrace B r := by
  rcases r with Y | c
  · simp only [reqTrace, Sum.map_inl, Sum.inl.injEq]
    rw [inter_assoc, inter_eq_right.2 h]
  · simp only [reqTrace, Sum.map_inr, Sum.inr.injEq, traceCover]
    have hc : cyl A ∩ cyl B = (cyl B : Set (Pt κ)) := by
      ext x
      simp only [cyl, mem_inter_iff, mem_prod, mem_univ, and_true]
      exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h h', h'⟩⟩
    rw [inter_assoc, hc, inter_assoc, hc]

theorem exists_reqTrace_ne {r r' : Request κ} (hne : r ≠ r') (β₀ : Col κ) :
    ∃ β, reqTrace {β} r ≠ reqTrace {β} r' := by
  by_contra! h
  apply hne
  rcases r with Y | c <;> rcases r' with Y' | c'
  · congr 1
    ext β
    have := h β
    simp only [reqTrace, Sum.map_inl, Sum.inl.injEq] at this
    constructor
    · intro hβ
      have : β ∈ Y ∩ {β} := ⟨hβ, rfl⟩
      exact (by rwa [‹Y ∩ {β} = Y' ∩ {β}›] at this : β ∈ Y' ∩ {β}).1
    · intro hβ
      have : β ∈ Y' ∩ {β} := ⟨hβ, rfl⟩
      exact (by rwa [← ‹Y ∩ {β} = Y' ∩ {β}›] at this : β ∈ Y ∩ {β}).1
  · simpa [reqTrace] using h β₀
  · simpa [reqTrace] using h β₀
  · have key : ∀ x : Pt κ, (x ∈ c.1 ↔ x ∈ c'.1) ∧ (x ∈ c.2 ↔ x ∈ c'.2) := by
      intro x
      have := h x.1
      simp only [reqTrace, Sum.map_inr, Sum.inr.injEq, traceCover, Prod.mk.injEq] at this
      have hx : x ∈ (cyl {x.1} : Set (Pt κ)) := by simp [cyl]
      constructor
      · constructor
        · intro h1
          have h' : x ∈ c.1 ∩ cyl {x.1} := ⟨h1, hx⟩
          rw [this.1] at h'
          exact h'.1
        · intro h1
          have h' : x ∈ c'.1 ∩ cyl {x.1} := ⟨h1, hx⟩
          rw [← this.1] at h'
          exact h'.1
      · constructor
        · intro h1
          have h' : x ∈ c.2 ∩ cyl {x.1} := ⟨h1, hx⟩
          rw [this.2] at h'
          exact h'.1
        · intro h1
          have h' : x ∈ c'.2 ∩ cyl {x.1} := ⟨h1, hx⟩
          rw [← this.2] at h'
          exact h'.1
    congr 1
    exact Prod.ext (Set.ext fun x ↦ (key x).1) (Set.ext fun x ↦ (key x).2)

/-- **Trace separation.** If the trace witness of `ξ, η` lies in `A0` and the requests at `ξ` and
`η` have the same trace on `A0`, the requests are equal. -/
theorem req_eq_of_reqTrace_eq {ξ η : Stage κ} {A0 : Set (Col κ)} (β₀ : Col κ)
    (hw : traceWit ξ η ⊆ A0) (h : reqTrace A0 (req κ ξ) = reqTrace A0 (req κ η)) :
    req κ ξ = req κ η := by
  classical
  by_contra hne
  have hex := exists_reqTrace_ne hne β₀
  have hmem : hex.choose ∈ A0 := hw (by
    rw [traceWit, dite_eq_left_of_eq_true (eq_true hex)]
    exact mem_singleton _)
  apply hex.choose_spec
  rw [← reqTrace_reqTrace (singleton_subset_iff.2 hmem) (req κ ξ),
    ← reqTrace_reqTrace (singleton_subset_iff.2 hmem) (req κ η), h]

theorem mk_traceWit_le (ξ η : Stage κ) : (traceWit ξ η).Finite := by
  unfold traceWit
  split_ifs
  exacts [finite_singleton _, finite_empty]

/-! ## The models -/

/-- The closure sets replacing Balogh's elementary submodels `M ∈ N`, with the properties used
in the proof. -/
structure Models where
  /-- The stages of `M`. -/
  MI : Set (Stage κ)
  /-- The columns of `M`. -/
  MC : Set (Col κ)
  /-- The stages of `N`. -/
  NI : Set (Stage κ)
  /-- The columns of `N`. -/
  NC : Set (Col κ)
  /-- `M` has at most `κ` stages. -/
  card_MI : #MI ≤ κ
  /-- `N` has exactly `κ` columns. -/
  card_NC : #NC = κ
  /-- The chosen stages `ξs γ` lie in `M`. -/
  xi_mem : ∀ γ, ξs γ ∈ MI
  /-- The stages of `M` are stages of `N`. -/
  MI_sub : MI ⊆ NI
  /-- The columns of `M` are columns of `N`. -/
  MC_sub : MC ⊆ NC
  /-- The stages used by the neighbourhoods of points over columns of `M` lie in `M`. -/
  mo1 : ∀ δ ∈ MC, ∀ γ μ, ↑(stg S γ (δ, μ)) ⊆ MI
  /-- A maximal family `bigE S p` with parameters in `M` and at most `κ` members lies in `M`. -/
  mo2 : ∀ p : Param κ, p.stages ⊆ MI → #(bigE S p) ≤ κ → bigE S p ⊆ MC
  /-- The stages used by the neighbourhoods of points over columns of `N` lie in `N`. -/
  no1 : ∀ δ ∈ NC, ∀ γ μ, ↑(stg S γ (δ, μ)) ⊆ NI
  /-- The removed points of the neighbourhoods over columns of `N` lie over columns of `N`. -/
  no1K : ∀ δ ∈ NC, ∀ γ μ, ∀ y ∈ (S.d γ (δ, μ)).K, y.1 ∈ NC
  /-- For parameters in `M` with at least `κ` members of `E1`, the chosen subset lies in `N`. -/
  no3 : ∀ p : Param κ, p.stages ⊆ MI → κ ≤ #(E1 S MI p) → kset S MI p ⊆ NC
  /-- Trace witnesses of stages of `N` are columns of `N`. -/
  no4 : ∀ ξ ∈ NI, ∀ η ∈ NI, traceWit ξ η ⊆ NC

/-! ### Construction of `M` -/

/-- The closure operation for `mo1` on an element of `Stage ⊕ Col`. -/
def colStg (a : Stage κ ⊕ Col κ) : Set (Stage κ ⊕ Col κ) :=
  Sum.elim (fun _ ↦ ∅) (fun δ ↦ ⋃ (γ : Kap κ) (μ : Omega1), Sum.inl '' ↑(stg S γ (δ, μ))) a

/-- The stages in a finite subset of `Stage ⊕ Col`. -/
def leftOf (F : Finset (Stage κ ⊕ Col κ)) : Set (Stage κ) :=
  Sum.inl ⁻¹' (F : Set (Stage κ ⊕ Col κ))

open Classical in
/-- `E_p` if it is small, otherwise empty. -/
def smallE (p : Param κ) : Set (Col κ) := if #(bigE S p) ≤ κ then bigE S p else ∅

/-- The operation closing `M` (for the fields `mo1` and `mo2`). -/
def opM (_ : Unit) (F : Finset (Stage κ ⊕ Col κ)) : Set (Stage κ ⊕ Col κ) :=
  (⋃ a : (F : Set (Stage κ ⊕ Col κ)), colStg S a) ∪
    Sum.inr '' ⋃ p : {p : Param κ // p.stages ⊆ leftOf F}, smallE S p

theorem mk_colStg_le (hκ : ℵ₁ ≤ κ) (a : Stage κ ⊕ Col κ) : #(colStg S a) ≤ κ := by
  have hκ0 : ℵ₀ ≤ κ := aleph0_le_of_aleph_one_le hκ
  rcases a with ξ | δ
  · simp [colStg]
  · simp only [colStg, Sum.elim_inr]
    refine mk_iUnion_le_of_le hκ0 _ mk_kap.le fun γ ↦ ?_
    refine mk_iUnion_le_of_le hκ0 _ (by rw [mk_omega1]; exact hκ) fun μ ↦ ?_
    exact mk_finite_le hκ0 ((Finset.finite_toSet _).image _)

theorem mk_opM_le (hκ : ℵ₁ ≤ κ) (F : Finset (Stage κ ⊕ Col κ)) : #(opM S () F) ≤ κ := by
  have hκ0 : ℵ₀ ≤ κ := aleph0_le_of_aleph_one_le hκ
  have h1 : #(⋃ a : (F : Set (Stage κ ⊕ Col κ)), colStg S a) ≤ κ :=
    mk_iUnion_le_of_le hκ0 _ (mk_finite_le hκ0 F.finite_toSet) fun a ↦ mk_colStg_le S hκ a
  have hl : #(leftOf F) ≤ κ :=
    mk_finite_le hκ0 (F.finite_toSet.preimage Sum.inl_injective.injOn)
  have h2 : #(⋃ p : {p : Param κ // p.stages ⊆ leftOf F}, smallE S p.val) ≤ κ := by
    refine mk_iUnion_le_of_le hκ0 _ (mk_paramsOver_le hκ hl) fun p ↦ ?_
    unfold smallE
    split_ifs with h
    exacts [h, by simp]
  exact (Cardinal.mk_union_le _ _).trans ((add_le_add h1 (Cardinal.mk_image_le.trans h2)).trans
    (Cardinal.add_eq_self hκ0).le)

theorem exists_M (hκ : ℵ₁ ≤ κ) : ∃ M : Set (Stage κ ⊕ Col κ),
    Sum.inl '' range ξs ⊆ M ∧ #M ≤ κ ∧
      ∀ F : Finset (Stage κ ⊕ Col κ), (F : Set (Stage κ ⊕ Col κ)) ⊆ M → opM S () F ⊆ M := by
  have hκ0 : ℵ₀ ≤ κ := aleph0_le_of_aleph_one_le hκ
  obtain ⟨M, h1, h2, h3⟩ := exists_kappa_closed hκ0 (opM S) (by simpa using hκ0.trans' (by simp))
    (fun _ F ↦ mk_opM_le S hκ F) (S := Sum.inl '' range ξs)
    (Cardinal.mk_image_le.trans (Cardinal.mk_range_le.trans mk_kap.le))
  exact ⟨M, h1, h2, fun F hF ↦ h3 () F hF⟩

/-! ### Construction of `N` -/

/-- The closure operation for `no1` and `no1K` on an element of `Stage ⊕ Col`: stages and
removed columns. -/
def colStgK (a : Stage κ ⊕ Col κ) : Set (Stage κ ⊕ Col κ) :=
  Sum.elim (fun _ ↦ ∅) (fun δ ↦ ⋃ (γ : Kap κ) (μ : Omega1), (Sum.inl '' ↑(stg S γ (δ, μ)) ∪
    Sum.inr '' (Prod.fst '' ((S.d γ (δ, μ)).K : Set (Pt κ))))) a

/-- The closure operation for `no4` on two elements of `Stage ⊕ Col`. -/
def witOf : Stage κ ⊕ Col κ → Stage κ ⊕ Col κ → Set (Stage κ ⊕ Col κ)
  | .inl ξ, .inl η => Sum.inr '' traceWit ξ η
  | _, _ => ∅

/-- The operation closing `N` (for the fields `no1`, `no1K` and `no4`). -/
def opN (_ : Unit) (F : Finset (Stage κ ⊕ Col κ)) : Set (Stage κ ⊕ Col κ) :=
  (⋃ a : (F : Set (Stage κ ⊕ Col κ)), colStgK S a) ∪
    ⋃ (a : (F : Set (Stage κ ⊕ Col κ))) (b : (F : Set (Stage κ ⊕ Col κ))), witOf a b

theorem mk_colStgK_le (hκ : ℵ₁ ≤ κ) (a : Stage κ ⊕ Col κ) : #(colStgK S a) ≤ κ := by
  have hκ0 : ℵ₀ ≤ κ := aleph0_le_of_aleph_one_le hκ
  rcases a with ξ | δ
  · simp [colStgK]
  · simp only [colStgK, Sum.elim_inr]
    refine mk_iUnion_le_of_le hκ0 _ mk_kap.le fun γ ↦ ?_
    refine mk_iUnion_le_of_le hκ0 _ (by rw [mk_omega1]; exact hκ) fun μ ↦ ?_
    exact mk_finite_le hκ0 (((Finset.finite_toSet _).image _).union
      (((Finset.finite_toSet _).image _).image _))

theorem finite_witOf (a b : Stage κ ⊕ Col κ) : (witOf a b).Finite := by
  rcases a with ξ | δ <;> rcases b with η | ε
  · exact (mk_traceWit_le ξ η).image _
  all_goals exact finite_empty

theorem mk_opN_le (hκ : ℵ₁ ≤ κ) (F : Finset (Stage κ ⊕ Col κ)) : #(opN S () F) ≤ κ := by
  have hκ0 : ℵ₀ ≤ κ := aleph0_le_of_aleph_one_le hκ
  have hF := mk_finite_le hκ0 F.finite_toSet
  refine (Cardinal.mk_union_le _ _).trans ?_
  refine (add_le_add (mk_iUnion_le_of_le hκ0 _ hF fun a ↦ mk_colStgK_le S hκ a)
    (mk_iUnion_le_of_le hκ0 _ hF fun a ↦ mk_iUnion_le_of_le hκ0 _ hF fun b ↦
      mk_finite_le hκ0 (finite_witOf (κ := κ) a.val b.val))).trans ?_
  exact (Cardinal.add_eq_self hκ0).le

theorem exists_bigCols : ∃ s : Set (Col κ), #s = κ :=
  (Cardinal.le_mk_iff_exists_subset.1
    (by rw [Cardinal.mk_univ, mk_col]; exact (Cardinal.cantor κ).le)).imp fun _ h ↦ h.2

/-- The seed of `N`: `M`, a fixed set of `κ` columns, and the sets `kset` over `M`. -/
def seedN (M : Set (Stage κ ⊕ Col κ)) : Set (Stage κ ⊕ Col κ) :=
  M ∪ Sum.inr '' exists_bigCols.choose ∪
    Sum.inr '' ⋃ p : {p : Param κ // p.stages ⊆ Sum.inl ⁻¹' M}, kset S (Sum.inl ⁻¹' M) p

theorem mk_seedN_le (hκ : ℵ₁ ≤ κ) {M : Set (Stage κ ⊕ Col κ)} (hM : #M ≤ κ) :
    #(seedN S M) ≤ κ := by
  have hκ0 : ℵ₀ ≤ κ := aleph0_le_of_aleph_one_le hκ
  have hMI : #(Sum.inl ⁻¹' M : Set (Stage κ)) ≤ κ :=
    (Cardinal.mk_preimage_of_injective _ _ Sum.inl_injective).trans hM
  have h1 : #(M ∪ Sum.inr '' exists_bigCols.choose : Set (Stage κ ⊕ Col κ)) ≤ κ :=
    (Cardinal.mk_union_le _ _).trans ((add_le_add hM (Cardinal.mk_image_le.trans
      exists_bigCols.choose_spec.le)).trans (Cardinal.add_eq_self hκ0).le)
  have h2 : #(⋃ p : {p : Param κ // p.stages ⊆ Sum.inl ⁻¹' M},
      kset S (Sum.inl ⁻¹' M) p.val) ≤ κ := by
    refine mk_iUnion_le_of_le hκ0 _ (mk_paramsOver_le hκ hMI) fun p ↦ ?_
    unfold kset
    split_ifs with h
    · exact (Cardinal.le_mk_iff_exists_subset.1 h).choose_spec.2.le
    · simp
  exact (Cardinal.mk_union_le _ _).trans ((add_le_add h1 (Cardinal.mk_image_le.trans h2)).trans
    (Cardinal.add_eq_self hκ0).le)

/-- **The closure sets exist** (our replacement of Balogh's elementary submodels). -/
theorem exists_models (hκ : ℵ₁ ≤ κ) : Nonempty (Models S) := by
  have hκ0 : ℵ₀ ≤ κ := aleph0_le_of_aleph_one_le hκ
  obtain ⟨M, hMs, hMc, hMcl⟩ := exists_M S hκ
  obtain ⟨N, hNs, hNc, hNcl⟩ := exists_kappa_closed hκ0 (opN S)
    (by simpa using hκ0.trans' (by simp)) (fun _ F ↦ mk_opN_le S hκ F) (mk_seedN_le S hκ hMc)
  have hMN : M ⊆ N := fun a ha ↦ hNs (Or.inl (Or.inl ha))
  have hpre : ∀ (s : Set (Stage κ ⊕ Col κ)), #(Sum.inr ⁻¹' s : Set (Col κ)) ≤ #s :=
    fun s ↦ Cardinal.mk_preimage_of_injective _ _ Sum.inr_injective
  -- membership in `opM`/`opN` of singletons
  have hM1 : ∀ δ, Sum.inr δ ∈ M → ∀ γ μ, ∀ ξ ∈ stg S γ (δ, μ), Sum.inl ξ ∈ M := by
    intro δ hδ γ μ ξ hξ
    refine hMcl {Sum.inr δ} (by simpa using hδ) (Or.inl ?_)
    refine mem_iUnion.2 ⟨⟨Sum.inr δ, by simp⟩, ?_⟩
    simp only [colStg, Sum.elim_inr, mem_iUnion]
    exact ⟨γ, μ, ξ, hξ, rfl⟩
  have hN1 : ∀ δ, Sum.inr δ ∈ N → ∀ a ∈ colStgK S (Sum.inr δ), a ∈ N := by
    intro δ hδ a ha
    exact hNcl () {Sum.inr δ} (by simpa using hδ) (Or.inl (mem_iUnion.2
      ⟨⟨Sum.inr δ, by simp⟩, ha⟩))
  refine ⟨⟨Sum.inl ⁻¹' M, Sum.inr ⁻¹' M, Sum.inl ⁻¹' N, Sum.inr ⁻¹' N,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (Cardinal.mk_preimage_of_injective _ _ Sum.inl_injective).trans hMc
  · refine le_antisymm ((hpre N).trans hNc) ?_
    refine (exists_bigCols (κ := κ)).choose_spec.symm.le.trans ?_
    exact Cardinal.mk_le_mk_of_subset fun β hβ ↦ hNs (Or.inl (Or.inr ⟨β, hβ, rfl⟩))
  · exact fun γ ↦ hMs ⟨ξs γ, ⟨γ, rfl⟩, rfl⟩
  · exact fun ξ h ↦ hMN h
  · exact fun δ h ↦ hMN h
  · exact fun δ hδ γ μ ξ hξ ↦ hM1 δ hδ γ μ ξ hξ
  · intro p hp hsmall
    classical
    have hF : ((p.stagesF.image Sum.inl : Finset (Stage κ ⊕ Col κ)) : Set (Stage κ ⊕ Col κ)) ⊆
        M := by
      intro a ha
      simp only [Finset.coe_image, mem_image] at ha
      obtain ⟨ξ, hξ, rfl⟩ := ha
      exact hp hξ
    intro δ hδ
    refine hMcl _ hF (Or.inr ⟨δ, mem_iUnion.2 ⟨⟨p, fun ξ hξ ↦ ?_⟩, ?_⟩, rfl⟩)
    · simp only [leftOf, mem_preimage, Finset.coe_image, mem_image]
      exact ⟨ξ, hξ, rfl⟩
    · simp only [smallE]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hsmall)]
      exact hδ
  · intro δ hδ γ μ ξ hξ
    exact hN1 δ hδ _ (by
      simp only [colStgK, Sum.elim_inr, mem_iUnion]
      exact ⟨γ, μ, Or.inl ⟨ξ, hξ, rfl⟩⟩)
  · intro δ hδ γ μ y hy
    exact hN1 δ hδ _ (by
      simp only [colStgK, Sum.elim_inr, mem_iUnion]
      exact ⟨γ, μ, Or.inr ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩⟩)
  · intro p hp _ β hβ
    exact hNs (Or.inr ⟨β, mem_iUnion.2 ⟨⟨p, hp⟩, hβ⟩, rfl⟩)
  · intro ξ hξ η hη β hβ
    classical
    refine hNcl () {Sum.inl ξ, Sum.inl η} ?_ (Or.inr (mem_iUnion.2 ⟨⟨Sum.inl ξ, by simp⟩,
      mem_iUnion.2 ⟨⟨Sum.inl η, by simp⟩, ⟨β, hβ, rfl⟩⟩⟩))
    intro a ha
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    exacts [hξ, hη]

end MainArg

end TopologyByExample.Morita.Balogh
