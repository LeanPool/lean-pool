/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.ChibaPrzymusinskiRudin.Prop1BaseDefs
public import LeanPool.TopologyByExample.Theorems.NagataSmirnov

/-!
# A σ-locally finite base from the data of Proposition 1 of Chiba–Przymusiński–Rudin

This file carries out the base construction in the proof of Proposition 1 of K. Chiba,
T. C. Przymusiński and M. E. Rudin, *Normality of product spaces and Morita's conjectures*,
Topology Appl. 22 (1986), 19–32, from the abstract data `CprBaseData Y S` of `Prop1BaseDefs`.
The result: a regular `T₁` paracompact space in which every open set is `F_σ` and which carries
such data is metrizable (`metrizableSpace_of_cprBaseData`).

Fix `i₁, j₁ ∈ ℕ`. A node of the paper's trees is recorded by two lists, `js` of index pairs
`(i, j)` and `ys` of points, both newest first. Its open set `node js ys` is defined by recursion:
the empty node has the whole space; the node obtained by adding the block `(i, j)`, `y` to a node
`S` has the member indexed by `y` of the `j`-th locally finite refinement of the family
`x ↦ U_S ∩ W_{i₁ j₁}(x)`, where `x` ranges over the points of `U_S` outside the sets
`V σ_{i_k y_k}` of the blocks of `S` (the other members of the family are empty). In the paper the
open set of a new block is chosen among the members of that refinement and the point is the index
of the chosen member; here the open set is determined by the point and `j`, so every pair of
lists is a node and no validity predicate is needed (pairs of lists of different lengths get the
empty set).

The base consists of the families `fam (i₁, j₁, js, i', j')`, whose members, indexed by the lists
`ys` and the points `y`, are the members of the `j'`-th refinement at the node `(js, ys)` cut down
by `V σ_{i' y}`. The paper groups the members of all levels with the same index sequence into one
family `L_J`; we keep one family per level, which gives a countable index set as well. Each family
is locally finite, by induction on `js` (property (I) of the paper), and together they form a
base (property (II)): given `p` and a minimal index `σ = σ_{i₁ p}` of `p`, one follows a branch
of the tree along `p`, and property (K) shows that each new point lies in `V σ`; if `σ` is minimal
for the new point we have found a base member between `p` and `V σ`, and otherwise the new point
has a minimal index strictly below `σ` different from all earlier ones, which can happen only
finitely often. The Nagata–Smirnov theorem then gives metrizability.

## Main results

* `TopologyByExample.Morita.CprBaseData.locallyFinite_fam`: property (I).
* `TopologyByExample.Morita.CprBaseData.exists_fam`: property (II).
* `TopologyByExample.Morita.metrizableSpace_of_cprBaseData`.

## References

The construction follows the proof of Proposition 1 in the paper cited above (pp. 25–28), with
the details the paper leaves out supplied by us, and with
the tree bookkeeping reorganised as described above; nothing here is claimed to be new.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.Morita

namespace CprBaseData

variable {Y : Type*} [TopologicalSpace Y] {S : Type*} [Preorder S]
  (D : CprBaseData Y S) (rf : Refiner Y) (i₁ j₁ : ℕ)

/-- The union of the sets `V σ_{i y}` over the blocks `(i, j)`, `y` of a node. -/
noncomputable def blockV : List (ℕ × ℕ) → List Y → Set Y
  | (i, _) :: js, y :: ys => D.V (D.enum y i) ∪ blockV js ys
  | _, _ => ∅

/-- The list of the indices `σ_{i y}` over the blocks `(i, j)`, `y` of a node. -/
noncomputable def blockSig : List (ℕ × ℕ) → List Y → List S
  | (i, _) :: js, y :: ys => D.enum y i :: blockSig js ys
  | _, _ => []

open scoped Classical in
/-- The open set `U` of a node (empty for lists of different lengths). -/
noncomputable def node : List (ℕ × ℕ) → List Y → Set Y
  | [], [] => univ
  | (_, j) :: js, y :: ys => rf.R (fun x ↦ if x ∈ node js ys \ D.blockV js ys then
      node js ys ∩ D.nbhd i₁ j₁ x else ∅) j y
  | _, _ => ∅

open scoped Classical in
/-- The family refined at a node: `x ↦ U ∩ W_{i₁ j₁}(x)` for the points `x` of `U` outside the
sets of the blocks, and empty otherwise. -/
noncomputable def gen (js : List (ℕ × ℕ)) (ys : List Y) (x : Y) : Set Y :=
  if x ∈ D.node rf i₁ j₁ js ys \ D.blockV js ys then D.node rf i₁ j₁ js ys ∩ D.nbhd i₁ j₁ x
  else ∅

theorem node_cons (i j : ℕ) (js : List (ℕ × ℕ)) (y : Y) (ys : List Y) :
    D.node rf i₁ j₁ ((i, j) :: js) (y :: ys) = rf.R (D.gen rf i₁ j₁ js ys) j y := by
  simp only [node]
  rfl

theorem node_nil_cons (y : Y) (ys : List Y) : D.node rf i₁ j₁ [] (y :: ys) = ∅ := by
  simp only [node]

theorem node_cons_nil (b : ℕ × ℕ) (js : List (ℕ × ℕ)) : D.node rf i₁ j₁ (b :: js) [] = ∅ := by
  obtain ⟨i, j⟩ := b
  simp only [node]

theorem blockV_cons (i j : ℕ) (js : List (ℕ × ℕ)) (y : Y) (ys : List Y) :
    D.blockV ((i, j) :: js) (y :: ys) = D.V (D.enum y i) ∪ D.blockV js ys := by
  simp only [blockV]

theorem blockSig_cons (i j : ℕ) (js : List (ℕ × ℕ)) (y : Y) (ys : List Y) :
    D.blockSig ((i, j) :: js) (y :: ys) = D.enum y i :: D.blockSig js ys := by
  simp only [blockSig]

theorem isOpen_node : ∀ (js : List (ℕ × ℕ)) (ys : List Y), IsOpen (D.node rf i₁ j₁ js ys)
  | [], [] => isOpen_univ
  | (i, j) :: js, y :: ys => by rw [node_cons]; exact rf.isOpen _ _ _
  | [], y :: ys => by rw [node_nil_cons]; exact isOpen_empty
  | b :: js, [] => by rw [node_cons_nil]; exact isOpen_empty

theorem mem_gen {js : List (ℕ × ℕ)} {ys : List Y} {x z : Y} :
    z ∈ D.gen rf i₁ j₁ js ys x ↔ x ∈ D.node rf i₁ j₁ js ys \ D.blockV js ys ∧
      z ∈ D.node rf i₁ j₁ js ys ∧ z ∈ D.nbhd i₁ j₁ x := by
  unfold gen
  split_ifs with h <;> simp [h]

theorem isOpen_gen (js : List (ℕ × ℕ)) (ys : List Y) (x : Y) :
    IsOpen (D.gen rf i₁ j₁ js ys x) := by
  unfold gen
  split_ifs
  exacts [(D.isOpen_node rf i₁ j₁ js ys).inter (D.isOpen_nbhd _ _ _), isOpen_empty]

/-- A point of a refinement member at a node: the index lies in the node's open set outside the
sets of the blocks, and the point lies in the node's open set and in `W_{i₁ j₁}` of the index. -/
theorem mem_of_mem_R {js : List (ℕ × ℕ)} {ys : List Y} {j : ℕ} {x z : Y}
    (hz : z ∈ rf.R (D.gen rf i₁ j₁ js ys) j x) :
    x ∈ D.node rf i₁ j₁ js ys \ D.blockV js ys ∧ z ∈ D.node rf i₁ j₁ js ys ∧
      z ∈ D.nbhd i₁ j₁ x :=
  (D.mem_gen rf i₁ j₁).1 (interior_subset (rf.subset _ _ _ hz))

/-- The members of the `j`-th refinement at the nodes with index list `js`, indexed by the point
list of the node and the index point. -/
noncomputable def piece (js : List (ℕ × ℕ)) (j : ℕ) (k : List Y × Y) : Set Y :=
  rf.R (D.gen rf i₁ j₁ js k.1) j k.2

/-- The parent of a node with its last index point. -/
def parent : List Y × Y → List Y × Y
  | ([], y) => ([], y)
  | (z :: ys, _) => (ys, z)

theorem eq_nil_of_nonempty {j : ℕ} {k : List Y × Y} (h : (D.piece rf i₁ j₁ [] j k).Nonempty) :
    k.1 = [] := by
  obtain ⟨ys, y⟩ := k
  cases ys with
  | nil => rfl
  | cons w ys =>
    obtain ⟨z, hz⟩ := h
    have := (D.mem_of_mem_R rf i₁ j₁ hz).2.1
    rw [node_nil_cons] at this
    exact this.elim

theorem eq_cons_of_nonempty {b : ℕ × ℕ} {js : List (ℕ × ℕ)} {j : ℕ} {k : List Y × Y}
    {ys' : List Y} {w : Y} (hk : parent k = (ys', w))
    (h : (D.piece rf i₁ j₁ (b :: js) j k).Nonempty) : k.1 = w :: ys' := by
  obtain ⟨ys, y⟩ := k
  cases ys with
  | nil =>
    obtain ⟨z, hz⟩ := h
    have := (D.mem_of_mem_R rf i₁ j₁ hz).2.1
    rw [node_cons_nil] at this
    exact this.elim
  | cons v ys =>
    simp only [parent, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rfl

/-- **Property (I).** The members of the `j`-th refinement at all nodes with a given index list
form a locally finite family. -/
theorem locallyFinite_piece :
    ∀ (js : List (ℕ × ℕ)) (j : ℕ), LocallyFinite (D.piece rf i₁ j₁ js j)
  | [], j => by
    refine locallyFinite_of_fibres (f := fun _ : Unit ↦ (univ : Set Y))
      (locallyFinite_of_finite _) (fun _ ↦ ()) (fun _ ↦ subset_univ _) fun _ ↦ ?_
    refine ((rf.locallyFinite (D.gen rf i₁ j₁ [] []) j).comp_injective
      (g := fun k : {k : List Y × Y // () = () ∧ (D.piece rf i₁ j₁ [] j k).Nonempty} ↦
        k.val.2) ?_).subset ?_
    · rintro ⟨⟨ys, y⟩, -, h⟩ ⟨⟨ys', y'⟩, -, h'⟩ (hy : y = y')
      have h1 := D.eq_nil_of_nonempty rf i₁ j₁ h
      have h2 := D.eq_nil_of_nonempty rf i₁ j₁ h'
      simp only at h1 h2
      subst h1 h2 hy
      rfl
    · rintro ⟨⟨ys, y⟩, -, h⟩
      have h1 := D.eq_nil_of_nonempty rf i₁ j₁ h
      simp only at h1
      subst h1
      exact subset_rfl
  | (i, j') :: js, j => by
    refine locallyFinite_of_fibres (locallyFinite_piece js j') parent ?_ ?_
    · rintro ⟨ys, y⟩
      cases ys with
      | nil =>
        intro z hz
        have := (D.mem_of_mem_R rf i₁ j₁ hz).2.1
        rw [node_cons_nil] at this
        exact this.elim
      | cons w ys =>
        intro z hz
        have := (D.mem_of_mem_R rf i₁ j₁ hz).2.1
        rwa [node_cons] at this
    · rintro ⟨ys', w⟩
      refine ((rf.locallyFinite (D.gen rf i₁ j₁ ((i, j') :: js) (w :: ys')) j).comp_injective
        (g := fun k : {k : List Y × Y // parent k = (ys', w) ∧
          (D.piece rf i₁ j₁ ((i, j') :: js) j k).Nonempty} ↦ k.val.2) ?_).subset ?_
      · rintro ⟨⟨ys, y⟩, hk, h⟩ ⟨⟨ys₂, y₂⟩, hk₂, h₂⟩ (hy : y = y₂)
        have h1 := D.eq_cons_of_nonempty rf i₁ j₁ hk h
        have h2 := D.eq_cons_of_nonempty rf i₁ j₁ hk₂ h₂
        simp only at h1 h2
        subst h1 h2 hy
        rfl
      · rintro ⟨⟨ys, y⟩, hk, h⟩
        have h1 := D.eq_cons_of_nonempty rf i₁ j₁ hk h
        simp only at h1
        subst h1
        exact subset_rfl

end CprBaseData

/-- The index type of the base families: `(i₁, j₁, js, i', j')`. -/
abbrev CprIndex : Type := ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ

namespace CprBaseData

variable {Y : Type*} [TopologicalSpace Y] {S : Type*} [Preorder S]
  (D : CprBaseData Y S) (rf : Refiner Y)

/-- The base family with index `(i₁, j₁, js, i', j')`: the members of the `j'`-th refinement at the
nodes with index list `js`, each cut down by `V σ_{i' y}` for its index point `y`. -/
noncomputable def fam (K : CprIndex) (k : List Y × Y) : Set Y :=
  D.piece rf K.1 K.2.1 K.2.2.1 K.2.2.2.2 k ∩ D.V (D.enum k.2 K.2.2.2.1)

theorem isOpen_fam (K : CprIndex) (k : List Y × Y) : IsOpen (D.fam rf K k) :=
  (rf.isOpen _ _ _).inter (D.isOpen_V _)

/-- **Property (I).** Each base family is locally finite. -/
theorem locallyFinite_fam (K : CprIndex) : LocallyFinite (D.fam rf K) :=
  (D.locallyFinite_piece rf _ _ _ _).subset fun _ ↦ inter_subset_left

/-- The member sets of a node lie in the union of the sets of its blocks. -/
theorem V_subset_blockV :
    ∀ (js : List (ℕ × ℕ)) (ys : List Y) (τ : S), τ ∈ D.blockSig js ys → D.V τ ⊆ D.blockV js ys
  | (i, j) :: js, y :: ys, τ, h => by
    rw [blockSig_cons, List.mem_cons] at h
    rw [blockV_cons]
    rcases h with rfl | h
    · exact subset_union_left
    · exact (V_subset_blockV js ys τ h).trans subset_union_right
  | [], _, τ, h => by simp [blockSig] at h
  | _ :: _, [], τ, h => by simp [blockSig] at h

/-- The invariant of a branch along `p` for `σ = σ_{i₁ p}`: `p` lies in the node's open set and
outside the sets of its blocks, and the indices of the blocks are distinct and below `σ`. -/
def Inv (i₁ j₁ : ℕ) (p : Y) (js : List (ℕ × ℕ)) (ys : List Y) : Prop :=
  p ∈ D.node rf i₁ j₁ js ys ∧ p ∉ D.blockV js ys ∧ (D.blockSig js ys).Nodup ∧
    ∀ τ ∈ D.blockSig js ys, τ < D.enum p i₁

/-- One step along the branch: either a base member lies between `p` and `V σ_{i₁ p}`
(Case a), or the branch extends (Case b). -/
theorem step {i₁ j₁ : ℕ} {p : Y} (hp : p ∈ D.lower (D.V (D.enum p i₁)) j₁)
    {js : List (ℕ × ℕ)} {ys : List Y} (h : D.Inv rf i₁ j₁ p js ys) :
    (∃ K k, p ∈ D.fam rf K k ∧ D.fam rf K k ⊆ D.V (D.enum p i₁)) ∨
      ∃ i j y, D.Inv rf i₁ j₁ p ((i, j) :: js) (y :: ys) := by
  obtain ⟨hpU, hpB, hnd, hlt⟩ := h
  set σ := D.enum p i₁ with hσdef
  have hσ : IsMinSig D.V p σ := D.isMinSig_enum p i₁
  have hpG : p ∈ ⋃ x, interior (D.gen rf i₁ j₁ js ys x) := by
    refine mem_iUnion.2 ⟨p, (D.isOpen_gen rf i₁ j₁ js ys p).interior_eq.symm ▸ ?_⟩
    exact (D.mem_gen rf i₁ j₁).2 ⟨⟨hpU, hpB⟩, hpU, D.mem_nbhd_self _ _ _⟩
  rw [← rf.iUnion_eq] at hpG
  obtain ⟨j₂, y₂, hp2⟩ := mem_iUnion₂.1 hpG
  obtain ⟨hy₂X, -, hpW⟩ := D.mem_of_mem_R rf i₁ j₁ hp2
  have hy₂σ : y₂ ∈ D.V σ := D.mem_V_of_mem_nbhd hp hpW
  by_cases ha : IsMinSig D.V y₂ σ
  · obtain ⟨i', hi'⟩ := D.exists_enum_eq ha
    left
    refine ⟨(i₁, j₁, js, i', j₂), (ys, y₂), ⟨hp2, ?_⟩, ?_⟩
    · change p ∈ D.V (D.enum y₂ i')
      rw [hi']
      exact hσ.1
    · change _ ∩ D.V (D.enum y₂ i') ⊆ _
      rw [hi']
      exact inter_subset_right
  · right
    have : ∃ τ' < σ, y₂ ∈ D.V τ' := by
      by_contra hne
      exact ha ⟨hy₂σ, fun τ hτ hyτ ↦ hne ⟨τ, hτ, hyτ⟩⟩
    obtain ⟨τ', hτ'σ, hyτ'⟩ := this
    obtain ⟨τ, hττ', hτ⟩ := D.exists_isMinSig_le hyτ'
    have hτσ : τ < σ := lt_of_le_of_lt hττ' hτ'σ
    obtain ⟨i₂, hi₂⟩ := D.exists_enum_eq hτ
    refine ⟨i₂, j₂, y₂, ?_, ?_, ?_, ?_⟩
    · rw [node_cons]
      exact hp2
    · rw [blockV_cons, hi₂]
      exact fun h' ↦ h'.elim (hσ.2 τ hτσ) hpB
    · rw [blockSig_cons, hi₂, List.nodup_cons]
      exact ⟨fun hmem ↦ hy₂X.2 (D.V_subset_blockV js ys τ hmem hτ.1), hnd⟩
    · rw [blockSig_cons, hi₂]
      intro τ'' h''
      rcases List.mem_cons.1 h'' with rfl | h''
      exacts [hτσ, hlt τ'' h'']

/-- Along a branch the number of blocks is bounded by the number of indices below `σ_{i₁ p}`. -/
theorem length_le {i₁ j₁ : ℕ} {p : Y} {js : List (ℕ × ℕ)} {ys : List Y}
    (h : D.Inv rf i₁ j₁ p js ys) :
    (D.blockSig js ys).length ≤ (D.finite_le (D.enum p i₁)).toFinset.card := by
  classical
  rw [← List.toFinset_card_of_nodup h.2.2.1]
  refine Finset.card_le_card fun τ hτ ↦ ?_
  rw [List.mem_toFinset] at hτ
  rw [Set.Finite.mem_toFinset]
  exact (h.2.2.2 τ hτ).le

/-- **Property (II), for a minimal index.** If `p ∈ (V σ_{i₁ p})(j₁)`, some base member lies
between `p` and `V σ_{i₁ p}`. -/
theorem exists_fam_of_mem_lower {i₁ j₁ : ℕ} {p : Y} (hp : p ∈ D.lower (D.V (D.enum p i₁)) j₁) :
    ∃ K k, p ∈ D.fam rf K k ∧ D.fam rf K k ⊆ D.V (D.enum p i₁) := by
  suffices key : ∀ (n : ℕ) (js : List (ℕ × ℕ)) (ys : List Y), D.Inv rf i₁ j₁ p js ys →
      (D.finite_le (D.enum p i₁)).toFinset.card - (D.blockSig js ys).length ≤ n →
      ∃ K k, p ∈ D.fam rf K k ∧ D.fam rf K k ⊆ D.V (D.enum p i₁) by
    refine key _ [] [] ⟨mem_univ p, ?_, ?_, ?_⟩ le_rfl <;> simp [blockV, blockSig]
  intro n
  induction n with
  | zero =>
    intro js ys h hn
    rcases D.step rf hp h with hg | ⟨i, j, y, h'⟩
    · exact hg
    · have := D.length_le rf h'
      rw [blockSig_cons, List.length_cons] at this
      omega
  | succ n ih =>
    intro js ys h hn
    rcases D.step rf hp h with hg | ⟨i, j, y, h'⟩
    · exact hg
    · refine ih _ _ h' ?_
      rw [blockSig_cons, List.length_cons]
      omega

/-- **Property (II).** Every neighbourhood of every point contains a base member containing the
point. -/
theorem exists_fam {p : Y} {O : Set Y} (hO : IsOpen O) (hp : p ∈ O) :
    ∃ K k, p ∈ D.fam rf K k ∧ D.fam rf K k ⊆ O := by
  obtain ⟨i₁, hi₁⟩ := D.exists_enum_eq (D.isMinSig_sig p O hO hp)
  have hpV : p ∈ D.V (D.enum p i₁) := D.mem_V_enum p i₁
  obtain ⟨K, k, hpk, hk⟩ := D.exists_fam_of_mem_lower rf (D.mem_lower_self hpV)
  refine ⟨K, k, hpk, hk.trans ?_⟩
  rw [hi₁]
  exact D.V_sig_subset p O hO hp

end CprBaseData

/-- **The base construction of Proposition 1 of Chiba–Przymusiński–Rudin.** A regular `T₁`
paracompact space in which every open set is a countable union of closed sets, and which carries
the data `CprBaseData Y S`, has a σ-locally finite base, and so is metrizable. -/
theorem metrizableSpace_of_cprBaseData {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [RegularSpace Y] [ParacompactSpace Y]
    (hFσ : ∀ U : Set Y, IsOpen U → ∃ C : ℕ → Set Y, (∀ n, IsClosed (C n)) ∧ ⋃ n, C n = U)
    {S : Type*} [Preorder S] (D : CprBaseData Y S) : MetrizableSpace Y := by
  obtain ⟨rf⟩ := Refiner.nonempty hFσ
  obtain ⟨s, hs⟩ := exists_surjective_nat CprIndex
  have hbasis : TopologicalSpace.IsTopologicalBasis (⋃ n, range (D.fam rf (s n))) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun p O hp hO ↦ ?_
    · intro u hu
      obtain ⟨n, k, rfl⟩ := mem_iUnion.1 hu
      exact D.isOpen_fam rf _ k
    · obtain ⟨K, k, hpk, hk⟩ := D.exists_fam rf hO hp
      obtain ⟨n, rfl⟩ := hs K
      exact ⟨_, mem_iUnion.2 ⟨n, k, rfl⟩, hpk, hk⟩
  have : SigmaLocallyFiniteBase Y :=
    ⟨⟨fun n ↦ range (D.fam rf (s n)), hbasis,
      fun n ↦ (D.locallyFinite_fam rf (s n)).on_range⟩⟩
  exact metrizableSpace_of_sigmaLocallyFiniteBase

end TopologyByExample.Morita
