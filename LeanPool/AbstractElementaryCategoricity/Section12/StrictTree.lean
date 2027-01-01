/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.UpperTree

/-!
# Coherent strict-height stages of the tree of branch worlds

- result: Lemma 12.3 (Joint boundary comparisons), the stages of the tree construction
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:135-136
- step: definition (t0): the objects constructed below a height ℓ, i.e. the branch worlds C_η and
  reference worlds R_i at the levels i < ℓ, with the invariant (14), the reference steps and the
  splitting tests at the successor levels below ℓ, and coherence of the inclusions (the identity at
  i = j, composition along i ≤ j ≤ k), which the chain-union step at a limit level needs; the
  restriction of a stage to a smaller height; agreement of two stages; and the data of a new top
  level over a stage.
- excerpt: aec.tex 4706 "Start with C_∅ = R_0 = X⁻ and the identity boundary map. Suppose the
  objects at level i have been constructed."; 4716 "At a limit i ≤ ε, take unions along each branch
  and in the reference chain."; 4698 "Along a branch, these boundary maps commute with the
  inclusions into later branch and reference worlds. At each splitting node, the two new copies of
  its upper test d have the same image in the next reference boundary. Those images will be
  retained at all later stages."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bookkeeping for the transfinite recursion of
  `infra_12_3_up_tree`. The levels are indexed by i < ℓ (a strict height), so that the union of a
  chain of stages needs no case split on the top level, and a `BranchTree` of height ε is a stage
  of strict height succ ε. The inclusions of a stage are a coherent system ("unions along each
  branch", 4716, are unions of such systems). The splitting property is carried by the stage, and
  the root carries the given pointing of X (needed to apply the return transport, which is stated
  over it). Agreement of stages is equality after restriction, so that the levels of the union of a
  chain are well defined.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- Reindex a node along an equality of lengths. -/
def nodeCast {a b : Ordinal.{u}} (h : a = b) (η : Set.Iio a → Bool) : Set.Iio b → Bool :=
  fun x => η ⟨x.val, lt_of_lt_of_eq x.property h.symm⟩

/-- **A coherent stage of strict height ℓ** of the tree of branch worlds and the reference chain
(aec.tex 4698–4716): all levels `i < ℓ`. -/
structure StrictTree (K : AbstractElementaryClass.{u}) (D : MinimalData K) (SD : StableDiagram K)
    {n : ℕ} (L Q : Set (Finset (Fin n))) (μ : Cardinal.{u}) (ℓ : Ordinal.{u}) {α : Type u}
    (β : Type u) (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (f : α → (X.vertex Finset.univ).carrier) where
  /-- The geometric system at a given branch node below the length of the tree. -/
  C : ∀ i : Ordinal.{u}, i < ℓ → (Set.Iio i → Bool) → GeometricSystem K n L
  /-- The common reference system used at each level of the tree. -/
  R : ∀ i : Ordinal.{u}, i < ℓ → GeometricSystem K n L
  /-- The pointed data on the geometric system of a branch node. -/
  PC : ∀ i hi η, (C i hi η).IsPointed D
  /-- The pointed data on the reference system at a level. -/
  PR : ∀ i hi, (R i hi).IsPointed D
  C_uniform : ∀ i hi η, (C i hi η).UniformAt μ
  R_uniform : ∀ i hi, (R i hi).UniformAt μ
  /-- The branch transition obtained by restricting a path to an earlier level. -/
  incC : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j < ℓ) (η : Set.Iio j → Bool),
    GeometricArrow K (C i (hij.trans_lt hj) (branchRestrict hij η)) (C j hj η)
  /-- The corresponding transition between the reference systems. -/
  incR : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j < ℓ),
    GeometricArrow K (R i (hij.trans_lt hj)) (R j hj)
  incC_pointed : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j < ℓ) (η : Set.Iio j → Bool),
    GeometricArrow.IsPointed (PC i (hij.trans_lt hj) (branchRestrict hij η)) (PC j hj η)
      (incC hij hj η)
  incR_pointed : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j < ℓ),
    GeometricArrow.IsPointed (PR i (hij.trans_lt hj)) (PR j hj) (incR hij hj)
  incC_refl : ∀ {j : Ordinal.{u}} (hj : j < ℓ) (η : Set.Iio j → Bool) (t : Finset (Fin n))
    (x : ((C j hj η).vertex t).carrier), (incC (le_refl j) hj η).onVertex t x = x
  incR_refl : ∀ {j : Ordinal.{u}} (hj : j < ℓ) (t : Finset (Fin n))
    (x : ((R j hj).vertex t).carrier), (incR (le_refl j) hj).onVertex t x = x
  incC_comp : ∀ {i j k : Ordinal.{u}} (hij : i ≤ j) (hjk : j ≤ k) (hk : k < ℓ)
    (η : Set.Iio k → Bool) (t : Finset (Fin n))
    (x : ((C i ((hij.trans hjk).trans_lt hk) (branchRestrict (hij.trans hjk) η)).vertex t).carrier),
    (incC hjk hk η).onVertex t ((incC hij (hjk.trans_lt hk) (branchRestrict hjk η)).onVertex t x) =
      (incC (hij.trans hjk) hk η).onVertex t x
  incR_comp : ∀ {i j k : Ordinal.{u}} (hij : i ≤ j) (hjk : j ≤ k) (hk : k < ℓ)
    (t : Finset (Fin n)) (x : ((R i ((hij.trans hjk).trans_lt hk)).vertex t).carrier),
    (incR hjk hk).onVertex t ((incR hij (hjk.trans_lt hk)).onVertex t x) =
      (incR (hij.trans hjk) hk).onVertex t x
  R_step : ∀ (i : Ordinal.{u}) (hi : Order.succ i < ℓ),
    (incR (Order.le_succ i) hi).IsStepOfShape Q μ
  /-- The designated points propagated in the top vertex of each branch node. -/
  copyF : ∀ i hi η, α → ((C i hi η).vertex Finset.univ).carrier
  copyF_inc : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j < ℓ) (η : Set.Iio j → Bool) (a : α),
    (incC hij hj η).onVertex Finset.univ (copyF i (hij.trans_lt hj) (branchRestrict hij η) a) =
      copyF j hj η a
  /-- The boundary isomorphism from a branch node to its level's reference system. -/
  b : ∀ i hi η, PrescribedBoundaryIso K (C i hi η) (R i hi)
  b_pointed : ∀ i hi η, (b i hi η).IsPointed (PC i hi η) (PR i hi)
  b_comm : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j < ℓ) (η : Set.Iio j → Bool)
    (s : Finset (Fin n)) (hs : s ≠ Finset.univ)
    (x : ((C i (hij.trans_lt hj) (branchRestrict hij η)).vertex s).carrier),
    (b j hj η).onFace s hs ((incC hij hj η).onVertex s x) =
      (incR hij hj).onVertex s ((b i (hij.trans_lt hj) (branchRestrict hij η)).onFace s hs x)
  /-- The proper face at which the test for a splitting node is evaluated. -/
  testFace : ∀ (i : Ordinal.{u}), Order.succ i < ℓ → (Set.Iio i → Bool) → β →
    {s : Finset (Fin n) // s ≠ Finset.univ}
  /-- The points in the two children used to test the split at its designated faces. -/
  test : ∀ (i : Ordinal.{u}) (hi : Order.succ i < ℓ) (η : Set.Iio i → Bool) (c : Bool) (j : β),
    ((C (Order.succ i) hi (branchSnoc η c)).vertex (testFace i hi η j).val).carrier
  test_same : ∀ (i : Ordinal.{u}) (hi : Order.succ i < ℓ) (η : Set.Iio i → Bool) (j : β),
    (b _ hi (branchSnoc η false)).onFace _ (testFace i hi η j).property (test i hi η false j) =
      (b _ hi (branchSnoc η true)).onFace _ (testFace i hi η j).property (test i hi η true j)
  splits : ∀ (i : Ordinal.{u}) (hi : Order.succ i < ℓ) (η : Set.Iio i → Bool),
    TopListsDiffer SD (C _ hi (branchSnoc η false)) (C _ hi (branchSnoc η true))
      (topTestList _ (copyF _ hi (branchSnoc η false)) (testFace i hi η) (test i hi η false))
      (topTestList _ (copyF _ hi (branchSnoc η true)) (testFace i hi η) (test i hi η true))
  C_root : ∀ (h : 0 < ℓ) η, C 0 h η = X
  R_root : ∀ h : 0 < ℓ, R 0 h = X
  PC_root : ∀ (h : 0 < ℓ) η, HEq (PC 0 h η) PX
  PR_root : ∀ h : 0 < ℓ, HEq (PR 0 h) PX
  copyF_root : ∀ (h : 0 < ℓ) η (a : α), HEq (copyF 0 h η a) (f a)
  b_root : ∀ (h : 0 < ℓ) η (s : Finset (Fin n)) (hs : s ≠ Finset.univ)
    (x : ((C 0 h η).vertex s).carrier), HEq ((b 0 h η).onFace s hs x) x

variable {D : MinimalData K} {SD : StableDiagram K} {L Q : Set (Finset (Fin n))}
  {μ : Cardinal.{u}} {α β : Type u} {X : GeometricSystem K n L} {PX : X.IsPointed D}
  {f : α → (X.vertex Finset.univ).carrier}

/-- The restriction of a stage to a smaller strict height. -/
def StrictTree.restrict {ℓ ℓ' : Ordinal.{u}} (h : ℓ ≤ ℓ')
    (T : StrictTree K D SD L Q μ ℓ' β X PX f) : StrictTree K D SD L Q μ ℓ β X PX f where
  C i hi η := T.C i (hi.trans_le h) η
  R i hi := T.R i (hi.trans_le h)
  PC i hi η := T.PC i (hi.trans_le h) η
  PR i hi := T.PR i (hi.trans_le h)
  C_uniform i hi η := T.C_uniform i (hi.trans_le h) η
  R_uniform i hi := T.R_uniform i (hi.trans_le h)
  incC hij hj η := T.incC hij (hj.trans_le h) η
  incR hij hj := T.incR hij (hj.trans_le h)
  incC_pointed hij hj η := T.incC_pointed hij (hj.trans_le h) η
  incR_pointed hij hj := T.incR_pointed hij (hj.trans_le h)
  incC_refl hj η := T.incC_refl (hj.trans_le h) η
  incR_refl hj := T.incR_refl (hj.trans_le h)
  incC_comp hij hjk hk η := T.incC_comp hij hjk (hk.trans_le h) η
  incR_comp hij hjk hk := T.incR_comp hij hjk (hk.trans_le h)
  R_step i hi := T.R_step i (hi.trans_le h)
  copyF i hi η := T.copyF i (hi.trans_le h) η
  copyF_inc hij hj η := T.copyF_inc hij (hj.trans_le h) η
  b i hi η := T.b i (hi.trans_le h) η
  b_pointed i hi η := T.b_pointed i (hi.trans_le h) η
  b_comm hij hj η := T.b_comm hij (hj.trans_le h) η
  testFace i hi := T.testFace i (hi.trans_le h)
  test i hi := T.test i (hi.trans_le h)
  test_same i hi := T.test_same i (hi.trans_le h)
  splits i hi := T.splits i (hi.trans_le h)
  C_root hh := T.C_root (hh.trans_le h)
  R_root hh := T.R_root (hh.trans_le h)
  PC_root hh := T.PC_root (hh.trans_le h)
  PR_root hh := T.PR_root (hh.trans_le h)
  copyF_root hh := T.copyF_root (hh.trans_le h)
  b_root hh := T.b_root (hh.trans_le h)

theorem StrictTree.restrict_restrict {ℓ ℓ' ℓ'' : Ordinal.{u}} (h : ℓ ≤ ℓ') (h' : ℓ' ≤ ℓ'')
    (T : StrictTree K D SD L Q μ ℓ'' β X PX f) :
    (T.restrict h').restrict h = T.restrict (h.trans h') := rfl


/-- Two stages of the same height are equal when their data agree pointwise (the propositional
fields then agree by proof irrelevance). -/
theorem StrictTree.ext_pt {ℓ : Ordinal.{u}} {T1 T2 : StrictTree K D SD L Q μ ℓ β X PX f}
    (hC : ∀ i hi η, T1.C i hi η = T2.C i hi η) (hR : ∀ i hi, T1.R i hi = T2.R i hi)
    (hPC : ∀ i hi η, HEq (T1.PC i hi η) (T2.PC i hi η))
    (hPR : ∀ i hi, HEq (T1.PR i hi) (T2.PR i hi))
    (hincC : ∀ (i j : Ordinal.{u}) (hij : i ≤ j) (hj : j < ℓ) η,
      HEq (T1.incC hij hj η) (T2.incC hij hj η))
    (hincR : ∀ (i j : Ordinal.{u}) (hij : i ≤ j) (hj : j < ℓ),
      HEq (T1.incR hij hj) (T2.incR hij hj))
    (hcopy : ∀ i hi η, HEq (T1.copyF i hi η) (T2.copyF i hi η))
    (hb : ∀ i hi η, HEq (T1.b i hi η) (T2.b i hi η))
    (htf : ∀ i hi, T1.testFace i hi = T2.testFace i hi)
    (htest : ∀ i hi η c j, HEq (T1.test i hi η c j) (T2.test i hi η c j)) : T1 = T2 := by
  obtain ⟨C1, R1, PC1, PR1, _, _, inc1, incR1, _, _, _, _, _, _, _, cp1, _, b1, _, _, tf1, ts1,
    _, _, _, _, _, _, _, _⟩ := T1
  obtain ⟨C2, R2, PC2, PR2, _, _, inc2, incR2, _, _, _, _, _, _, _, cp2, _, b2, _, _, tf2, ts2,
    _, _, _, _, _, _, _, _⟩ := T2
  obtain rfl : C1 = C2 := by funext i hi η; exact hC i hi η
  obtain rfl : R1 = R2 := by funext i hi; exact hR i hi
  obtain rfl : PC1 = PC2 := by funext i hi η; exact eq_of_heq (hPC i hi η)
  obtain rfl : PR1 = PR2 := by funext i hi; exact eq_of_heq (hPR i hi)
  obtain rfl : @inc1 = @inc2 := by funext i j hij hj η; exact eq_of_heq (hincC i j hij hj η)
  obtain rfl : @incR1 = @incR2 := by funext i j hij hj; exact eq_of_heq (hincR i j hij hj)
  obtain rfl : cp1 = cp2 := by funext i hi η; exact eq_of_heq (hcopy i hi η)
  obtain rfl : b1 = b2 := by funext i hi η; exact eq_of_heq (hb i hi η)
  obtain rfl : tf1 = tf2 := by funext i hi; exact htf i hi
  obtain rfl : ts1 = ts2 := by funext i hi η c j; exact eq_of_heq (htest i hi η c j)
  rfl

/-- Agreement of two stages: the second extends the first. -/
def StrictTree.Agrees (a b : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f) : Prop :=
  ∃ h : a.1 ≤ b.1, b.2.restrict h = a.2

/-- **The data of a new top level ℓ over a stage of strict height ℓ** (aec.tex 4706–4716): the
branch worlds at the nodes of length ℓ, the reference world, the inclusions from all lower levels
(coherent with the stage), the copies of f, the boundary maps (14) commuting with the
inclusions, and, when ℓ is a successor, the reference step, the splitting tests and their
opposite comparisons. -/
structure StrictTree.TopData {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f) where
  /-- The top-level geometric system for each full branch. -/
  C : (Set.Iio ℓ → Bool) → GeometricSystem K n L
  /-- The reference geometric system at the added level. -/
  R : GeometricSystem K n L
  /-- The pointed data attached to a top-level branch system. -/
  PC : ∀ η, (C η).IsPointed D
  /-- The pointed data attached to the reference at the added level. -/
  PR : R.IsPointed D
  C_uniform : ∀ η, (C η).UniformAt μ
  R_uniform : R.UniformAt μ
  /-- The branch arrow from an earlier node to the corresponding top-level system. -/
  incC : ∀ {i : Ordinal.{u}} (hi : i < ℓ) (η : Set.Iio ℓ → Bool),
    GeometricArrow K (T.C i hi (branchRestrict hi.le η)) (C η)
  /-- The arrow from an earlier reference system into the reference at the added level. -/
  incR : ∀ {i : Ordinal.{u}} (hi : i < ℓ), GeometricArrow K (T.R i hi) R
  incC_pointed : ∀ {i : Ordinal.{u}} (hi : i < ℓ) (η : Set.Iio ℓ → Bool),
    GeometricArrow.IsPointed (T.PC i hi (branchRestrict hi.le η)) (PC η) (incC hi η)
  incR_pointed : ∀ {i : Ordinal.{u}} (hi : i < ℓ),
    GeometricArrow.IsPointed (T.PR i hi) PR (incR hi)
  incC_comp : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j < ℓ) (η : Set.Iio ℓ → Bool)
    (t : Finset (Fin n))
    (x : ((T.C i (hij.trans_lt hj) (branchRestrict (hij.trans hj.le) η)).vertex t).carrier),
    (incC hj η).onVertex t ((T.incC hij hj (branchRestrict hj.le η)).onVertex t x) =
      (incC (hij.trans_lt hj) η).onVertex t x
  incR_comp : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j < ℓ) (t : Finset (Fin n))
    (x : ((T.R i (hij.trans_lt hj)).vertex t).carrier),
    (incR hj).onVertex t ((T.incR hij hj).onVertex t x) = (incR (hij.trans_lt hj)).onVertex t x
  /-- The designated points in the top vertex of a full branch. -/
  copyF : ∀ η, α → ((C η).vertex Finset.univ).carrier
  copyF_inc : ∀ {i : Ordinal.{u}} (hi : i < ℓ) (η : Set.Iio ℓ → Bool) (a : α),
    (incC hi η).onVertex Finset.univ (T.copyF i hi (branchRestrict hi.le η) a) = copyF η a
  /-- The prescribed comparison of proper faces at the added branch level. -/
  b : ∀ η, PrescribedBoundaryIso K (C η) R
  b_pointed : ∀ η, (b η).IsPointed (PC η) PR
  b_comm : ∀ {i : Ordinal.{u}} (hi : i < ℓ) (η : Set.Iio ℓ → Bool) (s : Finset (Fin n))
    (hs : s ≠ Finset.univ) (x : ((T.C i hi (branchRestrict hi.le η)).vertex s).carrier),
    (b η).onFace s hs ((incC hi η).onVertex s x) =
      (incR hi).onVertex s ((T.b i hi (branchRestrict hi.le η)).onFace s hs x)
  R_step : ∀ (i : Ordinal.{u}) (h : Order.succ i = ℓ),
    (incR (lt_of_lt_of_eq (Order.lt_succ i) h)).IsStepOfShape Q μ
  /-- The proper face used for a test whose successor level is the added top level. -/
  testFace : ∀ (i : Ordinal.{u}), Order.succ i = ℓ → (Set.Iio i → Bool) → β →
    {s : Finset (Fin n) // s ≠ Finset.univ}
  /-- The testing points on the children of a split reaching the added level. -/
  test : ∀ (i : Ordinal.{u}) (h : Order.succ i = ℓ) (η : Set.Iio i → Bool) (c : Bool) (j : β),
    ((C (nodeCast h (branchSnoc η c))).vertex (testFace i h η j).val).carrier
  test_same : ∀ (i : Ordinal.{u}) (h : Order.succ i = ℓ) (η : Set.Iio i → Bool) (j : β),
    (b (nodeCast h (branchSnoc η false))).onFace _ (testFace i h η j).property
      (test i h η false j) =
      (b (nodeCast h (branchSnoc η true))).onFace _ (testFace i h η j).property (test i h η true j)
  splits : ∀ (i : Ordinal.{u}) (h : Order.succ i = ℓ) (η : Set.Iio i → Bool),
    TopListsDiffer SD (C (nodeCast h (branchSnoc η false))) (C (nodeCast h (branchSnoc η true)))
      (topTestList _ (copyF (nodeCast h (branchSnoc η false))) (testFace i h η) (test i h η false))
      (topTestList _ (copyF (nodeCast h (branchSnoc η true))) (testFace i h η) (test i h η true))

/-! ### The chains below a limit level (aec.tex 4716)

The levels below ℓ are indexed by `ℓ.ToType` (a type in the universe of the systems, order
isomorphic to `Set.Iio ℓ`), so that the chain-union property applies. -/

/-- The level `i < ℓ` named by an element of `ℓ.ToType`. -/
noncomputable def limIdx {ℓ : Ordinal.{u}} (k : ℓ.ToType) : Ordinal.{u} :=
  (Ordinal.ToType.mk.symm k).val

theorem limIdx_lt {ℓ : Ordinal.{u}} (k : ℓ.ToType) : limIdx k < ℓ :=
  (Ordinal.ToType.mk.symm k).property

theorem limIdx_le {ℓ : Ordinal.{u}} {k k' : ℓ.ToType} (h : k ≤ k') : limIdx k ≤ limIdx k' :=
  Ordinal.ToType.mk.symm.monotone h

/-- The branch world along `η` at the level named by `k`. -/
noncomputable def StrictTree.branchC {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f)
    (η : Set.Iio ℓ → Bool) (k : ℓ.ToType) : GeometricSystem K n L :=
  T.C (limIdx k) (limIdx_lt k) (branchRestrict (limIdx_lt k).le η)

/-- The pointed data of a branch node read from the strict tree. -/
noncomputable def StrictTree.branchPC {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f)
    (η : Set.Iio ℓ → Bool) (k : ℓ.ToType) : (T.branchC η k).IsPointed D :=
  T.PC (limIdx k) (limIdx_lt k) (branchRestrict (limIdx_lt k).le η)

/-- The inclusions along the branch `η` below ℓ. -/
noncomputable def StrictTree.branchInc {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f)
    (η : Set.Iio ℓ → Bool) {k k' : ℓ.ToType} (h : k ≤ k') :
    GeometricArrow K (T.branchC η k) (T.branchC η k') :=
  T.incC (limIdx_le h) (limIdx_lt k') (branchRestrict (limIdx_lt k').le η)

/-- The reference world at the level named by `k`. -/
noncomputable def StrictTree.refC {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f)
    (k : ℓ.ToType) : GeometricSystem K n L :=
  T.R (limIdx k) (limIdx_lt k)

/-- The pointed data of a reference system read from the strict tree. -/
noncomputable def StrictTree.refPC {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f)
    (k : ℓ.ToType) : (T.refC k).IsPointed D :=
  T.PR (limIdx k) (limIdx_lt k)

/-- The inclusions of the reference chain below ℓ. -/
noncomputable def StrictTree.refInc {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f)
    {k k' : ℓ.ToType} (h : k ≤ k') : GeometricArrow K (T.refC k) (T.refC k') :=
  T.incR (limIdx_le h) (limIdx_lt k')

end
end AEC
