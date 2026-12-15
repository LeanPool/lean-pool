/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BNT.Separation
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Transfer.Spectrum.GaugePhase

/-!
# MPV phase covers for canonical-form block families

This file contains the MPV phase-equivalence and phase-cover constructions used by the
canonical-form equal-norm and sector comparisons.

## Main statements

* `MPVPhaseClassData.enumEquiv`: the dependent family of class copies is
  equivalent to the original block-index set.
* `MPVPhaseClassData.regroup_matrix`: a matrix-valued sum can be regrouped by
  phase classes and their copies.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators
open Filter

namespace MPSTensor

variable {α : Type*}

/-! ### Section 4. MPV phase-class representatives -/

/-- MPV phase equivalence between two individual blocks with possibly different bond dimensions.

`MPVBlockPhaseEquiv A B` means that the finite-chain MPV of `B` is a nonzero
scalar power times the finite-chain MPV of `A`, uniformly in every positive
chain length and physical word.  The bond dimensions of `A` and `B` may differ.

Source: CPSV16, Proposition `prop:char-BNT`, lines 1135–1148. -/
def MPVBlockPhaseEquiv {DA DB : ℕ} (A : MPTensor α (Fin DA))
    (B : MPTensor α (Fin DB)) : Prop :=
  ∃ ζ : ℂ, ζ ≠ 0 ∧ ∀ (N : ℕ), 0 < N → ∀ σ : Fin N → α,
    mpv B σ = ζ ^ N * mpv A σ

namespace MPVBlockPhaseEquiv

/-- A bijective relabelling of the physical alphabet preserves MPV phase equivalence. -/
lemma reindexPhysical {α' : Type*} {DA DB : ℕ} {A : MPTensor α (Fin DA)}
    {B : MPTensor α (Fin DB)} (h : MPVBlockPhaseEquiv A B) (e : α' ≃ α) :
    MPVBlockPhaseEquiv (Kraus.reindexPhysical e A) (Kraus.reindexPhysical e B) := by
  obtain ⟨ζ, hζ, hmpv⟩ := h
  refine ⟨ζ, hζ, fun N hN σ ↦ ?_⟩
  simp only [MPTensor.mpv_reindexPhysical]
  exact hmpv N hN _

/-- Reflexivity of MPV phase equivalence for different bond dimensions. -/
lemma refl {D : ℕ} (A : MPTensor α (Fin D)) : MPVBlockPhaseEquiv A A :=
  ⟨1, one_ne_zero, fun N _hN σ => by simp⟩

/-- Symmetry of MPV phase equivalence for different bond dimensions. -/
lemma symm {DA DB : ℕ} {A : MPTensor α (Fin DA)} {B : MPTensor α (Fin DB)}
    (h : MPVBlockPhaseEquiv A B) : MPVBlockPhaseEquiv B A := by
  rcases h with ⟨ζ, hζ, hmpv⟩
  refine ⟨ζ⁻¹, inv_ne_zero hζ, ?_⟩
  intro N hN σ
  rw [hmpv N hN σ]
  rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N hζ), one_mul]

/-- Transitivity of MPV phase equivalence for different bond dimensions. -/
lemma trans {DA DB DC : ℕ} {A : MPTensor α (Fin DA)} {B : MPTensor α (Fin DB)}
    {C : MPTensor α (Fin DC)} (hAB : MPVBlockPhaseEquiv A B)
    (hBC : MPVBlockPhaseEquiv B C) : MPVBlockPhaseEquiv A C := by
  rcases hAB with ⟨ζ, hζ, hζmpv⟩
  rcases hBC with ⟨η, hη, hηmpv⟩
  refine ⟨η * ζ, mul_ne_zero hη hζ, ?_⟩
  intro N hN σ
  rw [hηmpv N hN σ, hζmpv N hN σ, mul_pow]
  ring

/-- Gauge-phase equivalence after a dimension cast gives rectangular MPV phase equivalence. -/
lemma of_gaugePhaseEquiv_cast {DA DB : ℕ} (A : MPTensor α (Fin DA)) (B : MPTensor α (Fin DB))
    (hdim : DA = DB)
    (hGPE : GaugePhaseEquiv
      (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B) :
    MPVBlockPhaseEquiv A B := by
  rcases hGPE with ⟨X, ζ, hζ, hX⟩
  refine ⟨ζ, hζ, ?_⟩
  intro N _hN σ
  rw [mpv_eq_pow_mul_of_gaugePhase
    (A := cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) (B := B) X ζ hX N σ,
    mpv_cast_dim hdim A N σ]

end MPVBlockPhaseEquiv

/-- Common MPV-phase cover for two block families.

The data consist of the finite common family, the class maps from the two block
families to it, the MPV-phase equivalences between each block and its chosen
common block, and surjectivity of both class maps.  These are the CPSV comparison
data needed by the span comparison result; constructing them from the full
structural `SameMPV₂` data is a separate comparison step. -/
structure MPVCommonPhaseCover {rA rB : ℕ}
    {dimA : Fin rA → ℕ} {dimB : Fin rB → ℕ}
    (blocksA : (j : Fin rA) → MPTensor α (Fin (dimA j)))
    (blocksB : (k : Fin rB) → MPTensor α (Fin (dimB k))) where
  /-- The number of representatives shared by the two tensor families. -/
  rC : ℕ
  /-- The bond dimension of each common representative. -/
  dimC : Fin rC → ℕ
  /-- The family of common representative tensors. -/
  common : (c : Fin rC) → MPTensor α (Fin (dimC c))
  /-- The common representative associated to each sector of the first family. -/
  classA : Fin rA → Fin rC
  /-- The common representative associated to each sector of the second family. -/
  classB : Fin rB → Fin rC
  phaseA : ∀ j : Fin rA, MPVBlockPhaseEquiv (common (classA j)) (blocksA j)
  phaseB : ∀ k : Fin rB, MPVBlockPhaseEquiv (common (classB k)) (blocksB k)
  surjA : Function.Surjective classA
  surjB : Function.Surjective classB

/-- MPV phase equivalence for a dependent block family.

`MPVPhaseEquiv blocks j k` means that block `k` has the same MPV family as
block `j` after multiplying length-`N` vectors by a nonzero scalar power
`ζ ^ N` for positive `N`. Gauge-phase equivalence implies this relation, and
quotienting a finite family by this relation is enough to absorb all repeated scalar-power
copies into sector weights.

This is the family-indexed specialization of `MPVBlockPhaseEquiv`, so the
fixed-family phase-class relation shares the block-level relation for different
bond dimensions rather than duplicating it. -/
def MPVPhaseEquiv {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) (j k : Fin r) : Prop :=
  MPVBlockPhaseEquiv (blocks j) (blocks k)

/-- Equivalence relation on block indices given by MPV phase equivalence. -/
def mpvPhaseSetoid {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) : Setoid (Fin r) where
  r := MPVPhaseEquiv blocks
  iseqv := {
    refl := fun j => MPVBlockPhaseEquiv.refl (blocks j)
    symm := fun {_ _} h => MPVBlockPhaseEquiv.symm h
    trans := fun {_ _ _} h₁ h₂ => MPVBlockPhaseEquiv.trans h₁ h₂
  }

/-- Quotient set of MPV phase equivalence classes. -/
abbrev MPVPhaseClass {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) :=
  Quotient (mpvPhaseSetoid blocks)

/-- The finite quotient by MPV phase classes is finite. -/
noncomputable instance instFintypeMPVPhaseClass {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) : Fintype (MPVPhaseClass blocks) := by
  dsimp [MPVPhaseClass]
  exact Fintype.ofFinite _

/-- Finite class data for the MPV phase relation.

The data consist of an enumeration of the quotient classes, a choice of
representative per class, the scalar-power relation from each representative to
each member, the separation property for the representatives, and the regrouping
identity for finite sums over the original blocks. -/
structure MPVPhaseClassData {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) where
  /-- The number of phase classes. -/
  g : ℕ
  /-- The size of each phase class. -/
  copies : Fin g → ℕ
  copiesPos : ∀ j, 0 < copies j
  /-- The enumeration of the original tensors by class and copy. -/
  enum : (j : Fin g) → Fin (copies j) → Fin r
  /-- The copy chosen to represent each phase class. -/
  repr : Fin g → Fin r
  enum_phase : ∀ j q, MPVPhaseEquiv blocks (repr j) (enum j q)
  blocks_not_equiv : BlocksNotGaugePhaseEquiv (fun j => blocks (repr j))
  regroup : ∀ f : Fin r → ℂ,
    ∑ j : Fin g, ∑ q : Fin (copies j), f (enum j q) = ∑ k : Fin r, f k

namespace MPVPhaseClassData

variable {r : ℕ} {dim : Fin r → ℕ}
variable {blocks : (k : Fin r) → MPTensor α (Fin (dim k))}

/-- Every original block index occurs in the finite enumeration of MPV phase classes. -/
lemma exists_enum_eq (classes : MPVPhaseClassData blocks) (k : Fin r) :
    ∃ j : Fin classes.g, ∃ q : Fin (classes.copies j), classes.enum j q = k := by
  classical
  by_contra h
  push Not at h
  have hzero :
      (∑ j : Fin classes.g, ∑ q : Fin (classes.copies j),
        (if classes.enum j q = k then (1 : ℂ) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro q _
    simp [h j q]
  have hone : (∑ x : Fin r, (if x = k then (1 : ℂ) else 0)) = 1 := by
    simp
  have hregroup := classes.regroup (fun x : Fin r => if x = k then (1 : ℂ) else 0)
  rw [hzero, hone] at hregroup
  exact zero_ne_one hregroup

/-- The phase-class enumeration is an equivalence with the original block indices.

The regrouping identity shows that the dependent sum of all class copies has the same
cardinality as the original index set.  Since every original index occurs in the enumeration,
the enumeration is therefore bijective. -/
noncomputable def enumEquiv (classes : MPVPhaseClassData blocks) :
    (Σ j : Fin classes.g, Fin (classes.copies j)) ≃ Fin r := by
  classical
  let enumFn : (Σ j : Fin classes.g, Fin (classes.copies j)) → Fin r :=
    fun jq ↦ classes.enum jq.1 jq.2
  refine Equiv.ofBijective enumFn
    ((Fintype.bijective_iff_surjective_and_card enumFn).2 ⟨?_, ?_⟩)
  · intro k
    obtain ⟨j, q, hq⟩ := classes.exists_enum_eq k
    exact ⟨⟨j, q⟩, hq⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hcard := classes.regroup (fun _ ↦ (1 : ℂ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcard
    exact_mod_cast hcard

@[simp]
lemma enumEquiv_apply (classes : MPVPhaseClassData blocks)
    (j : Fin classes.g) (q : Fin (classes.copies j)) :
    classes.enumEquiv ⟨j, q⟩ = classes.enum j q :=
  rfl

/-- A nonempty block family has at least one MPV phase class. -/
lemma g_pos_of_r_pos (classes : MPVPhaseClassData blocks) (hr : 0 < r) :
    0 < classes.g := by
  obtain ⟨j, _q, _hq⟩ := classes.exists_enum_eq ⟨0, hr⟩
  exact Nat.lt_of_le_of_lt (Nat.zero_le j) j.isLt

/-- Regroup a matrix-valued sum over the original block indices by phase
classes and their copies. -/
lemma regroup_matrix (classes : MPVPhaseClassData blocks) {n : ℕ}
    (f : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    ∑ j : Fin classes.g, ∑ q : Fin (classes.copies j), f (classes.enum j q) =
      ∑ k : Fin r, f k := by
  apply Matrix.ext
  intro a b
  simp_rw [Matrix.sum_apply]
  exact classes.regroup (fun k => f k a b)

end MPVPhaseClassData

/-- Construct the finite MPV phase classes of a block family.

The representative of each class is the first element in the finite enumeration
of that class.  If two representatives were gauge-phase equivalent, then they
would be MPV-phase equivalent and hence lie in the same quotient class; this
proves that distinct representatives are pairwise not gauge-phase equivalent. -/
noncomputable def mpvPhaseClassData {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) : MPVPhaseClassData blocks := by
  classical
  let cls := MPVPhaseClass blocks
  let e : cls ≃ Fin (Fintype.card cls) := Fintype.equivFin cls
  let g := Fintype.card cls
  let classOf : Fin g → cls := e.symm
  let classFinset : Fin g → Finset (Fin r) :=
    fun j => Finset.univ.filter (fun k => Quotient.mk (mpvPhaseSetoid blocks) k = classOf j)
  have hClass_nonempty : ∀ j, (classFinset j).Nonempty := by
    intro j
    obtain ⟨k, hk⟩ := Quotient.exists_rep (classOf j)
    refine ⟨k, ?_⟩
    simp [classFinset, hk]
  have hClass_disj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin g)) : Set (Fin g)) classFinset := by
    intro j _ k _ hne
    apply Finset.disjoint_left.mpr
    intro x hxj hxk
    have hxj' : Quotient.mk (mpvPhaseSetoid blocks) x = classOf j :=
      (Finset.mem_filter.mp hxj).2
    have hxk' : Quotient.mk (mpvPhaseSetoid blocks) x = classOf k :=
      (Finset.mem_filter.mp hxk).2
    have hclass : classOf j = classOf k := hxj'.symm.trans hxk'
    apply hne
    simpa [classOf, e] using congrArg e hclass
  have hClass_cover : Finset.biUnion Finset.univ classFinset = Finset.univ := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    refine ⟨e (Quotient.mk (mpvPhaseSetoid blocks) k), ?_⟩
    simp [classFinset, classOf, e]
  let copiesFn : Fin g → ℕ := fun j => (classFinset j).card
  have hcopies_pos : ∀ j, 0 < copiesFn j :=
    fun j => Finset.card_pos.mpr (hClass_nonempty j)
  let enumFn : (j : Fin g) → Fin (copiesFn j) → Fin r :=
    fun j => (classFinset j).orderEmbOfFin rfl
  let reprFn : Fin g → Fin r := fun j => enumFn j ⟨0, hcopies_pos j⟩
  have hrepr_mem : ∀ j, Quotient.mk (mpvPhaseSetoid blocks) (reprFn j) = classOf j := by
    intro j
    exact (Finset.mem_filter.mp ((classFinset j).orderEmbOfFin_mem rfl ⟨0, hcopies_pos j⟩)).2
  have hEnum_phase : ∀ j q, MPVPhaseEquiv blocks (reprFn j) (enumFn j q) := by
    intro j q
    have hrepr : Quotient.mk (mpvPhaseSetoid blocks) (reprFn j) = classOf j := hrepr_mem j
    have henum : Quotient.mk (mpvPhaseSetoid blocks) (enumFn j q) = classOf j :=
      (Finset.mem_filter.mp ((classFinset j).orderEmbOfFin_mem rfl q)).2
    exact Quotient.exact (hrepr.trans henum.symm)
  have hBlocks : BlocksNotGaugePhaseEquiv (fun j => blocks (reprFn j)) := by
    intro j k hjk hdim hGPE
    have hphase : MPVPhaseEquiv blocks (reprFn j) (reprFn k) :=
      MPVBlockPhaseEquiv.of_gaugePhaseEquiv_cast (blocks (reprFn j)) (blocks (reprFn k)) hdim hGPE
    have hquot : Quotient.mk (mpvPhaseSetoid blocks) (reprFn j) =
        Quotient.mk (mpvPhaseSetoid blocks) (reprFn k) :=
      Quotient.sound hphase
    have hclass : classOf j = classOf k :=
      (hrepr_mem j).symm.trans (hquot.trans (hrepr_mem k))
    apply hjk
    simpa [classOf, e] using congrArg e hclass
  have hRegroup : ∀ (f : Fin r → ℂ),
      ∑ j : Fin g, ∑ q : Fin (copiesFn j), f (enumFn j q) = ∑ k : Fin r, f k := by
    intro f
    have inner_eq : ∀ j : Fin g,
        ∑ q : Fin (copiesFn j), f (enumFn j q) = ∑ k ∈ classFinset j, f k := by
      intro j
      rw [← Finset.map_orderEmbOfFin_univ (classFinset j) rfl, Finset.sum_map]
      rfl
    simp_rw [inner_eq]
    calc ∑ j : Fin g, ∑ k ∈ classFinset j, f k
        = ∑ k ∈ Finset.biUnion Finset.univ classFinset, f k :=
            (Finset.sum_biUnion hClass_disj).symm
      _ = ∑ k ∈ Finset.univ, f k := by rw [hClass_cover]
      _ = ∑ k : Fin r, f k := rfl
  exact {
    g := g
    copies := copiesFn
    copiesPos := hcopies_pos
    enum := enumFn
    repr := reprFn
    enum_phase := hEnum_phase
    blocks_not_equiv := hBlocks
    regroup := hRegroup
  }

/-- The distinguished first member of each concrete phase class is its chosen
representative.

This is the normalization used for the copy labelled $k=1$ in the proof of
Proposition 4.13 of arXiv:1606.00608, line 1898. -/
@[simp] theorem mpvPhaseClassData_enum_zero_eq_repr
    {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (j : Fin (mpvPhaseClassData blocks).g) :
    (mpvPhaseClassData blocks).enum j
        ⟨0, (mpvPhaseClassData blocks).copiesPos j⟩ =
      (mpvPhaseClassData blocks).repr j :=
  rfl

end MPSTensor
