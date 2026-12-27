/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import LeanPool.EulerOfficers.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Transversals and orthogonal Latin squares

Two Latin squares are orthogonal when each pair of symbols comes exactly once in the superposed
square. The file has the product construction, the squares `a x + y` over a finite field, the
transversals cut out by an orthogonal mate, and the bound of `n - 1` squares in a mutually
orthogonal family, which excludes the order `2`.

Adapted from `PaperLib/Combinatorics/LatinSquare/Orthogonality.lean` of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), release v4.36.0
(commit 73c76b4). Only the declarations used by the main theorem are kept, in the namespace
`EulerOfficers`; their proofs are unchanged.
-/

@[expose] public section

namespace EulerOfficers

section ArrayOrthogonality

variable {α β : Type*}

/-- A map `c : α → α` is a transversal of an array `L : α → α → α` when `c` is bijective and the
diagonal symbol map `x ↦ L x (c x)` is bijective. -/
def IsLatinTransversal (L : α → α → α) (c : α → α) : Prop :=
  Function.Bijective c ∧ Function.Bijective (fun x ↦ L x (c x))

/-- Two arrays `L₁, L₂ : α → α → α` are orthogonal when the joint superposition map
`(x, y) ↦ (L₁ x y, L₂ x y)` is a bijection on `α × α`. -/
def AreOrthogonalArrays (L₁ L₂ : α → α → α) : Prop :=
  Function.Bijective (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2))

/-- Characterization of `AreOrthogonalArrays L₁ L₂` by bijectivity of the joint superposition
map `(x, y) ↦ (L₁ x y, L₂ x y)`. -/
@[simp, grind =]
lemma areOrthogonalArrays_iff {L₁ L₂ : α → α → α} :
    AreOrthogonalArrays L₁ L₂ ↔
      Function.Bijective (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) :=
  Iff.rfl

/-- On a finite carrier `α`, two arrays `L₁, L₂` are orthogonal if and only if their joint
superposition map `(x, y) ↦ (L₁ x y, L₂ x y)` is injective. -/
theorem areOrthogonalArrays_iff_injective [Finite α] {L₁ L₂ : α → α → α} :
    AreOrthogonalArrays L₁ L₂ ↔
      Function.Injective (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) :=
  Finite.injective_iff_bijective.symm

/-- Orthogonality of arrays is symmetric. -/
theorem AreOrthogonalArrays.symm {L₁ L₂ : α → α → α} (h : AreOrthogonalArrays L₁ L₂) :
    AreOrthogonalArrays L₂ L₁ := by
  have hcomp :
      (fun p : α × α ↦ (L₂ p.1 p.2, L₁ p.1 p.2)) =
        (Equiv.prodComm α α) ∘ (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) := rfl
  rw [areOrthogonalArrays_iff, hcomp]
  exact (Equiv.prodComm α α).bijective.comp h

/-- Array orthogonality is preserved under simultaneous row and column permutations `σR, σC` and
independent symbol permutations `α₁, α₂`. -/
theorem AreOrthogonalArrays.comp_perm {L₁ L₂ : α → α → α} (h : AreOrthogonalArrays L₁ L₂)
    (σR σC α₁ α₂ : Equiv.Perm α) :
    AreOrthogonalArrays (fun x y ↦ α₁ (L₁ (σR x) (σC y)))
      (fun x y ↦ α₂ (L₂ (σR x) (σC y))) := by
  have hcomp :
      (fun p : α × α ↦ (α₁ (L₁ (σR p.1) (σC p.2)), α₂ (L₂ (σR p.1) (σC p.2)))) =
        (α₁.prodCongr α₂) ∘ (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) ∘
          (σR.prodCongr σC) := by
    ext ⟨x, y⟩ <;> rfl
  rw [areOrthogonalArrays_iff, hcomp]
  exact (α₁.prodCongr α₂).bijective.comp (h.comp (σR.prodCongr σC).bijective)

/-- MacNeish's Kronecker-product theorem for orthogonal arrays: the Cartesian products of two pairs
of orthogonal arrays are orthogonal on `α × β`. -/
theorem AreOrthogonalArrays.prod {L₁ L₂ : α → α → α} {M₁ M₂ : β → β → β}
    (hL : AreOrthogonalArrays L₁ L₂) (hM : AreOrthogonalArrays M₁ M₂) :
    AreOrthogonalArrays (fun p q : α × β ↦ (L₁ p.1 q.1, M₁ p.2 q.2))
      (fun p q : α × β ↦ (L₂ p.1 q.1, M₂ p.2 q.2)) := by
  let τ : (α × β) × (α × β) ≃ (α × α) × (β × β) := Equiv.prodProdProdComm α β α β
  have hcomp :
      (fun r : (α × β) × (α × β) ↦
          ((L₁ r.1.1 r.2.1, M₁ r.1.2 r.2.2), (L₂ r.1.1 r.2.1, M₂ r.1.2 r.2.2))) =
        τ.symm ∘ (Prod.map (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2))
          (fun q : β × β ↦ (M₁ q.1 q.2, M₂ q.1 q.2))) ∘ τ := by
    ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ <;> rfl
  rw [areOrthogonalArrays_iff, hcomp]
  exact τ.symm.bijective.comp ((hL.prodMap hM).comp τ.bijective)

end ArrayOrthogonality

/-! ### Bundled `LatinSquare` transversals, orthogonality, and MOLS -/

namespace LatinSquare

section DefsAndSymmetry

variable {ι α : Type*}

/-- A map `c : α → α` is a transversal of a bundled Latin square `L` when both `c` and
`x ↦ L x (c x)` are bijections on `α`. -/
def IsTransversal (L : LatinSquare α) (c : α → α) : Prop :=
  IsLatinTransversal L c

/-- A Latin square `L` admits a transversal when `L.IsTransversal c` holds for some `c : α → α`. -/
def HasTransversal (L : LatinSquare α) : Prop :=
  ∃ c : α → α, L.IsTransversal c

/-- Two bundled Latin squares `L₁, L₂` on `α` are orthogonal (each is an orthogonal mate of the
other) when `(x, y) ↦ (L₁ x y, L₂ x y)` is bijective on `α × α`. -/
def Orthogonal (L₁ L₂ : LatinSquare α) : Prop :=
  AreOrthogonalArrays L₁ L₂

/-- Characterization of `L₁.Orthogonal L₂` by bijectivity of the joint superposition map. -/
@[simp, grind =]
lemma orthogonal_iff {L₁ L₂ : LatinSquare α} :
    L₁.Orthogonal L₂ ↔ Function.Bijective (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) :=
  Iff.rfl

/-- On a finite carrier `α`, two Latin squares `L₁, L₂` are orthogonal if and only if their joint
superposition map is injective. -/
theorem orthogonal_iff_injective [Finite α] {L₁ L₂ : LatinSquare α} :
    L₁.Orthogonal L₂ ↔ Function.Injective (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) :=
  areOrthogonalArrays_iff_injective

/-- An indexed family `L : ι → LatinSquare α` consists of mutually orthogonal Latin squares when
`(L j).Orthogonal (L k)` holds for all distinct indices `j ≠ k`. -/
def AreMutuallyOrthogonal (L : ι → LatinSquare α) : Prop :=
  Pairwise (fun j k ↦ (L j).Orthogonal (L k))

/-- Characterization of `AreMutuallyOrthogonal L` by pairwise orthogonality for distinct indices. -/
@[simp, grind =]
lemma areMutuallyOrthogonal_iff {L : ι → LatinSquare α} :
    AreMutuallyOrthogonal L ↔ ∀ ⦃j k⦄, j ≠ k → (L j).Orthogonal (L k) :=
  Iff.rfl

/-- Orthogonality of Latin squares is symmetric. -/
theorem Orthogonal.symm {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) : L₂.Orthogonal L₁ :=
  AreOrthogonalArrays.symm h

/-- `LatinSquare.isotopicMap` preserves orthogonality when two Latin squares undergo the same row
and column permutations `σR, σC` and arbitrary independent symbol permutations `α₁, α₂`. -/
theorem Orthogonal.isotopicMap {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂)
    (σR σC α₁ α₂ : Equiv.Perm α) :
    (L₁.isotopicMap σR σC α₁).Orthogonal (L₂.isotopicMap σR σC α₂) := by
  simpa [Orthogonal] using AreOrthogonalArrays.comp_perm h σR.symm σC.symm α₁ α₂

end DefsAndSymmetry

section TransversalPartition

variable {α : Type*}

/-- If `L₁` and `L₂` are orthogonal Latin squares on `α`, then for every symbol `b : α` the
`b`-level column-selection map `x ↦ L₂.ldiv x b` is a transversal of `L₁`. -/
theorem Orthogonal.isTransversal_ldiv {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) (b : α) :
    L₁.IsTransversal (fun x ↦ L₂.ldiv x b) := by
  refine ⟨?_, ?_⟩
  · rw [Function.bijective_iff_existsUnique]
    intro y
    refine ⟨L₂.rdiv b y, L₂.ldiv_eq_iff.mpr (L₂.apply_rdiv b y),
      fun x hx ↦ (L₂.rdiv_eq_iff.mpr (L₂.ldiv_eq_iff.mp hx)).symm⟩
  · rw [Function.bijective_iff_existsUnique]
    intro a
    obtain ⟨⟨x, y⟩, hxy, huniq⟩ := h.existsUnique (a, b)
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    have hy : L₂.ldiv x b = y := L₂.ldiv_eq_iff.mpr h2
    refine ⟨x, ?_, fun x' hx' ↦ ?_⟩
    · dsimp only
      rw [hy]
      exact h1
    · have hp : (L₁ x' (L₂.ldiv x' b), L₂ x' (L₂.ldiv x' b)) = (a, b) := by
        rw [hx', L₂.apply_ldiv]
      exact (Prod.mk.inj (huniq (x', L₂.ldiv x' b) hp)).1

/-- Every Latin square that admits an orthogonal mate admits a transversal. -/
theorem Orthogonal.hasTransversal {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) :
    L₁.HasTransversal := by
  rcases isEmpty_or_nonempty α with hEmpty | ⟨⟨b⟩⟩
  · exact ⟨id, Function.bijective_id, fun x ↦ (IsEmpty.false x).elim,
      fun y ↦ (IsEmpty.false y).elim⟩
  · exact ⟨fun x ↦ L₂.ldiv x b, h.isTransversal_ldiv b⟩

/-- Row bijectivity for the orthogonal mate constructed from a row-bijective family of
transversals. -/
theorem bijective_orthogonalMate_row {c : α → α → α}
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) (x : α) :
    Function.Bijective (fun y ↦ (Equiv.ofBijective (fun b ↦ c b x) (hpart x)).symm y) :=
  (Equiv.ofBijective (fun b ↦ c b x) (hpart x)).symm.bijective

/-- Column bijectivity for the orthogonal mate constructed from a row-bijective family of
transversals. -/
theorem bijective_orthogonalMate_col {L₁ : LatinSquare α} {c : α → α → α}
    (htrans : ∀ b, L₁.IsTransversal (c b))
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) (y : α) :
    Function.Bijective (fun x ↦ (Equiv.ofBijective (fun b ↦ c b x) (hpart x)).symm y) := by
  rw [Function.bijective_iff_existsUnique]
  intro b
  obtain ⟨x, hx, huniq⟩ := (htrans b).1.existsUnique y
  refine ⟨x, (Equiv.ofBijective (fun b' ↦ c b' x) (hpart x)).symm_apply_eq.mpr hx.symm,
    fun x' hx' ↦ huniq x' ?_⟩
  exact ((Equiv.ofBijective (fun b' ↦ c b' x') (hpart x')).symm_apply_eq.mp hx').symm

/-- Construct an orthogonal mate of `L₁` from a family `c : α → α → α` of transversals of `L₁`
whose evaluations `b ↦ c b x` are bijective at every row `x`, sending `(x, y)` to the unique `b`
with `c b x = y`. -/
noncomputable def orthogonalMateOfTransversals {L₁ : LatinSquare α} {c : α → α → α}
    (htrans : ∀ b, L₁.IsTransversal (c b))
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) : LatinSquare α where
  toFun x y := (Equiv.ofBijective (fun b ↦ c b x) (hpart x)).symm y
  row_bijective := bijective_orthogonalMate_row hpart
  col_bijective := bijective_orthogonalMate_col htrans hpart

/-- Evaluating `orthogonalMateOfTransversals htrans hpart` at `(x, y)` returns the inverse of
`b ↦ c b x` applied to `y`. -/
@[simp, grind =]
lemma orthogonalMateOfTransversals_apply {L₁ : LatinSquare α} {c : α → α → α}
    (htrans : ∀ b, L₁.IsTransversal (c b))
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) (x y : α) :
    orthogonalMateOfTransversals htrans hpart x y =
      (Equiv.ofBijective (fun b ↦ c b x) (hpart x)).symm y := rfl

/-- Evaluating `orthogonalMateOfTransversals` along the `b`-th transversal `(x, c b x)` yields `b`.
-/
theorem orthogonalMateOfTransversals_apply_col {L₁ : LatinSquare α} {c : α → α → α}
    (htrans : ∀ b, L₁.IsTransversal (c b))
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) (b x : α) :
    orthogonalMateOfTransversals htrans hpart x (c b x) = b :=
  (Equiv.ofBijective (fun b' ↦ c b' x) (hpart x)).symm_apply_apply b

/-- Entry characterization of `orthogonalMateOfTransversals`: the `(x, y)`-entry equals `b` if and
only if `c b x = y`. -/
theorem orthogonalMateOfTransversals_apply_eq_iff {L₁ : LatinSquare α} {c : α → α → α}
    (htrans : ∀ b, L₁.IsTransversal (c b))
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) (x y b : α) :
    orthogonalMateOfTransversals htrans hpart x y = b ↔ c b x = y := by
  rw [orthogonalMateOfTransversals_apply, Equiv.symm_apply_eq]
  exact eq_comm

/-- The Latin square `orthogonalMateOfTransversals htrans hpart` is orthogonal to `L₁`. -/
theorem orthogonal_orthogonalMateOfTransversals {L₁ : LatinSquare α} {c : α → α → α}
    (htrans : ∀ b, L₁.IsTransversal (c b))
    (hpart : ∀ x, Function.Bijective (fun b ↦ c b x)) :
    L₁.Orthogonal (orthogonalMateOfTransversals htrans hpart) := by
  rw [orthogonal_iff, Function.bijective_iff_existsUnique]
  rintro ⟨a, b⟩
  obtain ⟨x, hx, huniq⟩ := (htrans b).2.existsUnique a
  refine ⟨(x, c b x), ?_, ?_⟩
  · ext
    · exact hx
    · exact orthogonalMateOfTransversals_apply_col htrans hpart b x
  · rintro ⟨x', y'⟩ hxy'
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy'
    have hy' : c b x' = y' :=
      (orthogonalMateOfTransversals_apply_eq_iff htrans hpart x' y' b).mp h2
    have hx' : x' = x := huniq x' (by dsimp only; rwa [hy'])
    exact Prod.ext hx' (hx' ▸ hy'.symm)

/-- Transversal-partition characterization of orthogonal mates: a Latin square `L₁` on an arbitrary
carrier `α` admits an orthogonal mate if and only if `α × α` can be partitioned into a
row-bijective `α`-indexed family of transversals of `L₁`. -/
theorem exists_orthogonal_iff_exists_transversal_partition (L₁ : LatinSquare α) :
    (∃ L₂ : LatinSquare α, L₁.Orthogonal L₂) ↔
      ∃ c : α → α → α, (∀ b, L₁.IsTransversal (c b)) ∧ ∀ x, Function.Bijective (fun b ↦ c b x) :=
  ⟨fun ⟨L₂, h⟩ ↦ ⟨fun b x ↦ L₂.ldiv x b, h.isTransversal_ldiv, L₂.ldiv_bijective⟩,
    fun ⟨_, htrans, hpart⟩ ↦
      ⟨orthogonalMateOfTransversals htrans hpart,
        orthogonal_orthogonalMateOfTransversals htrans hpart⟩⟩

end TransversalPartition

section Obstructions

/-- On any `2`-element carrier `α`, no Latin square admits a transversal. -/
theorem not_hasTransversal_of_card_eq_two {α : Type*} [Fintype α] (hcard : Fintype.card α = 2)
    (L : LatinSquare α) : ¬ L.HasTransversal := by
  rintro ⟨c, hc, hd⟩
  let e : α ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  have huniv : ∀ z : α, z = e.symm 0 ∨ z = e.symm 1 := by
    intro z
    have hfin : e z = 0 ∨ e z = 1 := by
      rcases e z with ⟨k, hk⟩
      match k with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | _ + 2 => omega
    rcases hfin with h0 | h1
    · exact Or.inl (e.eq_symm_apply.mpr h0)
    · exact Or.inr (e.eq_symm_apply.mpr h1)
  have hx : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
  have hcx : c (e.symm 1) ≠ c (e.symm 0) := hc.injective.ne hx.symm
  have hrow : L (e.symm 0) (c (e.symm 1)) ≠ L (e.symm 0) (c (e.symm 0)) :=
    (L.row_injective (e.symm 0)).ne hcx
  have hcol : L (e.symm 1) (c (e.symm 1)) ≠ L (e.symm 0) (c (e.symm 1)) :=
    (L.col_injective (c (e.symm 1))).ne hx.symm
  have hdiag : L (e.symm 1) (c (e.symm 1)) ≠ L (e.symm 0) (c (e.symm 0)) :=
    hd.injective.ne hx.symm
  rcases huniv (L (e.symm 0) (c (e.symm 0))) with h0 | h0 <;>
    rcases huniv (L (e.symm 0) (c (e.symm 1))) with h1 | h1 <;>
    rcases huniv (L (e.symm 1) (c (e.symm 1))) with h2 | h2 <;>
    grind

/-- Euler's order-`2` impossibility theorem: on any `2`-element carrier `α`, no two Latin squares
are orthogonal. -/
theorem not_orthogonal_of_card_eq_two {α : Type*} [Fintype α] (hcard : Fintype.card α = 2)
    (L₁ L₂ : LatinSquare α) : ¬ L₁.Orthogonal L₂ :=
  fun h ↦ not_hasTransversal_of_card_eq_two hcard L₁ h.hasTransversal

end Obstructions

section BoundsAndConstructions

/-- MacNeish's Kronecker-product theorem for bundled Latin squares: if `L₁` is orthogonal to `L₂`
on `α` and `M₁` is orthogonal to `M₂` on `β`, then `L₁.prod M₁` is orthogonal to `L₂.prod M₂` on
`α × β`. -/
theorem Orthogonal.prod {α β : Type*} {L₁ L₂ : LatinSquare α} {M₁ M₂ : LatinSquare β}
    (hL : L₁.Orthogonal L₂) (hM : M₁.Orthogonal M₂) :
    (L₁.prod M₁).Orthogonal (L₂.prod M₂) :=
  AreOrthogonalArrays.prod hL hM

/-- MacNeish's product theorem for mutually orthogonal families: taking componentwise direct
products of two `ι`-indexed MOLS families yields an `ι`-indexed MOLS family on `α × β`. -/
theorem AreMutuallyOrthogonal.prod {ι α β : Type*} {L : ι → LatinSquare α} {M : ι → LatinSquare β}
    (hL : AreMutuallyOrthogonal L) (hM : AreMutuallyOrthogonal M) :
    AreMutuallyOrthogonal (fun k ↦ (L k).prod (M k)) :=
  fun _ _ hjk ↦ (hL hjk).prod (hM hjk)

/-- The affine Latin square `(x, y) ↦ a * x + y` over a field `K` associated with a nonzero scalar
`a : Kˣ`. -/
def linearField {K : Type*} [Field K] (a : Kˣ) : LatinSquare K where
  toFun x y := (a : K) * x + y
  row_bijective x := (Equiv.addLeft ((a : K) * x)).bijective
  col_bijective y := (Equiv.addRight y).bijective.comp a.mulLeft_bijective

/-- Evaluating `linearField a` at `(x, y)` returns `(a : K) * x + y`. -/
@[simp, grind =]
lemma linearField_apply {K : Type*} [Field K] (a : Kˣ) (x y : K) :
    linearField a x y = (a : K) * x + y := rfl

/-- Over any field `K`, the affine Latin squares `linearField a` and `linearField b` for distinct
units `a ≠ b` in `Kˣ` are orthogonal. -/
theorem orthogonal_linearField {K : Type*} [Field K] {a b : Kˣ} (hab : a ≠ b) :
    (linearField a).Orthogonal (linearField b) := by
  have hsub : (a : K) - (b : K) ≠ 0 := sub_ne_zero.mpr (Units.ext_iff.not.mp hab)
  let Φ : K × K → K × K := fun p ↦ ((a : K) * p.1 + p.2, (b : K) * p.1 + p.2)
  let Ψ : K × K → K × K := fun q ↦
    (((a : K) - (b : K))⁻¹ * (q.1 - q.2),
      q.1 - (a : K) * (((a : K) - (b : K))⁻¹ * (q.1 - q.2)))
  change Function.Bijective Φ
  refine Function.bijective_iff_has_inverse.mpr ⟨Ψ, fun ⟨x, y⟩ ↦ ?_, fun ⟨u, v⟩ ↦ ?_⟩
  · have h1 : (a : K) * x + y - ((b : K) * x + y) = ((a : K) - (b : K)) * x := by ring
    ext <;> dsimp [Φ, Ψ]
    · rw [h1, inv_mul_cancel_left₀ hsub]
    · rw [h1, inv_mul_cancel_left₀ hsub]
      ring
  · ext <;> dsimp [Φ, Ψ]
    · ring
    · calc
        (b : K) * (((a : K) - (b : K))⁻¹ * (u - v)) +
            (u - (a : K) * (((a : K) - (b : K))⁻¹ * (u - v)))
          = u - ((a : K) - (b : K)) * (((a : K) - (b : K))⁻¹ * (u - v)) := by ring
        _ = u - (u - v) := by rw [mul_inv_cancel_left₀ hsub]
        _ = v := by ring

/-- Over any field `K`, the `Kˣ`-indexed family `linearField : Kˣ → LatinSquare K` is a family of
mutually orthogonal Latin squares. -/
theorem areMutuallyOrthogonal_linearField (K : Type*) [Field K] :
    AreMutuallyOrthogonal (linearField (K := K)) :=
  fun _ _ hab ↦ orthogonal_linearField hab

end BoundsAndConstructions

end LatinSquare

end EulerOfficers
