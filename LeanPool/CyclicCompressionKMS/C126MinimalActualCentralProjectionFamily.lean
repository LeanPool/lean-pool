/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126FixedAlgebraKrausCommutant
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Data.Nat.Find
public import Lean.Elab.Tactic.Omega

/-!
# C126: existence of an actual minimal central projection family

The construction uses finite dimensionality and elementary projection
algebra to obtain the family, independently of block separation,
stabilizer theorems, and structural classifications of the algebra.

The dimension of the ambient matrix space gives a sufficient bound
for the existence proof. No sharp sector count is claimed.
-/

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix

namespace C126MinimalActualCentralProjectionFamily

open C126FaithfulSector C126FixedAlgebraKrausCommutant

variable {n e : Type*}
variable [Fintype n] [DecidableEq n]

/-- A central orthogonal projection in the actual supplied matrix algebra. -/
structure IsCentralProjection (A : StarSubalgebra ℂ (Op n)) (p : Op n) : Prop where
  mem : p ∈ A
  projection : IsStarProjection p
  central : ∀ X : Op n, X ∈ A → p * X = X * p

/-- Minimality is among CENTRAL orthogonal projections. It does not assert that
`p` has rank one or is a minimal projection of the possibly noncommutative A. -/
structure IsMinimalCentralProjection (A : StarSubalgebra ℂ (Op n)) (p : Op n) : Prop
    extends IsCentralProjection A p where
  nonzero : p ≠ 0
  minimal : ∀ q : Op n, IsCentralProjection A q → q * p = q → q = 0 ∨ q = p

/-- A finite family, represented without repeated matrices. Completeness and
minimality are conclusions of the maximum-cardinality argument below. -/
structure OrthogonalFamily (A : StarSubalgebra ℂ (Op n)) (s : Finset (Op n)) : Prop where
  centralProjection : ∀ p ∈ s, IsCentralProjection A p
  nonzero : ∀ p ∈ s, p ≠ 0
  orthogonal : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p * q = 0

variable {A : StarSubalgebra ℂ (Op n)} {p q : Op n} {s : Finset (Op n)}

theorem IsCentralProjection.orthogonalProjection (hp : IsCentralProjection A p) :
    OrthogonalProjection p := by
  refine ⟨?_, hp.projection.isIdempotentElem.eq⟩
  simpa only [Matrix.star_eq_conjTranspose] using hp.projection.isSelfAdjoint.star_eq

theorem IsCentralProjection.zero (A : StarSubalgebra ℂ (Op n)) :
    IsCentralProjection A 0 := by
  refine ⟨A.zero_mem, IsStarProjection.zero _, ?_⟩
  intro X hX
  simp only [zero_mul, mul_zero]

theorem IsCentralProjection.one (A : StarSubalgebra ℂ (Op n)) :
    IsCentralProjection A 1 := by
  refine ⟨A.one_mem, IsStarProjection.one _, ?_⟩
  intro X hX
  simp only [one_mul, mul_one]

theorem IsCentralProjection.one_sub (hp : IsCentralProjection A p) :
    IsCentralProjection A (1 - p) := by
  refine ⟨sub_mem A.one_mem hp.mem, hp.projection.one_sub, ?_⟩
  intro X hX
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  rw [hp.central X hX]

/-- The difference is an actual central orthogonal projection, rather than a
formal corner symbol. The order condition is the exact product identity. -/
theorem IsCentralProjection.sub (hp : IsCentralProjection A p)
    (hq : IsCentralProjection A q) (hqp : q * p = q) :
    IsCentralProjection A (p - q) := by
  refine ⟨sub_mem hp.mem hq.mem,
    hq.projection.sub_of_mul_eq_left hp.projection hqp, ?_⟩
  intro X hX
  simp only [sub_mul, mul_sub]
  rw [hp.central X hX, hq.central X hX]

theorem OrthogonalFamily.empty (A : StarSubalgebra ℂ (Op n)) :
    OrthogonalFamily A ∅ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

theorem OrthogonalFamily.mono (hs : OrthogonalFamily A s) {t : Finset (Op n)}
    (ht : t ⊆ s) : OrthogonalFamily A t := by
  exact ⟨fun p hp => hs.centralProjection p (ht hp),
    fun p hp => hs.nonzero p (ht hp),
    fun p hp q hq hpq => hs.orthogonal p (ht hp) q (ht hq) hpq⟩

theorem OrthogonalFamily.insert (hs : OrthogonalFamily A s)
    (hp : IsCentralProjection A p) (hp0 : p ≠ 0)
    (hps : ∀ q ∈ s, p * q = 0) : OrthogonalFamily A (insert p s) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp
    · exact hs.centralProjection q hq
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp0
    · exact hs.nonzero q hq
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hx_eq | hx_old
    · subst x
      have hy_old : y ∈ s := (Finset.mem_insert.mp hy).resolve_left (Ne.symm hxy)
      exact hps y hy_old
    · rcases Finset.mem_insert.mp hy with hy_eq | hy_old
      · subst y
        calc
          x * p = p * x := (hp.central x (hs.centralProjection x hx_old).mem).symm
          _ = 0 := hps x hx_old
      · exact hs.orthogonal x hx_old y hy_old hxy

theorem not_mem_of_nonzero_projection_of_orthogonal
    (hp : IsCentralProjection A p) (hp0 : p ≠ 0)
    (hps : ∀ q ∈ s, p * q = 0) : p ∉ s := by
  intro hmem
  exact hp0 (hp.projection.isIdempotentElem.eq.symm.trans (hps p hmem))

theorem OrthogonalFamily.mul_sum (hs : OrthogonalFamily A s) (hp : p ∈ s) :
    p * (∑ q ∈ s, q) = p := by
  classical
  calc
    p * (∑ q ∈ s, q) = ∑ q ∈ s, p * q := by rw [Finset.mul_sum]
    _ = p * p := Finset.sum_eq_single p
      (fun q hq hqp => hs.orthogonal p hp q hq (Ne.symm hqp))
      (fun h => (h hp).elim)
    _ = p := (hs.centralProjection p hp).projection.isIdempotentElem.eq

theorem OrthogonalFamily.sum_mul (hs : OrthogonalFamily A s) (hp : p ∈ s) :
    (∑ q ∈ s, q) * p = p := by
  classical
  calc
    (∑ q ∈ s, q) * p = ∑ q ∈ s, q * p := by rw [Finset.sum_mul]
    _ = p * p := Finset.sum_eq_single p
      (fun q hq hqp => hs.orthogonal q hq p hp hqp)
      (fun h => (h hp).elim)
    _ = p := (hs.centralProjection p hp).projection.isIdempotentElem.eq

theorem OrthogonalFamily.sum_centralProjection (hs : OrthogonalFamily A s) :
    IsCentralProjection A (∑ p ∈ s, p) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · exact A.toSubalgebra.sum_mem (fun p hp => (hs.centralProjection p hp).mem)
  · refine ⟨?_, ?_⟩
    · change (∑ p ∈ s, p) * (∑ p ∈ s, p) = ∑ p ∈ s, p
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun p hp => hs.mul_sum hp)
    · exact isSelfAdjoint_sum s
        (fun p hp => (hs.centralProjection p hp).projection.isSelfAdjoint)
  · intro X hX
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p hp => (hs.centralProjection p hp).central X hX)

/-- Multiplying a linear relation by a family member isolates its coefficient.
Thus no orthogonal nonzero family can exceed the ambient vector-space dimension.
This is the only finite-dimensional input to the construction. -/
theorem OrthogonalFamily.card_le (hs : OrthogonalFamily A s) :
    s.card ≤ Module.finrank ℂ (Op n) := by
  classical
  by_contra hle
  have hlt : Module.finrank ℂ (Op n) < s.card := Nat.lt_of_not_ge hle
  obtain ⟨f, hf, p, hp, hfp⟩ :=
    Module.exists_nontrivial_relation_of_finrank_lt_card (R := ℂ) hlt
  have hisolate : (∑ q ∈ s, f q • q) * p = f p • p := by
    calc
      (∑ q ∈ s, f q • q) * p = ∑ q ∈ s, f q • (q * p) := by
        simp only [Finset.sum_mul, Matrix.smul_mul]
      _ = f p • (p * p) := Finset.sum_eq_single p
        (fun q hq hqp => by rw [hs.orthogonal q hq p hp hqp, smul_zero])
        (fun h => (h hp).elim)
      _ = f p • p := by rw [(hs.centralProjection p hp).projection.isIdempotentElem.eq]
  have hz : f p • p = 0 := by rw [← hisolate, hf, zero_mul]
  exact hfp ((smul_eq_zero.mp hz).resolve_right (hs.nonzero p hp))

/-- This is a classical existence construction: maximize an achievable finite
cardinality bounded by the actual matrix-space dimension. No enumeration of
matrices or external solver is involved. -/
theorem exists_maximal_cardinality_family (A : StarSubalgebra ℂ (Op n)) :
    ∃ s : Finset (Op n), OrthogonalFamily A s ∧
      ∀ t : Finset (Op n), OrthogonalFamily A t → t.card ≤ s.card := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ s : Finset (Op n), OrthogonalFamily A s ∧ s.card = k
  have h0 : P 0 := ⟨∅, OrthogonalFamily.empty A, rfl⟩
  obtain ⟨s, hs, hcard⟩ := Nat.findGreatest_spec (P := P)
    (Nat.zero_le (Module.finrank ℂ (Op n))) h0
  refine ⟨s, hs, ?_⟩
  intro t ht
  rw [hcard]
  exact Nat.le_findGreatest (P := P) ht.card_le ⟨t, ht, rfl⟩

theorem complete_of_maximal_cardinality (hs : OrthogonalFamily A s)
    (hmax : ∀ t : Finset (Op n), OrthogonalFamily A t → t.card ≤ s.card) :
    ∑ p ∈ s, p = 1 := by
  classical
  let r : Op n := 1 - ∑ p ∈ s, p
  have hr : IsCentralProjection A r := hs.sum_centralProjection.one_sub
  have horth : ∀ q ∈ s, r * q = 0 := by
    intro q hq
    change (1 - ∑ p ∈ s, p) * q = 0
    rw [sub_mul, one_mul, hs.sum_mul hq, sub_self]
  have hr0 : r = 0 := by
    by_contra hr0
    have hrnot : r ∉ s :=
      not_mem_of_nonzero_projection_of_orthogonal hr hr0 horth
    have hcard := hmax (insert r s) (hs.insert hr hr0 horth)
    rw [Finset.card_insert_of_notMem hrnot] at hcard
    omega
  exact (sub_eq_zero.mp hr0).symm

/-- If a maximum-cardinality member had a proper nonzero central subprojection,
replace it by q and p-q. Both differences and all new zero products are proved
in the actual algebra; the contradiction increases the family cardinality by 1. -/
theorem minimal_of_maximal_cardinality (hs : OrthogonalFamily A s)
    (hmax : ∀ t : Finset (Op n), OrthogonalFamily A t → t.card ≤ s.card)
    (hp : p ∈ s) : IsMinimalCentralProjection A p := by
  classical
  refine ⟨hs.centralProjection p hp, hs.nonzero p hp, ?_⟩
  intro q hq hqp
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  by_cases hqp_eq : q = p
  · exact Or.inr hqp_eq
  exfalso
  let r : Op n := p - q
  have hr : IsCentralProjection A r := (hs.centralProjection p hp).sub hq hqp
  have hr0 : r ≠ 0 := by
    intro hz
    exact hqp_eq (sub_eq_zero.mp hz).symm
  have hqr : q * r = 0 := by
    change q * (p - q) = 0
    rw [mul_sub, hqp, hq.projection.isIdempotentElem.eq, sub_self]
  have hrq : r * q = 0 := (hq.central r hr.mem).symm.trans hqr
  let t : Finset (Op n) := s.erase p
  have ht : OrthogonalFamily A t := hs.mono (Finset.erase_subset _ _)
  have hqt : ∀ x ∈ t, q * x = 0 := by
    intro x hx
    have hx' : x ∈ s := Finset.mem_of_mem_erase hx
    have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
    calc
      q * x = (q * p) * x := by rw [hqp]
      _ = q * (p * x) := mul_assoc _ _ _
      _ = 0 := by rw [hs.orthogonal p hp x hx' (Ne.symm hxp), mul_zero]
  have hrt : ∀ x ∈ t, r * x = 0 := by
    intro x hx
    have hx' : x ∈ s := Finset.mem_of_mem_erase hx
    have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
    change (p - q) * x = 0
    rw [sub_mul, hs.orthogonal p hp x hx' (Ne.symm hxp), hqt x hx, sub_self]
  have hqnot : q ∉ t :=
    not_mem_of_nonzero_projection_of_orthogonal hq hq0 hqt
  have htq : OrthogonalFamily A (insert q t) := ht.insert hq hq0 hqt
  have hrtq : ∀ x ∈ insert q t, r * x = 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hrq
    · exact hrt x hx
  have hrnot : r ∉ insert q t :=
    not_mem_of_nonzero_projection_of_orthogonal hr hr0 hrtq
  have hrefined : OrthogonalFamily A (insert r (insert q t)) :=
    htq.insert hr hr0 hrtq
  have hcard := hmax (insert r (insert q t)) hrefined
  rw [Finset.card_insert_of_notMem hrnot,
    Finset.card_insert_of_notMem hqnot] at hcard
  have htcard : t.card = s.card - 1 := Finset.card_erase_of_mem hp
  have hspos : 0 < s.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

/-- Unconditional existence for ANY actual unital complex matrix star algebra.
No nonempty index assumption is needed: the zero-dimensional matrix algebra
has the empty complete family because its identity is zero. -/
theorem exists_complete_minimal_central_family (A : StarSubalgebra ℂ (Op n)) :
    ∃ s : Finset (Op n),
      (∀ p ∈ s, IsMinimalCentralProjection A p) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p * q = 0) ∧
      (∑ p ∈ s, p) = 1 := by
  obtain ⟨s, hs, hmax⟩ := exists_maximal_cardinality_family A
  exact ⟨s, fun p hp => minimal_of_maximal_cardinality hs hmax hp,
    hs.orthogonal, complete_of_maximal_cardinality hs hmax⟩

/-- Application to the ACCEPTED ACTUAL faithful fixed algebra. The family is
constructed from its actual predicate and every member is proved fixed; it is
not a supplied sector family. This does not prove stationary-output dependence
on central weights or the full noiseless-subsystem theorem. -/
theorem actual_fixed_exists_complete_minimal_central_family
    [Fintype e] [DecidableEq e]
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) :
    ∃ s : Finset (Op n),
      (∀ p ∈ s, IsMinimalCentralProjection
        (fixedStarSubalgebra σ hσ W hW hstationary) p) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p * q = 0) ∧
      (∑ p ∈ s, p) = 1 ∧
      (∀ p ∈ s, dual W p = p) := by
  obtain ⟨s, hminimal, horthogonal, hcomplete⟩ :=
    exists_complete_minimal_central_family (fixedStarSubalgebra σ hσ W hW hstationary)
  refine ⟨s, hminimal, horthogonal, hcomplete, ?_⟩
  intro p hp
  exact (mem_fixedStarSubalgebra σ hσ W hW hstationary p).mp
    (hminimal p hp).toIsCentralProjection.mem

end C126MinimalActualCentralProjectionFamily
