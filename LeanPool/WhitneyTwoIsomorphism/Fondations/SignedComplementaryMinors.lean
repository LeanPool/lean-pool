/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.OrderedMinors

/-! # Signed complementary minors — IX.J.3 -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {m n R : Type*}
/-- Laplace expansion along a prescribed vertex unit column. -/
theorem det_eq_signed_minor_of_unitColumn [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1))
    (h : ∀ k, A k j = if k = i then 1 else 0) :
    A.det = (-1 : R) ^ ((i : ℕ) + (j : ℕ)) *
      (A.submatrix i.succAbove j.succAbove).det := by
  classical
  rw [Matrix.det_succ_column A j]
  simp only [h, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp

/-- Deleting a later position preserves every earlier numerical index. -/
theorem succAbove_val_eq_of_lt {n : ℕ}
    (p : Fin (n + 1)) (i : Fin n) (h : (i : ℕ) < (p : ℕ)) :
    (p.succAbove i : ℕ) = (i : ℕ) := by
  have hi : i.castSucc < p := by
    exact h
  rw [Fin.succAbove_of_castSucc_lt p i hi]
  rfl

/-- Removing the greatest root leaves the numerical positions of all earlier roots unchanged. -/
def truncateRootEnumeration {n k : ℕ}
    (r : Fin (k + 1) → Fin (n + 1)) (hr : StrictMono r) (i : Fin k) : Fin n :=
  ⟨(r i.castSucc).val, by
    have hi : i.castSucc < Fin.last k := by
      change i.val < k
      exact i.isLt
    have hh := hr hi
    have hp := (r (Fin.last k)).isLt
    change (r i.castSucc).val < (r (Fin.last k)).val at hh
    omega⟩

theorem truncateRootEnumeration_val {n k : ℕ}
    (r : Fin (k + 1) → Fin (n + 1)) (hr : StrictMono r) (i : Fin k) :
    (truncateRootEnumeration r hr i).val = (r i.castSucc).val := rfl

theorem truncateRootEnumeration_strictMono {n k : ℕ}
    (r : Fin (k + 1) → Fin (n + 1)) (hr : StrictMono r) :
    StrictMono (truncateRootEnumeration r hr) := by
  intro i j hij
  change (r i.castSucc).val < (r j.castSucc).val
  exact hr (show i.castSucc < j.castSucc from hij)

theorem succAbove_truncateRootEnumeration {n k : ℕ}
    (r : Fin (k + 1) → Fin (n + 1)) (hr : StrictMono r) (i : Fin k) :
    (r (Fin.last k)).succAbove (truncateRootEnumeration r hr i) =
      r i.castSucc := by
  apply Fin.ext
  rw [succAbove_val_eq_of_lt]
  · rfl
  · change (r i.castSucc).val < (r (Fin.last k)).val
    exact hr (show i.castSucc < Fin.last k from i.isLt)

/-- The sum of root positions splits into the truncated sum and the greatest root. -/
theorem sum_rootPositions_truncate {n k : ℕ}
    (r : Fin (k + 1) → Fin (n + 1)) (hr : StrictMono r) :
    (∑ i : Fin (k + 1), (r i).val) =
      (∑ i : Fin k, (truncateRootEnumeration r hr i).val) +
        (r (Fin.last k)).val := by
  rw [Fin.sum_univ_castSucc]
  rfl

/-- Exponent of the complementary-minor sign for trailing unit columns. -/
def augmentedMinorExponent {m k : ℕ}
    (r : Fin k → Fin (m + k)) : ℕ :=
  (∑ i : Fin k, (r i).val) + ∑ i : Fin k, (m + i.val)

/-- The exponent splits exactly according to the last-column Laplace expansion. -/
theorem augmentedMinorExponent_truncate {m k : ℕ}
    (r : Fin (k + 1) → Fin (m + (k + 1))) (hr : StrictMono r) :
    augmentedMinorExponent r =
      augmentedMinorExponent (truncateRootEnumeration r hr) +
        ((r (Fin.last k)).val + (m + k)) := by
  unfold augmentedMinorExponent
  rw [sum_rootPositions_truncate r hr]
  rw [Fin.sum_univ_castSucc (fun i : Fin (k + 1) => m + i.val)]
  simp only [Fin.val_castSucc, Fin.val_last]
  omega

/-- The sign factor splits multiplicatively over the last unit column. -/
theorem augmentedMinorSign_truncate {R : Type*} [CommRing R] {m k : ℕ}
    (r : Fin (k + 1) → Fin (m + (k + 1))) (hr : StrictMono r) :
    (-1 : R) ^ augmentedMinorExponent r =
      (-1 : R) ^ ((r (Fin.last k)).val + (m + k)) *
        (-1 : R) ^ augmentedMinorExponent (truncateRootEnumeration r hr) := by
  rw [augmentedMinorExponent_truncate r hr, pow_add, mul_comm]

/-- Removing the greatest root preserves the remaining unit-column entries. -/
theorem unitEntry_truncateRootEnumeration {R : Type*} [Zero R] [One R]
    {n k : ℕ} (r : Fin (k + 1) → Fin (n + 1)) (hr : StrictMono r)
    (i : Fin n) (j : Fin k) :
    (if (r (Fin.last k)).succAbove i = r j.castSucc then (1 : R) else 0) =
      (if i = truncateRootEnumeration r hr j then 1 else 0) := by
  rw [← succAbove_truncateRootEnumeration r hr j]
  have he : (r (Fin.last k)).succAbove i =
      (r (Fin.last k)).succAbove (truncateRootEnumeration r hr j) ↔
        i = truncateRootEnumeration r hr j :=
    (Fin.strictMono_succAbove _).injective.eq_iff
  simp only [he]

/-- Deleting the last unit column and its root row preserves all earlier unit columns. -/
theorem unitColumns_submatrix_truncate {R : Type*} [Zero R] [One R]
    {n k : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (r : Fin (k + 1) → Fin (n + 1)) (hr : StrictMono r)
    (c : Fin (k + 1) → Fin (n + 1)) (hc : StrictMono c)
    (h : ∀ i j, A i (c j) = if i = r j then 1 else 0)
    (i : Fin n) (j : Fin k) :
    (A.submatrix (r (Fin.last k)).succAbove (c (Fin.last k)).succAbove)
      i (truncateRootEnumeration c hc j) =
        (if i = truncateRootEnumeration r hr j then 1 else 0) := by
  change A ((r (Fin.last k)).succAbove i)
    ((c (Fin.last k)).succAbove (truncateRootEnumeration c hc j)) = _
  rw [succAbove_truncateRootEnumeration c hc j, h]
  exact unitEntry_truncateRootEnumeration r hr i j

/-- The surviving non-root positions are exactly the original non-root positions. -/
theorem truncateRootEnumeration_complement_iff {n k : ℕ}
    (r : Fin (k + 1) → Fin (n + 1)) (hr : StrictMono r) (i : Fin n) :
    (∀ j : Fin k, i ≠ truncateRootEnumeration r hr j) ↔
      (∀ j : Fin (k + 1), (r (Fin.last k)).succAbove i ≠ r j) := by
  constructor
  · intro h j hj
    by_cases hjlast : j = Fin.last k
    · subst j
      exact Fin.succAbove_ne _ _ hj
    · have hjlt : j.val < k := by
        have hb := j.isLt
        have hn : j.val ≠ k := by
          intro he
          apply hjlast
          apply Fin.ext
          exact he
        omega
      let j0 : Fin k := ⟨j.val, hjlt⟩
      have he : j0.castSucc = j := by
        apply Fin.ext
        rfl
      apply h j0
      apply (Fin.strictMono_succAbove (r (Fin.last k))).injective
      rw [succAbove_truncateRootEnumeration r hr j0, he]
      exact hj
  · intro h j hj
    apply h j.castSucc
    rw [hj, succAbove_truncateRootEnumeration r hr j]

/-- Pull back a complementary enumeration through the deletion of one position. -/
noncomputable def truncateComplementEnumeration {n m : ℕ}
    (p : Fin (n + 1)) (s : Fin m → Fin (n + 1))
    (hs : ∀ i, s i ≠ p) : Fin m → Fin n :=
  fun i => Classical.choose (Fin.exists_succAbove_eq (hs i))

theorem succAbove_truncateComplementEnumeration {n m : ℕ}
    (p : Fin (n + 1)) (s : Fin m → Fin (n + 1))
    (hs : ∀ i, s i ≠ p) (i : Fin m) :
    p.succAbove (truncateComplementEnumeration p s hs i) = s i :=
  Classical.choose_spec (Fin.exists_succAbove_eq (hs i))

theorem truncateComplementEnumeration_strictMono {n m : ℕ}
    (p : Fin (n + 1)) (s : Fin m → Fin (n + 1))
    (hs : ∀ i, s i ≠ p) (hm : StrictMono s) :
    StrictMono (truncateComplementEnumeration p s hs) := by
  intro i j hij
  by_contra hn
  have hh := (Fin.strictMono_succAbove p).monotone (le_of_not_gt hn)
  rw [succAbove_truncateComplementEnumeration, succAbove_truncateComplementEnumeration] at hh
  exact (not_le_of_gt (hm hij)) hh

/-- Complementary positions remain disjoint from all truncated roots. -/
theorem truncateComplementEnumeration_disjoint {n m k : ℕ}
    (r : Fin (k + 1) → Fin (n + 1)) (hr : StrictMono r)
    (s : Fin m → Fin (n + 1)) (hs : ∀ i j, s i ≠ r j) (i : Fin m) :
    ∀ j : Fin k,
      truncateComplementEnumeration (r (Fin.last k)) s
        (fun a => hs a (Fin.last k)) i ≠ truncateRootEnumeration r hr j := by
  apply (truncateRootEnumeration_complement_iff r hr _).mpr
  rw [succAbove_truncateComplementEnumeration]
  exact hs i

/-- Taking a complementary submatrix commutes with deletion of an excluded row and column. -/
theorem submatrix_truncateComplementEnumeration {R : Type*} {n m : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (p q : Fin (n + 1)) (s t : Fin m → Fin (n + 1))
    (hs : ∀ i, s i ≠ p) (ht : ∀ j, t j ≠ q) :
    (A.submatrix p.succAbove q.succAbove).submatrix
      (truncateComplementEnumeration p s hs)
      (truncateComplementEnumeration q t ht) = A.submatrix s t := by
  ext i j
  change A (p.succAbove (truncateComplementEnumeration p s hs i))
    (q.succAbove (truncateComplementEnumeration q t ht j)) = A (s i) (t j)
  rw [succAbove_truncateComplementEnumeration, succAbove_truncateComplementEnumeration]

/-- The determinant of the complementary minor is unchanged by the intermediate deletion. -/
theorem det_submatrix_truncateComplementEnumeration {R : Type*} [CommRing R]
    {n m : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (p q : Fin (n + 1)) (s t : Fin m → Fin (n + 1))
    (hs : ∀ i, s i ≠ p) (ht : ∀ j, t j ≠ q) :
    ((A.submatrix p.succAbove q.succAbove).submatrix
      (truncateComplementEnumeration p s hs)
      (truncateComplementEnumeration q t ht)).det = (A.submatrix s t).det := by
  rw [submatrix_truncateComplementEnumeration A p q s t hs ht]

/-- A strictly increasing enumeration of Fin into itself is the identity. -/
theorem strictMono_fin_self_eq_id {m : ℕ}
    (s : Fin m → Fin m) (hs : StrictMono s) : s = id := by
  have hc : (Finset.univ : Finset (Fin m)).card = m := by simp
  have h1 := Finset.orderEmbOfFin_unique hc (f := s)
    (fun i => Finset.mem_univ (s i)) hs
  have h2 := Finset.orderEmbOfFin_unique hc (f := id)
    (fun i => Finset.mem_univ i) (fun _ _ h => h)
  exact h1.trans h2.symm

/-- Base case of the signed complementary-minor identity: no unit columns. -/
theorem det_signedComplement_zero {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R)
    (r : Fin 0 → Fin m) (s t : Fin m → Fin m)
    (hs : StrictMono s) (ht : StrictMono t) :
    A.det = (-1 : R) ^ augmentedMinorExponent (m := m) (k := 0) r *
      (A.submatrix s t).det := by
  rw [strictMono_fin_self_eq_id s hs, strictMono_fin_self_eq_id t ht]
  have he : augmentedMinorExponent (m := m) (k := 0) r = 0 := by
    simp [augmentedMinorExponent]
  rw [he, pow_zero, one_mul]
  rfl

/-- The leading columns of a matrix with trailing unit columns. -/
def leadingColumnIndex (m k : ℕ) (i : Fin m) : Fin (m + k) :=
  ⟨i.val, by have hi := i.isLt; omega⟩

/-- The positions of the trailing unit columns. -/
def trailingColumnIndex (m k : ℕ) (j : Fin k) : Fin (m + k) :=
  ⟨m + j.val, by have hj := j.isLt; omega⟩

theorem leadingColumnIndex_strictMono (m k : ℕ) :
    StrictMono (leadingColumnIndex m k) := by
  intro i j hij
  exact hij

theorem trailingColumnIndex_strictMono (m k : ℕ) :
    StrictMono (trailingColumnIndex m k) := by
  intro i j hij
  change m + i.val < m + j.val
  exact Nat.add_lt_add_left hij m

theorem trailingColumnIndex_last (m k : ℕ) :
    trailingColumnIndex m (k + 1) (Fin.last k) = Fin.last (m + k) := by
  apply Fin.ext
  rfl

theorem leadingColumnIndex_ne_last (m k : ℕ) (i : Fin m) :
    leadingColumnIndex m (k + 1) i ≠ Fin.last (m + k) := by
  intro h
  have hh := congrArg Fin.val h
  change i.val = m + k at hh
  have hi := i.isLt
  omega

theorem succAbove_last_leadingColumnIndex (m k : ℕ) (i : Fin m) :
    (Fin.last (m + k)).succAbove (leadingColumnIndex m k i) =
      leadingColumnIndex m (k + 1) i := by
  rw [Fin.succAbove_last]
  apply Fin.ext
  rfl

theorem succAbove_last_trailingColumnIndex (m k : ℕ) (j : Fin k) :
    (Fin.last (m + k)).succAbove (trailingColumnIndex m k j) =
      trailingColumnIndex m (k + 1) j.castSucc := by
  rw [Fin.succAbove_last]
  apply Fin.ext
  rfl

/-- Signed complementary-minor identity for a matrix with trailing unit columns. -/
theorem det_eq_signedComplement_of_trailingUnitColumns
    {R : Type*} [CommRing R] {m k : ℕ}
    (A : Matrix (Fin (m + k)) (Fin (m + k)) R)
    (r : Fin k → Fin (m + k)) (s : Fin m → Fin (m + k))
    (hr : StrictMono r) (hs : StrictMono s)
    (hd : ∀ i j, s i ≠ r j)
    (hu : ∀ i j, A i (trailingColumnIndex m k j) =
      if i = r j then 1 else 0) :
    A.det = (-1 : R) ^ augmentedMinorExponent r *
      (A.submatrix s (leadingColumnIndex m k)).det := by
  induction k with
  | zero =>
    exact det_signedComplement_zero A r s (leadingColumnIndex m 0)
      hs (leadingColumnIndex_strictMono m 0)
  | succ k ih =>
    let p := r (Fin.last k)
    let q := Fin.last (m + k)
    let A0 := A.submatrix p.succAbove q.succAbove
    let r0 := truncateRootEnumeration r hr
    let s0 := truncateComplementEnumeration p s (fun i => hd i (Fin.last k))
    have hr0 : StrictMono r0 := truncateRootEnumeration_strictMono r hr
    have hs0 : StrictMono s0 := truncateComplementEnumeration_strictMono p s _ hs
    have hd0 : ∀ i j, s0 i ≠ r0 j := truncateComplementEnumeration_disjoint r hr s hd
    have hlast : ∀ i, A i q = if i = p then 1 else 0 := by
      intro i
      change A i (Fin.last (m + k)) = _
      rw [← trailingColumnIndex_last m k]
      exact hu i (Fin.last k)
    have hu0 : ∀ i j, A0 i (trailingColumnIndex m k j) =
        if i = r0 j then 1 else 0 := by
      intro i j
      change A (p.succAbove i) (q.succAbove (trailingColumnIndex m k j)) = _
      change A (p.succAbove i) ((Fin.last (m + k)).succAbove (trailingColumnIndex m k j)) = _
      rw [succAbove_last_trailingColumnIndex, hu]
      exact unitEntry_truncateRootEnumeration r hr i j
    have hminor : A0.submatrix s0 (leadingColumnIndex m k) =
        A.submatrix s (leadingColumnIndex m (k + 1)) := by
      ext i j
      change A (p.succAbove (s0 i)) (q.succAbove (leadingColumnIndex m k j)) =
        A (s i) (leadingColumnIndex m (k + 1) j)
      change A (p.succAbove (truncateComplementEnumeration p s _ i))
        ((Fin.last (m + k)).succAbove (leadingColumnIndex m k j)) = _
      rw [succAbove_truncateComplementEnumeration, succAbove_last_leadingColumnIndex]
    have hstep := ih A0 r0 s0 hr0 hs0 hd0 hu0
    rw [hminor] at hstep
    calc
      A.det = (-1 : R) ^ ((p : ℕ) + (q : ℕ)) * A0.det :=
        det_eq_signed_minor_of_unitColumn A p q hlast
      _ = (-1 : R) ^ ((p : ℕ) + (q : ℕ)) *
          ((-1 : R) ^ augmentedMinorExponent r0 *
            (A.submatrix s (leadingColumnIndex m (k + 1))).det) := by rw [hstep]
      _ = (-1 : R) ^ augmentedMinorExponent r *
          (A.submatrix s (leadingColumnIndex m (k + 1))).det := by
        rw [← mul_assoc, augmentedMinorSign_truncate r hr]
        rfl

/-- The ordered enumerations of a finite set and its complement are disjoint. -/
theorem orderEmbOfFin_complement_disjoint {n m k : ℕ}
    (P : Finset (Fin n)) (hp : P.card = k) (hc : Pᶜ.card = m)
    (i : Fin m) (j : Fin k) :
    Pᶜ.orderEmbOfFin hc i ≠ P.orderEmbOfFin hp j := by
  intro h
  have hi := Pᶜ.orderEmbOfFin_mem hc i
  have hj := P.orderEmbOfFin_mem hp j
  rw [h] at hi
  exact (Finset.mem_compl.mp hi) hj

/-- Signed complementary-minor identity with canonical ordered root sets. -/
theorem det_eq_signedComplement_of_orderedUnitColumns
    {R : Type*} [CommRing R] {m k : ℕ}
    (A : Matrix (Fin (m + k)) (Fin (m + k)) R)
    (P : Finset (Fin (m + k))) (hp : P.card = k) (hc : Pᶜ.card = m)
    (hu : ∀ i j, A i (trailingColumnIndex m k j) =
      if i = P.orderEmbOfFin hp j then 1 else 0) :
    A.det = (-1 : R) ^ augmentedMinorExponent (P.orderEmbOfFin hp) *
      (A.submatrix (Pᶜ.orderEmbOfFin hc) (leadingColumnIndex m k)).det := by
  exact det_eq_signedComplement_of_trailingUnitColumns A
    (P.orderEmbOfFin hp) (Pᶜ.orderEmbOfFin hc)
    (P.orderEmbOfFin hp).strictMono (Pᶜ.orderEmbOfFin hc).strictMono
    (orderEmbOfFin_complement_disjoint P hp hc) hu

/-- Summation over the canonical ordered enumeration equals summation over the finite set. -/
theorem sum_orderEmbOfFin_eq_sum {W M : Type*} [LinearOrder W] [AddCommMonoid M]
    (P : Finset W) {k : ℕ} (hp : P.card = k) (f : W → M) :
    (∑ i : Fin k, f (P.orderEmbOfFin hp i)) = ∑ p ∈ P, f p := by
  classical
  apply Finset.sum_bij (fun i _ => P.orderEmbOfFin hp i)
  · intro i _
    exact P.orderEmbOfFin_mem hp i
  · intro i _ j _ hij
    exact (P.orderEmbOfFin hp).injective hij
  · intro p hp0
    obtain ⟨i, hi⟩ := (P.orderIsoOfFin hp).surjective ⟨p, hp0⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    exact congrArg Subtype.val hi
  · intro i _
    rfl

/-- The augmented-minor exponent is the sum of deleted row and column positions. -/
theorem augmentedMinorExponent_orderEmbOfFin {m k : ℕ}
    (P : Finset (Fin (m + k))) (hp : P.card = k) :
    augmentedMinorExponent (P.orderEmbOfFin hp) =
      (∑ p ∈ P, p.val) + ∑ j : Fin k, (m + j.val) := by
  unfold augmentedMinorExponent
  rw [sum_orderEmbOfFin_eq_sum P hp Fin.val]

/-- Every power of minus one has square one over an arbitrary commutative ring. -/
theorem negOne_pow_sq_eq_one {R : Type*} [CommRing R] (n : ℕ) :
    ((-1 : R) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp

/-- A common contribution to two sign exponents cancels in their product. -/
theorem negOne_pow_common_cancel {R : Type*} [CommRing R] (a b t : ℕ) :
    (-1 : R) ^ (a + t) * (-1 : R) ^ (b + t) = (-1 : R) ^ (a + b) := by
  rw [pow_add, pow_add, pow_add]
  calc
    (-1 : R) ^ a * (-1 : R) ^ t * ((-1 : R) ^ b * (-1 : R) ^ t) =
        ((-1 : R) ^ a * (-1 : R) ^ b) * ((-1 : R) ^ t) ^ 2 := by ring
    _ = (-1 : R) ^ a * (-1 : R) ^ b := by rw [negOne_pow_sq_eq_one, mul_one]

/-- The canonical deleted-position sign is involutive. -/
theorem deletedPositionSign_sq {n : ℕ} (P Q : Finset (Fin n)) :
    deletedPositionSign P Q ^ 2 = 1 := by
  unfold deletedPositionSign
  exact negOne_pow_sq_eq_one _

/-- The two augmented-minor signs multiply to the canonical deleted-position sign. -/
theorem augmentedMinorSign_product {m k : ℕ}
    (P Q : Finset (Fin (m + k))) (hp : P.card = k) (hq : Q.card = k) :
    (-1 : ℤ) ^ augmentedMinorExponent (P.orderEmbOfFin hp) *
      (-1 : ℤ) ^ augmentedMinorExponent (Q.orderEmbOfFin hq) =
        deletedPositionSign P Q := by
  rw [augmentedMinorExponent_orderEmbOfFin P hp,
    augmentedMinorExponent_orderEmbOfFin Q hq]
  unfold deletedPositionSign
  exact negOne_pow_common_cancel _ _ _

/-- Ordered augmented determinant with explicit deleted-position exponent. -/
theorem det_eq_signedComplement_of_orderedUnitColumns_explicit
    {R : Type*} [CommRing R] {m k : ℕ}
    (A : Matrix (Fin (m + k)) (Fin (m + k)) R)
    (P : Finset (Fin (m + k))) (hp : P.card = k) (hc : Pᶜ.card = m)
    (hu : ∀ i j, A i (trailingColumnIndex m k j) =
      if i = P.orderEmbOfFin hp j then 1 else 0) :
    A.det = (-1 : R) ^ ((∑ p ∈ P, p.val) + ∑ j : Fin k, (m + j.val)) *
      (A.submatrix (Pᶜ.orderEmbOfFin hc) (leadingColumnIndex m k)).det := by
  rw [det_eq_signedComplement_of_orderedUnitColumns A P hp hc hu,
    augmentedMinorExponent_orderEmbOfFin P hp]

end Theorie.Reseaux
