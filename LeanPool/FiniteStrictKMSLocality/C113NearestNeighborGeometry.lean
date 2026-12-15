/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ChainGeometry

/-! Actual nearest-neighbor restriction data on a finite, heterogeneous spin chain.
All onsite magnitudes are unrestricted. Global bond norm bounds, when used,
are explicit physical assumptions; no static commutation is assumed.
-/

@[expose] public section

noncomputable section
open Matrix Set Finset
open scoped BigOperators Kronecker Matrix.Norms.L2Operator
namespace C113.ChainGeometry
variable {N : ℕ}
variable (L : Fin N → Type*) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
/-- Classical decidability for membership in a set of chain sites. -/
local instance instDecidablePredFinMemSetLeanPool (S : Set (Fin N)) : DecidablePred (· ∈ S) :=
  Classical.decPred _
/-- The finite enumeration of a subset of chain sites. -/
local instance instFintypeElemFinLeanPool (S : Set (Fin N)) : Fintype S := Fintype.ofFinite S
/-- Classical decidable equality of restricted chain configurations. -/
local instance instDecidableEqCoordsFin (S : Set (Fin N)) : DecidableEq (Coords L S) :=
  Classical.decEq _

/-- Natural endpoints are clipped by the finite site set automatically. -/
def interval (l u : ℕ) : Set (Fin N) := {i | l ≤ i.val ∧ i.val < u}
/-- The singleton site set at the specified index. -/
def site (i : ℕ) : Set (Fin N) := {j | j.val = i}
/-- The two neighboring sites at the specified bond index. -/
def edge (i : ℕ) : Set (Fin N) := {j | j.val = i ∨ j.val = i+1}

/-- Local physical input matrices with arbitrary finite local dimensions. -/
structure LocalData where
  /-- The matrix of an onsite term in its single-site basis. -/
  localOnsite : (i : Fin N) → Matrix (Coords L (site i.val)) (Coords L (site i.val)) ℂ
  /-- The matrix of a bond term in its two-site basis. -/
  localBond : (i : Fin N) → Matrix (Coords L (edge i.val)) (Coords L (edge i.val)) ℂ
  onsiteHermitian : ∀ i, (localOnsite i).IsHermitian
  bondHermitian : ∀ i, (localBond i).IsHermitian

variable {L}
/-- The onsite operator extended by the identity, or zero outside the chain. -/
def LocalData.onsite (D : LocalData L) (i : ℕ) : Matrix (Config L) (Config L) ℂ :=
  if hi : i < N then extend L (site i) (D.localOnsite ⟨i,hi⟩) else 0

/-- The bond operator extended by the identity, or zero outside the chain. -/
def LocalData.bond (D : LocalData L) (i : ℕ) : Matrix (Config L) (Config L) ℂ :=
  if hi : i+1 < N then extend L (edge i) (D.localBond ⟨i,by omega⟩) else 0

lemma LocalData.onsite_support (D : LocalData L) (i : ℕ) :
    Supports L (site i) (D.onsite i) := by
  dsimp [LocalData.onsite]
  split_ifs
  · exact supports_extend L _ _
  · exact supports_zero L _

lemma LocalData.bond_support (D : LocalData L) (i : ℕ) :
    Supports L (edge i) (D.bond i) := by
  dsimp [LocalData.bond]
  split_ifs
  · exact supports_extend L _ _
  · exact supports_zero L _

lemma LocalData.onsite_hermitian (D : LocalData L) (i : ℕ) : (D.onsite i).IsHermitian := by
  dsimp [LocalData.onsite]
  split_ifs
  · exact extend_hermitian L _ (D.onsiteHermitian _)
  · simp [Matrix.IsHermitian]

lemma LocalData.bond_hermitian (D : LocalData L) (i : ℕ) : (D.bond i).IsHermitian := by
  dsimp [LocalData.bond]
  split_ifs
  · exact extend_hermitian L _ (D.bondHermitian _)
  · simp [Matrix.IsHermitian]

/-- Source restriction: only onsite terms and bonds entirely inside [l,u). -/
def LocalData.restrictedH (D : LocalData L) (l u : ℕ) : Matrix (Config L) (Config L) ℂ :=
  (∑ i ∈ Ico l u, D.onsite i) + (∑ i ∈ Ico l (u - 1), D.bond i)

lemma hermitian_sum {κ n : Type*} (s : Finset κ)
    (A : κ → Matrix n n ℂ) (hA : ∀ i ∈ s, (A i).IsHermitian) :
    (∑ i ∈ s, A i).IsHermitian := by
  change (∑ i ∈ s, A i)ᴴ = ∑ i ∈ s, A i
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (hA i hi).eq

lemma LocalData.restrictedH_hermitian (D : LocalData L) (l u : ℕ) :
    (D.restrictedH l u).IsHermitian :=
  (hermitian_sum _ _ (fun i _ => D.onsite_hermitian i)).add
    (hermitian_sum _ _ (fun i _ => D.bond_hermitian i))

/-- Exact right growth; the first added bond remains unrestricted. -/
lemma LocalData.restrictedH_right (D : LocalData L) {l u : ℕ} (hlu : l < u) :
    D.restrictedH l (u + 1) = D.restrictedH l u + D.onsite u + D.bond (u - 1) := by
  have hB : l ≤ u - 1 := by omega
  have hu : u = (u - 1) + 1 := by omega
  have hsons := sum_Ico_succ_top (by omega : l ≤ u) D.onsite
  have hsbond : (∑ i ∈ Ico l u, D.bond i) =
      (∑ i ∈ Ico l (u - 1), D.bond i) + D.bond (u - 1) := by
    conv_lhs => rw [hu]
    exact sum_Ico_succ_top hB D.bond
  simp only [LocalData.restrictedH, Nat.add_sub_cancel]
  rw [hsons, hsbond]
  abel

/-- Exact left growth from a nonempty prior restriction. -/
lemma LocalData.restrictedH_left (D : LocalData L) {l u : ℕ} (hlu : l + 1 < u) :
    D.restrictedH l u = D.restrictedH (l + 1) u + D.onsite l + D.bond l := by
  dsimp only [LocalData.restrictedH]
  rw [sum_eq_sum_Ico_succ_bot (by omega : l < u),
    sum_eq_sum_Ico_succ_bot (by omega : l < u - 1)]
  abel

variable [∀ i, Nonempty (L i)]

lemma LocalData.restrictedH_support (D : LocalData L) (l u : ℕ) :
    Supports L (interval l u) (D.restrictedH l u) := by
  apply Supports.add L
  · apply supports_sum L
    intro i hi
    apply (D.onsite_support i).mono L
    intro j hj
    have hm := Finset.mem_Ico.mp hi
    change j.val = i at hj
    change l ≤ j.val ∧ j.val < u
    omega
  · apply supports_sum L
    intro i hi
    apply (D.bond_support i).mono L
    intro j hj
    have hm := Finset.mem_Ico.mp hi
    change j.val = i ∨ j.val = i+1 at hj
    change l ≤ j.val ∧ j.val < u
    omega

lemma LocalData.onsite_commute_restrictedH (D : LocalData L) (l u i : ℕ) (hui : u ≤ i) :
    Commute (D.onsite i) (D.restrictedH l u) := by
  apply (D.onsite_support i).commute L (D.restrictedH_support l u)
  apply Set.disjoint_left.mpr
  intro j hj hi
  change j.val = i at hj
  change l ≤ j.val ∧ j.val < u at hi
  omega

lemma LocalData.bond_commute_restrictedH (D : LocalData L) (l u i : ℕ) (hui : u ≤ i) :
    Commute (D.bond i) (D.restrictedH l u) := by
  apply (D.bond_support i).commute L (D.restrictedH_support l u)
  apply Set.disjoint_left.mpr
  intro j hj hi
  change j.val = i ∨ j.val = i+1 at hj
  change l ≤ j.val ∧ j.val < u at hi
  omega

lemma LocalData.onsite_commute_supported (D : LocalData L) {Q : Matrix (Config L) (Config L) ℂ}
    {l u i : ℕ} (hQ : Supports L (interval l u) Q) (hui : u ≤ i) : Commute (D.onsite i) Q := by
  apply (D.onsite_support i).commute L hQ
  apply Set.disjoint_left.mpr
  intro j hj hi
  change j.val = i at hj
  change l ≤ j.val ∧ j.val < u at hi
  omega

lemma LocalData.bond_commute_supported (D : LocalData L) {Q : Matrix (Config L) (Config L) ℂ}
    {l u i : ℕ} (hQ : Supports L (interval l u) Q) (hui : u ≤ i) : Commute (D.bond i) Q := by
  apply (D.bond_support i).commute L hQ
  apply Set.disjoint_left.mpr
  intro j hj hi
  change j.val = i ∨ j.val = i+1 at hj
  change l ≤ j.val ∧ j.val < u at hi
  omega

omit [∀ i, Nonempty (L i)] in
/-- Literal equality of the locality recursion and the finite spin restriction. -/
lemma LocalData.hamiltonian_right (D : LocalData L) {l u : ℕ} (hlu : l < u) (r : ℕ) :
    C113.FactorialLocality.hamiltonian (D.restrictedH l u)
      (fun r => D.onsite (u + r)) (fun r => D.bond (u + r - 1)) r = D.restrictedH l (u + r) := by
  induction r with
  | zero => simp [C113.FactorialLocality.hamiltonian]
  | succ r ih =>
      rw [C113.FactorialLocality.hamiltonian, ih]
      simpa only [Nat.add_assoc] using (D.restrictedH_right (by omega : l < u + r)).symm

/-- All static geometric premises for FactorialLocality, derived from input tensors. -/
theorem LocalData.right_static (D : LocalData L) {Q : Matrix (Config L) (Config L) ℂ}
    {l u : ℕ} (hlu : l < u) (hQ : Supports L (interval l u) Q) :
    (∀ r, Commute (D.onsite (u + r))
      (C113.FactorialLocality.hamiltonian (D.restrictedH l u)
        (fun r => D.onsite (u + r)) (fun r => D.bond (u + r - 1)) r)) ∧
    (∀ r, Commute (D.onsite (u + r)) Q) ∧
    (∀ r, Commute (D.bond (u + (r + 1) - 1))
      (C113.FactorialLocality.hamiltonian (D.restrictedH l u)
        (fun r => D.onsite (u + r)) (fun r => D.bond (u + r - 1)) r)) ∧
    (∀ r, Commute (D.bond (u + (r + 1) - 1)) Q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    rw [D.hamiltonian_right hlu]
    exact D.onsite_commute_restrictedH l (u + r) (u + r) le_rfl
  · intro r
    exact D.onsite_commute_supported hQ (by omega)
  · intro r
    rw [D.hamiltonian_right hlu]
    exact D.bond_commute_restrictedH l (u + r) (u + (r + 1) - 1) (by omega)
  · intro r
    exact D.bond_commute_supported hQ (by omega)

end C113.ChainGeometry
