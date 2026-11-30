/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149EvenPseudoRemainder
public import LeanPool.C149.C149PolynomialDegreeBranches
public import LeanPool.C149.C149CHKernelInterface

/-! Uniform finite degree branches for a labeled lower family. The branch index
retains zero polynomials and constants. Each branch is a globally degree-bounded
symbolic list, rather than a premise about generic leading coefficients. -/

@[expose] public section

noncomputable section
open Polynomial
namespace C149.SymbolicDegreeBranches
open C149.PolynomialDegreeBranches C149.EvenPseudoRemainder
variable {R : Type*} [CommRing R]

/-- A zero-polynomial branch or a bounded index for the specialization degree. -/
abbrev Choice (N : ℕ) := Option (Fin (N+1))

/-- The polynomial truncated according to the chosen specialization branch. -/
def branchPoly (q : R[X]) {N : ℕ} : Choice N → R[X]
  | none => 0
  | some d => trunc q d.val

/-- The evaluated degree and coefficient conditions selecting a valid branch. -/
def Valid (f : R →+* ℝ) (q : R[X]) {N : ℕ} : Choice N → Prop
  | none => q.map f = 0
  | some d => (q.map f).natDegree = d.val ∧ q.map f ≠ 0

/-- The coefficients tested for the bounded degree branches of the input family. -/
def coeffTests (N : ℕ) (qs : List R[X]) : List R :=
  qs.flatMap (fun q => (List.range (N+1)).map q.coeff)

/-- Agreement of the evaluations on the tested coefficient signs. -/
def Agree (ts : List R) (f g : R →+* ℝ) : Prop :=
  ∀ a ∈ ts, SignType.sign (f a) = SignType.sign (g a)

/-- The symbolic pseudo-remainder for the chosen specialization degree. -/
def remBranch (N : ℕ) (p q : R[X]) : Choice N → R[X]
  | none => 0
  | some d => prem d.val (N-d.val+1) p (trunc q d.val)

lemma branchPoly_degree_le (q : R[X]) (N : ℕ) (b : Choice N) :
    (branchPoly q b).natDegree ≤ q.natDegree := by
  cases b with
  | none => simp [branchPoly]
  | some d =>
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [branchPoly, coeff_trunc, coeff_eq_zero_of_natDegree_lt hi]

lemma branchPoly_degree_bound (q : R[X]) (N : ℕ) (b : Choice N) :
    (branchPoly q b).natDegree ≤ N := by
  cases b with
  | none => simp [branchPoly]
  | some d => exact (natDegree_trunc_le q d.val).trans (by omega)

lemma branchPoly_map (f : R →+* ℝ) (q : R[X]) (N : ℕ) (b : Choice N)
    (hb : Valid f q b) : (branchPoly q b).map f = q.map f := by
  cases b with
  | none => simpa [branchPoly, Valid] using hb.symm
  | some d =>
    exact map_trunc_eq_map f q d.val (by simpa [Valid] using hb.1.le)

lemma exists_valid (f : R →+* ℝ) (q : R[X]) (N : ℕ) (hq : q.natDegree ≤ N) :
    ∃ b : Choice N, Valid f q b := by
  by_cases hz : q.map f = 0
  · exact ⟨none, hz⟩
  · exact ⟨some ⟨(q.map f).natDegree, by
      have h := (natDegree_map_le : (q.map f).natDegree ≤ q.natDegree)
      omega⟩, rfl, hz⟩

lemma coeff_agree_of_mem (N : ℕ) (qs : List R[X]) (f g : R →+* ℝ)
    (hs : Agree (coeffTests N qs) f g) (q : R[X]) (hq : q ∈ qs)
    (i : ℕ) (hi : i ≤ N) : SignType.sign (f (q.coeff i)) =
      SignType.sign (g (q.coeff i)) := by
  apply hs
  exact List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨i, by simp [hi], rfl⟩⟩

lemma valid_congr (f g : R →+* ℝ) (q : R[X]) (N : ℕ) (hq : q.natDegree ≤ N)
    (hs : ∀ i ≤ N, SignType.sign (f (q.coeff i)) = SignType.sign (g (q.coeff i)))
    (b : Choice N) : Valid f q b ↔ Valid g q b := by
  have hc : ∀ i ∈ Finset.range (q.natDegree+1),
      SignType.sign (f (q.coeff i)) = SignType.sign (g (q.coeff i)) := by
    intro i hi
    exact hs i (by simp only [Finset.mem_range] at hi; omega)
  cases b with
  | none =>
    change q.map f = 0 ↔ q.map g = 0
    rw [← zeroBranch_iff, ← zeroBranch_iff]
    exact zeroBranch_congr f g q hc
  | some d =>
    change (q.map f).natDegree = d.val ∧ q.map f ≠ 0 ↔
      (q.map g).natDegree = d.val ∧ q.map g ≠ 0
    by_cases hd : d.val ≤ q.natDegree
    · rw [← degreeBranch_iff, ← degreeBranch_iff]
      exact degreeBranch_congr f g q d.val (by simp [hd]) hc
    · have hf := (natDegree_map_le : (q.map f).natDegree ≤ q.natDegree)
      have hg := (natDegree_map_le : (q.map g).natDegree ≤ q.natDegree)
      constructor <;> rintro ⟨he, hz⟩ <;> omega

lemma remBranch_degree_lt (N : ℕ) (hN : 0 < N) (p q : R[X])
    (hp : p.natDegree ≤ N) (b : Choice N) :
    (remBranch N p q b).natDegree < N := by
  cases b with
  | none => simpa [remBranch] using hN
  | some d =>
    have hdeg := degree_prem_bound N d.val p (trunc q d.val) hp
      (natDegree_trunc_le q d.val)
    by_cases hz : prem d.val (N-d.val+1) p (trunc q d.val) = 0
    · simpa [remBranch, hz] using hN
    · have hh : (prem d.val (N-d.val+1) p (trunc q d.val)).natDegree < d.val :=
        (natDegree_lt_iff_degree_lt hz).mpr hdeg
      change (prem d.val (N-d.val+1) p (trunc q d.val)).natDegree < N
      omega

lemma sign_remBranch (f : R →+* ℝ) (N : ℕ) (p q : R[X]) (b : Choice N)
    (hb : Valid f q b) (hq : q.map f ≠ 0) (t : ℝ) (ht : (q.map f).eval t = 0) :
    SignType.sign (((remBranch N p q b).map f).eval t) =
      SignType.sign ((p.map f).eval t) := by
  cases b with
  | none => exact False.elim (hq hb)
  | some d =>
    have hb' : DegreeBranch f q d.val := (degreeBranch_iff f q d.val).mpr hb
    have he : (trunc q d.val).map f = q.map f :=
      map_trunc_eq_map_of_branch f q d.val hb'
    apply sign_map_prem_of_root f d.val (N-d.val+1) p (trunc q d.val) t
    · simpa [he] using ht
    · simpa [coeff_trunc] using hb'.1

end C149.SymbolicDegreeBranches
