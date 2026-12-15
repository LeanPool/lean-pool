/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualFiniteSelectors
public import LeanPool.BoseHubbardRootIdentification.C143ActualDiagonalBracket
public import Mathlib.Data.Finset.Union

/-!
# C143: actual interior drift and neighbor monomial actions

The representation is the actual unrestricted `MvPolynomial (Option V) ℂ`.
`none` is the arbitrary spectator root. The Hamiltonian is the literal accepted
ordered interior hopping sum and U/2 onsite Kerr sum. H1 allows complex J,U,
including zero, and every finite V, including the empty/singleton interior.

Natural subtraction is truncated. A zero donor has coefficient zero; the bare
truncated target exponent is never used to infer occupation preservation.
Only nonzero supported outputs of the actual operators receive preservation
conclusions. Root-neighbor creation raises interior total by one; its literal
reversed annihilation lowers it by one only on nonzero supported outputs.

This is the bounded actual H1/neighbor interface after the accepted W source.
There are no filtered H2/H3 operators, no-collision/Gram/leakage claims, physical
jets, general occupation sectors, Hilbert completion or new access assumptions.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualInteriorDriftMonomial

open scoped BigOperators
open AbPhLean.C143ActualRootAlgebra
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualPurePowers
open AbPhLean.C143ActualDiagonalBracket
open AbPhLean.C143ActualFiniteSelectors

universe u
variable {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

/-- The actual donor derivative is followed by receiver multiplication. -/
def hopExponent (m : Option V →₀ ℕ) (receiver donor : V) : Option V →₀ ℕ :=
  m - Finsupp.single (some donor) 1 + Finsupp.single (some receiver) 1

omit [Fintype V] in
/-- No distinct-site or positive-donor hypothesis is needed for the actual law. -/
theorem create_annihilate_monomial (i j : Option V)
    (m : Option V →₀ ℕ) (z : ℂ) :
    (create i * annihilate j) (MvPolynomial.monomial m z) =
      MvPolynomial.monomial (m - Finsupp.single j 1 + Finsupp.single i 1)
        (z * (m j : ℂ)) := by
  rw [mul_apply_eq_comp, annihilate_monomial, create_monomial]

omit [Fintype V] in
theorem interior_hop_monomial (receiver donor : V)
    (m : Option V →₀ ℕ) (z : ℂ) :
    (create (some receiver) * annihilate (some donor))
        (MvPolynomial.monomial m z) =
      MvPolynomial.monomial (hopExponent m receiver donor)
        (z * (m (some donor) : ℂ)) :=
  create_annihilate_monomial (some receiver) (some donor) m z

omit [Fintype V] in
/-- At zero donor occupation the actual polynomial is zero, regardless of target. -/
theorem interior_hop_zero_donor (receiver donor : V)
    (m : Option V →₀ ℕ) (z : ℂ) (hdonor : m (some donor) = 0) :
    (create (some receiver) * annihilate (some donor))
        (MvPolynomial.monomial m z) = 0 := by
  rw [interior_hop_monomial, hdonor]
  simp

omit [Fintype V] in
theorem hopExponent_root (m : Option V →₀ ℕ) (receiver donor : V) :
    hopExponent m receiver donor none = m none := by
  simp [hopExponent]

theorem interiorTotal_add (m t : Option V →₀ ℕ) :
    interiorTotal (m + t) = interiorTotal m + interiorTotal t := by
  simp only [interiorTotal, Finsupp.add_apply, Finset.sum_add_distrib]

theorem interiorTotal_single (v : V) (k : ℕ) :
    interiorTotal (Finsupp.single (some v) k) = k := by
  classical
  simp [interiorTotal, Finsupp.single_apply]

/-- Positivity is essential: natural subtraction otherwise truncates at zero. -/
theorem lower_interiorTotal (m : Option V →₀ ℕ) (donor : V)
    (hdonor : 0 < m (some donor)) :
    interiorTotal (m - Finsupp.single (some donor) 1) + 1 = interiorTotal m := by
  have h := congrArg (interiorTotal (V := V))
    (lower_raise_exponent_cancel (some donor) m 1 (by omega))
  simpa only [interiorTotal_add, interiorTotal_single] using h

theorem hopExponent_interiorTotal (m : Option V →₀ ℕ) (receiver donor : V)
    (hdonor : 0 < m (some donor)) :
    interiorTotal (hopExponent m receiver donor) = interiorTotal m := by
  rw [hopExponent, interiorTotal_add, interiorTotal_single]
  exact lower_interiorTotal m donor hdonor

/-- The Kerr sum is exactly the already accepted degree-two diagonal operator. -/
theorem interiorKerr_eq_D_two :
    (interiorKerr : Op V) = ((1 : ℂ) / 2) • D 2 := rfl

theorem interiorKerr_monomial (m : Option V →₀ ℕ) (z : ℂ) :
    interiorKerr (MvPolynomial.monomial m z) =
      MvPolynomial.monomial m
        (((1 : ℂ) / 2) * z * ∑ v : V, ((m (some v)).descFactorial 2 : ℂ)) := by
  rw [interiorKerr_eq_D_two, LinearMap.smul_apply, D_monomial,
    smul_smul, MvPolynomial.smul_monomial, smul_eq_mul]
  congr 1
  ring

/-- Every ordered interior adjacency occurs literally as in the accepted drift. -/
theorem interiorHopping_monomial (G : SimpleGraph (Option V))
    (m : Option V →₀ ℕ) (z : ℂ) :
    interiorHopping G (MvPolynomial.monomial m z) =
      ∑ receiver : V, ∑ donor : V,
        if G.Adj (some receiver) (some donor) then
          MvPolynomial.monomial (hopExponent m receiver donor)
            (z * (m (some donor) : ℂ)) else 0 := by
  classical
  simp only [interiorHopping, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro receiver _
  apply Finset.sum_congr rfl
  intro donor _
  by_cases h : G.Adj (some receiver) (some donor)
  · simp only [h, ite_true, interior_hop_monomial]
  · simp [h]

/-- H1: actual unrestricted ordered-edge hopping plus the exact onsite Kerr term. -/
theorem interiorDrift_monomial (G : SimpleGraph (Option V)) (J U : ℂ)
    (m : Option V →₀ ℕ) (z : ℂ) :
    interiorDrift G J U (MvPolynomial.monomial m z) =
      (∑ receiver : V, ∑ donor : V,
        if G.Adj (some receiver) (some donor) then
          MvPolynomial.monomial (hopExponent m receiver donor)
            (J * z * (m (some donor) : ℂ)) else 0) +
      MvPolynomial.monomial m
        ((U / 2) * z * ∑ v : V, ((m (some v)).descFactorial 2 : ℂ)) := by
  classical
  simp only [interiorDrift, LinearMap.add_apply, LinearMap.smul_apply,
    interiorHopping_monomial, interiorKerr_monomial]
  congr 1
  · simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro receiver _
    apply Finset.sum_congr rfl
    intro donor _
    by_cases h : G.Adj (some receiver) (some donor)
    · simp [h, MvPolynomial.smul_monomial, smul_eq_mul, mul_assoc]
    · simp [h]
  · rw [MvPolynomial.smul_monomial, smul_eq_mul]
    congr 1
    ring

/-! Two small finite-support eliminations; cancellation may delete terms. -/

omit [Fintype V] in
private theorem support_sum_term {ι : Type*} (s : Finset ι) (f : ι → Poly V)
    (t : Option V →₀ ℕ) (ht : t ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, t ∈ (f i).support := by
  classical
  exact Finset.mem_biUnion.mp (MvPolynomial.support_sum ht)

omit [Fintype V] in
private theorem monomial_support_data (m t : Option V →₀ ℕ) (z : ℂ)
    (ht : t ∈ (MvPolynomial.monomial m z).support) : t = m ∧ z ≠ 0 := by
  classical
  have htm : t = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)
  refine ⟨htm, ?_⟩
  subst t
  simpa using (MvPolynomial.mem_support_iff.mp ht)

/-- Nonzero H1 outputs preserve both the arbitrary root and the interior total. -/
theorem interiorDrift_monomial_support (G : SimpleGraph (Option V)) (J U : ℂ)
    (m t : Option V →₀ ℕ) (z : ℂ)
    (ht : t ∈ (interiorDrift G J U (MvPolynomial.monomial m z)).support) :
    t none = m none ∧ interiorTotal t = interiorTotal m := by
  classical
  rw [interiorDrift_monomial] at ht
  rcases Finset.mem_union.mp (MvPolynomial.support_add ht) with hhop | hkerr
  · obtain ⟨receiver, _, hr⟩ := support_sum_term Finset.univ _ t hhop
    obtain ⟨donor, _, hd⟩ := support_sum_term Finset.univ _ t hr
    by_cases ha : G.Adj (some receiver) (some donor)
    · rw [ite_eq_left ha] at hd
      obtain ⟨rfl, hc⟩ := monomial_support_data _ _ _ hd
      have hdonor : 0 < m (some donor) := by
        by_contra h
        have hz : m (some donor) = 0 := by omega
        exact hc (by simp [hz])
      exact ⟨hopExponent_root m receiver donor,
        hopExponent_interiorTotal m receiver donor hdonor⟩
    · simp [ha] at hd
  · obtain ⟨rfl, _⟩ := monomial_support_data _ _ _ hkerr
    exact ⟨rfl, rfl⟩

/-! Literal neighbor operators, with creation retained at zero occupation. -/

theorem neighbor_monomial (G : SimpleGraph (Option V))
    (m : Option V →₀ ℕ) (z : ℂ) :
    b G (MvPolynomial.monomial m z) =
      ∑ v : V, if G.Adj none (some v) then
        MvPolynomial.monomial (m - Finsupp.single (some v) 1)
          (z * (m (some v) : ℂ)) else 0 := by
  classical
  simp only [b, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : G.Adj none (some v)
  · simp only [h, ite_true, annihilate_monomial]
  · simp [h]

theorem neighborReverse_monomial (G : SimpleGraph (Option V))
    (m : Option V →₀ ℕ) (z : ℂ) :
    bReverse G (MvPolynomial.monomial m z) =
      ∑ v : V, if G.Adj none (some v) then
        MvPolynomial.monomial (m + Finsupp.single (some v) 1) z else 0 := by
  classical
  simp only [bReverse, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : G.Adj none (some v)
  · simp only [h, ite_true, create_monomial]
  · simp [h]

theorem neighbor_monomial_support (G : SimpleGraph (Option V))
    (m t : Option V →₀ ℕ) (z : ℂ)
    (ht : t ∈ (b G (MvPolynomial.monomial m z)).support) :
    t none = m none ∧ interiorTotal t + 1 = interiorTotal m := by
  classical
  rw [neighbor_monomial] at ht
  obtain ⟨v, _, hv⟩ := support_sum_term Finset.univ _ t ht
  by_cases ha : G.Adj none (some v)
  · rw [ite_eq_left ha] at hv
    obtain ⟨rfl, hc⟩ := monomial_support_data _ _ _ hv
    have hdonor : 0 < m (some v) := by
      by_contra h
      have hz : m (some v) = 0 := by omega
      exact hc (by simp [hz])
    exact ⟨by simp [Finsupp.tsub_apply], lower_interiorTotal m v hdonor⟩
  · simp [ha] at hv

theorem neighborReverse_monomial_support (G : SimpleGraph (Option V))
    (m t : Option V →₀ ℕ) (z : ℂ)
    (ht : t ∈ (bReverse G (MvPolynomial.monomial m z)).support) :
    t none = m none ∧ interiorTotal t = interiorTotal m + 1 := by
  classical
  rw [neighborReverse_monomial] at ht
  obtain ⟨v, _, hv⟩ := support_sum_term Finset.univ _ t ht
  by_cases ha : G.Adj none (some v)
  · rw [ite_eq_left ha] at hv
    obtain ⟨rfl, _⟩ := monomial_support_data _ _ _ hv
    exact ⟨by simp, by rw [interiorTotal_add, interiorTotal_single]⟩
  · simp [ha] at hv

end AbPhLean.C143ActualInteriorDriftMonomial
