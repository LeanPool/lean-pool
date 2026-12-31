/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualNoCollisionGram

/-!
# C143: actual compressed edge bits on the bounded polynomial core

Every operator acts on the full Option V polynomial core. The unrestricted
coefficient identities use the actual occupation polynomials, without Boolean
values above their interpolation range. Nonzero actual H1/neighbor support
establishes the intermediate root and total BEFORE the final restricted P.
Every shell probe, including unequal spectator roots and assignments, is then
controlled by the accepted full Gram laws and nonzero factorial weights.

The final idempotence and all three commutation families have the explicit
interior-total <=M input bound. Root occupations remain arbitrary. Real J,U
and J nonzero are used only in hopping compression; the root family includes
label zero, singleton interiors and arbitrary root occupation. Empty interiors
have no edge indices. No finite Recipe/Access/SAME, physical response, target
counting, global Booleanity or generated-Lie product closure is claimed here.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualCompressedEdges

open scoped BigOperators ComplexConjugate
open AbPhLean.C143ActualRootAlgebra AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualOccupation AbPhLean.C143ActualFiniteSelectors
open AbPhLean.C143ActualRestrictedShell AbPhLean.C143ActualInteriorDriftMonomial
open AbPhLean.C143ActualFilteredHopping AbPhLean.C143ActualNoCollisionGram

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- An actual scalar polynomial evaluation, with no interpolation-range premise. -/
def selectorValue (L q : ℕ) (m : Option V →₀ ℕ) : ℂ :=
  ∑ v : V, (ellC L q).eval (m (some v) : ℂ)

omit [Fintype V] in
/-- Elementary coefficient extraction for a diagonal endomorphism. -/
private theorem diagonal_coeff (A : Op V) (a : (Option V →₀ ℕ) → ℂ)
    (hA : ∀ m z, A (MvPolynomial.monomial m z) =
      a m • MvPolynomial.monomial m z) (p : Poly V) (t : Option V →₀ ℕ) :
    (A p).coeff t = a t * p.coeff t := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m z =>
    rw [hA, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, MvPolynomial.coeff_monomial]
    by_cases h : t = m
    · subst t
      simp
    · simp [h]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq, mul_add]

private theorem collectiveSelector_coeff (L q : ℕ) (p : Poly V)
    (t : Option V →₀ ℕ) :
    (collectiveSelector L q p).coeff t = selectorValue L q t * p.coeff t :=
  diagonal_coeff _ _ (fun m z => occupation_monomial (ellC L q) m z) p t

private theorem shellOp_support_subset (p : Poly V) :
    (shellOp p).support ⊆ p.support := by
  intro t ht
  apply MvPolynomial.mem_support_iff.mpr
  intro hz
  have h := diagonal_coeff shellOp
    (fun m => ∏ i : Fin (Fintype.card V), selectorValue (shellMass (Fintype.card V))
      (3 * i.val) m)
    (fun m z => partial_monomial _ _ m z) p t
  exact (MvPolynomial.mem_support_iff.mp ht) (by rw [h, hz, mul_zero])

omit [Fintype V] in
/-- The scalar difference law is valid on every exponent, including above M+1. -/
private theorem diagonal_comm_coeff (A B : Op V) (a : (Option V →₀ ℕ) → ℂ)
    (hA : ∀ m z, A (MvPolynomial.monomial m z) =
      a m • MvPolynomial.monomial m z)
    (m t : Option V →₀ ℕ) (z : ℂ) :
    (comm A B (MvPolynomial.monomial m z)).coeff t =
      (a t - a m) * (B (MvPolynomial.monomial m z)).coeff t := by
  rw [comm_apply, AddMonoidAlgebra.coeff_sub_apply, diagonal_coeff A a hA, hA,
    map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  ring

private theorem filteredHop_coeff_monomial (G : SimpleGraph (Option V)) (J U : ℂ)
    (i j : Fin (Fintype.card V)) (m t : Option V →₀ ℕ) (z : ℂ) :
    (filteredHop G J U i j (MvPolynomial.monomial m z)).coeff t =
      J⁻¹ *
        (selectorValue (shellMass (Fintype.card V) + 1) (3 * j.val - 1) t -
         selectorValue (shellMass (Fintype.card V) + 1) (3 * j.val - 1) m) *
        (selectorValue (shellMass (Fintype.card V) + 1) (3 * i.val + 1) t -
         selectorValue (shellMass (Fintype.card V) + 1) (3 * i.val + 1) m) *
        (interiorDrift G J U (MvPolynomial.monomial m z)).coeff t := by
  rw [filteredHop, LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    diagonal_comm_coeff (downSelector j) _ _
      (fun m z => occupation_monomial (ellC _ _) m z),
    diagonal_comm_coeff (upSelector i) _ _
      (fun m z => occupation_monomial (ellC _ _) m z)]
  simp only [selectorValue]
  ring

private theorem filteredRootReverse_coeff_monomial (G : SimpleGraph (Option V))
    (i : Fin (Fintype.card V)) (m t : Option V →₀ ℕ) (z : ℂ) :
    (filteredRootReverse G i (MvPolynomial.monomial m z)).coeff t =
      (selectorValue (shellMass (Fintype.card V) + 1) (3 * i.val + 1) m -
       selectorValue (shellMass (Fintype.card V) + 1) (3 * i.val + 1) t) *
        (b G (MvPolynomial.monomial m z)).coeff t := by
  rw [filteredRootReverse, comm_apply, AddMonoidAlgebra.coeff_sub_apply]
  rw [show upSelector i (MvPolynomial.monomial m z) =
      selectorValue (shellMass (Fintype.card V) + 1) (3 * i.val + 1) m •
        MvPolynomial.monomial m z from occupation_monomial (ellC _ _) m z,
    map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  change selectorValue (shellMass (Fintype.card V) + 1) (3 * i.val + 1) m *
      (b G (MvPolynomial.monomial m z)).coeff t -
    (collectiveSelector (shellMass (Fintype.card V) + 1) (3 * i.val + 1)
      (b G (MvPolynomial.monomial m z))).coeff t = _
  rw [collectiveSelector_coeff]
  ring

/-- Actual H1 support; cancellation can only remove outputs. Couplings may be complex or zero. -/
theorem filteredHop_monomial_support (G : SimpleGraph (Option V)) (J U : ℂ)
    (i j : Fin (Fintype.card V)) (m t : Option V →₀ ℕ) (z : ℂ)
    (ht : t ∈ (filteredHop G J U i j (MvPolynomial.monomial m z)).support) :
    t none = m none ∧ interiorTotal t = interiorTotal m := by
  apply interiorDrift_monomial_support G J U m t z
  apply MvPolynomial.mem_support_iff.mpr
  intro hz
  exact (MvPolynomial.mem_support_iff.mp ht) (by rw [filteredHop_coeff_monomial, hz, mul_zero])

/-- Actual annihilation support: its accepted proof removes zero donors BEFORE lowering total. -/
theorem filteredRootReverse_monomial_support (G : SimpleGraph (Option V))
    (i : Fin (Fintype.card V)) (m t : Option V →₀ ℕ) (z : ℂ)
    (ht : t ∈ (filteredRootReverse G i (MvPolynomial.monomial m z)).support) :
    t none = m none ∧ interiorTotal t + 1 = interiorTotal m := by
  apply neighbor_monomial_support G m t z
  apply MvPolynomial.mem_support_iff.mpr
  intro hz
  exact (MvPolynomial.mem_support_iff.mp ht)
    (by rw [filteredRootReverse_coeff_monomial, hz, mul_zero])

/-- Shell compression of the square of a filtered hop, normalized by `hopFactor`. -/
def compressedHop (G : SimpleGraph (Option V)) (J U : ℝ)
    (i j : Fin (Fintype.card V)) : Op V :=
  ((hopFactor i j : ℂ)⁻¹) •
    (((shellOp * filteredHop G (J : ℂ) (U : ℂ) i j) *
      filteredHop G (J : ℂ) (U : ℂ) i j) * shellOp)

/-- Shell compression of filtered root creation followed by its reverse, normalized by
`rootFactor`. -/
def compressedRoot (G : SimpleGraph (Option V)) (i : Fin (Fintype.card V)) : Op V :=
  ((rootFactor i : ℂ)⁻¹) •
    (((shellOp * filteredRootReverse G i) * filteredRoot G i) * shellOp)

private theorem shellOp_assignment (r : ℕ) (e : V ≃ Fin (Fintype.card V)) (z : ℂ) :
    shellOp (MvPolynomial.monomial (assignment r e) z) =
      MvPolynomial.monomial (assignment r e) z := by
  rw [shellOp_monomial _ _ (le_of_eq (assignment_total r e)), ite_eq_left (assignment_shell r e)]

/-- This is the actual argument of the final P, before any restricted-selector theorem. -/
private theorem hop_return_support (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i j : Fin (Fintype.card V)) (hij : i.val < j.val) (z : ℂ)
    (t : Option V →₀ ℕ)
    (ht : t ∈ (filteredHop G (J : ℂ) (U : ℂ) i j
      (filteredHop G (J : ℂ) (U : ℂ) i j
        (MvPolynomial.monomial (assignment r e) z))).support) :
    t none = r ∧ interiorTotal t = shellMass (Fintype.card V) := by
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ
  rw [filteredHop_assignment G _ _ hJc r e i j hij z] at ht
  by_cases ha : G.Adj (some (e.symm i)) (some (e.symm j))
  · rw [ite_eq_left ha] at ht
    have hs := filteredHop_monomial_support G (J : ℂ) (U : ℂ) i j _ t _ ht
    refine ⟨hs.1.trans (hopExponent_root _ _ _), ?_⟩
    exact hs.2.trans ((hopExponent_interiorTotal _ _ _
      (selected_donor_pos r e i j hij)).trans (assignment_total r e))
  · simp [ha] at ht

/-- The creation intermediate has M+1; nonzero actual reverse outputs return to M. -/
private theorem root_return_support (G : SimpleGraph (Option V))
    (r : ℕ) (e : V ≃ Fin (Fintype.card V)) (i : Fin (Fintype.card V)) (z : ℂ)
    (t : Option V →₀ ℕ)
    (ht : t ∈ (filteredRootReverse G i
      (filteredRoot G i (MvPolynomial.monomial (assignment r e) z))).support) :
    t none = r ∧ interiorTotal t = shellMass (Fintype.card V) := by
  rw [filteredRoot_assignment G r e i z] at ht
  by_cases ha : G.Adj none (some (e.symm i))
  · rw [ite_eq_left ha] at ht
    have hs := filteredRootReverse_monomial_support G i _ t z ht
    refine ⟨hs.1.trans (by simp [assignment_none]), ?_⟩
    have hm : interiorTotal (assignment r e + Finsupp.single (some (e.symm i)) 1) =
        shellMass (Fintype.card V) + 1 := by
      rw [interiorTotal_add, interiorTotal_single, assignment_total]
    have htTotal := hs.2
    rw [hm] at htTotal
    omega
  · simp [ha] at ht

theorem compressedHop_assignment_support (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i j : Fin (Fintype.card V)) (hij : i.val < j.val)
    (z : ℂ) (t : Option V →₀ ℕ)
    (ht : t ∈ (compressedHop G J U i j (MvPolynomial.monomial (assignment r e) z)).support) :
    t none = r ∧ Shell t := by
  simp only [compressedHop, LinearMap.smul_apply, mul_apply_eq_comp,
    shellOp_assignment] at ht
  have hP := MvPolynomial.support_smul ht
  have hQ := shellOp_support_subset _ hP
  have hs := hop_return_support G J U hJ r e i j hij z t hQ
  refine ⟨hs.1, shellOp_support _ ?_ t hP⟩
  intro m hm
  exact le_of_eq (hop_return_support G J U hJ r e i j hij z m hm).2

theorem compressedRoot_assignment_support (G : SimpleGraph (Option V))
    (r : ℕ) (e : V ≃ Fin (Fintype.card V)) (i : Fin (Fintype.card V))
    (z : ℂ) (t : Option V →₀ ℕ)
    (ht : t ∈ (compressedRoot G i (MvPolynomial.monomial (assignment r e) z)).support) :
    t none = r ∧ Shell t := by
  simp only [compressedRoot, LinearMap.smul_apply, mul_apply_eq_comp,
    shellOp_assignment] at ht
  have hP := MvPolynomial.support_smul ht
  have hQ := shellOp_support_subset _ hP
  have hs := root_return_support G r e i z t hQ
  refine ⟨hs.1, shellOp_support _ ?_ t hP⟩
  intro m hm
  exact le_of_eq (root_return_support G r e i z m hm).2

/-- Move P, then the actual paired operator, one at a time; no global adjoint is introduced. -/
private theorem compression_probe (A B : Op V) (hAB : Pair A B) (δ : ℂ)
    (r s : ℕ) (e f : V ≃ Fin (Fintype.card V)) (z : ℂ) :
    form (MvPolynomial.monomial (assignment s f) 1)
      ((δ • (((shellOp * B) * A) * shellOp) : Op V)
        (MvPolynomial.monomial (assignment r e) z)) =
      δ * form (A (MvPolynomial.monomial (assignment s f) 1))
        (A (MvPolynomial.monomial (assignment r e) z)) := by
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, shellOp_assignment,
    form_smul_right]
  rw [← pair_shellOp (MvPolynomial.monomial (assignment s f) 1), shellOp_assignment,
    ← hAB]

private theorem factorial_weight_ne_zero (m : Option V →₀ ℕ) : (weight m : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (weight_pos m))

/-- ALL assignment probes, including s≠r and f≠e; full off-diagonal Gram is used here. -/
private theorem compressedHop_shell_probe_coeff (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (r s : ℕ) (e f : V ≃ Fin (Fintype.card V))
    (i j : Fin (Fintype.card V)) (hij : i.val < j.val) (z : ℂ) :
    (compressedHop G J U i j (MvPolynomial.monomial (assignment r e) z)).coeff
      (assignment s f) =
      if s = r ∧ f = e then
        if G.Adj (some (f.symm i)) (some (f.symm j)) then z else 0 else 0 := by
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ
  have hd : (hopFactor i j : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (hopFactor_pos i j hij))
  have h := compression_probe _ _ (pair_filteredHop G J U hJ i j)
    (hopFactor i j : ℂ)⁻¹ r s e f z
  change form (MvPolynomial.monomial (assignment s f) 1)
    (compressedHop G J U i j (MvPolynomial.monomial (assignment r e) z)) = _ at h
  rw [form_monomial_left, filteredHop_gram G _ _ hJc s r f e i j hij 1 z] at h
  simp only [map_one, one_mul] at h
  apply mul_right_cancel₀ (factorial_weight_ne_zero (assignment s f))
  rw [h]
  by_cases he : s = r ∧ f = e
  · simp only [ite_eq_left he]
    by_cases ha : G.Adj (some (f.symm i)) (some (f.symm j))
    · simp only [ite_eq_left ha, Nat.cast_mul]
      calc
        _ = z * ((hopFactor i j : ℂ)⁻¹ * (hopFactor i j : ℂ)) *
            (weight (assignment s f) : ℂ) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hd]; ring
    · simp [ha]
  · simp [he]

private theorem compressedRoot_shell_probe_coeff (G : SimpleGraph (Option V))
    (r s : ℕ) (e f : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) (z : ℂ) :
    (compressedRoot G i (MvPolynomial.monomial (assignment r e) z)).coeff
      (assignment s f) =
      if s = r ∧ f = e then if G.Adj none (some (f.symm i)) then z else 0 else 0 := by
  have hc : (rootFactor i : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (rootFactor_pos i))
  have h := compression_probe _ _ (pair_filteredRoot G i) (rootFactor i : ℂ)⁻¹ r s e f z
  change form (MvPolynomial.monomial (assignment s f) 1)
    (compressedRoot G i (MvPolynomial.monomial (assignment r e) z)) = _ at h
  rw [form_monomial_left, filteredRoot_gram G s r f e i 1 z] at h
  simp only [map_one, one_mul] at h
  apply mul_right_cancel₀ (factorial_weight_ne_zero (assignment s f))
  rw [h]
  by_cases he : s = r ∧ f = e
  · simp only [ite_eq_left he]
    by_cases ha : G.Adj none (some (f.symm i))
    · simp only [ite_eq_left ha, Nat.cast_mul]
      calc
        _ = z * ((rootFactor i : ℂ)⁻¹ * (rootFactor i : ℂ)) *
            (weight (assignment s f) : ℂ) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hc]; ring
    · simp [ha]
  · simp [he]

private theorem compressedHop_assignment_coeff (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i j : Fin (Fintype.card V)) (hij : i.val < j.val) (z : ℂ) (t : Option V →₀ ℕ) :
    (compressedHop G J U i j (MvPolynomial.monomial (assignment r e) z)).coeff t =
      if t = assignment r e then
        if G.Adj (some (e.symm i)) (some (e.symm j)) then z else 0 else 0 := by
  by_cases ht : t none = r ∧ Shell t
  · obtain ⟨f, rfl⟩ := (shell_iff_assignment t r).mp ht
    rw [compressedHop_shell_probe_coeff G J U hJ r r e f i j hij z]
    have hf : assignment r f = assignment r e ↔ f = e :=
      ⟨(fun he => assignment_injective (V := V) r he), fun he => congrArg (assignment r) he⟩
    by_cases hfe : f = e
    · subst f
      simp
    · simp [hfe, hf]
  · have hz := MvPolynomial.notMem_support_iff.mp
      (fun hmem => ht (compressedHop_assignment_support G J U hJ r e i j hij z t hmem))
    have hne : t ≠ assignment r e := by
      rintro rfl
      exact ht ⟨rfl, assignment_shell r e⟩
    simp only [hz, ite_eq_right hne]

private theorem compressedRoot_assignment_coeff (G : SimpleGraph (Option V))
    (r : ℕ) (e : V ≃ Fin (Fintype.card V)) (i : Fin (Fintype.card V))
    (z : ℂ) (t : Option V →₀ ℕ) :
    (compressedRoot G i (MvPolynomial.monomial (assignment r e) z)).coeff t =
      if t = assignment r e then if G.Adj none (some (e.symm i)) then z else 0 else 0 := by
  by_cases ht : t none = r ∧ Shell t
  · obtain ⟨f, rfl⟩ := (shell_iff_assignment t r).mp ht
    rw [compressedRoot_shell_probe_coeff G r r e f i z]
    have hf : assignment r f = assignment r e ↔ f = e :=
      ⟨(fun he => assignment_injective (V := V) r he), fun he => congrArg (assignment r) he⟩
    by_cases hfe : f = e
    · subst f
      simp
    · simp [hfe, hf]
  · have hz := MvPolynomial.notMem_support_iff.mp
      (fun hmem => ht (compressedRoot_assignment_support G r e i z t hmem))
    have hne : t ≠ assignment r e := by
      rintro rfl
      exact ht ⟨rfl, assignment_shell r e⟩
    simp only [hz, ite_eq_right hne]

theorem compressedHop_assignment (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i j : Fin (Fintype.card V)) (hij : i.val < j.val) (z : ℂ) :
    compressedHop G J U i j (MvPolynomial.monomial (assignment r e) z) =
      if G.Adj (some (e.symm i)) (some (e.symm j)) then
        MvPolynomial.monomial (assignment r e) z else 0 := by
  apply MvPolynomial.ext
  intro t
  rw [compressedHop_assignment_coeff G J U hJ r e i j hij z t]
  split_ifs <;> simp_all [MvPolynomial.coeff_monomial]

theorem compressedRoot_assignment (G : SimpleGraph (Option V))
    (r : ℕ) (e : V ≃ Fin (Fintype.card V)) (i : Fin (Fintype.card V)) (z : ℂ) :
    compressedRoot G i (MvPolynomial.monomial (assignment r e) z) =
      if G.Adj none (some (e.symm i)) then MvPolynomial.monomial (assignment r e) z else 0 := by
  apply MvPolynomial.ext
  intro t
  rw [compressedRoot_assignment_coeff G r e i z t]
  split_ifs <;> simp_all [MvPolynomial.coeff_monomial]

theorem compressedHop_monomial_off_shell (G : SimpleGraph (Option V)) (J U : ℝ)
    (i j : Fin (Fintype.card V)) (m : Option V →₀ ℕ) (z : ℂ)
    (hm : interiorTotal m ≤ shellMass (Fintype.card V)) (hs : ¬ Shell m) :
    compressedHop G J U i j (MvPolynomial.monomial m z) = 0 := by
  simp only [compressedHop, LinearMap.smul_apply, mul_apply_eq_comp,
    shellOp_monomial m z hm, ite_eq_right hs, map_zero, smul_zero]

theorem compressedRoot_monomial_off_shell (G : SimpleGraph (Option V))
    (i : Fin (Fintype.card V)) (m : Option V →₀ ℕ) (z : ℂ)
    (hm : interiorTotal m ≤ shellMass (Fintype.card V)) (hs : ¬ Shell m) :
    compressedRoot G i (MvPolynomial.monomial m z) = 0 := by
  simp only [compressedRoot, LinearMap.smul_apply, mul_apply_eq_comp,
    shellOp_monomial m z hm, ite_eq_right hs, map_zero, smul_zero]

/-! Finite polynomial expansion only; these helpers introduce no new sector type. -/

private theorem bounded_ext (A B : Op V) (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V))
    (h : ∀ m z, interiorTotal m ≤ shellMass (Fintype.card V) →
      A (MvPolynomial.monomial m z) = B (MvPolynomial.monomial m z)) : A p = B p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun m hm => h m (p.coeff m) (hp m hm))

private theorem bounded_support (A : Op V) (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V))
    (h : ∀ m z, interiorTotal m ≤ shellMass (Fintype.card V) →
      ∀ t ∈ (A (MvPolynomial.monomial m z)).support, Shell t) :
    ∀ t ∈ (A p).support, Shell t := by
  intro t ht
  conv at ht => rw [p.as_sum]
  rw [map_sum] at ht
  obtain ⟨m, hm, htm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ht)
  exact h m (p.coeff m) (hp m hm) t htm

theorem compressedHop_bounded_support (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (i j : Fin (Fintype.card V)) (hij : i.val < j.val) (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V)) :
    ∀ t ∈ (compressedHop G J U i j p).support, Shell t := by
  apply bounded_support _ p hp
  intro m z hm t ht
  by_cases hs : Shell m
  · obtain ⟨e, he⟩ := (shell_iff_assignment m (m none)).mp ⟨rfl, hs⟩
    rw [← he] at ht
    exact (compressedHop_assignment_support G J U hJ _ e i j hij z t ht).2
  · rw [compressedHop_monomial_off_shell G J U i j m z hm hs] at ht
    simp at ht

theorem compressedRoot_bounded_support (G : SimpleGraph (Option V))
    (i : Fin (Fintype.card V)) (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V)) :
    ∀ t ∈ (compressedRoot G i p).support, Shell t := by
  apply bounded_support _ p hp
  intro m z hm t ht
  by_cases hs : Shell m
  · obtain ⟨e, he⟩ := (shell_iff_assignment m (m none)).mp ⟨rfl, hs⟩
    rw [← he] at ht
    exact (compressedRoot_assignment_support G _ e i z t ht).2
  · rw [compressedRoot_monomial_off_shell G i m z hm hs] at ht
    simp at ht

theorem compressedHop_idempotent (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (i j : Fin (Fintype.card V)) (hij : i.val < j.val) (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V)) :
    compressedHop G J U i j (compressedHop G J U i j p) = compressedHop G J U i j p := by
  change (compressedHop G J U i j * compressedHop G J U i j) p = _
  apply bounded_ext _ _ p hp
  intro m z hm
  by_cases hs : Shell m
  · obtain ⟨e, he⟩ := (shell_iff_assignment m (m none)).mp ⟨rfl, hs⟩
    rw [← he]
    by_cases ha : G.Adj (some (e.symm i)) (some (e.symm j)) <;>
      simp [compressedHop_assignment G J U hJ (m none) e i j hij, ha]
  · simp [compressedHop_monomial_off_shell G J U i j m z hm hs]

theorem compressedRoot_idempotent (G : SimpleGraph (Option V))
    (i : Fin (Fintype.card V)) (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V)) :
    compressedRoot G i (compressedRoot G i p) = compressedRoot G i p := by
  change (compressedRoot G i * compressedRoot G i) p = _
  apply bounded_ext _ _ p hp
  intro m z hm
  by_cases hs : Shell m
  · obtain ⟨e, he⟩ := (shell_iff_assignment m (m none)).mp ⟨rfl, hs⟩
    rw [← he]
    by_cases ha : G.Adj none (some (e.symm i)) <;>
      simp [compressedRoot_assignment G (m none) e i, ha]
  · simp [compressedRoot_monomial_off_shell G i m z hm hs]

theorem compressedHop_commute_hop (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (i j k l : Fin (Fintype.card V))
    (hij : i.val < j.val) (hkl : k.val < l.val) (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V)) :
    (compressedHop G J U i j * compressedHop G J U k l) p =
      (compressedHop G J U k l * compressedHop G J U i j) p := by
  apply bounded_ext _ _ p hp
  intro m z hm
  by_cases hs : Shell m
  · obtain ⟨e, he⟩ := (shell_iff_assignment m (m none)).mp ⟨rfl, hs⟩
    rw [← he]
    by_cases ha : G.Adj (some (e.symm i)) (some (e.symm j)) <;>
      by_cases hb : G.Adj (some (e.symm k)) (some (e.symm l)) <;>
      simp [compressedHop_assignment G J U hJ (m none) e i j hij,
        compressedHop_assignment G J U hJ (m none) e k l hkl, ha, hb]
  · simp [compressedHop_monomial_off_shell G J U i j m z hm hs,
      compressedHop_monomial_off_shell G J U k l m z hm hs]

theorem compressedHop_commute_root (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (i j k : Fin (Fintype.card V))
    (hij : i.val < j.val) (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V)) :
    (compressedHop G J U i j * compressedRoot G k) p =
      (compressedRoot G k * compressedHop G J U i j) p := by
  apply bounded_ext _ _ p hp
  intro m z hm
  by_cases hs : Shell m
  · obtain ⟨e, he⟩ := (shell_iff_assignment m (m none)).mp ⟨rfl, hs⟩
    rw [← he]
    by_cases ha : G.Adj (some (e.symm i)) (some (e.symm j)) <;>
      by_cases hb : G.Adj none (some (e.symm k)) <;>
      simp [compressedHop_assignment G J U hJ (m none) e i j hij,
        compressedRoot_assignment G (m none) e k, ha, hb]
  · simp [compressedHop_monomial_off_shell G J U i j m z hm hs,
      compressedRoot_monomial_off_shell G k m z hm hs]

theorem compressedRoot_commute_root (G : SimpleGraph (Option V))
    (i k : Fin (Fintype.card V)) (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V)) :
    (compressedRoot G i * compressedRoot G k) p =
      (compressedRoot G k * compressedRoot G i) p := by
  apply bounded_ext _ _ p hp
  intro m z hm
  by_cases hs : Shell m
  · obtain ⟨e, he⟩ := (shell_iff_assignment m (m none)).mp ⟨rfl, hs⟩
    rw [← he]
    by_cases ha : G.Adj none (some (e.symm i)) <;>
      by_cases hb : G.Adj none (some (e.symm k)) <;>
      simp [compressedRoot_assignment G (m none) e i,
        compressedRoot_assignment G (m none) e k, ha, hb]
  · simp [compressedRoot_monomial_off_shell G i m z hm hs,
      compressedRoot_monomial_off_shell G k m z hm hs]

end AbPhLean.C143ActualCompressedEdges
