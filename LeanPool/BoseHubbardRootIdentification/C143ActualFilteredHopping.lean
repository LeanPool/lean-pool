/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualInteriorDriftMonomial
public import LeanPool.BoseHubbardRootIdentification.C143ActualRestrictedShell

/-!
# C143: actual shell-filtered interior hopping and root-neighbor creation

The operators are the accepted actual operators on `MvPolynomial (Option V) ℂ`.
The cutoff is M+1. Selectors count occupations only on their proved bounded
inputs. All shell assignments, arbitrary root occupation r and scalar z are
retained. Zero donors are eliminated by their actual zero coefficients.
H2 uses i<j and nonzero J. H3 uses creation and retains i=0, including n=1.

Finite Recipe syntax has the necessary -1/J sign because `.drift F` evaluates
to [H_B,F]. Pair and both Access orientations use the accepted actual Recipe
theorem. Actual calibration and equal actualMomentData discharge the collective
premise in the final joins. No generated-Lie product closure is presumed.

No no-collision, factorial Gram, leakage, compressed Boolean edge, target
counting, physical response jet or global identification theorem is included.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualFilteredHopping

open scoped BigOperators
open AbPhLean.C143ActualRootAlgebra AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualOddMoments AbPhLean.C143ActualCommonNormalizer
open AbPhLean.C143ActualOccupation AbPhLean.C143ActualFiniteSelectors
open AbPhLean.C143ActualRestrictedShell AbPhLean.C143ActualInteriorDriftMonomial

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Occupation selector at the one-particle increase of shell label `i`. -/
def upSelector (i : Fin (Fintype.card V)) : Op V :=
  collectiveSelector (shellMass (Fintype.card V) + 1) (3 * i.val + 1)

/-- Occupation selector at the bounded decrement node for shell label `j`. -/
def downSelector (j : Fin (Fintype.card V)) : Op V :=
  collectiveSelector (shellMass (Fintype.card V) + 1) (3 * j.val - 1)

/-- Interior drift filtered by the receiver and donor selectors and scaled by `J⁻¹`. -/
def filteredHop (G : SimpleGraph (Option V)) (J U : ℂ)
    (i j : Fin (Fintype.card V)) : Op V :=
  J⁻¹ • comm (downSelector j) (comm (upSelector i) (interiorDrift G J U))

/-- Root-neighbor creation filtered by the increased occupation at label `i`. -/
def filteredRoot (G : SimpleGraph (Option V)) (i : Fin (Fintype.card V)) : Op V :=
  comm (upSelector i) (bReverse G)

/-- Reverse of the filtered root creation in the factorial pairing. -/
def filteredRootReverse (G : SimpleGraph (Option V))
    (i : Fin (Fintype.card V)) : Op V := comm (b G) (upSelector i)

theorem upNode_le (i : Fin (Fintype.card V)) :
    3 * i.val + 1 ≤ shellMass (Fintype.card V) + 1 := by
  have h := label_le_shellMass i
  omega

theorem downNode_le (j : Fin (Fintype.card V)) :
    3 * j.val - 1 ≤ shellMass (Fintype.card V) + 1 := by
  have h := label_le_shellMass j
  omega

theorem assignment_total (r : ℕ) (e : V ≃ Fin (Fintype.card V)) :
    interiorTotal (assignment r e) = shellMass (Fintype.card V) :=
  shell_interiorTotal (assignment_shell r e)

private theorem label_value_iff (e : V ≃ Fin (Fintype.card V))
    (v : V) (i : Fin (Fintype.card V)) :
    (e v).val = i.val ↔ v = e.symm i := by
  constructor
  · intro h
    have he : e v = i := Fin.ext h
    simpa only [Equiv.symm_apply_apply] using congrArg e.symm he
  · rintro rfl
    simp

private theorem multiplicity_zero_of_ne (m : Option V →₀ ℕ) (q : ℕ)
    (h : ∀ v : V, m (some v) ≠ q) : multiplicity m q = 0 := by
  change (Finset.univ.filter (fun v : V => m (some v) = q)).card = 0
  exact Finset.card_filter_eq_zero_iff.mpr (fun v _ => h v)

private theorem multiplicity_indicator (m : Option V →₀ ℕ) (q : ℕ) (s t : V)
    (h : ∀ v : V, m (some v) = q ↔ v = s ∧ s = t) :
    multiplicity m q = if s = t then 1 else 0 := by
  by_cases hs : s = t
  · have he : Finset.univ.filter (fun v : V => m (some v) = q) = {s} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      simpa only [hs, and_true] using h v
    change (Finset.univ.filter (fun v : V => m (some v) = q)).card =
      if s = t then 1 else 0
    rw [he, Finset.card_singleton, ite_eq_left hs]
  · exact (multiplicity_zero_of_ne m q (fun v hv => hs ((h v).mp hv).2)).trans
      (ite_eq_right hs).symm

theorem assignment_multiplicity_up (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) : multiplicity (assignment r e) (3 * i.val + 1) = 0 := by
  apply multiplicity_zero_of_ne
  intro v
  rw [assignment_some]
  omega

theorem assignment_multiplicity_down (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (j : Fin (Fintype.card V)) (hj : 0 < j.val) :
    multiplicity (assignment r e) (3 * j.val - 1) = 0 := by
  apply multiplicity_zero_of_ne
  intro v
  rw [assignment_some]
  omega

theorem upSelector_assignment (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) (z : ℂ) :
    upSelector i (MvPolynomial.monomial (assignment r e) z) = 0 := by
  rw [upSelector, collectiveSelector_monomial_of_total _ _ (upNode_le i) _ z
    (by rw [assignment_total]; omega), assignment_multiplicity_up]
  simp

theorem downSelector_assignment (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (j : Fin (Fintype.card V)) (hj : 0 < j.val) (z : ℂ) :
    downSelector j (MvPolynomial.monomial (assignment r e) z) = 0 := by
  rw [downSelector, collectiveSelector_monomial_of_total _ _ (downNode_le j) _ z
    (by rw [assignment_total]; omega), assignment_multiplicity_down r e j hj]
  simp

/-! Pointwise spacing-three arithmetic, before any filtering conclusion. -/

omit [Fintype V] in
theorem hopExponent_some (m : Option V →₀ ℕ) (receiver donor w : V)
    (hne : receiver ≠ donor) :
    hopExponent m receiver donor (some w) =
      if w = receiver then m (some w) + 1
      else if w = donor then m (some w) - 1 else m (some w) := by
  classical
  simp only [hopExponent, Finsupp.add_apply, Finsupp.tsub_apply,
    Finsupp.single_apply, Option.some.injEq]
  by_cases hr : w = receiver
  · subst w
    simp [Ne.symm hne]
  · by_cases hd : w = donor
    · subst w
      simp [hne, Ne.symm hne]
    · simp [hr, Ne.symm hr, hd, Ne.symm hd]

theorem hop_up_iff (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) (receiver donor w : V) (hne : receiver ≠ donor)
    (hpos : 0 < (assignment r e) (some donor)) :
    hopExponent (assignment r e) receiver donor (some w) = 3 * i.val + 1 ↔
      w = receiver ∧ receiver = e.symm i := by
  rw [hopExponent_some _ _ _ _ hne]
  by_cases hr : w = receiver
  · subst w
    simp only [ite_true, assignment_some, true_and]
    constructor
    · intro h
      exact (label_value_iff e receiver i).mp (by omega)
    · intro h
      have hv := (label_value_iff e receiver i).mpr h
      omega
  · by_cases hd : w = donor
    · subst w
      simp only [hr, ite_false, ite_true, assignment_some, false_and, iff_false]
      simp only [assignment_some] at hpos
      omega
    · simp only [hr, hd, ite_false, assignment_some, false_and, iff_false]
      omega

theorem hop_down_iff (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (j : Fin (Fintype.card V)) (hj : 0 < j.val)
    (receiver donor w : V) (hne : receiver ≠ donor)
    (hpos : 0 < (assignment r e) (some donor)) :
    hopExponent (assignment r e) receiver donor (some w) = 3 * j.val - 1 ↔
      w = donor ∧ donor = e.symm j := by
  rw [hopExponent_some _ _ _ _ hne]
  by_cases hr : w = receiver
  · subst w
    simp only [ite_true, assignment_some, hne, false_and, iff_false]
    omega
  · by_cases hd : w = donor
    · subst w
      simp only [hr, ite_false, ite_true, assignment_some, true_and]
      simp only [assignment_some] at hpos
      constructor
      · intro h
        exact (label_value_iff e donor j).mp (by omega)
      · intro h
        have hv := (label_value_iff e donor j).mpr h
        omega
    · simp only [hr, hd, ite_false, assignment_some, false_and, iff_false]
      omega

theorem creation_up_iff (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) (receiver w : V) :
    (assignment r e + Finsupp.single (some receiver) 1 : Option V →₀ ℕ) (some w) = 3 * i.val + 1 ↔
      w = receiver ∧ receiver = e.symm i := by
  classical
  by_cases hr : w = receiver
  · subst w
    simp only [Finsupp.add_apply, assignment_some, Finsupp.single_eq_same, true_and]
    constructor
    · intro h
      exact (label_value_iff e receiver i).mp (by omega)
    · intro h
      have hv := (label_value_iff e receiver i).mpr h
      omega
  · have hsome : some receiver ≠ some w := by
      simpa only [ne_eq, Option.some.injEq] using (Ne.symm hr)
    simp only [Finsupp.add_apply, assignment_some, Finsupp.single_eq_of_ne' hsome,
      add_zero, hr, false_and, iff_false]
    omega

theorem hop_multiplicity_up (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) (receiver donor : V) (hne : receiver ≠ donor)
    (hpos : 0 < (assignment r e) (some donor)) :
    multiplicity (hopExponent (assignment r e) receiver donor) (3 * i.val + 1) =
      if receiver = e.symm i then 1 else 0 :=
  multiplicity_indicator _ _ receiver (e.symm i)
    (fun w => hop_up_iff r e i receiver donor w hne hpos)

theorem hop_multiplicity_down (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (j : Fin (Fintype.card V)) (hj : 0 < j.val)
    (receiver donor : V) (hne : receiver ≠ donor)
    (hpos : 0 < (assignment r e) (some donor)) :
    multiplicity (hopExponent (assignment r e) receiver donor) (3 * j.val - 1) =
      if donor = e.symm j then 1 else 0 :=
  multiplicity_indicator _ _ donor (e.symm j)
    (fun w => hop_down_iff r e j hj receiver donor w hne hpos)

theorem creation_multiplicity_up (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) (receiver : V) :
    AbPhLean.C143ActualFiniteSelectors.multiplicity
        (assignment r e + Finsupp.single (some receiver) 1) (3 * i.val + 1) =
      if receiver = e.symm i then 1 else 0 :=
  multiplicity_indicator _ _ receiver (e.symm i)
    (fun w => creation_up_iff r e i receiver w)

theorem hop_up_difference (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) (receiver donor : V) (hne : receiver ≠ donor)
    (hpos : 0 < (assignment r e) (some donor)) :
    (multiplicity (hopExponent (assignment r e) receiver donor) (3 * i.val + 1) : ℂ) -
      (multiplicity (assignment r e) (3 * i.val + 1) : ℂ) =
      if receiver = e.symm i then 1 else 0 := by
  rw [hop_multiplicity_up r e i receiver donor hne hpos, assignment_multiplicity_up]
  split_ifs <;> simp

theorem hop_down_difference (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (j : Fin (Fintype.card V)) (hj : 0 < j.val)
    (receiver donor : V) (hne : receiver ≠ donor)
    (hpos : 0 < (assignment r e) (some donor)) :
    (multiplicity (hopExponent (assignment r e) receiver donor) (3 * j.val - 1) : ℂ) -
      (multiplicity (assignment r e) (3 * j.val - 1) : ℂ) =
      if donor = e.symm j then 1 else 0 := by
  rw [hop_multiplicity_down r e j hj receiver donor hne hpos,
    assignment_multiplicity_down r e j hj]
  split_ifs <;> simp

theorem creation_up_difference (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) (receiver : V) :
    (AbPhLean.C143ActualFiniteSelectors.multiplicity
        (assignment r e + Finsupp.single (some receiver) 1) (3 * i.val + 1) : ℂ) -
      (AbPhLean.C143ActualFiniteSelectors.multiplicity (assignment r e) (3 * i.val + 1) : ℂ) =
      if receiver = e.symm i then 1 else 0 := by
  rw [creation_multiplicity_up, assignment_multiplicity_up]
  split_ifs <;> simp

/-! Actual bounded selector evaluations, retaining arbitrary scalar coefficients. -/

theorem upSelector_hop (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) (receiver donor : V) (hne : receiver ≠ donor)
    (hpos : 0 < (assignment r e) (some donor)) (z : ℂ) :
    upSelector i (MvPolynomial.monomial (hopExponent (assignment r e) receiver donor) z) =
      if receiver = e.symm i then
        MvPolynomial.monomial (hopExponent (assignment r e) receiver donor) z else 0 := by
  have ht := hopExponent_interiorTotal (assignment r e) receiver donor hpos
  rw [assignment_total] at ht
  rw [upSelector, collectiveSelector_monomial_of_total _ _ (upNode_le i) _ z
    (by rw [ht]; omega), hop_multiplicity_up r e i receiver donor hne hpos]
  split_ifs <;> simp

theorem downSelector_hop (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (j : Fin (Fintype.card V)) (hj : 0 < j.val)
    (receiver donor : V) (hne : receiver ≠ donor)
    (hpos : 0 < (assignment r e) (some donor)) (z : ℂ) :
    downSelector j (MvPolynomial.monomial (hopExponent (assignment r e) receiver donor) z) =
      if donor = e.symm j then
        MvPolynomial.monomial (hopExponent (assignment r e) receiver donor) z else 0 := by
  have ht := hopExponent_interiorTotal (assignment r e) receiver donor hpos
  rw [assignment_total] at ht
  rw [downSelector, collectiveSelector_monomial_of_total _ _ (downNode_le j) _ z
    (by rw [ht]; omega), hop_multiplicity_down r e j hj receiver donor hne hpos]
  split_ifs <;> simp

theorem upSelector_creation (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) (receiver : V) (z : ℂ) :
    upSelector i (MvPolynomial.monomial
      (assignment r e + Finsupp.single (some receiver) 1) z) =
      if receiver = e.symm i then
        MvPolynomial.monomial (assignment r e + Finsupp.single (some receiver) 1) z else 0 := by
  have ht : interiorTotal (assignment r e + Finsupp.single (some receiver) 1) =
      shellMass (Fintype.card V) + 1 := by
    rw [interiorTotal_add, interiorTotal_single, assignment_total]
  rw [upSelector, collectiveSelector_monomial_of_total _ _ (upNode_le i) _ z
    (by rw [ht]), creation_multiplicity_up]
  split_ifs <;> simp

/-! Kerr cancellation is derived from its actual diagonal monomial action. -/

theorem selector_comm_kerr (L q : ℕ) :
    comm (collectiveSelector (V := V) L q) interiorKerr = 0 := by
  apply LinearMap.ext
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial m z =>
    simp only [comm_apply, collectiveSelector, occupation_monomial,
      interiorKerr_monomial, map_smul, sub_self, LinearMap.zero_apply]
  | add p q hp hq => simp only [map_add, hp, hq]

theorem selector_comm_drift (G : SimpleGraph (Option V)) (J U : ℂ) (L q : ℕ) :
    comm (collectiveSelector L q) (interiorDrift G J U) =
      J • comm (collectiveSelector L q) (interiorHopping G) := by
  rw [interiorDrift, comm_add_right, comm_smul_right, comm_smul_right,
    selector_comm_kerr, smul_zero, add_zero]

/-! H2 is derived from H1; the two finite sums collapse to actual selected sites. -/

theorem twoSelectors_hop (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i j : Fin (Fintype.card V)) (hj : 0 < j.val)
    (receiver donor : V) (hne : receiver ≠ donor)
    (hpos : 0 < (assignment r e) (some donor)) (z : ℂ) :
    downSelector j (upSelector i
      (MvPolynomial.monomial (hopExponent (assignment r e) receiver donor) z)) =
      if receiver = e.symm i then if donor = e.symm j then
        MvPolynomial.monomial (hopExponent (assignment r e) receiver donor) z
      else 0 else 0 := by
  rw [upSelector_hop r e i receiver donor hne hpos z]
  by_cases hr : receiver = e.symm i
  · simp only [ite_eq_left hr]
    exact downSelector_hop r e j hj receiver donor hne hpos z
  · simp [hr]

theorem doubleComm_assignment (G : SimpleGraph (Option V)) (J U : ℂ)
    (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i j : Fin (Fintype.card V)) (hj : 0 < j.val) (z : ℂ) :
    comm (downSelector j) (comm (upSelector i) (interiorDrift G J U))
        (MvPolynomial.monomial (assignment r e) z) =
      if G.Adj (some (e.symm i)) (some (e.symm j)) then
        MvPolynomial.monomial (hopExponent (assignment r e) (e.symm i) (e.symm j))
          (J * z * ((3 * j.val : ℕ) : ℂ)) else 0 := by
  classical
  have hterm (receiver donor : V) :
      downSelector j (upSelector i
        (if G.Adj (some receiver) (some donor) then
          MvPolynomial.monomial (hopExponent (assignment r e) receiver donor)
            (J * z * ((assignment r e) (some donor) : ℂ)) else 0)) =
        if receiver = e.symm i then if donor = e.symm j then
          (if G.Adj (some receiver) (some donor) then
            MvPolynomial.monomial (hopExponent (assignment r e) receiver donor)
              (J * z * ((assignment r e) (some donor) : ℂ)) else 0)
        else 0 else 0 := by
    by_cases ha : G.Adj (some receiver) (some donor)
    · have hne : receiver ≠ donor := by
        intro h
        exact (G.ne_of_adj ha) (congrArg some h)
      by_cases hpos : 0 < (assignment r e) (some donor)
      · simpa only [ite_eq_left ha] using
          twoSelectors_hop r e i j hj receiver donor hne hpos
            (J * z * ((assignment r e) (some donor) : ℂ))
      · have hz : (assignment r e) (some donor) = 0 := by omega
        simp [ha, hz]
    · simp [ha]
  calc
    _ = downSelector j (upSelector i
        (interiorDrift G J U (MvPolynomial.monomial (assignment r e) z))) := by
      simp only [comm_apply, upSelector_assignment, downSelector_assignment r e j hj,
        map_zero, sub_zero]
    _ = ∑ receiver : V, ∑ donor : V,
        if receiver = e.symm i then if donor = e.symm j then
          (if G.Adj (some receiver) (some donor) then
            MvPolynomial.monomial (hopExponent (assignment r e) receiver donor)
              (J * z * ((assignment r e) (some donor) : ℂ)) else 0)
        else 0 else 0 := by
      rw [interiorDrift_monomial]
      simp only [map_add, map_sum, upSelector_assignment, add_zero]
      apply Finset.sum_congr rfl
      intro receiver _
      apply Finset.sum_congr rfl
      intro donor _
      exact hterm receiver donor
    _ = _ := by
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, assignment_some,
        Equiv.apply_symm_apply]

/-- H2, unnormalized polynomial amplitude. No U restriction or access premise. -/
theorem filteredHop_assignment (G : SimpleGraph (Option V)) (J U : ℂ) (hJ : J ≠ 0)
    (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i j : Fin (Fintype.card V)) (hij : i.val < j.val) (z : ℂ) :
    filteredHop G J U i j (MvPolynomial.monomial (assignment r e) z) =
      if G.Adj (some (e.symm i)) (some (e.symm j)) then
        MvPolynomial.monomial (hopExponent (assignment r e) (e.symm i) (e.symm j))
          (z * ((3 * j.val : ℕ) : ℂ)) else 0 := by
  have hj : 0 < j.val := by omega
  rw [filteredHop, LinearMap.smul_apply, doubleComm_assignment G J U r e i j hj z]
  split_ifs
  · rw [MvPolynomial.smul_monomial, smul_eq_mul]
    congr 1
    field_simp [hJ]
  · simp

theorem selected_donor_pos (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i j : Fin (Fintype.card V)) (hij : i.val < j.val) :
    0 < (assignment r e) (some (e.symm j)) := by
  simp only [assignment_some, Equiv.apply_symm_apply]
  omega

theorem selected_sites_ne (e : V ≃ Fin (Fintype.card V))
    (i j : Fin (Fintype.card V)) (hij : i.val < j.val) : e.symm i ≠ e.symm j := by
  intro h
  have he : i = j := e.symm.injective h
  have hv := congrArg Fin.val he
  omega

/-! H3 is actual root-neighbor creation; there is no positive-label premise. -/

theorem filteredRoot_assignment (G : SimpleGraph (Option V))
    (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) (z : ℂ) :
    filteredRoot G i (MvPolynomial.monomial (assignment r e) z) =
      if G.Adj none (some (e.symm i)) then
        MvPolynomial.monomial
          (assignment r e + Finsupp.single (some (e.symm i)) 1) z else 0 := by
  classical
  rw [filteredRoot, comm_apply, upSelector_assignment, map_zero, sub_zero,
    neighborReverse_monomial, map_sum]
  have hterm (receiver : V) :
      upSelector i (if G.Adj none (some receiver) then
        MvPolynomial.monomial (assignment r e + Finsupp.single (some receiver) 1) z else 0) =
      if receiver = e.symm i then
        (if G.Adj none (some receiver) then
          MvPolynomial.monomial (assignment r e + Finsupp.single (some receiver) 1) z else 0)
      else 0 := by
    by_cases ha : G.Adj none (some receiver)
    · simpa only [ite_eq_left ha] using upSelector_creation r e i receiver z
    · simp [ha]
  calc
    _ = ∑ receiver : V, if receiver = e.symm i then
        (if G.Adj none (some receiver) then
          MvPolynomial.monomial (assignment r e + Finsupp.single (some receiver) 1) z else 0)
        else 0 := Finset.sum_congr rfl (fun receiver _ => hterm receiver)
    _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! Full polynomial-core Pair, including the literal reversed root operator. -/

theorem pair_filteredHop (G : SimpleGraph (Option V)) (J U : ℝ) (_hJ : J ≠ 0)
    (i j : Fin (Fintype.card V)) :
    Pair (filteredHop G (J : ℂ) (U : ℂ) i j)
      (filteredHop G (J : ℂ) (U : ℂ) i j) := by
  have hp := pair_comm
    (pair_collectiveSelector (V := V) (shellMass (Fintype.card V) + 1) (3 * j.val - 1))
    (pair_comm
      (pair_collectiveSelector (V := V) (shellMass (Fintype.card V) + 1) (3 * i.val + 1))
      (pair_interiorDrift_real G J U))
  change Pair (comm (downSelector j) (comm (upSelector i) (interiorDrift G _ _)))
    (comm (comm (interiorDrift G _ _) (upSelector i)) (downSelector j)) at hp
  have he (A B C : Op V) : comm (comm C B) A = comm A (comm B C) := by
    unfold AbPhLean.C143ActualRootAlgebra.comm
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  rw [he] at hp
  simpa only [filteredHop, Complex.conj_inv, Complex.conj_ofReal] using pair_smul (J : ℂ)⁻¹ hp

theorem pair_filteredRoot (G : SimpleGraph (Option V)) (i : Fin (Fintype.card V)) :
    Pair (filteredRoot G i) (filteredRootReverse G i) :=
  pair_comm (pair_collectiveSelector _ _) (pair_symm (pair_neighbors G))

/-! Finite literal syntax. Names avoid the accepted weighted-transfer FRecipe. -/

/-- Finite recipe for the occupation selector at the increased label `i`. -/
def upSelectorRecipe (n : ℕ) (U : ℝ) (R : Recipe) (i : Fin n) : Recipe :=
  selectorRecipe n U R (shellMass n + 1) (3 * i.val + 1)

/-- Finite recipe for the occupation selector at the decrement node for label `j`. -/
def downSelectorRecipe (n : ℕ) (U : ℝ) (R : Recipe) (j : Fin n) : Recipe :=
  selectorRecipe n U R (shellMass n + 1) (3 * j.val - 1)

/-- Finite commutator recipe for the normalized filtered interior hop. -/
def filteredHopRecipe (n : ℕ) (J U : ℝ) (R : Recipe) (i j : Fin n) : Recipe :=
  .smul (-1 / (J : ℂ))
    (commRecipe (downSelectorRecipe n U R j) (.drift (upSelectorRecipe n U R i)))

/-- Finite commutator recipe for filtered root-neighbor creation. -/
def filteredRootRecipe (n : ℕ) (U : ℝ) (R : Recipe) (i : Fin n) : Recipe :=
  commRecipe (upSelectorRecipe n U R i) .neighborReverse

theorem upSelectorRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ) (hU : U ≠ 0)
    (R : Recipe) (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (i : Fin (Fintype.card V)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (upSelectorRecipe (Fintype.card V) U R i) =
      upSelector i :=
  selectorRecipe_eval G J U hU R hR _ _

theorem downSelectorRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ) (hU : U ≠ 0)
    (R : Recipe) (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (j : Fin (Fintype.card V)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (downSelectorRecipe (Fintype.card V) U R j) =
      downSelector j :=
  selectorRecipe_eval G J U hU R hR _ _

theorem filteredHopRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (_hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (i j : Fin (Fintype.card V)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (filteredHopRecipe (Fintype.card V) J U R i j) =
      filteredHop G (J : ℂ) (U : ℂ) i j := by
  change (-1 / (J : ℂ)) • Recipe.eval G (J : ℂ) (U : ℂ)
    (commRecipe (downSelectorRecipe (Fintype.card V) U R j)
      (.drift (upSelectorRecipe (Fintype.card V) U R i))) = _
  rw [eval_commRecipe]
  change (-1 / (J : ℂ)) • comm
    (Recipe.eval G (J : ℂ) (U : ℂ) (downSelectorRecipe (Fintype.card V) U R j))
    (comm (interiorDrift G (J : ℂ) (U : ℂ))
      (Recipe.eval G (J : ℂ) (U : ℂ) (upSelectorRecipe (Fintype.card V) U R i))) = _
  rw [downSelectorRecipe_eval G J U hU R hR, upSelectorRecipe_eval G J U hU R hR]
  have ho (A B C : Op V) : comm A (comm C B) = -comm A (comm B C) := by
    unfold AbPhLean.C143ActualRootAlgebra.comm
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  rw [ho]
  simp only [filteredHop, neg_div, one_div, smul_neg, neg_smul, neg_neg]

theorem filteredRootRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (i : Fin (Fintype.card V)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (filteredRootRecipe (Fintype.card V) U R i) =
      filteredRoot G i := by
  rw [filteredRootRecipe, eval_commRecipe, upSelectorRecipe_eval G J U hU R hR]
  rfl

theorem filteredHopRecipe_reverse_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (i j : Fin (Fintype.card V)) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (reverseRecipe (filteredHopRecipe (Fintype.card V) J U R i j)) =
      filteredHop G (J : ℂ) (U : ℂ) i j :=
  reverse_eval_of_pair G J U _ (filteredHopRecipe_eval G J U hJ hU R hR i j)
    (pair_filteredHop G J U hJ i j)

theorem filteredRootRecipe_reverse_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (i : Fin (Fintype.card V)) :
    Recipe.eval G (J : ℂ) (U : ℂ)
      (reverseRecipe (filteredRootRecipe (Fintype.card V) U R i)) = filteredRootReverse G i :=
  reverse_eval_of_pair G J U _ (filteredRootRecipe_eval G J U hU R hR i)
    (pair_filteredRoot G i)

theorem filteredHop_paired_access_of_collective (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (i j : Fin (Fintype.card V)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (filteredHopRecipe (Fintype.card V) J U R i j) =
        filteredHop G (J : ℂ) (U : ℂ) i j ∧
    Recipe.eval G (J : ℂ) (U : ℂ)
        (reverseRecipe (filteredHopRecipe (Fintype.card V) J U R i j)) =
        filteredHop G (J : ℂ) (U : ℂ) i j ∧
    Pair (filteredHop G (J : ℂ) (U : ℂ) i j) (filteredHop G (J : ℂ) (U : ℂ) i j) ∧
    Access G (J : ℂ) (U : ℂ) (filteredHop G (J : ℂ) (U : ℂ) i j) ∧
    Access G (J : ℂ) (U : ℂ) (filteredHop G (J : ℂ) (U : ℂ) i j) := by
  have he := filteredHopRecipe_eval G J U hJ hU R hR i j
  have hr := filteredHopRecipe_reverse_eval G J U hJ hU R hR i j
  have ha := paired_recipe_accessibility G J U hJ hU
    (filteredHopRecipe (Fintype.card V) J U R i j)
  rw [he, hr] at ha
  exact ⟨he, hr, ha⟩

theorem filteredRoot_paired_access_of_collective (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (i : Fin (Fintype.card V)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (filteredRootRecipe (Fintype.card V) U R i) =
        filteredRoot G i ∧
    Recipe.eval G (J : ℂ) (U : ℂ)
        (reverseRecipe (filteredRootRecipe (Fintype.card V) U R i)) = filteredRootReverse G i ∧
    Pair (filteredRoot G i) (filteredRootReverse G i) ∧
    Access G (J : ℂ) (U : ℂ) (filteredRoot G i) ∧
    Access G (J : ℂ) (U : ℂ) (filteredRootReverse G i) := by
  have he := filteredRootRecipe_eval G J U hU R hR i
  have hr := filteredRootRecipe_reverse_eval G J U hU R hR i
  have ha := paired_recipe_accessibility G J U hJ hU
    (filteredRootRecipe (Fintype.card V) U R i)
  rw [he, hr] at ha
  exact ⟨he, hr, ha⟩

/-! Final joins derive the collective from the actual full connected graph. -/

theorem actual_uniform_filteredHop_paired_access (G : SimpleGraph (Option V))
    (hG : G.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (i j : Fin (Fintype.card V)) :
    let R := collectiveRecipe (Fintype.card V) J U (actualNormalizer G)
    Recipe.eval G (J : ℂ) (U : ℂ) (filteredHopRecipe (Fintype.card V) J U R i j) =
        filteredHop G (J : ℂ) (U : ℂ) i j ∧
    Recipe.eval G (J : ℂ) (U : ℂ)
        (reverseRecipe (filteredHopRecipe (Fintype.card V) J U R i j)) =
        filteredHop G (J : ℂ) (U : ℂ) i j ∧
    Pair (filteredHop G (J : ℂ) (U : ℂ) i j) (filteredHop G (J : ℂ) (U : ℂ) i j) ∧
    Access G (J : ℂ) (U : ℂ) (filteredHop G (J : ℂ) (U : ℂ) i j) ∧
    Access G (J : ℂ) (U : ℂ) (filteredHop G (J : ℂ) (U : ℂ) i j) := by
  dsimp only
  exact filteredHop_paired_access_of_collective G J U hJ hU _
    (actual_uniform_collective_recipe G hG J U hJ hU).1 i j

theorem actual_uniform_filteredRoot_paired_access (G : SimpleGraph (Option V))
    (hG : G.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (i : Fin (Fintype.card V)) :
    let R := collectiveRecipe (Fintype.card V) J U (actualNormalizer G)
    Recipe.eval G (J : ℂ) (U : ℂ) (filteredRootRecipe (Fintype.card V) U R i) =
        filteredRoot G i ∧
    Recipe.eval G (J : ℂ) (U : ℂ)
        (reverseRecipe (filteredRootRecipe (Fintype.card V) U R i)) = filteredRootReverse G i ∧
    Pair (filteredRoot G i) (filteredRootReverse G i) ∧
    Access G (J : ℂ) (U : ℂ) (filteredRoot G i) ∧
    Access G (J : ℂ) (U : ℂ) (filteredRootReverse G i) := by
  dsimp only
  exact filteredRoot_paired_access_of_collective G J U hJ hU _
    (actual_uniform_collective_recipe G hG J U hJ hU).1 i

theorem actual_equal_moments_common_filteredHop_recipe (G G' : SimpleGraph (Option V))
    (hG : G.Connected) (hG' : G'.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (hdata : actualMomentData G = actualMomentData G') (i j : Fin (Fintype.card V)) :
    ∃ RK : Recipe,
      RK = filteredHopRecipe (Fintype.card V) J U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)) i j ∧
      RK = filteredHopRecipe (Fintype.card V) J U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G')) i j ∧
      (Recipe.eval G (J : ℂ) (U : ℂ) RK = filteredHop G (J : ℂ) (U : ℂ) i j ∧
       Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe RK) = filteredHop G (J : ℂ) (U : ℂ) i j ∧
       Pair (filteredHop G (J : ℂ) (U : ℂ) i j) (filteredHop G (J : ℂ) (U : ℂ) i j) ∧
       Access G (J : ℂ) (U : ℂ) (filteredHop G (J : ℂ) (U : ℂ) i j) ∧
       Access G (J : ℂ) (U : ℂ) (filteredHop G (J : ℂ) (U : ℂ) i j)) ∧
      (Recipe.eval G' (J : ℂ) (U : ℂ) RK = filteredHop G' (J : ℂ) (U : ℂ) i j ∧
       Recipe.eval G' (J : ℂ) (U : ℂ) (reverseRecipe RK) = filteredHop G' (J : ℂ) (U : ℂ) i j ∧
       Pair (filteredHop G' (J : ℂ) (U : ℂ) i j) (filteredHop G' (J : ℂ) (U : ℂ) i j) ∧
       Access G' (J : ℂ) (U : ℂ) (filteredHop G' (J : ℂ) (U : ℂ) i j) ∧
       Access G' (J : ℂ) (U : ℂ) (filteredHop G' (J : ℂ) (U : ℂ) i j)) := by
  obtain ⟨R, hR, hR', he, he'⟩ :=
    actual_equal_moments_common_collective_recipe G G' hG hG' J U hJ hU hdata
  exact ⟨filteredHopRecipe (Fintype.card V) J U R i j,
    congrArg (fun S => filteredHopRecipe (Fintype.card V) J U S i j) hR,
    congrArg (fun S => filteredHopRecipe (Fintype.card V) J U S i j) hR',
    filteredHop_paired_access_of_collective G J U hJ hU R he.1 i j,
    filteredHop_paired_access_of_collective G' J U hJ hU R he'.1 i j⟩

theorem actual_equal_moments_common_filteredRoot_recipe (G G' : SimpleGraph (Option V))
    (hG : G.Connected) (hG' : G'.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (hdata : actualMomentData G = actualMomentData G') (i : Fin (Fintype.card V)) :
    ∃ RL : Recipe,
      RL = filteredRootRecipe (Fintype.card V) U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)) i ∧
      RL = filteredRootRecipe (Fintype.card V) U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G')) i ∧
      (Recipe.eval G (J : ℂ) (U : ℂ) RL = filteredRoot G i ∧
       Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe RL) = filteredRootReverse G i ∧
       Pair (filteredRoot G i) (filteredRootReverse G i) ∧
       Access G (J : ℂ) (U : ℂ) (filteredRoot G i) ∧
       Access G (J : ℂ) (U : ℂ) (filteredRootReverse G i)) ∧
      (Recipe.eval G' (J : ℂ) (U : ℂ) RL = filteredRoot G' i ∧
       Recipe.eval G' (J : ℂ) (U : ℂ) (reverseRecipe RL) = filteredRootReverse G' i ∧
       Pair (filteredRoot G' i) (filteredRootReverse G' i) ∧
       Access G' (J : ℂ) (U : ℂ) (filteredRoot G' i) ∧
       Access G' (J : ℂ) (U : ℂ) (filteredRootReverse G' i)) := by
  obtain ⟨R, hR, hR', he, he'⟩ :=
    actual_equal_moments_common_collective_recipe G G' hG hG' J U hJ hU hdata
  exact ⟨filteredRootRecipe (Fintype.card V) U R i,
    congrArg (fun S => filteredRootRecipe (Fintype.card V) U S i) hR,
    congrArg (fun S => filteredRootRecipe (Fintype.card V) U S i) hR',
    filteredRoot_paired_access_of_collective G J U hJ hU R he.1 i,
    filteredRoot_paired_access_of_collective G' J U hJ hU R he'.1 i⟩

end AbPhLean.C143ActualFilteredHopping
