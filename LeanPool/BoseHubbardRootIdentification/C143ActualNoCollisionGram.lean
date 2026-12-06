/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualFilteredHopping

/-!
# C143: actual selected-target injectivity and factorial Gram laws

All exponents and operators use the full `Option V` polynomial variables.
The spectator roots r/s and complex scalars z/w are arbitrary. Fixed labels
have spacing three. Hopping assumes i<j and J≠0; U is arbitrary complex.
Root creation includes label zero. The factorial change requires a positive
donor; the actual annihilation action vanishes at donor zero.

This source derives full off-diagonal Gram laws from the actual accepted H2/H3
actions. It defines no compressed edge, support bridge or normalized action.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualNoCollisionGram

open scoped BigOperators ComplexConjugate
open AbPhLean.C143ActualRootAlgebra AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal
open AbPhLean.C143ActualRestrictedShell AbPhLean.C143ActualInteriorDriftMonomial
open AbPhLean.C143ActualFilteredHopping

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Factorial-metric Gram multiplier for a selected interior hop. -/
def hopFactor {n : ℕ} (i j : Fin n) : ℕ := (3 * i.val + 1) * (3 * j.val)

/-- Factorial-metric Gram multiplier for a selected creation from the root. -/
def rootFactor {n : ℕ} (i : Fin n) : ℕ := 3 * i.val + 1

/-- Exponent of the shell assignment after one particle moves from label `j` to label `i`. -/
def selectedHopExponent (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i j : Fin (Fintype.card V)) : Option V →₀ ℕ :=
  hopExponent (assignment r e) (e.symm i) (e.symm j)

/-- Exponent of the shell assignment after adding one particle at interior label `i`. -/
def selectedCreationExponent (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) : Option V →₀ ℕ :=
  assignment r e + Finsupp.single (some (e.symm i)) 1

theorem selectedHopExponent_eq_iff (r s : ℕ)
    (e f : V ≃ Fin (Fintype.card V)) (i j : Fin (Fintype.card V))
    (hij : i.val < j.val) :
    selectedHopExponent r e i j = selectedHopExponent s f i j ↔ r = s ∧ e = f := by
  constructor
  · intro h
    change hopExponent (assignment r e) (e.symm i) (e.symm j) =
      hopExponent (assignment s f) (f.symm i) (f.symm j) at h
    have hne := selected_sites_ne e i j hij
    have hnf := selected_sites_ne f i j hij
    have hpe := selected_donor_pos r e i j hij
    have hpf := selected_donor_pos s f i j hij
    have hr : r = s := by
      simpa only [hopExponent_root, assignment_none] using
        congrArg (fun m : Option V →₀ ℕ => m none) h
    have hu : e.symm i = f.symm i := by
      apply ((hop_up_iff s f i (f.symm i) (f.symm j) (e.symm i) hnf hpf).mp ?_).1
      rw [← h]
      exact (hop_up_iff r e i (e.symm i) (e.symm j) (e.symm i) hne hpe).mpr ⟨rfl, rfl⟩
    have hv : e.symm j = f.symm j := by
      apply ((hop_down_iff s f j (by omega) (f.symm i) (f.symm j)
        (e.symm j) hnf hpf).mp ?_).1
      rw [← h]
      exact (hop_down_iff r e j (by omega) (e.symm i) (e.symm j)
        (e.symm j) hne hpe).mpr ⟨rfl, rfl⟩
    have ha : assignment r e = assignment s f := by
      apply Finsupp.ext
      intro o
      cases o with
      | none => simpa only [assignment_none] using hr
      | some w =>
          have hw := congrArg (fun m : Option V →₀ ℕ => m (some w)) h
          rw [hopExponent_some _ _ _ _ hne, hopExponent_some _ _ _ _ hnf,
            ← hu, ← hv] at hw
          by_cases hwu : w = e.symm i
          · simp only [ite_eq_left hwu] at hw
            omega
          · by_cases hwv : w = e.symm j
            · subst w
              rw [← hv] at hpf
              simp only [ite_eq_right hwu, ite_true] at hw
              omega
            · simpa only [ite_eq_right hwu, ite_eq_right hwv] using hw
    refine ⟨hr, ?_⟩
    subst s
    exact assignment_injective r ha
  · rintro ⟨rfl, rfl⟩
    rfl

theorem selectedCreationExponent_eq_iff (r s : ℕ)
    (e f : V ≃ Fin (Fintype.card V)) (i : Fin (Fintype.card V)) :
    selectedCreationExponent r e i = selectedCreationExponent s f i ↔ r = s ∧ e = f := by
  constructor
  · intro h
    change assignment r e + Finsupp.single (some (e.symm i)) 1 =
      assignment s f + Finsupp.single (some (f.symm i)) 1 at h
    have hu : e.symm i = f.symm i := by
      apply ((creation_up_iff s f i (f.symm i) (e.symm i)).mp ?_).1
      rw [← h]
      exact (creation_up_iff r e i (e.symm i) (e.symm i)).mpr ⟨rfl, rfl⟩
    have ha : assignment r e = assignment s f := by
      apply Finsupp.ext
      intro o
      have ho := congrArg (fun m : Option V →₀ ℕ => m o) h
      simp only [Finsupp.add_apply] at ho
      rw [← hu] at ho
      omega
    have hr : r = s := by
      simpa only [assignment_none] using
        congrArg (fun m : Option V →₀ ℕ => m none) ha
    refine ⟨hr, ?_⟩
    subst s
    exact assignment_injective r ha
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Positive donor is essential: no division or zero-donor weight identity. -/
theorem hop_weight_change (m : Option V →₀ ℕ) (receiver donor : V)
    (hne : receiver ≠ donor) (hpos : 0 < m (some donor)) :
    m (some donor) * weight (hopExponent m receiver donor) =
      (m (some receiver) + 1) * weight m := by
  classical
  let l := m - Finsupp.single (some donor) 1
  have hl : l + Finsupp.single (some donor) 1 = m :=
    Finsupp.sub_add_single_one_cancel (ne_of_gt hpos)
  have hld : l (some donor) + 1 = m (some donor) := by
    simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using
      congrArg (fun k : Option V →₀ ℕ => k (some donor)) hl
  have hlu : l (some receiver) = m (some receiver) := by
    simp [l, Finsupp.tsub_apply, hne]
  have hm : weight m = m (some donor) * weight l := by
    calc
      weight m = weight (l + Finsupp.single (some donor) 1) := congrArg weight hl.symm
      _ = m (some donor) * weight l := by rw [weight_succ, hld]
  have hh : weight (hopExponent m receiver donor) =
      (m (some receiver) + 1) * weight l := by
    change weight (l + Finsupp.single (some receiver) 1) = _
    rw [weight_succ, hlu]
  rw [hh, hm]
  ring

/-- The boundary is controlled by the actual zero annihilation coefficient. -/
theorem actual_hop_form_zero_donor (m : Option V →₀ ℕ) (receiver donor : V)
    (hdonor : m (some donor) = 0) (z w : ℂ) :
    form ((create (some receiver) * annihilate (some donor)) (MvPolynomial.monomial m z))
      ((create (some receiver) * annihilate (some donor)) (MvPolynomial.monomial m w)) = 0 := by
  rw [interior_hop_zero_donor receiver donor m z hdonor, form_zero_left]

theorem actual_hop_form (m : Option V →₀ ℕ) (receiver donor : V)
    (hne : receiver ≠ donor) (z w : ℂ) :
    form ((create (some receiver) * annihilate (some donor)) (MvPolynomial.monomial m z))
      ((create (some receiver) * annihilate (some donor)) (MvPolynomial.monomial m w)) =
      conj z * w * ((m (some donor) * (m (some receiver) + 1) * weight m : ℕ) : ℂ) := by
  by_cases hd : m (some donor) = 0
  · rw [actual_hop_form_zero_donor m receiver donor hd z w, hd]
    simp
  · have hc : (m (some donor) : ℂ) * (weight (hopExponent m receiver donor) : ℂ) =
        ((m (some receiver) + 1 : ℕ) : ℂ) * (weight m : ℂ) := by
      exact_mod_cast hop_weight_change m receiver donor hne (Nat.pos_of_ne_zero hd)
    rw [interior_hop_monomial, interior_hop_monomial, form_monomials, ite_eq_left rfl]
    simp only [map_mul, Complex.conj_natCast]
    calc
      _ = conj z * w * (m (some donor) : ℂ) *
          ((m (some donor) : ℂ) * (weight (hopExponent m receiver donor) : ℂ)) := by ring
      _ = _ := by rw [hc]; push_cast; ring

theorem selectedHop_weight_change (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i j : Fin (Fintype.card V)) (hij : i.val < j.val) :
    (3 * j.val) * weight (selectedHopExponent r e i j) =
      (3 * i.val + 1) * weight (assignment r e) := by
  simpa only [selectedHopExponent, assignment_some, Equiv.apply_symm_apply] using
    hop_weight_change (assignment r e) (e.symm i) (e.symm j)
      (selected_sites_ne e i j hij) (selected_donor_pos r e i j hij)

theorem selectedCreation_weight (r : ℕ) (e : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) :
    weight (selectedCreationExponent r e i) = rootFactor i * weight (assignment r e) := by
  simp only [selectedCreationExponent, weight_succ, assignment_some,
    Equiv.apply_symm_apply, rootFactor]

theorem hopFactor_pos {n : ℕ} (i j : Fin n) (hij : i.val < j.val) :
    0 < hopFactor i j := by
  exact Nat.mul_pos (by omega) (by omega)

theorem rootFactor_pos {n : ℕ} (i : Fin n) : 0 < rootFactor i := by
  unfold rootFactor
  omega

theorem filteredHop_gram (G : SimpleGraph (Option V)) (J U : ℂ) (hJ : J ≠ 0)
    (r s : ℕ) (e f : V ≃ Fin (Fintype.card V))
    (i j : Fin (Fintype.card V)) (hij : i.val < j.val) (z w : ℂ) :
    form (filteredHop G J U i j (MvPolynomial.monomial (assignment r e) z))
      (filteredHop G J U i j (MvPolynomial.monomial (assignment s f) w)) =
      if r = s ∧ e = f then
        if G.Adj (some (e.symm i)) (some (e.symm j)) then
          conj z * w * ((hopFactor i j * weight (assignment r e) : ℕ) : ℂ)
        else 0
      else 0 := by
  by_cases hsame : r = s ∧ e = f
  · rcases hsame with ⟨hrs, hef⟩
    subst s
    subst f
    rw [ite_eq_left ⟨rfl, rfl⟩, filteredHop_assignment G J U hJ r e i j hij z,
      filteredHop_assignment G J U hJ r e i j hij w]
    by_cases ha : G.Adj (some (e.symm i)) (some (e.symm j))
    · simp only [ite_eq_left ha]
      have hh := actual_hop_form (assignment r e) (e.symm i) (e.symm j)
        (selected_sites_ne e i j hij) z w
      rw [interior_hop_monomial, interior_hop_monomial] at hh
      simpa only [assignment_some, Equiv.apply_symm_apply, hopFactor, Nat.mul_comm] using hh
    · simp only [ite_eq_right ha, form_zero_left]
  · have htargets : hopExponent (assignment s f) (f.symm i) (f.symm j) ≠
        hopExponent (assignment r e) (e.symm i) (e.symm j) := by
      intro he
      exact hsame ((selectedHopExponent_eq_iff r s e f i j hij).mp he.symm)
    rw [ite_eq_right hsame, filteredHop_assignment G J U hJ r e i j hij z,
      filteredHop_assignment G J U hJ s f i j hij w]
    split_ifs <;> simp only [form_monomials, ite_eq_right htargets, form_zero_left, form_zero_right]

theorem filteredRoot_gram (G : SimpleGraph (Option V))
    (r s : ℕ) (e f : V ≃ Fin (Fintype.card V))
    (i : Fin (Fintype.card V)) (z w : ℂ) :
    form (filteredRoot G i (MvPolynomial.monomial (assignment r e) z))
      (filteredRoot G i (MvPolynomial.monomial (assignment s f) w)) =
      if r = s ∧ e = f then
        if G.Adj none (some (e.symm i)) then
          conj z * w * ((rootFactor i * weight (assignment r e) : ℕ) : ℂ)
        else 0
      else 0 := by
  by_cases hsame : r = s ∧ e = f
  · rcases hsame with ⟨hrs, hef⟩
    subst s
    subst f
    rw [ite_eq_left ⟨rfl, rfl⟩, filteredRoot_assignment G r e i z,
      filteredRoot_assignment G r e i w]
    by_cases ha : G.Adj none (some (e.symm i))
    · simp only [ite_eq_left ha]
      rw [form_monomials, ite_eq_left rfl]
      change conj z * w * (weight (selectedCreationExponent r e i) : ℂ) = _
      rw [selectedCreation_weight]
    · simp only [ite_eq_right ha, form_zero_left]
  · have htargets : selectedCreationExponent s f i ≠ selectedCreationExponent r e i := by
      intro he
      exact hsame ((selectedCreationExponent_eq_iff r s e f i).mp he.symm)
    change assignment s f + Finsupp.single (some (f.symm i)) 1 ≠
      assignment r e + Finsupp.single (some (e.symm i)) 1 at htargets
    rw [ite_eq_right hsame, filteredRoot_assignment G r e i z, filteredRoot_assignment G s f i w]
    split_ifs <;> simp only [form_monomials, ite_eq_right htargets, form_zero_left, form_zero_right]

end AbPhLean.C143ActualNoCollisionGram
