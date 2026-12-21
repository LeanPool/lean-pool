/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualCompressedRecipes
public import LeanPool.BoseHubbardRootIdentification.C143ActualShellWitness
public import Mathlib.Data.List.FinRange

/-!
# C143: actual ordered target witness and matching-assignment quotient

The word has the literal root-then-upper/lower order and n(n+1)/2 factors.
Its factors are the actual compressedRoot/compressedHop or P minus that edge.
Their accepted assignment actions derive the matching indicator. The actual
W expansion and full Option V factorial form then derive matchCount/n!.
Arbitrary unnormalized spectator roots retain r!; complex z retains conj z*z.

Drev is the reversed word. Only polynomial-core Pair is used globally. No
D=Drev, global Booleanity, global commutation, Hilbert adjoint, supplied Gram,
count, desired action or Access premise occurs. The actual same-R join calls
the accepted common collective theorem once and exhibits the whole normalized
Recipe, including W, every factor and every reversal, with both Access facts.

The rootedIso/Aut equivalence is the frozen dependent next source. Physical
jets, equality of physical output data, response orders and resource claims
are outside this source. Algebraic claims permit arbitrary real U; actual
access joins require real nonzero J,U and connected host(s). F is any simple
target. Empty/singleton interiors and the zero occupation label are included.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualTargetWitness

open scoped BigOperators ComplexConjugate
open AbPhLean.C143ActualRootAlgebra AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualOddMoments AbPhLean.C143ActualCommonNormalizer
open AbPhLean.C143ActualRestrictedShell AbPhLean.C143ActualShellWitness
open AbPhLean.C143ActualFilteredHopping AbPhLean.C143ActualCompressedEdges

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Indices of root edges and unordered pairs of distinct interior labels. -/
abbrev BitIndex (n : ℕ) := Fin n ⊕ (Σ j : Fin n, Fin j.val)

/-- Embed a label lower than `j` into the full set of interior labels. -/
def lower {n : ℕ} (j : Fin n) (i : Fin j.val) : Fin n :=
  ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩

/-- Endpoints of an edge bit in the labelled rooted graph. -/
def bitEnds {n : ℕ} : BitIndex n → Option (Fin n) × Option (Fin n)
  | .inl i => (none, some i)
  | .inr ⟨j, i⟩ => (some (lower j i), some j)

/-- List root bits first, then list interior pairs by upper and lower label. -/
def bitOrder (n : ℕ) : List (BitIndex n) :=
  (List.finRange n).map Sum.inl ++
    (List.finRange n).flatMap (fun j =>
      (List.finRange j.val).map (fun i => Sum.inr ⟨j, i⟩))

theorem bitOrder_mem (n : ℕ) (b : BitIndex n) : b ∈ bitOrder n := by
  cases b with
  | inl i =>
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  | inr p =>
    obtain ⟨j, i⟩ := p
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩

/-- A local constructor proof avoids any commutative-product API. -/
private lemma nodup_append_of {α : Type*} {l k : List α}
    (hl : l.Nodup) (hk : k.Nodup)
    (hsep : ∀ a ∈ l, ∀ b ∈ k, a ≠ b) : (l ++ k).Nodup := by
  revert hl hsep
  induction l with
  | nil => intro _ _; simpa using hk
  | cons a l ih =>
    intro hl hsep
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hl
    apply List.Pairwise.cons
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact ha b hb
      · exact hsep a (by simp) b hb
    · exact ih ht (fun x hx y hy => hsep x (by simp [hx]) y hy)

private lemma nodup_flatMap_of {α β : Type*} (l : List α) (f : α → List β)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hsep : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, ∀ y ∈ f b, x ≠ y) :
    (l.flatMap f).Nodup := by
  revert hl hf hsep
  induction l with
  | nil => intro _ _ _; exact List.Pairwise.nil
  | cons a l ih =>
    intro hl hf hsep
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hl
    change (f a ++ l.flatMap f).Nodup
    apply nodup_append_of (hf a (by simp))
      (ih ht (fun b hb => hf b (by simp [hb]))
        (fun b hb c hc hbc => hsep b (by simp [hb]) c (by simp [hc]) hbc))
    intro x hx y hy
    obtain ⟨b, hb, hy⟩ := List.mem_flatMap.mp hy
    exact hsep a (by simp) b (by simp [hb]) (ha b hb) x hx y hy

theorem bitOrder_nodup (n : ℕ) : (bitOrder n).Nodup := by
  apply nodup_append_of
  · exact (List.nodup_finRange n).map (fun _ _ h => Sum.inl.inj h)
  · apply nodup_flatMap_of _ _ (List.nodup_finRange n)
    · intro j _
      apply (List.nodup_finRange j.val).map
      intro i k hik
      have hs : (⟨j, i⟩ : Σ j : Fin n, Fin j.val) = ⟨j, k⟩ := Sum.inr.inj hik
      exact Fin.ext (congrArg (fun p : Σ j : Fin n, Fin j.val => p.2.val) hs)
    · intro j _ k _ hjk x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
      exact hjk (congrArg Sigma.fst (Sum.inr.inj hxy))
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
    cases hxy

private def indexSum (n : ℕ) : ℕ := ((List.finRange n).map Fin.val).sum

private lemma indexSum_succ (n : ℕ) : indexSum (n + 1) = indexSum n + n := by
  simp [indexSum, List.finRange_succ_last, List.map_map, Function.comp_def]

private lemma indexSum_twice (n : ℕ) : 2 * indexSum n = n * (n - 1) := by
  induction n with
  | zero => simp [indexSum]
  | succ n ih =>
    rw [indexSum_succ]
    cases n with
    | zero => simp [indexSum]
    | succ n =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      nlinarith

private lemma bitOrder_length_indexSum (n : ℕ) :
    (bitOrder n).length = n + indexSum n := by
  simp [bitOrder, List.length_flatMap, indexSum]

theorem bitOrder_length_twice (n : ℕ) : 2 * (bitOrder n).length = n * (n + 1) := by
  rw [bitOrder_length_indexSum]
  have h := indexSum_twice n
  cases n with
  | zero => simp [indexSum]
  | succ n =>
    simp only [Nat.add_sub_cancel] at h ⊢
    nlinarith

theorem bitOrder_length (n : ℕ) : (bitOrder n).length = n * (n + 1) / 2 := by
  have h := bitOrder_length_twice n
  omega

/-- Bits are compared under the actual assignment, including the root row. -/
def targetAdj {n : ℕ} (F : SimpleGraph (Option (Fin n))) (b : BitIndex n) : Prop :=
  F.Adj (bitEnds b).1 (bitEnds b).2

/-- Host adjacency at the vertices corresponding to a labelled edge bit. -/
def assignedAdj (G : SimpleGraph (Option V)) (e : V ≃ Fin (Fintype.card V))
    (b : BitIndex (Fintype.card V)) : Prop :=
  G.Adj ((Equiv.optionCongr e.symm) (bitEnds b).1)
    ((Equiv.optionCongr e.symm) (bitEnds b).2)

/-- An assignment matches the target when every edge bit agrees. -/
def Matches (G : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V))))
    (e : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ b, assignedAdj G e b ↔ targetAdj F b

/-- Finite set of interior assignments matching all target adjacency bits. -/
def matchingAssignments (G : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V)))) :
    Finset (V ≃ Fin (Fintype.card V)) := Finset.univ.filter (Matches G F)

/-- Number of interior assignments that realize the labelled target. -/
def matchCount (G : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V)))) : ℕ :=
  (matchingAssignments G F).card

/-- Shell-compressed operator that tests the presence of an edge. -/
def edgeOp (G : SimpleGraph (Option V)) (J U : ℝ) :
    BitIndex (Fintype.card V) → Op V
  | .inl i => compressedRoot G i
  | .inr ⟨j, i⟩ => compressedHop G J U (lower j i) j

/-- Test for an edge or nonedge according to the target adjacency bit. -/
def testOp (G : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V)))) (J U : ℝ)
    (b : BitIndex (Fintype.card V)) : Op V :=
  if targetAdj F b then edgeOp G J U b else shellOp - edgeOp G J U b

/-- Ordered product of the tests selected by a bit list. -/
def wordOp (G : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V)))) (J U : ℝ)
    (l : List (BitIndex (Fintype.card V))) : Op V := (l.map (testOp G F J U)).prod

/-- Product of the bit tests in reverse factor order. -/
def wordReverse (G : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V)))) (J U : ℝ)
    (l : List (BitIndex (Fintype.card V))) : Op V :=
  (l.reverse.map (testOp G F J U)).prod

/-- Ordered product that tests all target adjacency bits. -/
def targetOp (G : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V)))) (J U : ℝ) : Op V :=
  wordOp G F J U (bitOrder (Fintype.card V))

/-- Reverse of the full target test product. -/
def targetReverse (G : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V)))) (J U : ℝ) : Op V :=
  wordReverse G F J U (bitOrder (Fintype.card V))

/-- Apply the target test product after the shell witness. -/
def targetSeed (G : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V)))) (J U : ℝ) : Op V :=
  targetOp G F J U * witnessOp

/-- Reverse the composition of the target test and the shell witness. -/
def targetSeedReverse (G : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V)))) (J U : ℝ) : Op V :=
  witnessReverse * targetReverse G F J U

/-- Compose the target seed with its factorial-pairing reverse. -/
def targetInvariant (G : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V)))) (J U : ℝ) : Op V :=
  targetSeedReverse G F J U * targetSeed G F J U

/-- Normalize the target invariant by the squared shell witness norm. -/
def targetPhiOp (G : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V)))) (J U : ℝ) : Op V :=
  ((witnessNorm (Fintype.card V) : ℂ)⁻¹) • targetInvariant G F J U

/-- Vacuum matrix element of the normalized target invariant. -/
def targetPhi (G : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V)))) (J U : ℝ) : ℂ :=
  vacuum (targetPhiOp G F J U)

variable (G G' : SimpleGraph (Option V))
variable (F : SimpleGraph (Option (Fin (Fintype.card V)))) (J U : ℝ)

private lemma shell_assignment (r : ℕ) (e : V ≃ Fin (Fintype.card V)) (z : ℂ) :
    shellOp (MvPolynomial.monomial (assignment r e) z) =
      MvPolynomial.monomial (assignment r e) z := by
  rw [shellOp_monomial _ _ (le_of_eq (assignment_total r e)), ite_eq_left (assignment_shell r e)]

private lemma edge_assignment (hJ : J ≠ 0) (r : ℕ)
    (e : V ≃ Fin (Fintype.card V)) (b : BitIndex (Fintype.card V)) (z : ℂ) :
    edgeOp G J U b (MvPolynomial.monomial (assignment r e) z) =
      if assignedAdj G e b then MvPolynomial.monomial (assignment r e) z else 0 := by
  cases b with
  | inl i =>
    have hA := compressedRoot_assignment G r e i z
    by_cases ha : G.Adj none (some (e.symm i))
    · have hb : assignedAdj G e (.inl i) := ha
      simpa only [edgeOp, ite_eq_left hb, ite_eq_left ha] using hA
    · have hb : ¬ assignedAdj G e (.inl i) := ha
      simpa only [edgeOp, ite_eq_right hb, ite_eq_right ha] using hA
  | inr p =>
    obtain ⟨j, i⟩ := p
    have hA := compressedHop_assignment G J U hJ r e (lower j i) j i.isLt z
    by_cases ha : G.Adj (some (e.symm (lower j i))) (some (e.symm j))
    · have hb : assignedAdj G e (.inr ⟨j, i⟩) := ha
      simpa only [edgeOp, ite_eq_left hb, ite_eq_left ha] using hA
    · have hb : ¬ assignedAdj G e (.inr ⟨j, i⟩) := ha
      simpa only [edgeOp, ite_eq_right hb, ite_eq_right ha] using hA

theorem test_assignment (hJ : J ≠ 0) (r : ℕ)
    (e : V ≃ Fin (Fintype.card V)) (b : BitIndex (Fintype.card V)) (z : ℂ) :
    testOp G F J U b (MvPolynomial.monomial (assignment r e) z) =
      if (assignedAdj G e b ↔ targetAdj F b) then
        MvPolynomial.monomial (assignment r e) z else 0 := by
  have hP := shell_assignment (V := V) r e z
  have hE := edge_assignment G J U hJ r e b z
  by_cases hf : targetAdj F b <;> by_cases ha : assignedAdj G e b <;>
    simp [testOp, hf, ha, LinearMap.sub_apply, hP, hE]

theorem word_assignment (hJ : J ≠ 0) (r : ℕ)
    (e : V ≃ Fin (Fintype.card V)) (l : List (BitIndex (Fintype.card V))) (z : ℂ) :
    wordOp G F J U l (MvPolynomial.monomial (assignment r e) z) =
      if (∀ b ∈ l, assignedAdj G e b ↔ targetAdj F b) then
        MvPolynomial.monomial (assignment r e) z else 0 := by
  induction l with
  | nil => simp [wordOp]
  | cons b l ih =>
    change testOp G F J U b
      (wordOp G F J U l (MvPolynomial.monomial (assignment r e) z)) = _
    rw [ih]
    by_cases ht : ∀ c ∈ l, assignedAdj G e c ↔ targetAdj F c
    · have hcons :
          (∀ c ∈ b :: l, assignedAdj G e c ↔ targetAdj F c) ↔
            (assignedAdj G e b ↔ targetAdj F b) := by
        constructor
        · intro h
          exact h b List.mem_cons_self
        · intro hb c hc
          rcases List.mem_cons.mp hc with hcb | hcl
          · subst c
            exact hb
          · exact ht c hcl
      rw [ite_eq_left ht, test_assignment G F J U hJ r e b z]
      simp only [hcons]
    · have hcons : ¬ ∀ c ∈ b :: l, assignedAdj G e c ↔ targetAdj F c := by
        intro h
        apply ht
        intro c hc
        exact h c (List.mem_cons_of_mem b hc)
      simp only [ite_eq_right ht, ite_eq_right hcons, map_zero]

theorem target_assignment (hJ : J ≠ 0) (r : ℕ)
    (e : V ≃ Fin (Fintype.card V)) (z : ℂ) :
    targetOp G F J U (MvPolynomial.monomial (assignment r e) z) =
      if Matches G F e then MvPolynomial.monomial (assignment r e) z else 0 := by
  have hcoverage :
      (∀ b ∈ bitOrder (Fintype.card V), assignedAdj G e b ↔ targetAdj F b) ↔ Matches G F e := by
    exact ⟨fun h b => h b (bitOrder_mem _ b), fun h b _ => h b⟩
  rw [targetOp, word_assignment G F J U hJ r e _ z]
  by_cases hm : Matches G F e
  · simp only [ite_eq_left (hcoverage.mpr hm), ite_eq_left hm]
  · have hl : ¬ ∀ b ∈ bitOrder (Fintype.card V), assignedAdj G e b ↔ targetAdj F b := by
      intro h
      exact hm (hcoverage.mp h)
    simp only [ite_eq_right hl, ite_eq_right hm]

private lemma pair_edge (hJ : J ≠ 0) (b : BitIndex (Fintype.card V)) :
    Pair (edgeOp G J U b) (edgeOp G J U b) := by
  cases b with
  | inl i => exact pair_compressedRoot G i
  | inr p => exact pair_compressedHop G J U hJ (lower p.1 p.2) p.1

private lemma pair_test (hJ : J ≠ 0) (b : BitIndex (Fintype.card V)) :
    Pair (testOp G F J U b) (testOp G F J U b) := by
  unfold testOp
  split_ifs
  · exact pair_edge G J U hJ b
  · exact pair_sub (pair_shellOp (V := V)) (pair_edge G J U hJ b)

/-- The second product is reversed; no commutative reversal lemma is used. -/
theorem pair_word (hJ : J ≠ 0) (l : List (BitIndex (Fintype.card V))) :
    Pair (wordOp G F J U l) (wordReverse G F J U l) := by
  induction l with
  | nil => simpa [wordOp, wordReverse] using (pair_one (V := V))
  | cons b l ih =>
    simpa only [wordOp, wordReverse, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one] using pair_mul (pair_test G F J U hJ b) ih

theorem pair_target (hJ : J ≠ 0) : Pair (targetOp G F J U) (targetReverse G F J U) :=
  pair_word G F J U hJ _

theorem pair_targetSeed (hJ : J ≠ 0) :
    Pair (targetSeed G F J U) (targetSeedReverse G F J U) :=
  pair_mul (pair_target G F J U hJ) (pair_witness (V := V))

theorem targetSeed_root_expansion (hJ : J ≠ 0) (r : ℕ) (z : ℂ) :
    targetSeed G F J U (MvPolynomial.monomial (Finsupp.single none r) z) =
      ∑ e ∈ matchingAssignments G F,
        MvPolynomial.monomial (assignment r e) (z * (shellCoefficient (Fintype.card V) : ℂ)) := by
  rw [targetSeed, mul_apply_eq_comp, witness_root_expansion, map_sum]
  simp only [matchingAssignments, Finset.sum_filter, target_assignment G F J U hJ]

theorem targetSeed_assignment_coeff (hJ : J ≠ 0) (r : ℕ) (z : ℂ)
    (e : V ≃ Fin (Fintype.card V)) :
    (targetSeed G F J U (MvPolynomial.monomial (Finsupp.single none r) z)).coeff
      (assignment r e) =
        if Matches G F e then z * (shellCoefficient (Fintype.card V) : ℂ) else 0 := by
  rw [targetSeed_root_expansion G F J U hJ r z, MvPolynomial.coeff_sum]
  by_cases he : Matches G F e
  · rw [ite_eq_left he, Finset.sum_eq_single e]
    · simp
    · intro f _ hfe
      have hfm : assignment r e ≠ assignment r f :=
        fun h => hfe (assignment_injective r h.symm)
      simp [MvPolynomial.coeff_monomial, hfm]
    · simp [matchingAssignments, he]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro f hf
    have hfe : f ≠ e := by
      intro h
      subst f
      exact he (Finset.mem_filter.mp hf).2
    have hfm : assignment r e ≠ assignment r f :=
      fun h => hfe (assignment_injective r h.symm)
    simp [MvPolynomial.coeff_monomial, hfm]

private lemma form_sum_left {ι : Type*} (s : Finset ι) (p : ι → Poly V) (q : Poly V) :
    form (∑ i ∈ s, p i) q = ∑ i ∈ s, form (p i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, form_add_left, ih]

/-- Full factorial form: unnormalized root r contributes exactly r!. -/
theorem targetSeed_root_form (hJ : J ≠ 0) (r : ℕ) (z : ℂ) :
    form (targetSeed G F J U (MvPolynomial.monomial (Finsupp.single none r) z))
      (targetSeed G F J U (MvPolynomial.monomial (Finsupp.single none r) z)) =
        conj z * z * ((r.factorial * matchCount G F * shellCoefficient (Fintype.card V) *
          (shellMass (Fintype.card V)).factorial : ℕ) : ℂ) := by
  let q : Poly V := targetSeed G F J U (MvPolynomial.monomial (Finsupp.single none r) z)
  have hexp : q = ∑ e ∈ matchingAssignments G F,
      MvPolynomial.monomial (assignment r e) (z * (shellCoefficient (Fintype.card V) : ℂ)) :=
    targetSeed_root_expansion G F J U hJ r z
  change form q q = _
  calc
    form q q = form (∑ e ∈ matchingAssignments G F,
        MvPolynomial.monomial (assignment r e) (z * (shellCoefficient (Fintype.card V) : ℂ))) q :=
      congrArg (fun p => form p q) hexp
    _ = ∑ e ∈ matchingAssignments G F,
        form (MvPolynomial.monomial (assignment r e)
          (z * (shellCoefficient (Fintype.card V) : ℂ))) q := form_sum_left _ _ _
    _ = ∑ _e ∈ matchingAssignments G F,
        conj z * z * ((r.factorial : ℂ) * (shellCoefficient (Fintype.card V) : ℂ) ^ 2 *
          (labelFactorial (Fintype.card V) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro e he
      have hem : Matches G F e := (Finset.mem_filter.mp he).2
      rw [form_monomial_left]
      change conj (z * (shellCoefficient (Fintype.card V) : ℂ)) *
        (targetSeed G F J U (MvPolynomial.monomial (Finsupp.single none r) z)).coeff
          (assignment r e) * (weight (assignment r e) : ℂ) = _
      rw [targetSeed_assignment_coeff G F J U hJ r z e, ite_eq_left hem, assignment_weight]
      simp only [map_mul, Complex.conj_natCast, Nat.cast_mul]
      ring
    _ = conj z * z * ((r.factorial * matchCount G F * shellCoefficient (Fintype.card V) *
        (shellMass (Fintype.card V)).factorial : ℕ) : ℂ) := by
      rw [Finset.sum_const]
      simp only [nsmul_eq_mul, matchCount, Nat.cast_mul]
      have hDA : (labelFactorial (Fintype.card V) : ℂ) *
          (shellCoefficient (Fintype.card V) : ℂ) =
          ((shellMass (Fintype.card V)).factorial : ℂ) := by
        exact_mod_cast coefficient_factorial (Fintype.card V)
      rw [← hDA]
      ring

theorem targetInvariant_vacuum (hJ : J ≠ 0) :
    vacuum (targetInvariant G F J U) =
      ((matchCount G F * shellCoefficient (Fintype.card V) *
        (shellMass (Fintype.card V)).factorial : ℕ) : ℂ) := by
  rw [targetInvariant, vacuum_pair (pair_targetSeed G F J U hJ)]
  simpa using targetSeed_root_form G F J U hJ 0 1

/-- Exactly Wrev*Drev*D*W, with source normalization retained. -/
theorem targetPhi_eq_source :
    targetPhi G F J U = (witnessNorm (Fintype.card V) : ℂ)⁻¹ *
      vacuum ((witnessReverse * targetReverse G F J U) *
        (targetOp G F J U * witnessOp)) := by
  simp only [targetPhi, targetPhiOp, vacuum, LinearMap.smul_apply,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, targetInvariant, targetSeedReverse, targetSeed]

theorem targetPhi_eq_factorial_source :
    targetPhi G F J U =
      ((Fintype.card V).factorial * ((shellMass (Fintype.card V)).factorial : ℂ) ^ 2 /
        (labelFactorial (Fintype.card V) : ℂ))⁻¹ *
      vacuum ((witnessReverse * targetReverse G F J U) *
        (targetOp G F J U * witnessOp)) := by
  rw [targetPhi_eq_source, witnessNorm_eq_source]

theorem targetPhi_eq_matchCount (hJ : J ≠ 0) :
    targetPhi G F J U = (matchCount G F : ℂ) / ((Fintype.card V).factorial : ℂ) := by
  rw [targetPhi_eq_source]
  change (witnessNorm (Fintype.card V) : ℂ)⁻¹ * vacuum (targetInvariant G F J U) = _
  rw [targetInvariant_vacuum G F J U hJ]
  have hn : ((Fintype.card V).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Nat.factorial_pos (Fintype.card V)))
  have hA : (shellCoefficient (Fintype.card V) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (shellCoefficient_pos (Fintype.card V)))
  have hM : ((shellMass (Fintype.card V)).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Nat.factorial_pos (shellMass (Fintype.card V))))
  simp only [witnessNorm, Nat.cast_mul]
  field_simp [hn, hA, hM]

/-! One literal composite Recipe from one collective R. -/

/-- Select the compressed root or interior edge recipe for a bit. -/
def edgeRecipe {n : ℕ} (J U : ℝ) (R : Recipe) : BitIndex n → Recipe
  | .inl i => compressedRootRecipe n U R i
  | .inr ⟨j, i⟩ => compressedHopRecipe n J U R (lower j i) j

/-- Choose the edge or complementary shell test recipe according to the target bit. -/
def testRecipe {n : ℕ} (F : SimpleGraph (Option (Fin n))) (J U : ℝ)
    (R : Recipe) (b : BitIndex n) : Recipe :=
  if targetAdj F b then edgeRecipe J U R b else
    .add (shellRecipe n U R) (.smul (-1) (edgeRecipe J U R b))

/-- Multiply bit-test recipes in the given list order. -/
def wordRecipe {n : ℕ} (F : SimpleGraph (Option (Fin n))) (J U : ℝ)
    (R : Recipe) : List (BitIndex n) → Recipe
  | [] => .one
  | b :: l => .mul (testRecipe F J U R b) (wordRecipe F J U R l)

/-- Recipe that tests the complete ordered target bit list. -/
def targetRecipe {n : ℕ} (F : SimpleGraph (Option (Fin n))) (J U : ℝ)
    (R : Recipe) : Recipe := wordRecipe F J U R (bitOrder n)

/-- Compose the complete target test recipe after the shell witness recipe. -/
def targetSeedRecipe {n : ℕ} (F : SimpleGraph (Option (Fin n))) (J U : ℝ)
    (R : Recipe) : Recipe := .mul (targetRecipe F J U R) (witnessRecipe n U R)

/-- Compose the target seed recipe with its reverse. -/
def targetInvariantRecipe {n : ℕ} (F : SimpleGraph (Option (Fin n))) (J U : ℝ)
    (R : Recipe) : Recipe :=
  .mul (reverseRecipe (targetSeedRecipe F J U R)) (targetSeedRecipe F J U R)

/-- Recipe for the target invariant scaled by the inverse shell witness norm. -/
def targetPhiRecipe {n : ℕ} (F : SimpleGraph (Option (Fin n))) (J U : ℝ)
    (R : Recipe) : Recipe :=
  .smul ((witnessNorm n : ℂ)⁻¹) (targetInvariantRecipe F J U R)

/-- Evaluation, pairing, and access facts for a recipe and its reverse. -/
def PairedEval (G : SimpleGraph (Option V)) (J U : ℝ)
    (R : Recipe) (X Y : Op V) : Prop :=
  Recipe.eval G (J : ℂ) (U : ℂ) R = X ∧
  Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe R) = Y ∧
  Pair X Y ∧ Access G (J : ℂ) (U : ℂ) X ∧ Access G (J : ℂ) (U : ℂ) Y

/-- Paired evaluation facts for the target test, seed, and normalized invariant. -/
def TargetRecipeFacts (G : SimpleGraph (Option V))
    (F : SimpleGraph (Option (Fin (Fintype.card V)))) (J U : ℝ) (R : Recipe) : Prop :=
  PairedEval G J U (targetRecipe F J U R) (targetOp G F J U) (targetReverse G F J U) ∧
  PairedEval G J U (targetSeedRecipe F J U R) (targetSeed G F J U)
    (targetSeedReverse G F J U) ∧
  PairedEval G J U (targetPhiRecipe F J U R) (targetPhiOp G F J U) (targetPhiOp G F J U)

private lemma edgeRecipe_eval_of_collective (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (b : BitIndex (Fintype.card V)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (edgeRecipe J U R b) = edgeOp G J U b := by
  cases b with
  | inl i => exact compressedRootRecipe_eval G J U hU R hR i
  | inr p => exact compressedHopRecipe_eval G J U hJ hU R hR (lower p.1 p.2) p.1

private lemma testRecipe_eval_of_collective (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (b : BitIndex (Fintype.card V)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (testRecipe F J U R b) = testOp G F J U b := by
  have hP : Recipe.eval G (J : ℂ) (U : ℂ) (shellRecipe (Fintype.card V) U R) = shellOp :=
    partialRecipe_eval G J U hU R hR (shellMass (Fintype.card V)) (Fintype.card V)
  have hE := edgeRecipe_eval_of_collective G J U hJ hU R hR b
  by_cases hf : targetAdj F b
  · simpa only [testRecipe, testOp, ite_eq_left hf] using hE
  · have hneg : (-1 : ℂ) • edgeOp G J U b = -edgeOp G J U b :=
      _root_.neg_one_smul ℂ (edgeOp G J U b)
    simp only [testRecipe, testOp, ite_eq_right hf]
    change Recipe.eval G (J : ℂ) (U : ℂ) (shellRecipe (Fintype.card V) U R) +
      (-1 : ℂ) • Recipe.eval G (J : ℂ) (U : ℂ) (edgeRecipe J U R b) =
        shellOp - edgeOp G J U b
    simp only [hP, hE, hneg, sub_eq_add_neg]

private lemma wordRecipe_eval_of_collective (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1))
    (l : List (BitIndex (Fintype.card V))) :
    Recipe.eval G (J : ℂ) (U : ℂ) (wordRecipe F J U R l) = wordOp G F J U l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change Recipe.eval G (J : ℂ) (U : ℂ) (testRecipe F J U R b) *
      Recipe.eval G (J : ℂ) (U : ℂ) (wordRecipe F J U R l) = _
    rw [testRecipe_eval_of_collective G F J U hJ hU R hR b, ih]
    rfl

theorem targetRecipe_eval_of_collective (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (targetRecipe F J U R) = targetOp G F J U :=
  wordRecipe_eval_of_collective G F J U hJ hU R hR _

/-- Reprove the small private W bridge through accepted PUBLIC interfaces. -/
private lemma witness_eval_local (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (witnessRecipe (Fintype.card V) U R) = witnessOp := by
  have hP : Recipe.eval G (J : ℂ) (U : ℂ) (shellRecipe (Fintype.card V) U R) = shellOp :=
    partialRecipe_eval G J U hU R hR (shellMass (Fintype.card V)) (Fintype.card V)
  change Recipe.eval G (J : ℂ) (U : ℂ) (shellRecipe (Fintype.card V) U R) *
    Recipe.eval G (J : ℂ) (U : ℂ)
      (powerRecipe (reverseRecipe R) (shellMass (Fintype.card V))) = _
  rw [hP, powerRecipe_eval, reverse_collective_eval G J U R (fun _ : V => 1) hR]
  rfl

private lemma pairedEval_of_eval (hJ : J ≠ 0) (hU : U ≠ 0)
    (R : Recipe) (X Y : Op V)
    (he : Recipe.eval G (J : ℂ) (U : ℂ) R = X) (hp : Pair X Y) :
    PairedEval G J U R X Y := by
  have hr := reverse_eval_of_pair G J U R he hp
  have ha := paired_recipe_accessibility G J U hJ hU R
  rw [he, hr] at ha
  exact ⟨he, hr, ha⟩

theorem target_recipe_facts_of_collective (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) :
    TargetRecipeFacts G F J U R := by
  have hD := targetRecipe_eval_of_collective G F J U hJ hU R hR
  have hW := witness_eval_local G J U hU R hR
  have hSeed : Recipe.eval G (J : ℂ) (U : ℂ) (targetSeedRecipe F J U R) =
      targetSeed G F J U := by
    change Recipe.eval G (J : ℂ) (U : ℂ) (targetRecipe F J U R) *
      Recipe.eval G (J : ℂ) (U : ℂ) (witnessRecipe (Fintype.card V) U R) = _
    rw [hD, hW]
    rfl
  have hpSeed := pair_targetSeed G F J U hJ
  have hrSeed := reverse_eval_of_pair G J U _ hSeed hpSeed
  have hInv : Recipe.eval G (J : ℂ) (U : ℂ) (targetInvariantRecipe F J U R) =
      targetInvariant G F J U := by
    change Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe (targetSeedRecipe F J U R)) *
      Recipe.eval G (J : ℂ) (U : ℂ) (targetSeedRecipe F J U R) = _
    rw [hrSeed, hSeed]
    rfl
  have hpInv : Pair (targetInvariant G F J U) (targetInvariant G F J U) :=
    pair_mul (pair_symm hpSeed) hpSeed
  have hPhi : Recipe.eval G (J : ℂ) (U : ℂ) (targetPhiRecipe F J U R) =
      targetPhiOp G F J U := by
    change (witnessNorm (Fintype.card V) : ℂ)⁻¹ •
      Recipe.eval G (J : ℂ) (U : ℂ) (targetInvariantRecipe F J U R) = _
    rw [hInv]
    rfl
  have hpPhi : Pair (targetPhiOp G F J U) (targetPhiOp G F J U) := by
    simpa only [targetPhiOp, Complex.conj_inv, Complex.conj_natCast] using
      pair_smul (witnessNorm (Fintype.card V) : ℂ)⁻¹ hpInv
  exact ⟨pairedEval_of_eval G J U hJ hU _ _ _ hD (pair_target G F J U hJ),
    pairedEval_of_eval G J U hJ hU _ _ _ hSeed hpSeed,
    pairedEval_of_eval G J U hJ hU _ _ _ hPhi hpPhi⟩

theorem actual_uniform_target_recipe (hG : G.Connected) (hJ : J ≠ 0) (hU : U ≠ 0) :
    TargetRecipeFacts G F J U
      (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)) := by
  exact target_recipe_facts_of_collective G F J U hJ hU _
    (actual_uniform_collective_recipe G hG J U hJ hU).1

/-- Derive the common R ONCE; this is not equality of Phi or of physical data. -/
theorem actual_equal_moments_common_target_recipe
    (hG : G.Connected) (hG' : G'.Connected) (hJ : J ≠ 0) (hU : U ≠ 0)
    (hdata : actualMomentData G = actualMomentData G') :
    ∃ R : Recipe,
      R = collectiveRecipe (Fintype.card V) J U (actualNormalizer G) ∧
      R = collectiveRecipe (Fintype.card V) J U (actualNormalizer G') ∧
      TargetRecipeFacts G F J U R ∧ TargetRecipeFacts G' F J U R := by
  obtain ⟨R, hR, hR', he, he'⟩ :=
    actual_equal_moments_common_collective_recipe G G' hG hG' J U hJ hU hdata
  exact ⟨R, hR, hR', target_recipe_facts_of_collective G F J U hJ hU R he.1,
    target_recipe_facts_of_collective G' F J U hJ hU R he'.1⟩

end AbPhLean.C143ActualTargetWitness
