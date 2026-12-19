/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Stability.Density
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The densities of Section 6 computed in the labellings used in the proof. -/

@[expose] public section

/- EN.Stability.Labelled -/
section


namespace EN

open scoped BigOperators

universe u

section Labelled

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {V : Type u} [Fintype V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)

/-- The adjacency condition on a map from the active positions in (1). -/
def RespectsAdjacency (adj : A → A → Bool) (π : A → V) : Prop :=
  ∀ i j, i ≠ j → (adj i j = true ↔ H.Adj (π i) (π j))

/-- The adjacency test in (1) is finite. -/
instance (adj : A → A → Bool) (π : A → V) : Decidable (RespectsAdjacency H adj π) := by
  unfold RespectsAdjacency
  infer_instance

/-- Equation (1) for a labelled active adjacency relation with one repeated mark.
The leaf counts indicate which vertex supplies each degree-deficit factor. -/
noncomputable def doubleMarkedDensity (adj : A → A → Bool) (mark : A × A)
    (leaves : A → ℕ) : ℝ :=
  (∑ π : A → V,
    if RespectsAdjacency H adj π then
      weightAt H w (π mark.1) (π mark.2) ^ 2 *
      ∏ i, (1 - (H.degree (π i) : ℝ) / (D : ℝ)) ^ (leaves i)
    else 0) / (2 * (D : ℝ) ^ (Fintype.card A - 2) * W₂ H w)

/-- Every double-marked density used in the stability argument is nonnegative. -/
theorem doubleMarkedDensity_nonneg (adj : A → A → Bool) (mark : A × A)
    (leaves : A → ℕ) (hD : H.maxDegree ≤ D) :
    0 ≤ doubleMarkedDensity H w D adj mark leaves := by
  unfold doubleMarkedDensity
  refine div_nonneg (Finset.sum_nonneg fun π _ => ?_) ?_
  · split
    · exact mul_nonneg (sq_nonneg _)
        (Finset.prod_nonneg fun i _ => pow_nonneg (degreeDeficit_nonneg hD (π i)) _)
    · exact le_rfl
  · unfold W₂
    positivity

/-- Relabelling the positions and reversing the orientation of the mark preserve
the density of a double-marked pattern. -/
theorem doubleMarkedDensity_relabel (σ : A ≃ B)
    (adjA : A → A → Bool) (adjB : B → B → Bool)
    (markA : A × A) (markB : B × B) (leavesA : A → ℕ) (leavesB : B → ℕ)
    (hAdj : ∀ i j, adjA i j = adjB (σ i) (σ j))
    (hLeaves : ∀ i, leavesA i = leavesB (σ i))
    (hMark : (σ markA.1, σ markA.2) = markB ∨ (σ markA.2, σ markA.1) = markB) :
    doubleMarkedDensity H w D adjA markA leavesA =
      doubleMarkedDensity H w D adjB markB leavesB := by
  classical
  unfold doubleMarkedDensity RespectsAdjacency
  rw [Fintype.card_congr σ]
  congr 1
  apply Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl V))
  intro π
  change (if ∀ i j, i ≠ j → (adjA i j = true ↔ H.Adj (π i) (π j)) then _ else 0) =
    (if ∀ i j, i ≠ j → (adjB i j = true ↔ H.Adj (π (σ.symm i)) (π (σ.symm j)))
     then _ else 0)
  have hfaith :
      (∀ i j, i ≠ j → (adjA i j = true ↔ H.Adj (π i) (π j))) ↔
      (∀ i j, i ≠ j → (adjB i j = true ↔ H.Adj (π (σ.symm i)) (π (σ.symm j)))) := by
    constructor
    · intro h i j hij
      simpa only [hAdj, σ.apply_symm_apply] using
        h (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
    · intro h i j hij
      simpa only [hAdj, σ.symm_apply_apply] using h (σ i) (σ j) (σ.injective.ne hij)
  simp only [hfaith]
  congr 1
  · have hweights :
        weightAt H w (π markA.1) (π markA.2) =
          weightAt H w (π (σ.symm markB.1)) (π (σ.symm markB.2)) := by
      rcases hMark with h | h
      · rw [← h]
        simp
      · rw [← h]
        simpa using (weightAt_comm (H := H) (w := w) (π markA.1) (π markA.2))
    rw [hweights]
    congr 1
    exact Fintype.prod_equiv σ _ _ (fun i => by
      change (1 - (H.degree (π i) : ℝ) / (D : ℝ)) ^ leavesA i =
        (1 - (H.degree (π (σ.symm (σ i))) : ℝ) / (D : ℝ)) ^ leavesB (σ i)
      rw [hLeaves, σ.symm_apply_apply])

/-- For a canonical pattern whose marks coincide, the labelled formula is (1). -/
theorem tK_eq_doubleMarkedDensity [DecidableEq V] (K : Pattern)
    (hmark : K.data.secondMark = K.data.firstMark) :
    tK K H w D =
      doubleMarkedDensity H w D K.data.adjacent K.data.firstMark
        (fun i => (K.data.leaves i).val) := by
  simp only [tK, doubleMarkedDensity, RespectsAdjacency, Faithful, hmark, pow_two]

end Labelled

end EN
end

/- EN.Stability.ExtendPattern -/
section
/- Counting one-position extensions in Section 6 directly from (1). -/

namespace EN

open scoped BigOperators

universe u

variable {V : Type u} [Fintype V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
variable {n : ℕ}

/-- Add one active position with the indicated set of neighbours among the old positions. -/
def extendAdj (adj : Fin n → Fin n → Bool) (neighbors : Fin n → Bool) :
    Fin (n + 1) → Fin (n + 1) → Bool :=
  Fin.snoc (fun i => Fin.snoc (adj i) (neighbors i)) (Fin.snoc neighbors false)

/-- The signature of an extra image is the set of positions whose images are adjacent to it. -/
def activeSignature (π : Fin n → V) (z : V) (i : Fin n) : Bool :=
  decide (H.Adj (π i) z)

omit [Fintype V] in
theorem respectsAdjacency_extendAdj (adj : Fin n → Fin n → Bool)
    (neighbors : Fin n → Bool) (π : Fin n → V) (z : V) :
    RespectsAdjacency H (extendAdj adj neighbors) (Fin.snoc π z) ↔
      RespectsAdjacency H adj π ∧ activeSignature H π z = neighbors := by
  constructor
  · intro h
    constructor
    · intro i j hij
      simpa [extendAdj] using h i.castSucc j.castSucc (Fin.castSucc_injective n |>.ne hij)
    · funext i
      have hi := h i.castSucc (Fin.last n) (Fin.castSucc_ne_last i)
      simp [extendAdj] at hi
      simp [activeSignature, ← hi]
  · rintro ⟨h, hsig⟩ i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j =>
        simpa [extendAdj, ← hsig, activeSignature] using H.adj_comm (u := π j) (v := z)
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [extendAdj, ← hsig, activeSignature]
      | cast j =>
        simpa [extendAdj] using h i j (fun heq => hij (congrArg Fin.castSucc heq))

/-- The weighted number of faithful maps with fully active positions. -/
noncomputable def markedMapSum (adj : Fin n → Fin n → Bool) (mark : Fin n × Fin n) : ℝ :=
  ∑ π : Fin n → V, if RespectsAdjacency H adj π then weightAt H w (π mark.1) (π mark.2) ^ 2 else 0

theorem doubleMarkedDensity_noLeaves (adj : Fin n → Fin n → Bool) (mark : Fin n × Fin n) :
    doubleMarkedDensity H w D adj mark (fun _ => 0) =
      markedMapSum H w adj mark / (2 * (D : ℝ) ^ (n - 2) * W₂ H w) := by
  simp [doubleMarkedDensity, markedMapSum]

omit [Fintype V] in
/-- Split off the image of the last position in a sum over maps. -/
theorem sum_snoc {Z M : Type*} [Fintype Z] [AddCommMonoid M]
    (f : (Fin (n + 1) → Z) → M) :
    (∑ π, f π) = ∑ π : Fin n → Z, ∑ z : Z, f (Fin.snoc π z) := by
  let snoc : ((Fin n → Z) × Z) ≃ (Fin (n + 1) → Z) :=
    (Equiv.prodComm (Fin n → Z) Z).trans (Fin.snocEquiv fun _ => Z)
  let summand (πz : (Fin n → Z) × Z) := f (Fin.snoc πz.1 πz.2)
  change _ = ∑ π, ∑ z, summand (π, z)
  rw [← Fintype.sum_prod_type summand]
  exact (Fintype.sum_equiv snoc summand f (fun _ => rfl)).symm

theorem markedMapSum_extendAdj (adj : Fin n → Fin n → Bool)
    (mark : Fin n × Fin n) (sig : Fin n → Bool) :
    markedMapSum H w (extendAdj adj sig) (mark.1.castSucc, mark.2.castSucc) =
      ∑ π : Fin n → V, ∑ z : V,
        if RespectsAdjacency H adj π ∧ activeSignature H π z = sig then
          weightAt H w (π mark.1) (π mark.2) ^ 2 else 0 := by
  unfold markedMapSum
  rw [sum_snoc]
  simp [respectsAdjacency_extendAdj]

/-- A set of active signatures counts the images of the new position whose
signatures lie in that set. -/
theorem markedMapSum_sum_signatures (adj : Fin n → Fin n → Bool)
    (mark : Fin n × Fin n) (S : Finset (Fin n → Bool)) :
    (∑ sig ∈ S, markedMapSum H w (extendAdj adj sig) (mark.1.castSucc, mark.2.castSucc)) =
      ∑ π : Fin n → V, if RespectsAdjacency H adj π then
        weightAt H w (π mark.1) (π mark.2) ^ 2 *
          ((Finset.univ.filter fun z => activeSignature H π z ∈ S).card : ℝ)
      else 0 := by
  classical
  simp only [markedMapSum_extendAdj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_comm]
  by_cases hp : RespectsAdjacency H adj π
  · simp only [hp, true_and, ite_true, Finset.sum_ite_eq]
    rw [← Finset.sum_filter]
    simp [mul_comm]
  · simp [hp]

/-- Summing all active extensions at a specified position counts each neighbour
of its image once. -/
theorem sum_markedMapSum_extendAdj (adj : Fin n → Fin n → Bool)
    (mark : Fin n × Fin n) (i : Fin n) :
    (∑ sig : Fin n → Bool with sig i = true,
        markedMapSum H w (extendAdj adj sig) (mark.1.castSucc, mark.2.castSucc)) =
      ∑ π : Fin n → V, if RespectsAdjacency H adj π then
        weightAt H w (π mark.1) (π mark.2) ^ 2 * (H.degree (π i) : ℝ) else 0 := by
  simp only [markedMapSum_extendAdj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  rw [Finset.sum_comm]
  by_cases hf : RespectsAdjacency H adj π
  · simp only [hf, true_and, ite_true]
    have heval (z : V) :
        (∑ sig : Fin n → Bool with sig i = true,
          if activeSignature H π z = sig then weightAt H w (π mark.1) (π mark.2) ^ 2 else 0) =
        if H.Adj (π i) z then weightAt H w (π mark.1) (π mark.2) ^ 2 else 0 := by
      simp [Finset.sum_ite_eq, activeSignature]
    simp_rw [heval]
    rw [← Finset.sum_filter]
    have hfilter :
        (Finset.univ.filter fun z => H.Adj (π i) z) = H.neighborFinset (π i) := by
      ext z
      simp
    rw [hfilter]
    simp [mul_comm]
  · simp [hf]

/-- The weighted count with one inactive leaf is the deficit contribution
at its parent. -/
theorem doubleMarkedDensity_oneLeaf (adj : Fin n → Fin n → Bool)
    (mark : Fin n × Fin n) (i : Fin n) :
    doubleMarkedDensity H w D adj mark (fun j => if j = i then 1 else 0) =
      (∑ π : Fin n → V, if RespectsAdjacency H adj π then
        weightAt H w (π mark.1) (π mark.2) ^ 2 * (1 - (H.degree (π i) : ℝ) / D)
        else 0) / (2 * (D : ℝ) ^ (n - 2) * W₂ H w) := by
  simp only [doubleMarkedDensity, Fintype.card_fin]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have hprod :
      (∏ j : Fin n, (1 - (H.degree (π j) : ℝ) / D) ^ (if j = i then 1 else 0 : ℕ)) =
      1 - (H.degree (π i) : ℝ) / D := by
    simp [pow_ite]
  rw [hprod]

/-- The degree split at a chosen active position of a double-marked pattern
with no inactive positions, as needed in Lemma 6.2. -/
theorem doubleMarkedDensity_degreeSplit (adj : Fin n → Fin n → Bool)
    (mark : Fin n × Fin n) (i : Fin n) (hn : 2 ≤ n) (hD : 0 < D) :
    doubleMarkedDensity H w D adj mark (fun _ => 0) =
      (∑ sig : Fin n → Bool with sig i = true,
        doubleMarkedDensity H w D (extendAdj adj sig) (mark.1.castSucc, mark.2.castSucc)
          (fun _ => 0)) +
      doubleMarkedDensity H w D adj mark (fun j => if j = i then 1 else 0) := by
  simp_rw [doubleMarkedDensity_noLeaves, doubleMarkedDensity_oneLeaf, ← Finset.sum_div]
  rw [sum_markedMapSum_extendAdj]
  have hpow : n + 1 - 2 = n - 2 + 1 := by omega
  rw [hpow, pow_succ]
  have hnorm : 2 * ((D : ℝ) ^ (n - 2) * D) * W₂ H w =
      (D : ℝ) * (2 * (D : ℝ) ^ (n - 2) * W₂ H w) := by ring
  rw [hnorm]
  conv_rhs =>
    congr
    · rw [div_mul_eq_div_div, Finset.sum_div]
    · skip
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  unfold markedMapSum
  apply Finset.sum_congr rfl
  intro π _
  by_cases h : RespectsAdjacency H adj π
  · simp only [h, ite_true]
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD
    field_simp [hD']
    ring
  · simp [h]

end EN
end
