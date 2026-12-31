/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.BK.Lift
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The van den Berg–Kesten inequality (infrastructure I5)

On a finite index type `ι`, configurations are `ω : ι → Bool` with the coordinatewise order
(`false < true`) and the coordinates are independent Bernoulli variables with open probabilities
`p i ∈ [0, 1]`. An event is *increasing* if it is an upper set (`IsUpperSet`) and *decreasing* if it
is a lower set (`IsLowerSet`). The *disjoint occurrence* `A □ B` (`disjointOcc`) is the set of `ω`
for which there are disjoint finite sets `K L ⊆ ι` such that every `ω'` agreeing with `ω` on `K`
lies in `A` and every `ω'` agreeing with `ω` on `L` lies in `B`. Probabilities are given in two
equivalent forms: the explicit weight sum `prob p` (with
`weight p ω = ∏ i, if ω i then p i else 1 - p i`) and the product measure `bernoulliPi p`
(`Measure.pi` of Mathlib's Bernoulli measures), related by `bernoulliPi_apply`.

* `isUpperSet_disjointOcc`: `A □ B` is increasing when `A` and `B` are;
* `prob_disjointOcc_le`, `measure_disjointOcc_le`: BK, `P(A □ B) ≤ P(A) P(B)` for increasing
  `A`, `B` (van den Berg–Kesten 1985, Theorem 3.3);
* `prob_disjointOccFamily_le`, `measure_disjointOccFamily_le`: for increasing `A₀, …, A_{q-1}`
  (repetitions allowed), the probability that there are pairwise disjoint `K₀, …, K_{q-1}` with
  `K_r` witnessing `A_r` is at most `∏ r, P(A_r)`;
* `prob_disjointOcc_le_of_isLowerSet` and `prob_disjointOccFamily_le_of_isLowerSet`: the same
  bounds for decreasing events (by complementing all bits).

The proof is the induction on the number of coordinates for open probabilities `≤ 1/2`
(`Infra/BK/Core`, `Infra/BK/Basic`), and a reduction of general probabilities to that case by
replacing each coordinate with the maximum of `k` independent ones (`Infra/BK/Lift`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory unitInterval

namespace AhlbergHoffman.BK

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-- Disjoint occurrence of `q` events: there are pairwise disjoint finite sets `K r` of
coordinates such that every configuration agreeing with `ω` on `K r` lies in `A r`, for each `r`. -/
def disjointOccFamily {q : ℕ} (A : Fin q → Set (ι → Bool)) : Set (ι → Bool) :=
  {ω | ∃ K : Fin q → Finset ι, Pairwise (Function.onFun Disjoint K) ∧
    ∀ r, ∀ ω' : ι → Bool, (∀ i ∈ K r, ω' i = ω i) → ω' ∈ A r}

omit [Fintype ι] [DecidableEq ι] in
/-- The disjoint occurrence of increasing events is increasing. -/
theorem isUpperSet_disjointOccFamily {q : ℕ} {A : Fin q → Set (ι → Bool)}
    (hA : ∀ r, IsUpperSet (A r)) : IsUpperSet (disjointOccFamily A) := by
  intro ω ω2 hle ⟨K, hK, hw⟩
  exact ⟨K, hK, fun r => witness_mono (hA r) hle (hw r)⟩

omit [Fintype ι] [DecidableEq ι] in
lemma disjointOccFamily_zero (A : Fin 0 → Set (ι → Bool)) :
    disjointOccFamily A = Set.univ := by
  ext ω
  simp only [disjointOccFamily, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨fun _ => ∅, fun a => a.elim0, fun r => r.elim0⟩

omit [Fintype ι] [DecidableEq ι] in
lemma disjointOccFamily_succ_subset {q : ℕ} (A : Fin (q + 1) → Set (ι → Bool)) :
    disjointOccFamily A ⊆ disjointOcc (A 0) (disjointOccFamily fun r => A r.succ) := by
  classical
  rintro ω ⟨K, hK, hw⟩
  refine ⟨K 0, Finset.univ.biUnion fun r : Fin q => K r.succ, ?_, hw 0, ?_⟩
  · rw [Finset.disjoint_biUnion_right]
    intro r _
    exact hK (Fin.succ_ne_zero r).symm
  · intro ω' hω'
    refine ⟨fun r : Fin q => K r.succ, fun a b hab => hK ?_,
      fun (r : Fin q) ω'' hω'' => hw r.succ ω'' fun i hi => ?_⟩
    · exact fun h => hab (Fin.succ_injective _ h)
    · rw [hω'' i hi, hω' i (Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, hi⟩)]

/-- The BK inequality for the disjoint occurrence of `q` increasing events (repetitions
allowed): `P(∃ pairwise disjoint witnesses) ≤ ∏ r, P(A r)`. -/
theorem prob_disjointOccFamily_le (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∀ {q : ℕ} (A : Fin q → Set (ι → Bool)), (∀ r, IsUpperSet (A r)) →
      prob p (disjointOccFamily A) ≤ ∏ r, prob p (A r) := by
  intro q
  induction q with
  | zero =>
    intro A _
    rw [disjointOccFamily_zero, prob_univ]; simp
  | succ q ih =>
    intro A hA
    have hF : IsUpperSet (disjointOccFamily fun r : Fin q => A r.succ) :=
      isUpperSet_disjointOccFamily fun r => hA r.succ
    rw [Fin.prod_univ_succ]
    calc prob p (disjointOccFamily A) ≤ prob p (disjointOcc (A 0)
          (disjointOccFamily fun r : Fin q => A r.succ)) :=
          prob_mono hp (disjointOccFamily_succ_subset A)
      _ ≤ prob p (A 0) * prob p (disjointOccFamily fun r : Fin q => A r.succ) :=
          prob_disjointOcc_le hp (hA 0) hF
      _ ≤ prob p (A 0) * ∏ r : Fin q, prob p (A r.succ) :=
          mul_le_mul_of_nonneg_left (ih _ fun r => hA r.succ) (prob_nonneg hp _)

/-- The configuration with all bits complemented. -/
def flipBits (ω : ι → Bool) : ι → Bool := fun i => !ω i

omit [Fintype ι] [DecidableEq ι] in
lemma flipBits_flipBits (ω : ι → Bool) : flipBits (flipBits ω) = ω := by
  funext i; simp [flipBits]

/-- Complementing all bits is an equivalence. -/
def flipEquiv : (ι → Bool) ≃ (ι → Bool) where
  toFun := flipBits
  invFun := flipBits
  left_inv := flipBits_flipBits
  right_inv := flipBits_flipBits

omit [Fintype ι] [DecidableEq ι] in
lemma antitone_flipBits : Antitone (flipBits : (ι → Bool) → ι → Bool) := by
  intro ω ω2 h i
  have := h i
  cases hω : ω i <;> cases hω2 : ω2 i <;> simp_all [flipBits]

omit [DecidableEq ι] in
lemma weight_flip (p : ι → ℝ) (ω : ι → Bool) :
    weight (fun i => 1 - p i) ω = weight p (flipBits ω) := by
  unfold weight flipBits
  refine Finset.prod_congr rfl fun i _ => ?_
  cases ω i <;> simp

/-- Complementing all bits replaces `p` by `1 - p`. -/
lemma prob_flip (p : ι → ℝ) (A : Set (ι → Bool)) :
    prob (fun i => 1 - p i) (flipBits ⁻¹' A) = prob p A := by
  unfold prob
  refine Fintype.sum_equiv flipEquiv _ _ fun ω => ?_
  change _ = A.indicator (weight p) (flipBits ω)
  by_cases h : flipBits ω ∈ A
  · rw [Set.indicator_of_mem (show ω ∈ flipBits ⁻¹' A from h), Set.indicator_of_mem h]
    exact weight_flip p ω
  · rw [Set.indicator_of_notMem (show ω ∉ flipBits ⁻¹' A from h), Set.indicator_of_notMem h]

omit [Fintype ι] [DecidableEq ι] in
lemma isUpperSet_preimage_flipBits {A : Set (ι → Bool)} (hA : IsLowerSet A) :
    IsUpperSet (flipBits ⁻¹' A) :=
  fun _ _ hab ha => hA (antitone_flipBits hab) ha

omit [Fintype ι] [DecidableEq ι] in
lemma flip_preimage_disjointOcc_subset (A B : Set (ι → Bool)) :
    flipBits ⁻¹' disjointOcc A B ⊆ disjointOcc (flipBits ⁻¹' A) (flipBits ⁻¹' B) := by
  rintro ω ⟨K, L, hd, hK, hL⟩
  refine ⟨K, L, hd, fun ω' h => hK _ fun i hi => ?_, fun ω' h => hL _ fun i hi => ?_⟩
  · simp [flipBits, h i hi]
  · simp [flipBits, h i hi]

omit [Fintype ι] [DecidableEq ι] in
lemma flip_preimage_disjointOccFamily_subset {q : ℕ} (A : Fin q → Set (ι → Bool)) :
    flipBits ⁻¹' disjointOccFamily A ⊆ disjointOccFamily fun r => flipBits ⁻¹' A r := by
  rintro ω ⟨K, hK, hw⟩
  exact ⟨K, hK, fun r ω' h => hw r _ fun i hi => by simp [flipBits, h i hi]⟩

omit [Fintype ι] [DecidableEq ι] in
lemma one_sub_mem (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (i : ι) :
    0 ≤ (fun i => 1 - p i) i ∧ (fun i => 1 - p i) i ≤ 1 :=
  ⟨by linarith [(hp i).2], by linarith [(hp i).1]⟩

/-- BK for decreasing events: `P(A □ B) ≤ P(A) P(B)` when `A` and `B` are lower sets. -/
theorem prob_disjointOcc_le_of_isLowerSet (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {A B : Set (ι → Bool)}
    (hA : IsLowerSet A) (hB : IsLowerSet B) :
    prob p (disjointOcc A B) ≤ prob p A * prob p B := by
  rw [← prob_flip p A, ← prob_flip p B, ← prob_flip p (disjointOcc A B)]
  exact (prob_mono (one_sub_mem hp) (flip_preimage_disjointOcc_subset A B)).trans
    (prob_disjointOcc_le (one_sub_mem hp) (isUpperSet_preimage_flipBits hA)
      (isUpperSet_preimage_flipBits hB))

/-- BK for the disjoint occurrence of `q` decreasing events (repetitions allowed). -/
theorem prob_disjointOccFamily_le_of_isLowerSet (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {q : ℕ}
    (A : Fin q → Set (ι → Bool)) (hA : ∀ r, IsLowerSet (A r)) :
    prob p (disjointOccFamily A) ≤ ∏ r, prob p (A r) := by
  rw [← prob_flip p (disjointOccFamily A)]
  simp_rw [← prob_flip p (A _)]
  exact (prob_mono (one_sub_mem hp) (flip_preimage_disjointOccFamily_subset A)).trans
    (prob_disjointOccFamily_le (one_sub_mem hp) _ fun r => isUpperSet_preimage_flipBits (hA r))

/-- The product of independent Bernoulli measures on `ι → Bool`: coordinate `i` is `true` with
probability `p i`. -/
noncomputable def bernoulliPi (p : ι → I) : Measure (ι → Bool) :=
  Measure.pi fun i => Ber(true, false, p i)

lemma bernoulli_singleton (x : I) (b : Bool) :
    (Ber(true, false, x) : Measure Bool) {b} = ENNReal.ofReal (if b then (x : ℝ) else 1 - x) := by
  cases b <;> simp [bernoulliMeasure_def, ← ENNReal.ofReal_coe_nnreal]

lemma bernoulliPi_apply (p : ι → I) (A : Set (ι → Bool)) :
    bernoulliPi p A = ENNReal.ofReal (prob (fun i => (p i : ℝ)) A) := by
  classical
  have hA : A = ↑(Finset.univ.filter (· ∈ A)) := by ext; simp
  have hnn : ∀ i (b : Bool), 0 ≤ (if b then (p i : ℝ) else 1 - p i) := by
    intro i b; cases b
    · simpa using (p i).property.2
    · simpa using (p i).property.1
  conv_lhs => rw [hA, ← sum_measure_singleton]
  simp only [bernoulliPi, Measure.pi_singleton, bernoulli_singleton]
  have hw : ∀ ω, 0 ≤ weight (fun i => (p i : ℝ)) ω := fun ω =>
    Finset.prod_nonneg fun i _ => hnn i (ω i)
  have hsum : prob (fun i => (p i : ℝ)) A =
      ∑ ω ∈ Finset.univ.filter (· ∈ A), weight (fun i => (p i : ℝ)) ω := by
    unfold prob
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h]; simp [h]
    · rw [Set.indicator_of_notMem h]; simp [h]
  rw [hsum, ENNReal.ofReal_sum_of_nonneg (fun ω _ => hw ω)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold weight
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hnn i (ω i))]

omit [DecidableEq ι] in
/-- BK for increasing events, as a statement about the product Bernoulli measure. -/
theorem measure_disjointOcc_le (p : ι → I) {A B : Set (ι → Bool)} (hA : IsUpperSet A)
    (hB : IsUpperSet B) :
    bernoulliPi p (disjointOcc A B) ≤ bernoulliPi p A * bernoulliPi p B := by
  classical
  have hp : ∀ i, 0 ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ 1 := fun i => ⟨(p i).property.1, (p i).property.2⟩
  rw [bernoulliPi_apply, bernoulliPi_apply, bernoulliPi_apply,
    ← ENNReal.ofReal_mul (prob_nonneg hp A)]
  exact ENNReal.ofReal_le_ofReal (prob_disjointOcc_le hp hA hB)

omit [DecidableEq ι] in
/-- BK for decreasing events, as a statement about the product Bernoulli measure. -/
theorem measure_disjointOcc_le_of_isLowerSet (p : ι → I) {A B : Set (ι → Bool)}
    (hA : IsLowerSet A) (hB : IsLowerSet B) :
    bernoulliPi p (disjointOcc A B) ≤ bernoulliPi p A * bernoulliPi p B := by
  classical
  have hp : ∀ i, 0 ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ 1 := fun i => ⟨(p i).property.1, (p i).property.2⟩
  rw [bernoulliPi_apply, bernoulliPi_apply, bernoulliPi_apply,
    ← ENNReal.ofReal_mul (prob_nonneg hp A)]
  exact ENNReal.ofReal_le_ofReal (prob_disjointOcc_le_of_isLowerSet hp hA hB)

omit [DecidableEq ι] in
/-- BK for `q` increasing events (repetitions allowed), as a statement about the product
Bernoulli measure. -/
theorem measure_disjointOccFamily_le (p : ι → I) {q : ℕ} (A : Fin q → Set (ι → Bool))
    (hA : ∀ r, IsUpperSet (A r)) :
    bernoulliPi p (disjointOccFamily A) ≤ ∏ r, bernoulliPi p (A r) := by
  classical
  have hp : ∀ i, 0 ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ 1 := fun i => ⟨(p i).property.1, (p i).property.2⟩
  simp_rw [bernoulliPi_apply]
  rw [← ENNReal.ofReal_prod_of_nonneg fun r _ => prob_nonneg hp (A r)]
  exact ENNReal.ofReal_le_ofReal (prob_disjointOccFamily_le hp A hA)

omit [DecidableEq ι] in
/-- BK for `q` decreasing events (repetitions allowed), as a statement about the product
Bernoulli measure. -/
theorem measure_disjointOccFamily_le_of_isLowerSet (p : ι → I) {q : ℕ}
    (A : Fin q → Set (ι → Bool)) (hA : ∀ r, IsLowerSet (A r)) :
    bernoulliPi p (disjointOccFamily A) ≤ ∏ r, bernoulliPi p (A r) := by
  classical
  have hp : ∀ i, 0 ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ 1 := fun i => ⟨(p i).property.1, (p i).property.2⟩
  simp_rw [bernoulliPi_apply]
  rw [← ENNReal.ofReal_prod_of_nonneg fun r _ => prob_nonneg hp (A r)]
  exact ENNReal.ofReal_le_ofReal (prob_disjointOccFamily_le_of_isLowerSet hp A hA)

end AhlbergHoffman.BK
