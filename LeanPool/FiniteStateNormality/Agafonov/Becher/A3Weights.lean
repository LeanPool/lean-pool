/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Statements
public import LeanPool.FiniteStateNormality.Agafonov.NivenSourceConventions
public import LeanPool.FiniteStateNormality.Agafonov.FiniteStationary
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Aligned counts and componentwise stationary weights

Álvarez, Becher and Carton, *Finite-state independence and normal
sequences*, J. Comput. System Sci. 103 (2019), Definition 3, the
stationary-weight convention of Section 3, and Lemma 13.

The stochastic matrix counts letters rather than distinct targets.
Each closed class is normalized separately.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators Matrix

noncomputable section

open Classical in
/-- At a whole-block cutoff the contained aligned count agrees
exactly with the sampled-block count. -/
theorem alignedCount_prefix_blocks {a : ℕ} (x : ℕ → Fin a)
    (w : List (Fin a)) (hw : 0 < w.length) (n : ℕ) :
    alignedCount w (prefixList x (w.length * n)) =
      stepBlockCount x w w.length 0 n := by
  have hn : w ≠ [] := by
    intro h
    rw [h] at hw
    exact (Nat.lt_irrefl 0) hw
  rw [alignedCount, ite_eq_right hn, finiteResidueCount_prefix_eq x w hw]
  unfold containedResidueCount
  rw [Nat.mul_comm w.length n]
  calc
    residueBlockCount x w 0 (n * w.length - (w.length - 1)) =
        residueBlockCount x w 0 (n * w.length) := by
      unfold residueBlockCount
      apply Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _))
      intro i hi hnmem
      have hi' : i < n * w.length := Finset.mem_range.mp hi
      have hout : n * w.length - (w.length - 1) ≤ i :=
        Nat.le_of_not_gt (fun h => hnmem (Finset.mem_range.mpr h))
      have hmod : i % w.length ≠ 0 := by
        intro hz
        have hdiv : i / w.length < n :=
          (Nat.div_lt_iff_lt_mul hw).mpr hi'
        have hmul := Nat.mul_le_mul_right w.length (Nat.succ_le_of_lt hdiv)
        rw [Nat.succ_mul] at hmul
        have he := Nat.mod_add_div i w.length
        rw [hz, Nat.zero_add, Nat.mul_comm w.length (i / w.length)] at he
        omega
      exact ite_eq_right hmod
    _ = _ := residueBlockCount_mul x w hw n

open Classical in
/-- The aligned normality convention of Definition 3 agrees with the
existing sliding normality predicate. -/
theorem alignedNormalStatement_holds : alignedNormalStatement := by
  intro a ha x
  have ha' : 0 < a := by omega
  constructor
  · intro hx w hw
    simpa only [alignedCount_prefix_blocks x w hw] using
      (IsNormal.stepBlockFrequency_tendsto ha' hx w hw 0)
  · intro hx
    apply (isWeightedNormal_uniform_iff ha' x).mp
    apply (isWeightedNormal_iff_blocking (LetterDistribution.uniform a ha') x).mpr
    intro w hw
    simpa only [alignedCount_prefix_blocks x w hw,
      LetterDistribution.uniform_wordMass] using hx w hw

namespace CompleteDriver

variable {a b : ℕ} {Q : Type}

open Classical in
theorem degree_pos (M : CompleteDriver a b Q)
    (ha : 0 < a) (hb : 0 < b) (p : Q) : 0 < M.degree p := by
  cases h : M.table p with
  | inl f => simpa only [degree, h] using ha
  | inr f => simpa only [degree, h] using hb

open Classical in
private theorem fibre_sum {I R : Type} [Fintype I]
    (f : I → R) (r : R) (w : ℝ) :
    (∑ c : I, if f c = r then w else 0) =
      ((Finset.univ.filter (fun c => f c = r)).card : ℝ) * w := by
  classical
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul]

open Classical in
/-- Each legal letter has mass reciprocal to the degree of its
source, even when several letters have the same destination. -/
theorem kernel_letter_sum (M : CompleteDriver a b Q) (p q : Q) :
    M.kernel p q =
      ∑ c : Fin a ⊕ Fin b,
        (if M.target p c = some q then (M.degree p : ℝ)⁻¹ else 0) := by
  classical
  cases h : M.table p with
  | inl f =>
    simp [kernel, target, degree, h, fibre_sum, div_eq_mul_inv]
  | inr f =>
    simp [kernel, target, degree, h, fibre_sum, div_eq_mul_inv]

open Classical in
theorem kernel_nonneg (M : CompleteDriver a b Q) (p q : Q) :
    0 ≤ M.kernel p q := by
  rw [kernel_letter_sum]
  apply Finset.sum_nonneg
  intro c _
  split <;> positivity

open Classical in
/-- The support graph of the kernel is precisely the letter graph. -/
theorem kernel_pos_iff_adj (M : CompleteDriver a b Q)
    (ha : 0 < a) (hb : 0 < b) (p q : Q) :
    0 < M.kernel p q ↔ M.Adj p q := by
  classical
  rw [kernel_letter_sum, Finset.sum_pos_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_and, Adj]
    constructor
    · rintro ⟨c, hc⟩
      by_cases h : M.target p c = some q
      · exact ⟨c, h⟩
      · rw [ite_eq_right h] at hc
        exact (lt_irrefl _ hc).elim
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [ite_eq_left hc]
      exact inv_pos.mpr (by exact_mod_cast M.degree_pos ha hb p)
  · intro c _
    split <;> positivity

open Classical in
theorem kernel_zero_of_not_adj (M : CompleteDriver a b Q)
    (ha : 0 < a) (hb : 0 < b) (p q : Q) (h : ¬ M.Adj p q) :
    M.kernel p q = 0 :=
  le_antisymm (le_of_not_gt (fun hpos => h ((M.kernel_pos_iff_adj ha hb p q).mp hpos)))
    (M.kernel_nonneg p q)

open Classical in
/-- Completeness is what makes the kernel row stochastic. -/
theorem kernel_rowStochastic [Fintype Q] (M : CompleteDriver a b Q)
    (ha : 0 < a) (hb : 0 < b) : M.kernel ∈ Matrix.rowStochastic ℝ Q := by
  classical
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨M.kernel_nonneg, ?_⟩
  intro p
  simp_rw [kernel_letter_sum]
  rw [Finset.sum_comm]
  cases h : M.table p with
  | inl f =>
    simp [target, degree, h, Nat.ne_of_gt ha]
  | inr f =>
    simp [target, degree, h, Nat.ne_of_gt hb]

open Classical in
/-- Closure under letter edges gives closure under finite paths. -/
theorem closedClass_reaches_mem (M : CompleteDriver a b Q)
    {C : Set Q} (hC : M.ClosedClass C) {p q : Q}
    (hp : p ∈ C) (hr : M.Reaches p q) : q ∈ C := by
  induction hr with
  | refl => exact hp
  | tail _ hstep ih => exact hC.2.2 _ ih _ hstep

open Classical in
/-- Two closed classes which intersect must be the same class. -/
theorem closedClass_eq_of_mem (M : CompleteDriver a b Q)
    {C D : Set Q} (hC : M.ClosedClass C) (hD : M.ClosedClass D)
    {p : Q} (hpC : p ∈ C) (hpD : p ∈ D) : C = D := by
  apply Set.Subset.antisymm
  · intro q hq
    exact M.closedClass_reaches_mem hD hpD (hC.2.1 p hpC q hq)
  · intro q hq
    exact M.closedClass_reaches_mem hC hpC (hD.2.1 p hpD q hq)

open Classical in
/-- Every vertex of a finite graph reaches a closed class: choose
a reachable vertex with a smallest reachable set. -/
theorem exists_reachable_closedClass [Finite Q] (M : CompleteDriver a b Q)
    (p : Q) : ∃ C : Set Q, M.ClosedClass C ∧ ∃ r ∈ C, M.Reaches p r := by
  classical
  let := Fintype.ofFinite Q
  let R : Q → Finset Q := fun s => Finset.univ.filter (M.Reaches s)
  have hmem (s t : Q) : t ∈ R s ↔ M.Reaches s t := by
    simp [R]
  have hself (s : Q) : s ∈ R s :=
    (hmem s s).mpr Relation.ReflTransGen.refl
  obtain ⟨r, hr, hmin⟩ :=
    Finset.exists_min_image (R p) (fun s => (R s).card) ⟨p, hself p⟩
  have hpr : M.Reaches p r := (hmem p r).mp hr
  have hreturn (s : Q) (hrs : M.Reaches r s) : M.Reaches s r := by
    have hsub : R s ⊆ R r := by
      intro t ht
      exact (hmem r t).mpr (hrs.trans ((hmem s t).mp ht))
    have hle : (R r).card ≤ (R s).card :=
      hmin s ((hmem p s).mpr (hpr.trans hrs))
    have he : R s = R r := Finset.eq_of_subset_of_card_le hsub hle
    apply (hmem s r).mp
    rw [he]
    exact hself r
  let C : Set Q := {s | M.Reaches r s}
  have hrr : r ∈ C := Relation.ReflTransGen.refl
  refine ⟨C, ⟨⟨r, hrr⟩, ?_, ?_⟩, r, hrr, hpr⟩
  · intro s hs t ht
    exact (hreturn s hs).trans ht
  · intro s hs t ht
    exact Relation.ReflTransGen.tail hs ht

open Classical in
/-- Sum over a finite subset, for a summand supported on that subset. -/
theorem sum_supported [Fintype Q] (C : Set Q) [Fintype C]
    (f : Q → ℝ) (hf : ∀ p, p ∉ C → f p = 0) :
    (∑ p : C, f p.val) = ∑ p, f p := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p => p ∈ C)) (by simp) f]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p _ hp
  exact hf p (fun hc => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))

open Classical in
/-- A positive coordinate of a nonnegative stationary vector
propagates along every finite support path. -/
theorem stationary_pos_of_reaches [Fintype Q] (M : CompleteDriver a b Q)
    (ha : 0 < a) (hb : 0 < b) (v : Q → ℝ)
    (hv : ∀ p, 0 ≤ v p) (hs : v ᵥ* M.kernel = v)
    {p q : Q} (hp : 0 < v p) (hr : M.Reaches p q) : 0 < v q := by
  classical
  induction hr with
  | refl => exact hp
  | @tail r s _ hstep ih =>
    have hk := (M.kernel_pos_iff_adj ha hb r s).mpr hstep
    have he := congrFun hs s
    change (∑ t, v t * M.kernel t s) = v s at he
    rw [← he]
    exact (mul_pos ih hk).trans_le
      (Finset.single_le_sum
        (fun t _ => mul_nonneg (hv t) (M.kernel_nonneg t s))
        (Finset.mem_univ r))

open Classical in
private def extendClass (C : Set Q) (v : C → ℝ) (p : Q) : ℝ :=
  if h : p ∈ C then v ⟨p, h⟩ else 0

open Classical in
private theorem extendClass_inside (C : Set Q) (v : C → ℝ) (p : C) :
    extendClass C v p.val = v p := by
  rcases p with ⟨p, hp⟩
  exact dite_eq_left hp

open Classical in
private theorem extendClass_outside (C : Set Q) (v : C → ℝ)
    (p : Q) (hp : p ∉ C) : extendClass C v p = 0 := dite_eq_right hp

open Classical in
/-- A nonempty closed class has a normalized stationary probability
positive at every one of its vertices and zero elsewhere. -/
theorem exists_componentLaw [Fintype Q] (M : CompleteDriver a b Q)
    (ha : 0 < a) (hb : 0 < b) (C : Set Q) (hC : M.ClosedClass C) :
    ∃ π : Q → ℝ, M.ComponentLaw C π := by
  classical
  let : Fintype C := Fintype.ofFinite _
  let : Nonempty C := by
    obtain ⟨p, hp⟩ := hC.1
    exact ⟨⟨p, hp⟩⟩
  let P : Matrix C C ℝ := fun p q => M.kernel p.val q.val
  have hzero (p : C) (q : Q) (hq : q ∉ C) : M.kernel p.val q = 0 :=
    M.kernel_zero_of_not_adj ha hb _ _ (fun h => hq (hC.2.2 _ p.property _ h))
  have hP : P ∈ Matrix.rowStochastic ℝ C := by
    refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun p q => M.kernel_nonneg p.val q.val, ?_⟩
    intro p
    change (∑ q : C, M.kernel p.val q.val) = 1
    rw [sum_supported C (M.kernel p.val) (hzero p)]
    exact Matrix.sum_row_of_mem_rowStochastic (M.kernel_rowStochastic ha hb) p.val
  obtain ⟨σ, hσ⟩ := FiniteMarkov.exists_stationary hP
  let v := extendClass C σ
  have hv (p : Q) : 0 ≤ v p := by
    by_cases hp : p ∈ C
    · change 0 ≤ extendClass C σ p
      rw [show extendClass C σ p = σ ⟨p, hp⟩ from dite_eq_left hp]
      exact hσ.1.1 _
    · change 0 ≤ extendClass C σ p
      rw [extendClass_outside C σ p hp]
  have hout (p : Q) (hp : p ∉ C) : v p = 0 := extendClass_outside C σ p hp
  have hnorm : (∑ p, v p) = 1 := by
    rw [← sum_supported C v hout]
    change (∑ p : C, extendClass C σ p.val) = 1
    simp_rw [extendClass_inside]
    exact hσ.1.2
  have hstat : v ᵥ* M.kernel = v := by
    funext q
    change (∑ p, v p * M.kernel p q) = v q
    rw [← sum_supported C (fun p => v p * M.kernel p q)
      (fun p hp => by rw [hout p hp, zero_mul])]
    by_cases hq : q ∈ C
    · have h := congrFun hσ.2 (⟨q, hq⟩ : C)
      change (∑ p : C, σ p * M.kernel p.val q) = σ ⟨q, hq⟩ at h
      change (∑ p : C, extendClass C σ p.val * M.kernel p.val q) =
        extendClass C σ q
      simp_rw [extendClass_inside]
      rw [show extendClass C σ q = σ ⟨q, hq⟩ from dite_eq_left hq]
      exact h
    · rw [hout q hq]
      apply Finset.sum_eq_zero
      intro p _
      rw [hzero p q hq, mul_zero]
  have hsumpos : 0 < ∑ p, v p := by rw [hnorm]; norm_num
  obtain ⟨p, _, hp⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun p _ => hv p)).mp hsumpos
  have hpC : p ∈ C := by
    by_contra hn
    rw [hout p hn] at hp
    exact lt_irrefl _ hp
  refine ⟨v, ⟨⟨hv, hnorm⟩, hstat⟩, ?_, hout⟩
  intro q hq
  exact M.stationary_pos_of_reaches ha hb v hv hstat hp (hC.2.1 p hpC q hq)

open Classical in
/-- Uniqueness on a closed class, by ratio minimization and
propagation of positivity in the support graph. -/
theorem componentLaw_unique [Fintype Q] (M : CompleteDriver a b Q)
    (ha : 0 < a) (hb : 0 < b) (C : Set Q) (hC : M.ClosedClass C)
    (π ρ : Q → ℝ) (hπ : M.ComponentLaw C π) (hρ : M.ComponentLaw C ρ) :
    π = ρ := by
  classical
  let : Fintype C := Fintype.ofFinite _
  have hne : (Finset.univ : Finset C).Nonempty := by
    obtain ⟨p, hp⟩ := hC.1
    exact ⟨⟨p, hp⟩, Finset.mem_univ _⟩
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image (Finset.univ : Finset C)
    (fun p => ρ p.val / π p.val) hne
  let c := ρ r.val / π r.val
  let v : Q → ℝ := ρ - c • π
  have hv (p : Q) : 0 ≤ v p := by
    by_cases hp : p ∈ C
    · have hratio : c ≤ ρ p / π p := hr ⟨p, hp⟩ (Finset.mem_univ _)
      have hmul := (le_div_iff₀ (hπ.2.1 p hp)).mp hratio
      change 0 ≤ ρ p - c * π p
      linarith
    · change 0 ≤ ρ p - c * π p
      rw [hρ.2.2 p hp, hπ.2.2 p hp, mul_zero, sub_zero]
  have hstat : v ᵥ* M.kernel = v := by
    simp only [v, Matrix.sub_vecMul, Matrix.smul_vecMul, hπ.1.2, hρ.1.2]
  have hvr : v r.val = 0 := by
    change ρ r.val - (ρ r.val / π r.val) * π r.val = 0
    simp [ne_of_gt (hπ.2.1 _ r.property)]
  have hz (p : Q) : v p = 0 := by
    by_cases hp : p ∈ C
    · by_contra hn
      have hpos : 0 < v p := lt_of_le_of_ne (hv p) (Ne.symm hn)
      have h := M.stationary_pos_of_reaches ha hb v hv hstat hpos
        (hC.2.1 p hp r.val r.property)
      rw [hvr] at h
      exact lt_irrefl _ h
    · change ρ p - c * π p = 0
      rw [hρ.2.2 p hp, hπ.2.2 p hp, mul_zero, sub_zero]
  have hzero : v = 0 := funext hz
  have he : ρ = c • π := sub_eq_zero.mp hzero
  have hc : c = 1 := by
    have h := hρ.1.1.2
    rw [he] at h
    simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ.1.1.2, mul_one] using h
  simpa only [hc, one_smul] using he.symm

open Classical in
/-- Componentwise weights are obtained by selecting the law of the
unique closed class containing a vertex; transient vertices get zero. -/
theorem exists_componentWeight [Fintype Q] (M : CompleteDriver a b Q)
    (ha : 0 < a) (hb : 0 < b) : ∃ π : Q → ℝ, M.ComponentWeight π := by
  classical
  let law : Set Q → Q → ℝ := fun C =>
    if hC : M.ClosedClass C then Classical.choose (M.exists_componentLaw ha hb C hC)
    else fun _ => 0
  have hlaw (C : Set Q) (hC : M.ClosedClass C) : M.ComponentLaw C (law C) := by
    change M.ComponentLaw C (if h : M.ClosedClass C then
      Classical.choose (M.exists_componentLaw ha hb C h) else fun _ => 0)
    rw [dite_eq_left hC]
    exact Classical.choose_spec (M.exists_componentLaw ha hb C hC)
  let π : Q → ℝ := fun p =>
    if h : ∃ C, M.ClosedClass C ∧ p ∈ C then law (Classical.choose h) p else 0
  refine ⟨π, ?_, ?_⟩
  · intro C hC
    have he : (fun p => if p ∈ C then π p else 0) = law C := by
      funext p
      by_cases hp : p ∈ C
      · rw [ite_eq_left hp]
        have hex : ∃ D, M.ClosedClass D ∧ p ∈ D := ⟨C, hC, hp⟩
        change (if h : ∃ D, M.ClosedClass D ∧ p ∈ D then
          law (Classical.choose h) p else 0) = law C p
        rw [dite_eq_left hex]
        have hD := Classical.choose_spec hex
        rw [M.closedClass_eq_of_mem hD.1 hC hD.2 hp]
      · rw [ite_eq_right hp, (hlaw C hC).2.2 p hp]
    rw [he]
    exact hlaw C hC
  · intro p hp
    change (if h : ∃ C, M.ClosedClass C ∧ p ∈ C then
      law (Classical.choose h) p else 0) = 0
    exact dite_eq_right hp

end CompleteDriver

open Classical in
/-- The componentwise normalization in Section 3, including drivers
with multiple recurrent classes. -/
theorem componentWeightStatement_holds : componentWeightStatement := by
  intro a b ha hb q M
  exact M.exists_componentWeight (by omega) (by omega)

open Classical in
private theorem inverseTrace_exists {a : ℕ} {Q : Type}
    (M : CompleteDriver a a Q) (p : Q) (w : List (Fin a)) :
    ∃ es, inverseTrace M.toSerial p w = some es := by
  induction w generalizing p with
  | nil => exact ⟨[], rfl⟩
  | cons c w ih =>
    cases h : M.table p with
    | inl f =>
      obtain ⟨es, he⟩ := ih (f c)
      have ht : M.toSerial.table p = Sum.inl (fun c => some (f c)) := by
        simp [CompleteDriver.toSerial, h]
      exact ⟨(p, Sum.inl c) :: es, by
        simp [inverseTrace, ht, he]⟩
    | inr f =>
      obtain ⟨es, he⟩ := ih (f c)
      have ht : M.toSerial.table p = Sum.inr (fun c => some (f c)) := by
        simp [CompleteDriver.toSerial, h]
      exact ⟨(p, Sum.inr c) :: es, by
        simp [inverseTrace, ht, he]⟩

open Classical in
/-- Lemma 13: every finite emitted word has exactly one inverse
source-state/letter trace for a complete shuffler. -/
theorem finiteInverseTraceStatement_holds : finiteInverseTraceStatement := by
  intro a _ha q M p w
  obtain ⟨es, he⟩ := inverseTrace_exists M p w
  exact ⟨es, he, fun es' he' => inverseTrace_unique M.toSerial p w es' es he' he⟩

end

end Agafonov.Becher.A3
