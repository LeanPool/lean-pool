/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153ConditionalMix

public import LeanPool.ThreeFourStateParity.FourState.C153PositiveMix
/-! # Exact path law and conditional-binomial smoothing at a fixed reset count -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal

namespace C153.FastSmoothing

open IntegerSmoothing CXS61Lean3.TV

/-- The displacement of a real reset word counts every change between
consecutive bits, including all edges between triples. -/
def displacement (n : ℕ) (w : Fin (n + 1) → Bool) : ℕ :=
  ∑ j ∈ Finset.range n, flip (extendWord n w) j

/-- Exact native (n)-attempt displacement law under independent reset bits. -/
def atCount (n : ℕ) (p : ℝ) : Mass :=
  ∑ w : Fin (n + 1) → Bool, independentWeight p w • atom (displacement n w : ℤ)

/-- Fill the unretained middle positions with zero to read the fixed count. -/
def retainedMiddle (n : ℕ) (e : Fin (blocks n) → Bool × Bool)
    (r : {i : Fin (blocks n) // ¬freeBit e i = true} → Bool) (i : Fin (blocks n)) : Bool :=
  if h : freeBit e i = true then false else r ⟨i, h⟩

/-- Fixed displacement contribution determined by the retained word. -/
def retainedCount (n : ℕ) (e : Fin (blocks n) → Bool × Bool)
    (t : Fin (tailSize n) → Bool) (r : {i : Fin (blocks n) // ¬freeBit e i = true} → Bool) : ℕ :=
  fixedCount (extendWord n (packWord n (e, t, retainedMiddle n e r))) n

private theorem packed_middle (n : ℕ) (b : BlockWord n) (i : Fin (blocks n)) :
    extendWord n (packWord n b) (3 * i.val + 1) = b.2.2 i := by
  have h := extendWord_triple n b i 1
  rw [tripleBit_one] at h
  exact (congrArg (extendWord n (packWord n b)) (Nat.add_comm _ _)).trans h

private theorem free_of_eligibleIndex (n : ℕ) (b : BlockWord n) (i : Fin (blocks n))
    (he : freeBit b.1 i = true) :
    3 * i.val + 1 ∈ freeCenters (extendWord n (packWord n b)) n := by
  unfold freeCenters
  exact Finset.mem_image.mpr ⟨i.val, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr i.isLt, (eligible_packed_iff n b i).mpr he⟩, rfl⟩

private theorem nonfree_agreement (n : ℕ) (b : BlockWord n) :
    ∀ j, j ∉ freeCenters (extendWord n (packWord n
      (b.1, b.2.1, retainedMiddle n b.1 (fun i ↦ b.2.2 i)))) n →
    extendWord n (packWord n b) j =
      extendWord n (packWord n (b.1, b.2.1, retainedMiddle n b.1 (fun i ↦ b.2.2 i))) j := by
  intro j hn
  let b₀ : BlockWord n := (b.1, b.2.1, retainedMiddle n b.1 (fun i ↦ b.2.2 i))
  change j ∉ freeCenters (extendWord n (packWord n b₀)) n at hn
  change extendWord n (packWord n b) j = extendWord n (packWord n b₀) j
  by_cases hj : j < n + 1
  · obtain ⟨slot, hslot⟩ := (siteEquiv n).surjective ⟨j, hj⟩
    obtain rfl : (siteEquiv n slot).val = j := congrArg Fin.val hslot
    simp only [extendWord_val]
    rcases slot with ⟨i, k⟩ | k
    · fin_cases k
      · simp [b₀]
      · have hf : ¬freeBit b.1 i = true := by
          intro he
          exact hn (by
            simpa only [siteEquiv_triple, Fin.val_one, Nat.add_comm] using
              free_of_eligibleIndex n b₀ i he)
        simp [b₀, retainedMiddle, hf]
      · simp [b₀]
    · simp [b₀]
  · simp [extendWord, hj]

private theorem retainedCount_identify (n : ℕ) (b : BlockWord n) :
    fixedCount (extendWord n (packWord n b)) n =
      retainedCount n b.1 b.2.1 (fun i ↦ b.2.2 i) :=
  (conditioning_fixes_count (nonfree_agreement n b)).2

private theorem free_count_identify (n : ℕ) (b : BlockWord n) :
    (∑ i ∈ Finset.range (blocks n),
      if eligible (extendWord n (packWord n b)) i ∧
        extendWord n (packWord n b) (3 * i + 1) = true then 1 else 0) =
      (occupied (fun i : {x : Fin (blocks n) // freeBit b.1 x = true} ↦ b.2.2 i)).card := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [eligible_packed_iff n b, packed_middle n b]
  rw [occupied, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i : Fin (blocks n) ↦ freeBit b.1 i = true))
    (by simp) (fun i ↦ if b.2.2 i = true then (1 : ℕ) else 0)]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases h : freeBit b.1 i = true <;> simp [h]

theorem displacement_packed (n : ℕ) (b : BlockWord n) :
    displacement n (packWord n b) =
      retainedCount n b.1 b.2.1 (fun i ↦ b.2.2 i) +
        2 * (occupied (fun i : {x : Fin (blocks n) // freeBit b.1 x = true} ↦ b.2.2 i)).card := by
  rw [displacement, flip_count_decomposition, retainedCount_identify, free_count_identify]

theorem norm_atCount_le (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    ‖atCount n p‖ ≤ 1 := by
  unfold atCount
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_smul, norm_atom, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (independentWeight_nonneg hp hp₁ _), sum_independentWeight]

/-- The fixed-count law is the exact mixture over retained bits of
the stretched binomial laws. Both laws are formed from all original bits. -/
theorem atCount_conditional (n : ℕ) (p : ℝ) :
    atCount n p =
      ∑ e : Fin (blocks n) → Bool × Bool, endpointWeight p e •
        ∑ t : Fin (tailSize n) → Bool, independentWeight p t •
          ∑ r : {x : Fin (blocks n) // ¬freeBit e x = true} → Bool, independentWeight p r •
            stretch (retainedCount n e t r : ℤ)
              (integerBinomial (Fintype.card {x : Fin (blocks n) // freeBit e x = true}) p) := by
  classical
  unfold atCount
  rw [← (packWordEquiv n).sum_comp]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  calc
    _ = ∑ c : Fin (blocks n) → Bool, endpointWeight p e • (independentWeight p t •
        (independentWeight p c • atom ((retainedCount n e t (fun i ↦ c i) : ℤ) +
          2 * ((occupied (fun i : {x : Fin (blocks n) // freeBit e x = true} ↦
            c i)).card : ℤ)))) := by
      apply Finset.sum_congr rfl
      intro c _
      change independentWeight p (packWord n (e, t, c)) •
        atom (displacement n (packWord n (e, t, c)) : ℤ) = _
      rw [packWord_weight, displacement_packed]
      push_cast
      simp only [smul_smul, mul_assoc]
    _ = _ := by
      rw [← Finset.smul_sum, ← Finset.smul_sum]
      congr 2
      rw [conditional_center_mix p (fun i ↦ freeBit e i = true) (fun r k ↦
          atom ((retainedCount n e t r : ℤ) + 2 * (k : ℤ)))]
      simp_rw [binomial_atoms_eq_stretch]

end C153.FastSmoothing
