/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceParity

/-! # Face Live Refinement -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

variable {K : Type*} [Field K] [χ : CharP K 2]

/-- The possible coarse Laurent offsets of a single dyadic step. -/
def SmallOffset (p : ℤ × ℤ) : Prop :=
  -1 ≤ p.1 ∧ p.1 ≤ 2 ∧ -1 ≤ p.2 ∧ p.2 ≤ 0

/-- True when a parity class contains a live term among the explicitly bounded shifts.
The multiplier collects the starting offset and the remaining coarser target. -/
def LiveParity (x : K) (evaluator : K →+ ZMod 2) (m : K) (n : ℕ) (i : Fin 4) : Prop :=
  ∃ p,
    SmallOffset p ∧ evaluator (m * (coarseMonomial x p * parityFactor x i) ^ (2 ^ n : ℕ)) ≠ 0

/-- Precompose an additive detector functional with multiplication by a fixed field label. -/
def scaleEvaluator (evaluator : K →+ ZMod 2) (m : K) : K →+ ZMod 2
    where
  toFun a := evaluator (m * a)
  map_zero' := by simp
  map_add' a b := by simp [mul_add]

include χ in
/-- The Frobenius lift of the exact pair identity makes every pair contain a live class. -/
theorem live_of_parity_pair (x : K) (hx : x ≠ 0) (hz : zVar x ≠ 0) (evaluator : K →+ ZMod 2)
    (m : K) (n : ℕ) (e : Bool) (h : evaluator (m * residualFactor x e ^ (2 ^ n : ℕ)) ≠ 0)
    (i j : Fin 4) (hij : i < j) :
    LiveParity x evaluator m n i ∨ LiveParity x evaluator m n j := by
  classical
  by_contra hex
  push Not at hex
  let ev := scaleEvaluator evaluator m
  have h₁ :
    (((pairShifts i j e).1.map
          (fun p => ev ((coarseMonomial x p * parityFactor x i) ^ (2 ^ n : ℕ)))).sum) =
      0 :=
    by
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    by_contra hh
    exact hex.1 ⟨p, pairShifts_box i j e p (List.mem_append_left _ hp), hh⟩
  have h₂ :
    (((pairShifts i j e).2.map
          (fun p => ev ((coarseMonomial x p * parityFactor x j) ^ (2 ^ n : ℕ)))).sum) =
      0 :=
    by
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    by_contra hh
    exact hex.2 ⟨p, pairShifts_box i j e p (List.mem_append_right _ hp), hh⟩
  apply h
  change ev (residualFactor x e ^ (2 ^ n : ℕ)) = 0
  rw [residual_eq_pair x hx hz i j hij e, add_pow_char_pow, map_add]
  -- All shifts remain in their own class after raising to the dyadic power.
  rw [list_sum_pow_char_pow, list_sum_pow_char_pow, map_list_sum, map_list_sum]
  simp only [List.map_map]
  change
    ((pairShifts i j e).1.map
            (fun p => ev ((coarseMonomial x p * parityFactor x i) ^ (2 ^ n : ℕ)))).sum +
        ((pairShifts i j e).2.map
            (fun p => ev ((coarseMonomial x p * parityFactor x j) ^ (2 ^ n : ℕ)))).sum =
      0
  rw [h₁, h₂, add_zero]

include χ in
/-- At least three of the four parity classes survive each dyadic refinement of a live node.
-/
theorem three_live_parities (x : K) (hx : x ≠ 0) (hz : zVar x ≠ 0) (evaluator : K →+ ZMod 2)
    (m : K) (n : ℕ) (e : Bool) (h : evaluator (m * residualFactor x e ^ (2 ^ n : ℕ)) ≠ 0) :
    letI := Classical.propDecidable
    3 ≤ (univ.filter (LiveParity x evaluator m n)).card :=
  by
  classical
  let live := (univ : Finset (Fin 4)).filter (LiveParity x evaluator m n)
  have hdead : liveᶜ.card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    by_contra hne
    have hi' : ¬LiveParity x evaluator m n i := by simpa [live] using hi
    have hj' : ¬LiveParity x evaluator m n j := by simpa [live] using hj
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact (live_of_parity_pair x hx hz evaluator m n e h i j hij).elim hi' hj'
    · exact (live_of_parity_pair x hx hz evaluator m n e h j i hji).elim hj' hi'
  have hp := card_add_card_compl live
  simp only [Fintype.card_fin] at hp
  change 3 ≤ live.card
  omega

end
end U1.OpenFace
