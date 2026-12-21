/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceBranchCount

/-! # Face Live Tree -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

variable {K : Type*} [Field K] [χ : CharP K 2]

/-- Coordinatewise integer box centered at the original interior bit. -/
def BoxBound (b : ℤ) (p : ℤ × ℤ) : Prop :=
  -b ≤ p.1 ∧ p.1 ≤ b ∧ -b ≤ p.2 ∧ p.2 ≤ b

/--
A translated center bit is live when its current residual label is detected by the given functional.
-/
def NodeLive (x : K) (evaluator : K →+ ZMod 2) (s N : ℕ) (p : ℤ × ℤ) : Prop :=
  evaluator (faceLabel x p * (yVar x) ^ (s * N)) ≠ 0

theorem refined_box {s : ℕ} (p : ℤ × ℤ) (i : Fin 4) (w : ℤ × ℤ)
    (hp : BoxBound (5 * ((s : ℤ) - 1)) p) (hw : SmallOffset w) :
    BoxBound (5 * ((2 * (s : ℤ)) - 1)) (refinedOffset s p i w) :=
  by
  have sn : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  obtain ⟨b₁, b₂, b₃, b₄⟩ := fineOffset_box i w hw
  obtain ⟨a₁, a₂, a₃, a₄⟩ := hp
  have c₁ := mul_le_mul_of_nonneg_left b₁ sn
  have c₂ := mul_le_mul_of_nonneg_left b₂ sn
  have c₃ := mul_le_mul_of_nonneg_left b₃ sn
  have c₄ := mul_le_mul_of_nonneg_left b₄ sn
  unfold BoxBound refinedOffset
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The exact set of viable parity classes at a parent offset. -/
def viableClasses (x : K) (evaluator : K →+ ZMod 2) (s N : ℕ) (p : ℤ × ℤ) : Finset (Fin 4) :=
  by
  classical
    exact
    univ.filter
      (fun i => ∃ w, SmallOffset w ∧ NodeLive x evaluator (2 * s) N (refinedOffset s p i w))

include χ in
theorem viableClasses_ge_three (x : K) (hx : x ≠ 0) (hz : zVar x ≠ 0)
    (evaluator : K →+ ZMod 2) (n N : ℕ) (e : Bool) (p : ℤ × ℤ)
    (hlive : NodeLive x evaluator (2 ^ n) ((if e then 3 else 2) + 2 * N) p) :
    3 ≤ (viableClasses x evaluator (2 ^ n) N p).card := by
  classical
  let s : ℕ := 2 ^ n
  let m := faceLabel x p * (yVar x) ^ (2 * s * N)
  have hp : (yVar x) ^ (s * ((if e then 3 else 2) + 2 * N)) =
      (yVar x) ^ (2 * s * N) * residualFactor x e ^ s := by
    unfold residualFactor
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have ht : evaluator (m * residualFactor x e^(2 ^ n : ℕ)) ≠ 0 := by
    unfold NodeLive at hlive
    change evaluator (faceLabel x p * (yVar x) ^ (s * ((if e then 3 else 2) + 2 * N))) ≠ 0 at hlive
    rw [hp, ← mul_assoc] at hlive
    exact hlive
  refine (actual_three_parity_children x hx hz evaluator m n e ht).trans ?_
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and, viableClasses] at hi ⊢
  obtain ⟨w, hw, hb⟩ := hi
  refine ⟨w,hw,?_⟩
  have he : faceLabel x (refinedOffset (s:ℤ) p i w) =
      faceLabel x p * faceLabel x (dilateOffset s (fineOffset i w)) := by
    exact faceLabel_add x hx hz p (dilateOffset s (fineOffset i w))
  unfold NodeLive
  change evaluator (faceLabel x (refinedOffset ↑s p i w) * (yVar x) ^ (2 * s * N)) ≠ 0
  rw [he]
  convert hb using 2
  unfold m
  ring

/--
A whole level of live dyadic representatives, with its cardinality and geometric invariants.
-/
structure LiveLevel (x : K) (evaluator : K →+ ZMod 2) (n N : ℕ) where
  /-- Lattice sites chosen as representatives at level `n`. -/
  reps : Finset (ℤ × ℤ)
  many : 3 ^ n ≤ reps.card
  separate : ResiduesDistinct ((2 : ℕ) ^ n : ℕ) reps
  boxed : ∀ p ∈ reps, BoxBound (5 * (((2 : ℕ) ^ n : ℕ) - 1 : ℤ)) p
  live : ∀ p ∈ reps, NodeLive x evaluator (2 ^ n) N p

omit χ in
theorem liveLevel_init (x : K) (evaluator : K →+ ZMod 2) (r : ℕ)
    (h : evaluator ((yVar x) ^ r) ≠ 0) : Nonempty (LiveLevel x evaluator 0 r) :=
  by
  refine ⟨⟨{(0, 0)}, by simp, ?_, ?_, ?_⟩⟩
  · intro p hp q hq _
    simp only [mem_singleton] at hp hq
    exact hp.trans hq.symm
  · intro p hp
    simp only [mem_singleton] at hp
    simp [hp, BoxBound]
  · intro p hp
    simp only [mem_singleton] at hp
    simpa [hp, NodeLive, faceLabel] using h

include χ in
/--
One complete native tree step, preserving the count, lattice separation and physical labels.
-/
theorem liveLevel_step (x : K) (hx : x ≠ 0) (hz : zVar x ≠ 0) (evaluator : K →+ ZMod 2)
    (n N : ℕ) (e : Bool) (L : LiveLevel x evaluator n ((if e then 3 else 2) + 2 * N)) :
    Nonempty (LiveLevel x evaluator (n + 1) N) := by
  classical
  let s : ℕ := 2 ^ n
  let classes := viableClasses x evaluator s N
  have h₀ : ∀ p ∈ L.reps, 3 ≤ (classes p).card := fun p hp =>
    viableClasses_ge_three x hx hz evaluator n N e p (L.live p hp)
  let w (p : ℤ × ℤ) (i : Fin 4) : ℤ × ℤ :=
    if h : ∃ a, SmallOffset a ∧ NodeLive x evaluator (2 * s) N (refinedOffset s p i a) then
      Classical.choose h
    else (0, 0)
  have hw (p : ℤ × ℤ) (i : Fin 4) (hi : i ∈ classes p) :
    SmallOffset (w p i) ∧ NodeLive x evaluator (2 * s) N (refinedOffset s p i (w p i)) :=
    by
    have hex : ∃ a, SmallOffset a ∧ NodeLive x evaluator (2 * s) N (refinedOffset s p i a) :=
      (mem_filter.mp hi).2
    unfold w
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  let f : (Σ _ : ℤ × ℤ, Fin 4) → (ℤ × ℤ) := fun q => refinedOffset s q.1 q.2 (w q.1 q.2)
  let reps := (L.reps.sigma classes).image f
  have hs : (s : ℤ) ≠ 0 := by unfold s; positivity
  have H := triple_refinement (s : ℤ) hs L.reps L.separate classes h₀ w
  change 3 * L.reps.card ≤ reps.card ∧ ResiduesDistinct ((s : ℤ) * 2) reps at H
  refine ⟨⟨reps, ?_, ?_, ?_, ?_⟩⟩
  · rw [pow_succ, mul_comm]
    exact (Nat.mul_le_mul_left 3 L.many).trans H.1
  · simpa [s, pow_succ, Nat.cast_mul] using H.2
  · intro p hp
    obtain ⟨⟨q, i⟩, ht, rfl⟩ := mem_image.mp hp
    obtain ⟨hq, hi⟩ := mem_sigma.mp ht
    have hh := refined_box (s := s) q i (w q i) (L.boxed q hq) (hw q i hi).1
    simpa [f, s, pow_succ, Nat.cast_mul, mul_comm (2 : ℤ)] using hh
  · intro p hp
    obtain ⟨⟨q, i⟩, ht, rfl⟩ := mem_image.mp hp
    obtain ⟨_, hi⟩ := mem_sigma.mp ht
    simpa [f, s, pow_succ, mul_comm (2 : ℕ)] using (hw q i hi).2

/-- Residual exponent after n exact halving steps from the original integer radius. -/
def residualExp (r n : ℕ) : ℕ :=
  (r + 2) / 2 ^ n - 2

include χ in
/-- For any allowed dyadic depth, the manuscript's actual residual exponent has at least 3ⁿ
live representatives, separated modulo 2ⁿ and confined to the stated 5(2ⁿ−1) box. -/
theorem live_levels (x : K) (hx : x ≠ 0) (hz : zVar x ≠ 0) (evaluator : K →+ ZMod 2) (r : ℕ)
    (h : evaluator ((yVar x) ^ r) ≠ 0) (n : ℕ) (hr : 2 * 2 ^ n ≤ r + 2) :
    Nonempty (LiveLevel x evaluator n (residualExp r n)) := by
  induction n with
  | zero => simpa [residualExp] using liveLevel_init x evaluator r h
  | succ n ih =>
    have hpos : 0 < (2 : ℕ) ^ n := by positivity
    have h₄ : 4 * 2 ^ n ≤ r + 2 := by
      rw [pow_succ] at hr
      omega
    obtain ⟨L⟩ := ih (by omega)
    have hmid : 4 ≤ (r + 2) / 2 ^ n :=
      by
      apply (Nat.le_div_iff_mul_le hpos).2
      omega
    have hN : 2 ≤ residualExp r n := by unfold residualExp; omega
    let e : Bool := decide (residualExp r n % 2 = 1)
    have he : residualExp r n = (if e then 3 else 2) + 2 * (residualExp r (n + 1)) :=
      by
      have heq : residualExp r (n + 1) = ((r + 2) / 2 ^ n) / 2 - 2 := by
        rw [residualExp, pow_succ, ← Nat.div_div_eq_div_mul]
      unfold e residualExp at *
      rw [heq]
      split <;> simp_all <;> omega
    exact liveLevel_step x hx hz evaluator n (residualExp r (n + 1)) e (he ▸ L)

end
end U1.OpenFace
