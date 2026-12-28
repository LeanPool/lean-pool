/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.WheelBoxes

/-!
# Distinguishing marked and unmarked tests

For cycle lengths at least two, the unmarked language projects onto every residue of each
cycle. Translation tests separate it from languages that omit residues in a marked coordinate.
-/

@[expose] public section

namespace FactorBound.Unanimity

variable {t : ℕ} (p : Fin t → ℕ)

/-- The tests for phase zero give the same answer on every cycle. -/
def same (x : Phases p) : Prop := ∀ i j, x i = 0 → x j = 0

/-- The unmarked agreement test or the restrictions from a chosen mark. -/
def language : Option (Tag p) → Phases p → Prop
  | none, x => same p x
  | some a, x => box p a x

lemma diagonal (r : ℕ) :
    same p (fun i => (r : ZMod (p i))) ↔ agree p r := by
  simp only [same, agree, ZMod.natCast_eq_zero_iff]

lemma same_injective (hp : ∀ i, 2 ≤ p i) (cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (varied : ∃ i j, p i ≠ p j) {x y : Phases p}
    (eq : ∀ z, same p (x + z) ↔ same p (y + z)) : x = y := by
  obtain ⟨d, hd⟩ := crt p hp cop (y - x)
  have dvd := (agree_period p varied d).mp (by
    intro r
    let w : Phases p := fun i => (r : ZMod (p i))
    have e : y + (w - x) = fun i => (↑(r + d) : ZMod (p i)) := by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Nat.cast_add, hd, w]
      rw [← add_sub_assoc, add_comm (y i), add_sub_assoc]
    have z := (eq (w - x)).symm
    rw [add_sub_cancel, e] at z
    exact (diagonal p (r + d)).symm.trans (z.trans (diagonal p r)))
  funext i
  have h := (ZMod.natCast_eq_zero_iff d (p i)).mpr
    ((Finset.lcm_dvd_iff.mp dvd) i (Finset.mem_univ _))
  rw [hd, Pi.sub_apply, sub_eq_zero] at h
  exact h.symm

lemma not_box (hp : ∀ i, 2 ≤ p i) (b : Tag p) (x y : Phases p) :
    ¬ (∀ z, same p (x + z) ↔ box p b (y + z)) := by
  intro H
  let i := b.1
  by_cases h : x i = y i
  · have e : same p (x + -x) := by simp [same]
    have a := ((H _).mp e i).1
    exact a (by simp [h])
  · let z : Phases p := Function.update (fun j => 1 - x j) i (-y i)
    have e : same p (x + z) := by
      intro j _ hj
      exfalso
      by_cases u : j = i
      · subst j; exact h (by simpa [z, ← sub_eq_add_neg, sub_eq_zero] using hj)
      · have n : (1 : ZMod (p j)) ≠ 0 := by
          simpa using cast_ne (m := p j) (d := 1) (by decide) (hp j)
        exact n (by simpa [z, u] using hj)
    have a := ((H _).mp e i).1
    exact a (by simp [z])

lemma distinguish (hp : ∀ i, 2 ≤ p i) (cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (varied : ∃ i j, p i ≠ p j)
    (a b : Option (Tag p) × Phases p)
    (eq : ∀ z, language p a.1 (a.2 + z) ↔ language p b.1 (b.2 + z)) : a = b := by
  rcases a with ⟨_ | a, x⟩ <;> rcases b with ⟨_ | b, y⟩
  · exact Prod.ext rfl (same_injective p hp cop varied (x := x) (y := y) eq)
  · exact False.elim (not_box p hp b x y eq)
  · exact False.elim (not_box p hp a y x (fun z => (eq z).symm))
  · obtain ⟨rfl, rfl⟩ := box_injective p hp (a := a) (b := b) (x := x) (y := y) eq
    rfl

lemma marked_test (a : Tag p) (r : ℕ) :
    (∀ i, decide (p i ∣ r) = decide (p a.1 ∣ a.2.val + 1 + r)) ↔
    box p a (fun i => (r : ZMod (p i))) := by
  simp only [decide_eq_decide]
  let h := a.2.val + 1
  have ne : ¬ p a.1 ∣ h := by
    have := a.2.isLt
    exact fun d => (by
      have := Nat.le_of_dvd (show 0 < h by unfold h; omega) d; unfold h at *; omega)
  have u (i) : permit p a i (r : ZMod (p i)) ↔ ¬ p i ∣ r ∧ ¬ p i ∣ amount p a i + r := by
    simp only [permit, ne_eq, ← Nat.cast_add, Nat.add_comm r, ZMod.natCast_eq_zero_iff]
  constructor
  · intro eq
    have deny : ¬ p a.1 ∣ h + r :=
      fun d => ne ((Nat.dvd_add_iff_left ((eq _).mpr d)).mpr d)
    have all (i) : ¬ p i ∣ r := fun d => deny ((eq i).mp d)
    intro i
    apply (u i).mpr
    refine ⟨all i, ?_⟩
    by_cases e : i = a.1
    · subst i; simpa only [amount, ite_true, h] using deny
    · simpa only [amount, e, ite_false, zero_add] using all i
  · intro all i
    have bad := ((u a.1).mp (all a.1)).2
    simp only [amount, ite_true] at bad
    exact iff_of_false ((u i).mp (all i)).1 bad

end FactorBound.Unanimity
