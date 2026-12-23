/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Scale
public import LeanPool.SevenCosines.Descent

/-! # Classification of the two types of cyclotomic coordinates -/

@[expose] public section

namespace Sept
noncomputable section
variable {K E : Type} [Field K] [Field E] [CharP E 2]
variable {m : ℕ} {f : Ints K →+* E}
variable {x y : K} {u v : E} {e : Bool}

/-- An ordinary coordinate of type T or H, with an odd-order root and its residue. -/
def Axis (f : Ints K →+* E) (m : ℕ) (e : Bool) (x : K) (u : E) :=
  ∃ (z : K) (a : E), z ^ m = 1 ∧ a ≠ 0 ∧ atTwo f z a ∧ u = a + a⁻¹ ∧
    if e then x = z - z⁻¹ else x = tr z ∨ x = -tr z

/-- A coordinate of the prescribed type, allowing the separate zero exception on a T axis. -/
def Entry (f : Ints K →+* E) (m : ℕ) (e : Bool) (x : K) (u : E) :=
  Axis f m e x u ∨ (e = false ∧ x = 0 ∧ u = 0)

theorem Axis.red (h : Axis f m e x u) : atTwo f x u := by
  obtain ⟨z, a, hz, ha, hza, rfl, hx⟩ := h
  have H := hza.add (hza.inv ha)
  have he : -a⁻¹ = a⁻¹ := by grind
  cases e
  · rcases hx with rfl | rfl
    · exact H
    · rw [show a + a⁻¹ = -(a + a⁻¹) by grind]
      exact H.neg
  · change x = z - z⁻¹ at hx
    rw [hx, sub_eq_add_neg]
    simpa only [he] using hza.add (hza.inv ha).neg

theorem Entry.red (h : Entry f m e x u) : atTwo f x u := by
  rcases h with h | ⟨-, rfl, rfl⟩
  · exact h.red
  · exact atTwo.zero f

theorem odd_ne {z : K} (hm : Odd m) (hz : z ^ m = 1) : z ≠ 0 := by
  rintro rfl
  simp [hm.pos.ne'] at hz

omit [CharP E 2] in
theorem makeAxis (f : Ints K →+* E) (hm : Odd m) (e : Bool)
    (z : K) (hz : z ^ m = 1) (hx : if e then x = z - z⁻¹ else x = tr z ∨ x = -tr z) :
    ∃ u, Axis f m e x u := by
  obtain ⟨a, ha, hn⟩ := atTwo.root f hm.pos hz
  exact ⟨_, z, a, hz, hn, ha, rfl, hx⟩

omit [CharP E 2] in
theorem transform (f : Ints K →+* E) (hm : Odd m) (e : Bool)
    (j : K) (hj : j ^ 2 = sign e) (z : K)
    (hx : x = tr z) (hz : x ≠ 0 → z ^ (2 * m) = sign e) :
    ∃ u, Entry f m e (x / j) u := by
  by_cases h : x = 0
  · rw [h, zero_div]
    cases e
    · exact ⟨0, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨u, hu⟩ := makeAxis (x := (0 : K)) f hm true 1 (by simp) (by simp)
      exact ⟨u, Or.inl hu⟩
  have hj0 : j ≠ 0 := by
    intro he; rw [he, _root_.zero_pow (by decide : 2 ≠ 0)] at hj; exact sign_ne e hj.symm
  have hsign : (sign e : K) ^ m = sign e := by
    cases e
    · simp [sign]
    · exact hm.neg_one_pow
  let t := z / j
  have ht : (t ^ m) ^ 2 = 1 := by
    unfold t
    rw [← pow_mul, Nat.mul_comm, div_pow, hz h, pow_mul, hj, hsign, div_self (sign_ne e)]
  have he : x / j = t + sign e * t⁻¹ := by
    rw [hx, ← hj]
    unfold t tr
    have H : j ^ 2 * j ^ 2 = 1 := by rw [hj]; cases e <;> simp [sign]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
    have H' : j ^ 2 * j = j⁻¹ := by
      apply mul_right_cancel₀ hj0
      rw [inv_mul_cancel₀ hj0, ← H]
      ring
    linear_combination -z⁻¹ * H'
  suffices ∃ u, Axis f m e (x / j) u from this.imp fun _ hu ↦ Or.inl hu
  rcases sq_eq_one_iff.mp ht with ht|ht
  · apply makeAxis f hm e t ht
    cases e <;> simp [he, sign, tr, sub_eq_add_neg]
  · have ht' : (-t) ^ m = 1 := by rw [hm.neg_pow, ht, neg_neg]
    cases e
    · apply makeAxis f hm false (-t) ht'
      simp [he, sign, tr, add_comm]
    · apply makeAxis f hm true (-t)⁻¹ (by rw [inv_pow, ht', inv_one])
      simp [he, sign, sub_eq_add_neg, add_comm]

theorem trace_equal {F : Type} [Field F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + a⁻¹ = b + b⁻¹) : a = b ∨ a = b⁻¹ := by
  have H : (a - b) * (a - b⁻¹) = 0 := by
    field_simp at h ⊢
    linear_combination h
  simpa only [mul_eq_zero, sub_eq_zero] using H

theorem Axis.same (hm : Odd m) (h : Axis f m e x u) (g : Axis f m e y u) :
    x = y ∨ x = -y := by
  obtain ⟨z, a, hz, ha, hza, eu, hx⟩ := h
  obtain ⟨w, b, hw, hb, hwb, ev, hy⟩ := g
  have hzw : z = w ∨ z = w⁻¹ := by
    rcases trace_equal ha hb (eu.symm.trans ev) with h|h
    · subst b; exact Or.inl (hza.lift_eq hwb hm hz hw)
    · subst a; exact Or.inr (hza.lift_eq (hwb.inv hb) hm hz (by rw [inv_pow, hw, inv_one]))
  cases e <;> simp only [ite_true, ite_false, Bool.false_eq_true, tr] at hx hy <;>
    rcases hzw with rfl | rfl <;> (try simp only [inv_inv] at *) <;> grind

theorem Axis.zero_red (hm : Odd m) (h : Axis f m e x 0) :
    if e then x = 0 else x = 2 ∨ x = -2 := by
  obtain ⟨z, a, hz, ha, hza, eu, hx⟩ := h
  have he : a = 1 := by
    have h1 : a = a⁻¹ := by grind
    have h2 : a ^ 2 = 1 := by
      calc
        _ = a * a⁻¹ := by rw [← h1, sq]
        _ = 1 := mul_inv_cancel₀ ha
    rcases sq_eq_one_iff.mp h2 with h|h <;> grind
  subst a
  have h1 := hza.lift_one hm hz
  subst z
  cases e <;> simpa [tr, one_add_one_eq_two] using hx

end
end Sept
