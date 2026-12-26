/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Axis

/-! # Coordinate types for normalized cyclotomic points -/

@[expose] public section

namespace Sept
noncomputable section
variable {K E : Type} [Field K] [CharZero K] [Field E] [CharP E 2]
variable {m : ℕ} {f : Ints K →+* E} {σ : K ≃ₐ[ℚ] K}
variable {x y : K} {u v : E} {e : Bool}

/-- The cyclotomic automorphism acts by squaring roots of the given odd order. -/
def Squares (σ : K ≃ₐ[ℚ] K) (m : ℕ) := ∀ z, z ^ m = 1 → σ z = z ^ 2
/-- The second Frobenius difference data for either sign of a T-type coordinate. -/
def SignedJet (f : Ints K →+* E) (σ : K ≃ₐ[ℚ] K) (x : K) (u : E) :=
  Jet f σ x u 1 0 ∨ Jet f σ (-x) u 1 0
/-- The second Frobenius difference data for an H-type coordinate. -/
def HJet (f : Ints K →+* E) (σ : K ≃ₐ[ℚ] K) (x : K) (u : E) :=
  ∃ g, Jet f σ x u g g ∧ g ^ 2 = u ^ 2 * (g + 1)

theorem Axis.jetT (hs : Squares σ m) (h : Axis f m false x u) : SignedJet f σ x u := by
  obtain ⟨z, a, hz, ha, hza, rfl, hx⟩ := h
  have H := (Jet.base_root f σ hza (hs _ hz)).add
    (Jet.base_root f σ (hza.inv ha) (hs _ (by rw [inv_pow, hz, inv_one])))
  have H' : Jet f σ (tr z) (a + a⁻¹) 1 0 := by simpa [tr, mul_inv_cancel₀ ha] using H
  rcases hx with rfl | rfl
  · exact Or.inl H'
  · exact Or.inr (by simpa using H')

theorem Axis.jetH (hs : Squares σ m) (h : Axis f m true x u) : HJet f σ x u := by
  obtain ⟨z, a, hz, ha, hza, rfl, hx⟩ := h
  have H := (Jet.base_root f σ hza (hs _ hz)).add
    (Jet.base_root f σ (hza.inv ha) (hs _ (by rw [inv_pow, hz, inv_one]))).neg
  change x = z - z⁻¹ at hx
  have h1 : a ^ 2 * (a⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]
  refine ⟨a⁻¹ ^ 2 + 1, ?_, ?_⟩
  · rw [hx, sub_eq_add_neg]
    simpa [mul_inv_cancel₀ (pow_ne_zero 2 ha), mul_inv_cancel₀ ha, add_comm] using H
  · have H2 : (a⁻¹ ^ 2 + 1) ^ 2 = (a + a⁻¹) ^ 2 * (a⁻¹ ^ 2 + 1 + 1) := by
      linear_combination (norm := (clear * -; grind only)) h1
    exact H2

theorem Entry.jet (hs : Squares σ m) (h : Entry f m e x u) : ∃ v w, Jet f σ x u v w := by
  rcases h with h | ⟨-, rfl, rfl⟩
  · cases e
    · rcases h.jetT hs with t|t
      · exact ⟨_, _, t⟩
      · have H := t.neg
        rw [neg_neg] at H
        exact ⟨_, _, H⟩
    · obtain ⟨_, h, -⟩ := h.jetH hs
      exact ⟨_, _, h⟩
  · refine ⟨0, 0, atTwo.zero _, ?_, ?_⟩ <;> simpa [delta] using atTwo.zero f

omit [CharP E 2] in
theorem SignedJet.flip (h : SignedJet f σ x u) : SignedJet f σ (-x) u := by
  rcases h with h|h
  · exact Or.inr (by simpa using h)
  · exact Or.inl h

/-- The two Frobenius differences of a scaled coordinate expressed in normalized variables. -/
def Form (f : Ints K →+* E) (σ : K ≃ₐ[ℚ] K) (x : K) (u k p g R : E) :=
  Jet f σ x u (k * u ^ 2 + g) (Binary.D R k p u g)

theorem Form.norm {r s k l p q g h R S : E}
    (hu : Form f σ x u k p g R) (hv : Form f σ (1 + x) (1 + u) l q h S) :
    Binary.Normalized u k l p q r s g h R S := by
  obtain ⟨h1, h2⟩ := Jet.normalize hu hv
  constructor <;> grind only

theorem Factor.sine {b k p : E} (h : Factor f σ y b k p) (h0 : HJet f σ x u) :
    ∃ g, Form f σ (y * x) (b * u) k p g (b ^ 2) ∧ g ^ 2 = (b * u) ^ 2 * (g + b ^ 2) := by
  obtain ⟨z, hz, h2⟩ := h0
  refine ⟨b ^ 2 * z, ?_, ?_⟩
  · unfold Form Binary.D
    convert h.scale hz using 1
    ring
  · linear_combination b ^ 4 * h2

theorem Factor.trace {b k p : E} (h : Factor f σ y b k p) (h0 : SignedJet f σ x u) :
    ∃ i : Bool, Form f σ (y * x) (b * u)
      (k + (if i then 1 else 0)) (p + (if i then 1 else 0) * (k ^ 2 + k)) (b ^ 2) 0 := by
  rcases h0 with h0|h0
  · exact ⟨false, by simpa [Form, Binary.D] using h.scale h0⟩
  · refine ⟨true, ?_⟩
    have H := h.neg.scale h0
    rw [neg_mul_neg] at H
    simp only [Form, Binary.D, ite_true, one_mul]
    convert H using 1 <;> ring

end
end Sept
