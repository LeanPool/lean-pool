/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Jets
public import LeanPool.SevenCosines.HH

/-! # Scaling identities for Frobenius differences -/

@[expose] public section

namespace Sept
noncomputable section
variable {K E : Type} [Field K] [CharZero K] [Field E] [CharP E 2]
variable {f : Ints K →+* E} {σ : K ≃ₐ[ℚ] K}
variable {x y : K} {u v w a b c : E}

/-- A residue and a first Frobenius difference residue for a field element. -/
def J1 (f : Ints K →+* E) (σ : K ≃ₐ[ℚ] K) (x : K) (u : E) :=
  atTwo f x u ∧ ∃ v, atTwo f (delta σ x) v

theorem J1.mul (h : J1 f σ x u) (g : J1 f σ y a) : J1 f σ (x * y) (u * a) := by
  obtain ⟨h, h₁, h₂⟩ := h
  obtain ⟨g, g₁, g₂⟩ := g
  exact ⟨h.mul g, _, h.dmul h₂ g g₂⟩

omit [CharP E 2] in
theorem J1.neg (h : J1 f σ x u) : J1 f σ (-x) (-u) := by
  obtain ⟨h, v, hv⟩ := h
  exact ⟨h.neg, _, by rw [delta_neg]; exact (h.pow 2).sub hv⟩

theorem atTwo.frob (h : atTwo f x u) (g : atTwo f (delta σ x) v) : atTwo f (σ x) (u ^ 2) := by
  have H := (h.pow 2).sub ((atTwo.two f).mul g)
  rw [show x ^ 2 - 2 * delta σ x = σ x by unfold delta; ring] at H
  simpa using H

theorem J1.inv (h : J1 f σ x u) (hu : u ≠ 0) : J1 f σ x⁻¹ u⁻¹ := by
  obtain ⟨h, v, hv⟩ := h
  refine ⟨h.inv hu, -v * (u⁻¹) ^ 2 * (u ^ 2)⁻¹, ?_⟩
  rw [delta_inv σ (h.nz hu)]
  exact (hv.neg.mul ((h.inv hu).pow 2)).mul ((h.frob hv).inv (pow_ne_zero _ hu))

theorem Jet.inv (h : Jet f σ x u v w) (hu : u ≠ 0) : ∃ v' w', Jet f σ x⁻¹ u⁻¹ v' w' := by
  have ht : J1 f σ x u := ⟨h.val, _, h.first⟩
  have hs : J1 f σ (σ x) (u ^ 2) := by
    refine ⟨h.val.frob h.first, v ^ 2, ?_⟩
    rw [show delta σ (σ x) = σ (delta σ x) by simp [delta, map_ofNat]]
    exact h.first.frob h.second
  have hd : J1 f σ (delta σ x) v := ⟨h.first, w, h.second⟩
  have hg := (hd.neg.mul ((ht.inv hu).mul (ht.inv hu))).mul (hs.inv (pow_ne_zero _ hu))
  rw [← sq, ← delta_inv σ (h.val.nz hu)] at hg
  obtain ⟨h1, b, h2⟩ := hg
  exact ⟨_, b, h.val.inv hu, h1, h2⟩

/-- Normalized first and second Frobenius differences of a unit field element. -/
structure Factor (f : Ints K →+* E) (σ : K ≃ₐ[ℚ] K) (x : K) (u k p : E) : Prop where
  nz : u ≠ 0
  jet : Jet f σ x u (k * u ^ 2) (p * u ^ 4)

omit [CharP E 2] in
theorem Jet.factor (h : Jet f σ x u v w) (hu : u ≠ 0) :
    ∃ k p, Factor f σ x u k p := by
  refine ⟨v / u ^ 2, w / u ^ 4, hu, ?_⟩
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hu), div_mul_cancel₀ _ (pow_ne_zero _ hu)]
  exact h

theorem Factor.neg (h : Factor f σ x u v w) : Factor f σ (-x) u (v + 1) (w + v ^ 2 + v) := by
  refine ⟨h.nz, ?_⟩
  convert h.jet.neg using 1 <;> ring

theorem Factor.scale (h : Factor f σ x u v w) (g : Jet f σ y a b c) :
    Jet f σ (x * y) (u * a) (v * (u * a) ^ 2 + u ^ 2 * b)
      (w * (u * a) ^ 4 + v ^ 2 * (u ^ 2 * b) ^ 2 + v * (u * a) ^ 2 * (u ^ 2 * b) + u ^ 4 * c) := by
  convert h.jet.mul g using 1 <;> ring

theorem Jet.normalize (h : Jet f σ x u v w) (g : Jet f σ (1 + x) (1 + u) b c) :
    b = v + u ∧ c = w + (1 + u) * v := by
  have j := (Jet.one f σ).add h
  have H := g.first.unique j.first
  have G := g.second.unique j.second
  constructor
  · simpa using H
  · rw [G]; ring

end
end Sept
