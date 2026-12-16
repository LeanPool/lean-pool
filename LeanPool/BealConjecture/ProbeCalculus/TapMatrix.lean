/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.SectorTap.Basic

/-! # Tap Matrix in the Probe Calculus development -/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.World

open NumberField Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K] {c : Cut} {d : ℝ} {m : ℕ}

/-- Multiplication scaling the modulus too. -/
lemma HasTapMod.natCast_mul {x : W.Val (fun _ => 𝓞 K)}
    (h : W.HasTapMod c d m x) (n : ℕ) :
    W.HasTapMod c d (m * n) (fun i w => (n : 𝓞 K) * x i w) where
  typed := h.typed.map _
  floor := h.floor.map _
  send φ hφ := h.send (fun i => (φ i).comp (AddMonoidHom.mulLeft n)) (by
    intro i z
    change φ i ((n : 𝓞 K) * _) = 0
    rw [← nsmul_eq_mul, ← mul_smul, mul_comm n, hφ])

variable {A B : Type} [Fintype B] {x : W.Val (fun _ => B → 𝓞 K)}

lemma hasTapMod_mulVec (M : Matrix A B (𝓞 K))
    (h : ∀ j, W.HasTapMod c d m (fun i w => x i w j)) (k : A) :
    W.HasTapMod c d m (fun i w => (M *ᵥ x i w) k) := by
  unfold mulVec dotProduct
  exact hasTapMod_pointwise_sum fun j _ => (h j).mul_left _

lemma hasTapMod_mulVec_iff [DecidableEq B] {M : Matrix B B (𝓞 K)} (hM : IsUnit M) :
    (∀ j, W.HasTapMod c d m (fun i w => (M *ᵥ x i w) j)) ↔
      ∀ j, W.HasTapMod c d m (fun i w => x i w j) := by
  refine ⟨?_, hasTapMod_mulVec M⟩
  obtain ⟨M, rfl⟩ := hM
  intro h
  simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using hasTapMod_mulVec (A := B) ↑M⁻¹ h

end OAI.NumberTheory.Beal.ProbeCalculus.World
