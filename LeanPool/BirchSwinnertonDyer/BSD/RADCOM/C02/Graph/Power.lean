/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Power

/-! # Gluing gates for power registers -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.G

variable {F : Frame}

/-- Coherence gate multiplying two powers. -/
def powGlue (A : F) : (n m k : ℕ) → (n + m = k) →
    powReg A n ▣ powReg A m ⟶ᵍ powReg A k
  | 0, m, k, h =>
    (show m = k from Nat.zero_add m ▸ h) ▸
      F.swap F.unit (powReg A m) ≫ᵍ F.unitor _
  | n + 1, _, 0, h => by omega
  | n + 1, m, k + 1, h =>
    F.assoc A (powReg A n) (powReg A m) ≫ᵍ
      F.id A ⊠ᵍ powGlue A n m k (by omega)

lemma powGlue_zero (A : F) (m : ℕ) :
    powGlue A 0 m m (Nat.zero_add m) =
    F.swap F.unit (powReg A m) ≫ᵍ F.unitor _ := rfl

lemma powGlue_succ (A : F) (n m k : ℕ) (h : n + 1 + m = k + 1) :
    powGlue A (n + 1) m (k + 1) h =
    F.assoc A (powReg A n) (powReg A m) ≫ᵍ
      F.id A ⊠ᵍ powGlue A n m k (by omega) := rfl

end OAI.NumberTheory.HeckeWeil.G
