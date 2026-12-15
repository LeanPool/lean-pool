/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.RootStart

/-! Applying both speeds to a finite local window. The conclusion
retains a prescribed region for subsequent uses as conjugators. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise

variable {G : Type} [DecidableEq G] {L : Local G} {K : Budget} {A X : Finset G}
  [Fintype (Window L A)] {h : L.Covered K A} {σ : G → Perm (Window L A)}
  {T : Finset (Perm (Window L A))} {v : Window L A → ℝ} {u r : ℕ}

theorem expand (hu : Size u) (ne : X.Nonempty) (ta : Alphabet T)
    (lo : 16 ≤ r) (cap : r ≤ 46)
    (steps : ∀ s, s ∈ letters σ X T ∨ s ∈ T → Acts h s 12 (r + 8))
    (unit : len v = 1) (V : Located h v) (C : Cover v (region h) u)
    (act : ∀ s ∈ letters σ X T, len (jump v s) ≤ ρ u ^ 1710)
    (base : ∀ s ∈ T, len (jump v s) ≤ ρ u ^ 1710) :
    ∃ Y ⊆ X, X.card ≤ 2 ^ (u ^ 1650) * Y.card ∧
      ∀ p, Route (letters σ Y T) T (2 ^ u) (u ^ 100) p → Acts h p 4 r := by
  let N := C.net unit (localized V unit (letters_alpha σ ne ta) ta steps lo cap)
  obtain ⟨Y, sub, sz, ⟨F⟩⟩ := smooth hu unit ne ta N act base
  refine ⟨Y, sub, sz,?_⟩
  intro p word
  have reached := (F.path hu word le_rfl le_rfl).mono (letters_mono σ sub T) Subset.rfl
  exact reached.genuine V unit (letters_alpha σ ne ta) ta steps cap

theorem Lift.long (l : Lift h σ) (hu : Size u) (lim : param K ≤ 2 ^ u) :
    ∃ X ⊆ A, A.card ≤ 2 ^ (u ^ longRootLossExponent) * X.card ∧
      ∀ p ∈ (ratios σ X) ^ (2 ^ u), Acts h p 4 46 := by
  obtain ⟨v, X, sub, sz, unit, V, jump0, ⟨C⟩⟩ := l.start hu lim
  let T : Finset (Perm (Window L A)) := {1}
  have ta : Alphabet T := ⟨mem_singleton_self _, by simp [T]⟩
  have ne := dense_ne (show A.Nonempty from ⟨_, h.1.1⟩) sz
  have steps (s) (hs : s ∈ letters σ X T ∨ s ∈ T) : Acts h s 12 (46 + 8) := by
    rcases hs with hs|hs
    · rw [show T = {1} from rfl, letters_one] at hs
      exact (l.ratio sub hs).weaken (by decide) (by decide) (by decide) (by decide)
    rw [mem_singleton.mp hs]
    exact .one h (by decide) _
  have base (s) (hs : s ∈ T) : len (jump v s) ≤ ρ u ^ 1710 := by
    rw [mem_singleton.mp hs, jump_id, len_zero]
    exact pow_nonneg hu.rp.le _
  obtain ⟨Y, yx, sz', good⟩ := expand hu ne ta (by decide) le_rfl steps unit V C
    (by rw [show T = {1} from rfl, letters_one]; exact jump0) base
  refine ⟨Y, yx.trans sub,?_,?_⟩
  · apply (sz.trans (Nat.mul_le_mul_left _ sz')).trans
    rw [← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (hu.sum_pow (by decide) (by decide)))
  intro p hp
  apply good
  rw [show T = {1} from rfl, letters_one]
  exact (Route.active_power hp).pad le_rfl (Nat.zero_le _)

end BGT.Root
