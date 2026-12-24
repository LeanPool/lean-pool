/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapDetect

/-!
# Uniqueness of points in the simplicial caps

A nonzero inner-ring coordinate determines the cap and leaves at most
two adjacent sectors. On their shared radial edge, the next sector has
zero weight at its second inner vertex. This determines the angular
parameter and reduces to injectivity in one sector.
-/

@[expose] public section

open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.CapPlan
universe u

variable {K L F : Type u} {D : Simplices K L} (P : CapPlan D F)

private theorem ring_face {j k : F} {i : Fin (P.n j)} {l : Fin (P.n k)}
    (e : P.ring j i = P.ring k l) : j = k :=
  (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj e))).1

private theorem sector
    (f : ∀ j, Fin (P.n j) → I → I → P.shape.Space) (valid : I → Prop)
    (pos : ∀ j i r s, valid r →
      (f j i r s).val (P.ring j i) + (f j i r s).val (P.ring j ((P.grid j).next i)) ≠ 0)
    (off : ∀ j i r s k l, P.ring k l ≠ P.ring j i →
      P.ring k l ≠ P.ring j ((P.grid j).next i) → (f j i r s).val (P.ring k l) = 0)
    (zero : ∀ j i r s, valid r →
      (f j i r s).val (P.ring j ((P.grid j).next i)) = 0 → s = 0)
    (join : ∀ j i r, f j i r 1 = f j ((P.grid j).next i) r 0)
    (inj : ∀ j i r s t w, valid r → f j i r s = f j i t w → r = t ∧ s = w)
    (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (r s t w : I)
    (hr : valid r) (ht : valid t) (eq : f j i r s = f k l t w) :
    j = k ∧ r = t ∧ (P.grid j).arc i s = (P.grid k).arc l w := by
  have pair : P.ring j i = P.ring k l ∨ P.ring j i = P.ring k ((P.grid k).next l) ∨
      P.ring j ((P.grid j).next i) = P.ring k l ∨
      P.ring j ((P.grid j).next i) = P.ring k ((P.grid k).next l) := by
    by_contra! h
    have ne := pos j i r s hr
    rw [eq, off _ _ _ _ _ _ h.1 h.2.1, off _ _ _ _ _ _ h.2.2.1 h.2.2.2, add_zero] at ne
    exact ne rfl
  have face : j = k := by
    rcases pair with h|h|h|h <;> exact P.ring_face h
  subst k
  refine ⟨rfl, ?_⟩
  let g := P.grid j
  have adj (a : Fin (P.n j)) (u v x y : I) (hu : valid u) (hx : valid x)
      (he : f j a u v = f j (g.next a) x y) :
      u = x ∧ g.arc a v = g.arc (g.next a) y := by
    have hy : y = 0 := by
      apply zero _ _ _ _ hx
      rw [← he]
      exact off _ _ _ _ _ _ (fun h => g.apart2 a ((P.ring_inj _ _ _).mp h))
        (fun h => g.apart (g.next a) ((P.ring_inj _ _ _).mp h))
    subst y
    rw [show f j (g.next a) x 0 = f j a x 1 from (join _ _ _).symm] at he
    obtain ⟨hu', rfl⟩ := inj _ _ _ _ _ _ hu he
    exact ⟨hu', g.joins a⟩
  have same (h : i = l) : r = t ∧ g.arc i s = g.arc l w := by
    subst l
    obtain ⟨e, rfl⟩ := inj _ _ _ _ _ _ hr eq
    exact ⟨e, rfl⟩
  simp only [P.ring_inj] at pair
  rcases pair with h|h|h|h
  · exact same h
  · subst i
    obtain ⟨a, b⟩ := adj l t w r s ht hr eq.symm
    exact ⟨a.symm, b.symm⟩
  · subst l
    exact adj i r s t w hr ht eq
  · exact same (g.next.injective h)

private theorem core_at_center (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (s t w : I)
    (eq : P.core j i 0 s = P.core k l t w) : j = k ∧ t = 0 := by
  have h := P.core_center j i 0 s j
  rw [eq, P.core_center, ite_eq_left rfl] at h
  split at h
  · exact ⟨by assumption, Subtype.ext (by linarith)⟩
  · norm_num at h

theorem core_disj (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (r s t w : I)
    (eq : P.core j i r s = P.core k l t w) :
    j = k ∧ r = t ∧ (r = 0 ∨ (P.grid j).arc i s = (P.grid k).arc l w) := by
  by_cases hr : r = 0
  · subst r
    obtain ⟨e, h⟩ := P.core_at_center j k i l s t w eq
    exact ⟨e, h.symm, .inl rfl⟩
  have ht : t ≠ 0 := by
    rintro rfl
    exact hr (P.core_at_center k j l i w r s eq.symm).2
  have pos (u : I) (h : u ≠ 0) : 0 < (u : ℝ) :=
    lt_of_le_of_ne u.property.1 (fun e => h (Subtype.ext e.symm))
  suffices h : j = k ∧ r = t ∧ (P.grid j).arc i s = (P.grid k).arc l w from
    ⟨h.1, h.2.1, .inr h.2.2⟩
  refine P.sector P.core (fun u => 0 < (u : ℝ)) ?_ ?_ ?_ P.core_join P.core_inj
    j k i l r s t w (pos r hr) (pos t ht) eq
  · intro j i r s h
    rw [P.core_sum]
    exact h.ne'
  · intro j i r s k l h h'
    simp only [core, Pi.add_apply, Tile.off h, Tile.off h', Tile.off (P.center_ne_ring j k l).symm,
      add_zero]
  · intro j i r s h e
    rw [P.core_v] at e
    exact Subtype.ext ((mul_eq_zero.mp e).resolve_left h.ne')

theorem band_disj (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (r s t w : I)
    (hr : (r : ℝ) < 1) (ht : (t : ℝ) < 1)
    (eq : P.band j i r s = P.band k l t w) :
    j = k ∧ r = t ∧ (P.grid j).arc i s = (P.grid k).arc l w := by
  refine P.sector P.band (fun u => (u : ℝ) < 1) ?_ ?_ P.band_v_zero P.band_join P.band_inj
    j k i l r s t w hr ht eq
  · intro j i r s h
    rw [P.band_sum]
    exact (sub_pos.mpr h).ne'
  · intro j i r s k l h h'
    have ho (x : K) : P.ring k l ≠ P.old x := by simp [ring, old]
    simp only [band, bandVal, Pi.add_apply, Tile.off h, Tile.off h', Tile.off (ho _), add_zero]

end WhiteheadDirect.CapPlan
