/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.SecondCover
public import LeanPool.EffectiveBGT.RootProducts

/-! Two layers of dense differences. The outer alphabet is kept fixed
during the second refinement. Every padded product of inner conjugates
has a prescribed translation on a common region. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise


variable {G : Type} [DecidableEq G] {L : Local G} {K : Budget} {A X : Finset G}
  [Fintype (Window L A)] {h : L.Covered K A} {σ : G → Perm (Window L A)}
  {S T : Finset (Perm (Window L A))} {u U B J : ℕ}

theorem Scales.initialize (C : Scales u B J U) (s : Alphabet S)
    (size : Fintype.card (Window L A) ≤ 2 ^ B * (sites h S).card)
    (long : ∀ p ∈ S ^ (2 ^ u), Acts h p 4 46) :
    ∃ v, len v = 1 ∧ Located h v ∧ Nonempty (Cover v (region h) U) ∧
      ∀ p ∈ S ^ (3 * J), Acts h p 12 46 ∧ len (jump v p) ≤ ρ U ^ 1710 := by
  obtain ⟨a, ha, bd, sz⟩ := C.find s size
  let E := sites h (S ^ a)
  let v := direction (flag E)
  have ne : E.Nonempty := ⟨_, sites_one h (s.power a).unit⟩
  have act (p) (hp : p ∈ S ^ (3 * J)) := long _ (s.pad hp (by omega))
  have maps (p) (hp : p ∈ S ^ (3 * J)) (x) (hx : x ∈ E) : p x ∈ sites h (S ^ (a + 3 * J)) := by
    obtain ⟨q, hq, rfl⟩ := mem_sites.mp hx
    rw [add_comm]
    exact mem_sites.mpr ⟨_, mem_power hp hq, rfl⟩
  have near (p) (hp : p ∈ S ^ (3 * J)) : len (jump v p) ≤ ρ U ^ 1710 :=
    flag_move C.second ne sz (maps p hp) (maps p⁻¹ ((s.power _).inv _ hp))
  have loc : Located h v := by
    apply located_sites (s.power a)
    · exact fun _ hp => (long _ (s.pad hp (by omega))).loc
    · exact fun _ hp _ hq => (long _ (s.pad (mem_power hp hq) (by omega))).weaken le_rfl
        (by decide) (by decide) (by decide)
    intro z hz
    by_contra hb
    exact hz (by simp [v, E, direction, flag, hb])
  have jp : 1 ≤ 3 * J := by have := C.outer; omega
  refine ⟨v, unit_direction (flag_pos ne), loc, loc.cover C.second s ?_ ?_ ?_,?_⟩
  · exact size.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (C.net.trans (C.second.le_pow _ (by decide)))))
  · exact fun _ hp => (act _ (in_power s.unit hp jp)).weaken le_rfl (by decide)
      (by decide) (by decide)
  · exact fun _ hp => near _ (in_power s.unit hp jp)
  exact fun _ hp => ⟨(act _ hp).weaken (by decide) (by decide) le_rfl (by decide), near _ hp⟩

theorem Scales.refine (C : Scales u B J U) (ne : X.Nonempty)
    (size : Fintype.card (Window L A) ≤ 2 ^ B * (sites h (ratios σ X)).card)
    (long : ∀ p ∈ (ratios σ X) ^ (2 ^ u), Acts h p 4 46) :
    ∃ Y ⊆ X, X.card ≤ 2 ^ (U ^ 1650) * Y.card ∧
      ∀ p ∈ Pool (ratios σ X) (ratios σ Y) J (2 ^ U) J, Acts h p 4 38 := by
  let S := ratios σ X
  have s : Alphabet S := ratios_alpha _ ne
  obtain ⟨v, unit, loc, ⟨cov⟩, moves⟩ := C.initialize s size long
  have allp (p) (hp : p ∈ letters σ X (S ^ J) ∨ p ∈ S ^ J) : p ∈ S ^ (3 * J) := by
    rcases hp with hp|hp
    · rw [letters_power] at hp
      have jp := C.outer
      exact s.pad (spin_sub s (show S ⊆ S ^ 1 by rw [pow_one]) J hp) (by omega)
    exact s.pad hp (by omega)
  obtain ⟨Y, yx, sz, act⟩ := expand (σ := σ) (r := 38) C.second ne (s.power J)
    (by decide) (by decide) (fun p hp => (moves _ (allp p hp)).1) unit loc cov
    (fun p hp => (moves _ (allp p (.inl hp))).2)
    (fun p hp => (moves _ (allp p (.inr hp))).2)
  refine ⟨Y, yx, sz,?_⟩
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hp
  apply act
  rw [letters_power]
  exact ((Route.active_power hx).mul (Route.ambient hy)).pad (by omega)
    (Nat.one_le_pow _ _ C.second.pos)

/-- The outer and inner alphabets with the scale bounds used for the second root. -/
structure Control (h : L.Covered K A) (S T : Finset (Perm (Window L A))) (B J U : ℕ) : Prop where
  outer : Alphabet S
  inner : Alphabet T
  sub : T ⊆ S
  volume : Fintype.card (Window L A) ≤ 2 ^ B * (points h S).card
  density : Fintype.card (Window L A) ≤ 2 ^ (B + U ^ 1650) * (points h T).card
  act : ∀ p ∈ Pool S T J (2 ^ U) J, Acts h p 4 38

theorem Scales.control (C : Scales u B J U) (h : L.Covered K A) (lim : param K ≤ 2 ^ u) :
    ∃ S T, Control h S T B J U := by
  obtain ⟨σ, l⟩ := lift_exists h
  obtain ⟨X, sub, sz, long⟩ := l.long C.first lim
  have ne := dense_ne (show A.Nonempty from ⟨_, h.1.1⟩) sz
  have w : Fintype.card (Window L A) ≤ 2 ^ B * X.card := by
    apply (window_cap h C.first lim).trans ((Nat.mul_le_mul_left _ sz).trans ?_)
    rw [← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) C.loss)
  have v := w.trans (Nat.mul_le_mul_left _ (l.ratio_size ne sub))
  obtain ⟨Y, yx, sz', good⟩ := C.refine ne v long
  have yn := dense_ne ne sz'
  refine ⟨_, _, ratios_alpha _ ne, ratios_alpha _ yn, ratios_mono σ yx,?_,?_, good⟩
  · rwa [card_points]
  rw [card_points, pow_add, mul_assoc]
  exact w.trans (Nat.mul_le_mul_left _ (sz'.trans
    (Nat.mul_le_mul_left _ (l.ratio_size yn (yx.trans sub)))))

end BGT.Root
