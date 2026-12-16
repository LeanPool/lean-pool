/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootSix

/-! A short preparatory root provides the support condition needed to
turn permutation estimates into local translations all along the path. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise

variable {G : Type} [DecidableEq G] {L : Local G} {K : Budget} {A X : Finset G}
  {h : L.Covered K A} {σ : G → Perm (Window L A)}
  {S : Finset (Perm (Window L A))} {v : Window L A → ℝ} {u : ℕ}

theorem located_sites (s : Alphabet S)
    (loc : ∀ p ∈ S, atId h p ∈ L.power A 4)
    (pair : ∀ p ∈ S, ∀ q ∈ S, Acts h (p * q) 4 4)
    (supp : ∀ z, v z ≠ 0 → z ∈ sites h S) : Located h v := by
  constructor
  · intro z nz
    obtain ⟨p, hp, rfl⟩ := mem_sites.mp (supp z nz)
    exact loc p hp
  intro x y nx ny
  obtain ⟨p, hp, rfl⟩ := mem_sites.mp (supp x nx)
  obtain ⟨q, hq, rfl⟩ := mem_sites.mp (supp y ny)
  have a := pair q hq p⁻¹ (s.inv _ hp)
  have e := a.app _ (loc p hp)
  rw [← Perm.mul_apply, mul_assoc, inv_mul_cancel, mul_one] at e
  exact ⟨_, a.loc, e⟩

theorem site_lifts (h : L.Covered K A) (S : Finset (Perm (Window L A))) :
    ∃ R : ↥(sites h S) → Perm (Window L A), ∀ z, R z ∈ S ∧ R z (origin h) = z.val := by
  have a (z : ↥(sites h S)) : ∃ p ∈ S, p (origin h) = z.val := mem_sites.mp z.property
  choose R hr using a
  exact ⟨R, hr⟩

variable [Fintype (Window L A)]

theorem Lift.reference (l : Lift h σ) (hu : Size u) (s : Alphabet S)
    (size : Fintype.card (Window L A) ≤ 2 ^ (u ^ 8) * (sites h S).card)
    (short : ∀ p ∈ S ^ 6, Acts h p 4 46) :
    ∃ (v : Window L A → ℝ) (X : Finset G), X ⊆ A ∧ A.card ≤ 2 ^ (u ^ 3500) * X.card ∧
      len v = 1 ∧ Located h v ∧ (∀ p ∈ ratios σ X, len (jump v p) ≤ ρ u ^ 1710) ∧
      Nonempty (Cover v (region h) u) := by
  obtain ⟨R, hr⟩ := site_lifts h S
  let J := ↥(sites h S)
  let : Nonempty J := ⟨⟨_, sites_one h s.unit⟩⟩
  have inj : Function.Injective (label (origin h) R) := by
    intro x y e
    exact Subtype.ext ((hr x).2.symm.trans (e.trans (hr y).2))
  have tab : Table (rows (origin h) R) (label (origin h) R) (u ^ 8) :=
    ⟨rows_bd _ _, inj, hu.two_pow _ (by decide), by rwa [Fintype.card_coe]⟩
  have acts (j) : Acts h (R j) 4 16 :=
    (short _ (in_power s.unit (hr j).1 (by decide))).weaken le_rfl (by decide)
      (by decide) (by decide)
  have inc (x) (hx : x ∈ A) : σ x ∈ region h :=
    mem_region.mpr ((l.act _ hx).weaken (by decide) (by decide) (by decide) (by decide))
  obtain ⟨v, X, sub, sz, unit, nz, act, cov⟩ := tab.prepare hu (rows_core _ _) ⟨_, h.1.1⟩ inc
    (fun p hp q hq => rows_aligned acts (mem_region.mp hp) (mem_region.mp hq))
  refine ⟨v, X, sub, sz, unit,?_, act, cov⟩
  apply located_sites (s.power 3)
  · exact fun _ hp => (short _ (s.pad hp (by decide))).loc
  · exact fun _ hp _ hq => (short _ (mem_power hp hq)).weaken le_rfl
      (by decide) (by decide) (by decide)
  intro z hz
  obtain ⟨i, j, k, rfl⟩ := rows_support _ _ (nz z hz)
  exact mem_sites.mpr ⟨_, mem_power (show R i ∈ S ^ 1 by simpa using (hr i).1)
    (show (R j)⁻¹ * R k ∈ S ^ 2 by
      rw [sq]; exact mul_mem_mul (s.inv _ (hr j).1) (hr k).1), rfl⟩

theorem Lift.start (l : Lift h σ) (hu : Size u) (lim : param K ≤ 2 ^ u) :
    ∃ (v : Window L A → ℝ) (X : Finset G), X ⊆ A ∧ A.card ≤ 2 ^ (u ^ 3500) * X.card ∧
      len v = 1 ∧ Located h v ∧ (∀ p ∈ ratios σ X, len (jump v p) ≤ ρ u ^ 1710) ∧
      Nonempty (Cover v (region h) u) := by
  let : Nonempty ↥A := ⟨⟨_, h.1.1⟩⟩
  have size := window_cap h hu lim
  obtain ⟨X, sub, sz, short⟩ := l.initial hu size
  have ne := dense_ne (show A.Nonempty from ⟨_, h.1.1⟩) sz
  apply l.reference hu (ratios_alpha _ ne) _ short
  refine size.trans ((Nat.mul_le_mul_left _ sz).trans ?_)
  rw [← mul_assoc, ← pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    (hu.sum_pow (by decide) (by decide))) (l.ratio_size ne sub)

end BGT.Root
