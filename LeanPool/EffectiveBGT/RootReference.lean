/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootScales

/-! Initializing the analytic iteration. Fine and coarse samples serve
different purposes and use the same normalized reference vector. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Real


variable {ι J G : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [Nonempty J]
  {u : ℕ} {S : Finset G} {σ : G → Perm ι} {f : J → ι → ℝ} {label : J → ι}
  {E H T : Finset (Perm ι)} {v : ι → ℝ}

/-- A finite family of permutations covering the designated set at the reference resolution. -/
structure Cover (v : ι → ℝ) (E : Finset (Perm ι)) (u : ℕ) where
  /-- The finite set of permutations indexing the reference cover. -/
  centers : Finset (Perm ι)
  size : centers.card ≤ 2 ^ (u ^ 100)
  cover : ∀ p ∈ E, ∃ q ∈ centers, len (jump v (p⁻¹ * q)) ≤ ρ u ^ 20

/-- Turn the reference cover into a displacement net for reachable permutations. -/
def Cover.net (C : Cover v E u) (unit : len v = 1)
    (path : ∀ p, Reach v H T p → p ∈ E) : Net v H T (ρ u ^ 20) ((u : ℝ) ^ 100) where
  pts := C.centers.image fun q => shift q *ᵥ v
  unit := by
    intro w hw
    obtain ⟨q, _, rfl⟩ := mem_image.mp hw
    rw [moved_len, unit]
  size := by
    obtain ⟨q, hq, _⟩ := C.cover _ (path _ .start)
    rw [← Nat.cast_pow]
    exact log_card_bound (card_pos.mpr ⟨_, mem_image_of_mem _ hq⟩) (card_image_le.trans C.size)
  cover := by
    intro p hp
    obtain ⟨q, hq, d⟩ := C.cover p (path _ hp)
    rw [jump_pair, len_comm] at d
    exact ⟨_, mem_image_of_mem _ hq, d⟩

theorem Table.prepare (tab : Table f label (u ^ 8)) (h : Size u)
    (core : ∀ j, (uniform J).meanVec f (label j) = 1) (sn : S.Nonempty)
    (inc : ∀ x ∈ S, σ x ∈ E) (agree : ∀ p ∈ E, ∀ q ∈ E, Aligned f label p q) :
    ∃ (v : ι → ℝ) (X : Finset G), X ⊆ S ∧ S.card ≤ 2 ^ (u ^ 3500) * X.card ∧
      len v = 1 ∧ (∀ z, v z ≠ 0 → 0 < (uniform J).meanVec f z) ∧
      (∀ s ∈ ratios σ X, len (jump v s) ≤ ρ u ^ 1710) ∧ Nonempty (Cover v E u) := by
  let D := univ.image label
  have large : Fintype.card J ≤ D.card := by
    unfold D
    rw [card_image_of_injective _ tab.inj, card_univ]
  obtain ⟨R⟩ := choose_ramp (by have := h.pos; positivity) tab.size large
    (v := (uniform J).meanVec f) (by
      intro z hz
      obtain ⟨j, _, rfl⟩ := mem_image.mp hz
      exact core _)
  have kp := Fintype.card_pos (α := J)
  obtain ⟨X, sub, sz, act⟩ := tab.fine (pow_pos h.pos fineSamplingExponent)
    (h.poly_le_exp (by decide) (by decide))
    sn (fun x hx z hz => agree _ (inc x hx) _ (inc z hz))
  obtain ⟨Y, _, ys, cov⟩ := tab.coarse (σ := id) (pow_pos h.pos 30)
    (h.poly_le_exp (by decide) (by decide)) agree
  have rp := h.rp
  refine ⟨direction R.raw, X, sub, sz.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h.fine_cost)),
    unit_direction (R.len_pos kp), fun _ => R.support,?_,
    ⟨Y, ys.trans (Nat.pow_le_pow_right (by decide) h.coarse_cost),?_⟩⟩
  · intro s hs
    have fine_budget := h.ramp_budget 1710
    erw [← show fineSamplingExponent = 1710 + 10 from rfl] at fine_budget
    exact R.near kp (by positivity) fine_budget (act s hs)
  intro p hp
  obtain ⟨q, hq, close⟩ := cov p hp
  exact ⟨q, hq, R.near kp (by positivity) (h.ramp_budget 20) close⟩

end BGT.Root
