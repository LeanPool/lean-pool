/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootFibre

/-! Selecting fine almost periods or a coarse covering family. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral

/-- The bit cost of encoding the sampled coordinate words. -/
def tupleBits (B y : ℕ) := B * samples B y + 1

variable {ι J G : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [Nonempty J]
    {B y : ℕ} {S : Finset G} {σ : G → Perm ι} {f : J → ι → ℝ} {label : J → ι}

/-- The coordinate label records the sample, and agreement of two
transported labels means agreement of the entire transported rows. -/
structure Table (f : J → ι → ℝ) (label : J → ι) (B : ℕ) : Prop where
  bd : ∀ j z, 0 ≤ f j z ∧ f j z ≤ 1
  inj : Function.Injective label
  bp : 2 ≤ B
  size : Fintype.card ι ≤ 2 ^ B * Fintype.card J

namespace Table
variable (h : Table f label B)
include h

omit [DecidableEq ι] in
theorem space (yp : 0 < y) (yb : y ≤ 2 ^ B) :
    (good f B y).Nonempty ∧
    Fintype.card (Fin (samples B y) → ι) ≤ 2 ^ tupleBits B y * (good f B y).card := by
  have t := half_good f h.bd h.bp yp yb h.size
  have p := pow_pos (Fintype.card_pos (α := J)) (samples B y)
  refine ⟨card_pos.mp (Nat.pos_of_mul_pos_left (p.trans_le t)),?_⟩
  rw [Fintype.card_fun, Fintype.card_fin]
  apply (Nat.pow_le_pow_left h.size _).trans
  rw [mul_pow, tupleBits, pow_succ, pow_mul, mul_assoc]
  exact Nat.mul_le_mul_left _ t

theorem fine (yp : 0 < y) (yb : y ≤ 2 ^ B) (ne : S.Nonempty)
    (agree : ∀ x ∈ S, ∀ z ∈ S, Aligned f label (σ x) (σ z)) :
    ∃ X ⊆ S, S.card ≤ 2 ^ tupleBits B y * X.card ∧
      ∀ p ∈ ratios σ X,
        Almost ((uniform J).meanVec f) p (2 * ρ y) (2 * ((Fintype.card J : ℝ) * ρ y ^ 2)) := by
  obtain ⟨yn, bd⟩ := h.space yp yb
  obtain ⟨X, sub, sz, common⟩ := common_fibre ne yn (fun x => encode label (σ x))
    (fun _ _ => encode_inj h.inj _) bd
  refine ⟨X, sub, sz,?_⟩
  intro p hp
  obtain ⟨x, hx, z, hz, rfl⟩ := mem_ratios.mp hp
  obtain ⟨w, hw, w', hw', eq⟩ := common x hx z hz
  exact (agree x (sub hx) z (sub hz)).collision h.bp yp hw hw' eq

theorem coarse (yp : 0 < y) (yb : y ≤ 2 ^ B)
    (agree : ∀ x ∈ S, ∀ z ∈ S, Aligned f label (σ x) (σ z)) :
    ∃ X ⊆ S, X.card ≤ 2 ^ tupleBits B y ∧
      ∀ p ∈ S, ∃ q ∈ X, Almost ((uniform J).meanVec f) ((σ p)⁻¹ * σ q)
        (2 * ρ y) (2 * ((Fintype.card J : ℝ) * ρ y ^ 2)) := by
  obtain ⟨yn, bd⟩ := h.space yp yb
  obtain ⟨X, sub, sz, cov⟩ := packed_fibres S yn (fun x => encode label (σ x))
    (fun _ _ => encode_inj h.inj _) bd
  refine ⟨X, sub, sz,?_⟩
  intro p hp
  obtain ⟨q, hq, w, hw, w', hw', eq⟩ := cov p hp
  exact ⟨q, hq, (agree p hp q (sub hq)).collision h.bp yp hw hw' eq⟩

end Table
end BGT.Root
