/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchTests
public import LeanPool.EffectiveBGT.GateWords

/-! Compare a local conjugation with a bounded word of the
developed model. The test elements are closed under conjugation
up to a specified word length. Lengths add under composition. -/

@[expose] public noncomputable section
namespace BGT.Layers.Patch
open Finset Local Local.Paths
open scoped Pointwise

variable {G H : Type} [Group H] {L : Local G} {K : Local.Budget} {D : Finset G}
  {R : Regular L D K} {ρ : ℝ} (P : Patch R ρ H)
  {x y z : G} {M N r n m : ℕ}

open Classical in
/-- The forward matching condition against all bounded test words. -/
def Move (M N m : ℕ) (x : G) (a : P.W) : Prop :=
  ∀ (j : ℕ), j + m ≤ M → ∀ v ∈ P.S ^ j, ∀ t ∈ P.T N, ∀ z ∈ R.inner (1 * ρ),
    P.q z = v * t * v⁻¹ → ∃ w ∈ R.inner (1 * ρ),
      L.total x z = L.total w x ∧ P.q w = a * P.q z * a⁻¹

open Classical in
/-- The matching condition in both directions, for the element and its inverse. -/
def Match (M N m : ℕ) (x : G) (a : P.W) :=
  a ∈ P.S ^ m ∧ P.Move M N m x a ∧ P.Move M N m (L.inv x) a⁻¹

variable {P} {a b : P.W}

open Classical in
theorem Match.invert (f : P.Match M N m x a) : P.Match M N m (L.inv x) a⁻¹ := by
  refine ⟨?_, f.2.2,?_⟩
  · have sub : P.S⁻¹ ⊆ P.S := by
      intro c hc
      obtain ⟨_, h, rfl⟩ := mem_inv.mp hc
      exact P.sym _ h
    have d := inv_mem_inv f.1
    rw [← inv_pow] at d
    exact pow_subset_pow_left sub d
  rw [_root_.inv_inv, inverse_of_left (L.rightInv _)]
  exact f.2.1

open Classical in
theorem Match.extend (f : P.Match M N m x a) (l : m ≤ n) : P.Match M N n x a :=
  ⟨pow_subset_pow_right (P.unit zero_le_one) l f.1, fun j len => f.2.1 j (by omega),
    fun j len => f.2.2 j (by omega)⟩

namespace Ready
variable (h : P.Ready r M N)
include h

open Classical in
theorem move (hx : x ∈ R.inner (1 * ρ)) : P.Move M N 1 x (P.q x) := by
  intro j len v hv t ht z hz eq
  have a : P.q x ∈ P.S := P.mem_ball.mpr ⟨_, hx, rfl⟩
  have v' : P.q x * v ∈ P.S ^ (j + 1) := by rw [pow_succ']; exact mul_mem_mul a hv
  have δ := h.test v' len ht
  have e : P.q x * P.q z * (P.q x)⁻¹ ∈ P.S := by simpa [eq, mul_assoc] using δ
  obtain ⟨xz, fxz⟩ := P.prod hx hz (by norm_num : (1 : ℝ) + 2 * 1 ≤ 3) (by norm_num)
  let w := L.total (L.total x z) (L.inv x)
  obtain ⟨hw, fw⟩ := P.prod xz (R.inverse P.h hx) (by norm_num : (3 : ℝ) + 2 * 1 ≤ 5) (by norm_num)
  change P.f w = _ at fw
  rw [P.inverse (P.big hx (by norm_num)), fxz] at fw
  have wq : P.q w = P.q x * P.q z * (P.q x)⁻¹ := by
    rw [q, fw, P.send_mul (P.U.mul_mem (P.member hx) (P.member hz)) (P.U.inv_mem (P.member hx)),
      P.send_mul (P.member hx) (P.member hz), P.send_inv (P.member hx)]
    rfl
  have full : P.f w ∈ P.U := by
    rw [fw]
    exact P.U.mul_mem (P.U.mul_mem (P.member hx) (P.member hz)) (P.U.inv_mem (P.member hx))
  refine ⟨w, P.restore hw full (by rwa [wq]) le_rfl,?_, wq⟩
  obtain ⟨wx, fx⟩ := P.prod hw hx (by norm_num : (5 : ℝ) + 2 * 1 ≤ 7) (by norm_num)
  apply P.inj (P.big xz (by norm_num)) (P.big wx (by norm_num))
  change P.f (L.total w x) = _ at fx
  rw [fxz, fx, fw, inv_mul_cancel_right]

open Classical in
theorem start (hx : x ∈ R.inner (1 * ρ)) : P.Match M N 1 x (P.q x) := by
  refine ⟨by rw [pow_one]; exact P.mem_ball.mpr ⟨x, hx, rfl⟩, h.move hx,?_⟩
  rw [← P.q_inv hx]
  exact h.move (R.inverse P.h hx)

end Ready

end BGT.Layers.Patch
