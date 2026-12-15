/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchMap

/-! The commutator estimate from LAGauge in the constant-power project. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset
open scoped Pointwise commutatorElement

open Local Local.Paths

variable {G H : Type} [Group H] {L : Local G} {K : Local.Budget} {A : Finset G}
  {R : Regular L A K} {ρ a b c : ℝ} {x y z : G} {u v : H}

namespace Patch
variable (P : Patch R ρ H)
include P

open Classical in
theorem comm (hx : x ∈ R.inner (a * ρ)) (hy : y ∈ R.inner (b * ρ)) (p : a ≤ 1) (q : b ≤ 1) :
    ⁅P.f x, P.f y⁆ ∈ P.img (a * b) := by
  obtain ⟨hl, el⟩ := P.prod hx hy (by linarith : a + 2 * b ≤ 3) (by norm_num)
  obtain ⟨hr, er⟩ := P.prod hy hx (by linarith : b + 2 * a ≤ 3) (by norm_num)
  obtain ⟨hz, ez⟩ := P.prod hl (R.inverse P.h hr) (by norm_num : (3 : ℝ) + 2 * 3 ≤ 9) (by norm_num)
  let z := L.total (L.total x y) (L.inv (L.total y x))
  have m : L.mul z (L.total y x) (L.total x y) := by
    have d := P.prod hz hr (by norm_num : (9 : ℝ) + 2 * 3 ≤ 15) (by norm_num)
    have h := total_mul P.h hz.1.1 hr.1.1 (by decide)
    have e := d.2
    rw [ez, P.inverse (P.big hr (by norm_num)), inv_mul_cancel_right] at e
    rw [P.inj (P.big d.1 (by norm_num)) (P.big hl (by norm_num)) e] at h
    exact h
  have nz : 0 ≤ R.t z := R.nn (R.near P.h hz)
  have nx := R.nn (R.near P.h hx)
  have ny := R.nn (R.near P.h hy)
  have diff : R.t z ≤ 2 * R.t x * R.t y / 1000000 + R.t z * R.t (L.total y x) / 1000000 := by
    have := R.nn (R.near P.h hr)
    apply R.sup (by positivity)
    intro i
    have s := R.error (R.four hz) (R.four hr) m i
    have u := R.error (R.four hx) (R.four hy) (total_mul P.h hx.1.1 hy.1.1 (by decide)) i
    have v := R.error (R.four hy) (R.four hx) (total_mul P.h hy.1.1 hx.1.1 (by decide)) i
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp s, abs_le.mp u, abs_le.mp v]
  have bd : R.t z ≤ a * b * ρ := by
    have t : R.t x * R.t y ≤ a * b * ρ :=
      (mul_le_mul hx.2 hy.2 ny (nx.trans hx.2)).trans (by
        rw [show a * ρ * (b * ρ) = a * b * ρ * ρ by ring]
        have := P.nonneg hx
        have := P.nonneg hy
        have := P.pos
        exact mul_le_of_le_one_right (by positivity) (by linarith [P.cap]))
    have e := mul_le_mul_of_nonneg_left (hr.2.trans (by linarith [P.cap] : 3 * ρ ≤ 1)) nz
    linarith only [diff, t, nz, e]
  refine P.mem.mpr ⟨z, ⟨hz.1, bd⟩,?_⟩
  rw [P.inverse (P.big hr (by norm_num)), el, er] at ez
  exact ez.trans (by simp [commutatorElement_def, mul_assoc])

end Patch

end BGT.Layers
