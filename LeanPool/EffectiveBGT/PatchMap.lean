/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchFlag

/-! The local embedding interface from LAPatch in the constant-power project. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset
open scoped Pointwise

open Local Local.Paths

variable {G H : Type} [Group H] {L : Local G} {K : Local.Budget} {A : Finset G}
  {R : Regular L A K} {ρ a b c : ℝ} {x y z : G} {u v : H}

open Classical in
/-- A faithful multiplication table on a small ball of the first chart. -/
structure Patch (R : Regular L A K) (ρ : ℝ) (H : Type) [Group H] where
  h : L.Covered K A
  pos : 0 < ρ
  cap : ρ ≤ 1 / 1000
  /-- The map into the total group that models the local patch. -/
  f : G → H
  one : f L.e = 1
  inj : Set.InjOn f (R.inner (20 * ρ))
  mul : ∀ {x y z}, x ∈ R.inner (20 * ρ) → y ∈ R.inner (20 * ρ) →
    z ∈ R.inner (20 * ρ) → L.mul x y z → f z = f x * f y

namespace Patch
variable (P : Patch R ρ H)
include P

open Classical in
theorem big (hx : x ∈ R.inner (a * ρ)) (sm : a ≤ 20) : x ∈ R.inner (20 * ρ) :=
  R.mono (mul_le_mul_of_nonneg_right sm P.pos.le) hx

open Classical in
theorem inverse (hx : x ∈ R.inner (20 * ρ)) : P.f (L.inv x) = (P.f x)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  rw [← P.mul (R.inverse P.h hx) hx (R.unit P.h (by have := P.pos; positivity)) (L.leftInv _)]
  exact P.one

open Classical in
theorem join (hx : x ∈ R.inner a) (hy : y ∈ R.inner b) (p : a ≤ 1) (q : b ≤ 1) :
    L.total x y ∈ R.inner (a + 2 * b) := by
  have t := (R.nn (R.near P.h hy)).trans hy.2
  exact R.combine P.h hx hy (total_mul P.h hx.1.1 hy.1.1 (by decide)) (by nlinarith) (by linarith)

open Classical in
theorem prod (hx : x ∈ R.inner (a * ρ)) (hy : y ∈ R.inner (b * ρ)) (le : a + 2 * b ≤ c)
    (sm : c ≤ 20) : L.total x y ∈ R.inner (c * ρ) ∧
      P.f (L.total x y) = P.f x * P.f y := by
  have ax := (R.nn (R.near P.h hx)).trans hx.2
  have ay := (R.nn (R.near P.h hy)).trans hy.2
  have m := mul_le_mul_of_nonneg_right le P.pos.le
  have p := mul_le_mul_of_nonneg_right sm P.pos.le
  have z := R.mono (by linarith : a * ρ + 2 * (b * ρ) ≤ c * ρ)
    (P.join hx hy (by linarith [P.cap]) (by linarith [P.cap]))
  exact ⟨z, P.mul (R.mono (by linarith) hx) (R.mono (by linarith) hy)
    (P.big z sm) (total_mul P.h hx.1.1 hy.1.1 (by decide))⟩

open Classical in
/-- The image under the patch map of the inner ball at rescaled radius. -/
def img (a : ℝ) := ((R.inner_finite P.h (a * ρ)).toFinset).image P.f

open Classical in
theorem mem : u ∈ P.img a ↔ ∃ x ∈ R.inner (a * ρ), P.f x = u := by
  simp only [img, mem_image, Set.Finite.mem_toFinset]

open Classical in
theorem back (h : P.f x ∈ P.img a) (hx : x ∈ R.inner (20 * ρ)) (sm : a ≤ 20) :
    x ∈ R.inner (a * ρ) := by
  obtain ⟨y, hy, e⟩ := P.mem.mp h
  exact (P.inj (P.big hy sm) hx e) ▸ hy

open Classical in
theorem nonneg (hx : x ∈ R.inner (a * ρ)) : 0 ≤ a :=
  nonneg_of_mul_nonneg_left ((R.nn (R.near P.h hx)).trans hx.2) P.pos

end Patch

end BGT.Layers
