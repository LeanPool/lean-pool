/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.FamilyAmbientGroup
public import LeanPool.MoebiusSymmetry.SphereDihedral

/-!
# FamilyDihedral

The ambient symmetry group of the extremal family is dihedral, with explicit generators and order.

Vendored from `carlok/curve-symmetry-lean` at `ad8d394`.
-/

@[expose] public section

namespace CurveSymmetry
open OnePoint
noncomputable section

theorem dihedralSphereMap_mem {m : ℕ} [NeZero (2 * m)] (hm : 0 < m) {α b : ℂ}
    (ha : α ≠ star α) (hα : ‖α‖ = 1) (hb : b ≠ 0) (hbr : b ^ (2 * m) = star α ^ 2)
    (x : DihedralGroup (2 * m)) :
    dihedralSphereMap (2 * m) b hb x ∈ familyAmbientGroup m α := by
  cases x with
  | r i => exact sphereDilationPerm_mem hm ha hα _ (rootCharacter_pow _ i)
  | sr i =>
    apply sphereInversionPerm_mem hm ha hα
    simp [div_pow, rootCharacter_pow, hbr]

theorem dihedralSphereMap_surjective {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m)
    {α b : ℂ} (ha : α ≠ star α) (hα : ‖α‖ = 1) (hb : b ≠ 0)
    (hbr : b ^ (2 * m) = star α ^ 2) (f : familyAmbientGroup m α) :
    ∃ x : DihedralGroup (2 * m), dihedralSphereMap (2 * m) b hb x = f.val := by
  obtain ⟨c, hc, ⟨hr, he⟩ | ⟨hr, he⟩⟩ := familyAmbientGroup_normal_forms hm ha hα f
  · obtain ⟨i, hi⟩ := rootCharacter_surjective (2 * m) hr
    refine ⟨.r i, ?_⟩
    simp [dihedralSphereMap, ← he, hi]
  · have hbc : (b / c) ^ (2 * m) = 1 := by
      rw [div_pow, hbr, ← hr]
      exact div_self (pow_ne_zero _ hc)
    obtain ⟨i, hi⟩ := rootCharacter_surjective (2 * m) hbc
    refine ⟨.sr i, ?_⟩
    have hi' : b / rootCharacter (2 * m) i = c := by rw [hi]; field_simp
    simp [dihedralSphereMap, hi', he]

/-- Explicit dihedral isomorphism once a base inversion coefficient is chosen. -/
def familyDihedralEquivOfRoot {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m)
    {α b : ℂ} (ha : α ≠ star α) (hα : ‖α‖ = 1) (hb : b ≠ 0)
    (hbr : b ^ (2 * m) = star α ^ 2) :
    DihedralGroup (2 * m) ≃* familyAmbientGroup m α :=
  MulEquiv.ofBijective
    ({ toFun := fun x => ⟨dihedralSphereMap (2 * m) b hb x,
          dihedralSphereMap_mem (by omega) ha hα hb hbr x⟩
       map_one' := by
         apply Subtype.ext
         ext p
         change sphereDilationPerm (rootCharacter (2 * m) 0) _ p = p
         cases p using OnePoint.rec <;>
           simp [rootCharacter, sphereDilationPerm_apply, sphereDilation]
       map_mul' := by
         intro x y
         exact Subtype.ext (dihedralSphereMap_mul _ b hb x y) } :
       DihedralGroup (2 * m) →* familyAmbientGroup m α)
    ⟨fun _ _ h => dihedralSphereMap_injective _ b hb (congrArg Subtype.val h),
      fun f => by
        obtain ⟨x, hx⟩ := dihedralSphereMap_surjective hm ha hα hb hbr f
        exact ⟨x, Subtype.ext hx⟩⟩

/-- The full group of actual ambient Möbius symmetries is dihedral.
The earlier no-anti-map theorem excludes anti-Möbius additions. -/
theorem familyAmbientGroup_dihedral {m : ℕ} (hm : 2 ≤ m) {α : ℂ}
    (ha : α ≠ star α) (hα : ‖α‖ = 1) :
    Nonempty (DihedralGroup (2 * m) ≃* familyAmbientGroup m α) := by
  let : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (star α ^ 2) (by omega : 0 < 2 * m)
  have ha0 : α ≠ 0 := by intro h; simp [h] at ha
  have hb0 : b ≠ 0 := by
    intro h
    have hz : star α ^ 2 = 0 := by simpa [h, Nat.ne_of_gt (by omega : 0 < 2 * m)] using hb.symm
    exact (pow_ne_zero 2 (star_ne_zero.mpr ha0)) hz
  exact ⟨familyDihedralEquivOfRoot hm ha hα hb0 hb⟩

theorem familyAmbientGroup_card {m : ℕ} (hm : 2 ≤ m) {α : ℂ}
    (ha : α ≠ star α) (hα : ‖α‖ = 1) :
    Nat.card (familyAmbientGroup m α) = 4 * m := by
  obtain ⟨e⟩ := familyAmbientGroup_dihedral hm ha hα
  rw [← Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  omega

/-- Generators, exact rotation order, involution, conjugation relation, and
exhaustion by the two usual normal forms. This includes m = 2. -/
theorem familyAmbientGroup_generators {m : ℕ} (hm : 2 ≤ m) {α : ℂ}
    (ha : α ≠ star α) (hα : ‖α‖ = 1) :
    ∃ r s : familyAmbientGroup m α,
      orderOf r = 2 * m ∧ orderOf s = 2 ∧ s * r * s = r⁻¹ ∧
      ∀ g, ∃ i : ℕ, i < 2 * m ∧ (g = r ^ i ∨ g = s * r ^ i) := by
  let : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨e⟩ := familyAmbientGroup_dihedral hm ha hα
  refine ⟨e (.r 1), e (.sr 0), ?_, ?_, ?_, ?_⟩
  · rw [e.orderOf_eq, DihedralGroup.orderOf_r_one]
  · rw [e.orderOf_eq, DihedralGroup.orderOf_sr]
  · rw [← map_mul, ← map_mul, ← map_inv]
    congr 1
    simp
  · intro g
    obtain ⟨x, rfl⟩ := e.surjective g
    cases x with
    | r i =>
      refine ⟨i.val, ZMod.val_lt i, Or.inl ?_⟩
      rw [← map_pow]
      congr 1
      simp
    | sr i =>
      refine ⟨i.val, ZMod.val_lt i, Or.inr ?_⟩
      rw [← map_pow, ← map_mul]
      congr 1
      simp

end
end CurveSymmetry
