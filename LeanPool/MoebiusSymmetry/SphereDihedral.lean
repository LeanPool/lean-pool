/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.SphereActions
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The dihedral action on the Riemann sphere

Rotations from the complex roots of unity and inversions give a faithful
dihedral action with any nonzero base inversion coefficient.

Vendored from `carlok/curve-symmetry-lean` at `ad8d394`.
-/

@[expose] public section

namespace CurveSymmetry

open OnePoint
noncomputable section

theorem sphereDilationPerm_mul (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    sphereDilationPerm a ha * sphereDilationPerm b hb =
      sphereDilationPerm (a * b) (mul_ne_zero ha hb) := by
  ext p
  cases p using OnePoint.rec <;>
    simp [Equiv.Perm.mul_apply, sphereDilationPerm_apply, sphereDilation, mul_assoc]

theorem sphereDilationPerm_mul_inversion (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    sphereDilationPerm a ha * sphereInversionPerm b hb =
      sphereInversionPerm (a * b) (mul_ne_zero ha hb) := by
  ext p
  cases p using OnePoint.rec with
  | infty => simp [Equiv.Perm.mul_apply, sphereDilationPerm_apply,
      sphereInversionPerm_apply, sphereDilation, sphereInversion]
  | coe z =>
    by_cases hz : z = 0 <;>
      simp [Equiv.Perm.mul_apply, sphereDilationPerm_apply, sphereInversionPerm_apply,
        sphereDilation, sphereInversion, hz, mul_div_assoc]

theorem sphereInversionPerm_mul_dilation (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    sphereInversionPerm a ha * sphereDilationPerm b hb =
      sphereInversionPerm (a / b) (div_ne_zero ha hb) := by
  ext p
  cases p using OnePoint.rec with
  | infty => simp [Equiv.Perm.mul_apply, sphereDilationPerm_apply,
      sphereInversionPerm_apply, sphereDilation, sphereInversion]
  | coe z =>
    by_cases hz : z = 0 <;>
      simp [Equiv.Perm.mul_apply, sphereDilationPerm_apply, sphereInversionPerm_apply,
        sphereDilation, sphereInversion, hz, hb, div_mul_eq_div_div]

theorem sphereInversionPerm_mul (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    sphereInversionPerm a ha * sphereInversionPerm b hb =
      sphereDilationPerm (a / b) (div_ne_zero ha hb) := by
  ext p
  cases p using OnePoint.rec with
  | infty => simp [Equiv.Perm.mul_apply, sphereDilationPerm_apply,
      sphereInversionPerm_apply, sphereDilation, sphereInversion]
  | coe z =>
    by_cases hz : z = 0 <;>
      simp [Equiv.Perm.mul_apply, sphereDilationPerm_apply, sphereInversionPerm_apply,
        sphereDilation, sphereInversion, hz, hb, div_div_eq_mul_div, div_mul_eq_mul_div]

/-- A cyclic parametrization of all complex nth roots. -/
def complexRootEquiv (n : ℕ) [NeZero n] :
    Multiplicative (ZMod n) ≃* rootsOfUnity n ℂ :=
  mulEquivOfCyclicCardEq (by rw [Complex.card_rootsOfUnity]; simp)

/-- The `i`-th complex `n`-th root of unity, for `i : ZMod n`. -/
def rootCharacter (n : ℕ) [NeZero n] (i : ZMod n) : ℂ :=
  ((complexRootEquiv n (Multiplicative.ofAdd i)).val : ℂ)

theorem rootCharacter_ne_zero (n : ℕ) [NeZero n] (i : ZMod n) :
    rootCharacter n i ≠ 0 := Units.ne_zero _

theorem rootCharacter_pow (n : ℕ) [NeZero n] (i : ZMod n) :
    rootCharacter n i ^ n = 1 :=
  (mem_rootsOfUnity' _ _).mp (complexRootEquiv n (Multiplicative.ofAdd i)).property

theorem rootCharacter_add (n : ℕ) [NeZero n] (i j : ZMod n) :
    rootCharacter n (i + j) = rootCharacter n i * rootCharacter n j := by
  exact congrArg (fun u : rootsOfUnity n ℂ => (u.val : ℂ))
    ((complexRootEquiv n).map_mul (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))

theorem rootCharacter_sub (n : ℕ) [NeZero n] (i j : ZMod n) :
    rootCharacter n (i - j) = rootCharacter n i / rootCharacter n j := by
  simp [rootCharacter]

theorem rootCharacter_injective (n : ℕ) [NeZero n] :
    Function.Injective (rootCharacter n) := by
  intro i j h
  have he : complexRootEquiv n (Multiplicative.ofAdd i) =
      complexRootEquiv n (Multiplicative.ofAdd j) := rootsOfUnity.coe_injective h
  exact (complexRootEquiv n).injective he

theorem rootCharacter_surjective (n : ℕ) [NeZero n] {c : ℂ} (hc : c ^ n = 1) :
    ∃ i : ZMod n, rootCharacter n i = c := by
  obtain ⟨i, hi⟩ := (complexRootEquiv n).surjective (rootsOfUnity.mkOfPowEq c hc)
  exact ⟨Multiplicative.toAdd i, congrArg (fun u : rootsOfUnity n ℂ => (u.val : ℂ)) hi⟩

/-- The standard dihedral action: r(i) is multiplication by the ith root,
and sr(i) is inversion with coefficient b divided by that root. -/
def dihedralSphereMap (n : ℕ) [NeZero n] (b : ℂ) (hb : b ≠ 0) :
    DihedralGroup n → Equiv.Perm Sphere
  | .r i => sphereDilationPerm (rootCharacter n i) (rootCharacter_ne_zero n i)
  | .sr i => sphereInversionPerm (b / rootCharacter n i)
      (div_ne_zero hb (rootCharacter_ne_zero n i))

theorem dihedralSphereMap_mul (n : ℕ) [NeZero n] (b : ℂ) (hb : b ≠ 0)
    (x y : DihedralGroup n) :
    dihedralSphereMap n b hb (x * y) =
      dihedralSphereMap n b hb x * dihedralSphereMap n b hb y := by
  cases x with
  | r i =>
    cases y with
    | r j => simp [dihedralSphereMap, sphereDilationPerm_mul, rootCharacter_add]
    | sr j =>
      simp only [DihedralGroup.r_mul_sr, dihedralSphereMap,
        sphereDilationPerm_mul_inversion]
      congr 1
      rw [rootCharacter_sub]
      field_simp
  | sr i =>
    cases y with
    | r j =>
      simp only [DihedralGroup.sr_mul_r, dihedralSphereMap,
        sphereInversionPerm_mul_dilation]
      congr 1
      rw [rootCharacter_add]
      field_simp
    | sr j =>
      simp only [DihedralGroup.sr_mul_sr, dihedralSphereMap, sphereInversionPerm_mul]
      congr 1
      rw [rootCharacter_sub]
      field_simp

theorem dihedralSphereMap_injective (n : ℕ) [NeZero n] (b : ℂ) (hb : b ≠ 0) :
    Function.Injective (dihedralSphereMap n b hb) := by
  intro x y h
  cases x with
  | r i =>
    cases y with
    | r j =>
      exact congrArg DihedralGroup.r (rootCharacter_injective n
        (sphereDilationPerm_injective _ _ h))
    | sr j => exact False.elim (sphereDilationPerm_ne_inversion _ _ _ _ h)
  | sr i =>
    cases y with
    | r j => exact False.elim (sphereDilationPerm_ne_inversion _ _ _ _ h.symm)
    | sr j =>
      have he := sphereInversionPerm_injective _ _ h
      have hr : rootCharacter n i = rootCharacter n j := by
        have hi := rootCharacter_ne_zero n i
        have hj := rootCharacter_ne_zero n j
        field_simp at he
        exact he.symm
      exact congrArg DihedralGroup.sr (rootCharacter_injective n hr)

end
end CurveSymmetry
