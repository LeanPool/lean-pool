/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Permutations of the Riemann sphere

The image of the general linear group, its dilations and inversions, and the
obstruction to complex conjugation belonging to that image.

The Möbius action lemmas come from `carlok/curve-symmetry-lean` at `ad8d394`.
-/

@[expose] public section

namespace CurveSymmetry

open OnePoint

/-- The ordinary one-point compactification of the complex plane. -/
abbrev Sphere := OnePoint ℂ

/-- Arbitrary invertible matrices, not just the anticipated classified forms. -/
abbrev MobiusMatrix := Matrix.GeneralLinearGroup (Fin 2) ℂ

lemma mobius_finite_formula (g : MobiusMatrix) (z : ℂ) :
    g • (z : Sphere) = if g 1 0 * z + g 1 1 = 0 then ∞
      else ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) : ℂ) :=
  OnePoint.smul_some_eq_ite

lemma mobius_infinity_formula (g : MobiusMatrix) :
    g • (∞ : Sphere) = if g 1 0 = 0 then ∞ else (g 0 0 / g 1 0 : ℂ) :=
  OnePoint.smul_infty_eq_ite g

lemma mobius_fixes_zero_iff (g : MobiusMatrix) :
    g • ((0 : ℂ) : Sphere) = ((0 : ℂ) : Sphere) ↔ g 0 1 = 0 := by
  rw [mobius_finite_formula]
  by_cases hd : g 1 1 = 0
  · have hb : g 0 1 ≠ 0 := by
      intro hb
      have hn := g.det_ne_zero
      simp [Matrix.det_fin_two, hd, hb] at hn
    simp [hd, hb]
  · simp [hd]

/-- The dilation `z ↦ c z` of the sphere, fixing `∞`. -/
def sphereDilation (c : ℂ) : Sphere → Sphere := OnePoint.map (fun z : ℂ => c * z)

/-- The inversion `z ↦ c / z` of the sphere, exchanging `0` and `∞`. -/
noncomputable def sphereInversion (c : ℂ) (p : Sphere) : Sphere :=
  p.elim ((0 : ℂ) : Sphere) (fun z : ℂ => if z = 0 then ∞ else ((c / z : ℂ) : Sphere))

lemma mobius_diagonal_action (g : MobiusMatrix) (hb : g 0 1 = 0) (hc : g 1 0 = 0) :
    g 0 0 / g 1 1 ≠ 0 ∧ ∀ p : Sphere, g • p = sphereDilation (g 0 0 / g 1 1) p := by
  have hn := g.det_ne_zero
  simp only [Matrix.det_fin_two, hb, hc, zero_mul, sub_zero, ne_eq, mul_eq_zero, not_or] at hn
  refine ⟨div_ne_zero hn.1 hn.2, ?_⟩
  intro p
  cases p using OnePoint.rec with
  | infty => simp [mobius_infinity_formula, hc, sphereDilation]
  | coe z =>
    simp [mobius_finite_formula, hb, hc, hn.2, sphereDilation, div_eq_mul_inv,
      mul_comm, mul_assoc]

lemma mobius_antidiagonal_action (g : MobiusMatrix) (ha : g 0 0 = 0) (hd : g 1 1 = 0) :
    g 0 1 / g 1 0 ≠ 0 ∧ ∀ p : Sphere, g • p = sphereInversion (g 0 1 / g 1 0) p := by
  have hn := g.det_ne_zero
  simp only [Matrix.det_fin_two, ha, hd, zero_mul, zero_sub, neg_ne_zero, ne_eq,
    mul_eq_zero, not_or] at hn
  refine ⟨div_ne_zero hn.1 hn.2, ?_⟩
  intro p
  cases p using OnePoint.rec with
  | infty => simp [mobius_infinity_formula, ha, hn.2, sphereInversion]
  | coe z =>
    by_cases hz : z = 0
    · simp [mobius_finite_formula, hd, hz, sphereInversion]
    · simp [mobius_finite_formula, ha, hd, hn.2, hz, sphereInversion, div_mul_eq_div_div]

noncomputable section

/-- Permutations preserving a set in both directions. -/
def sphereSetStabilizer (S : Set Sphere) : Subgroup (Equiv.Perm Sphere) where
  carrier := {f | ∀ p, f p ∈ S ↔ p ∈ S}
  one_mem' := by intro p; rfl
  mul_mem' := by
    intro f g hf hg p
    exact (hf (g p)).trans (hg p)
  inv_mem' := by
    intro f hf p
    simpa using (hf (f⁻¹ p)).symm

/-- The full image of GL(2,C) in actual sphere permutations. Scalar-equivalent
matrices therefore represent the same element, not extra group elements. -/
def sphereMobiusHom : MobiusMatrix →* Equiv.Perm Sphere :=
  MulAction.toPermHom MobiusMatrix Sphere

/-- The matrix `!![c, 0; 0, 1]` of the dilation `z ↦ c z`. -/
def dilationMatrix (c : ℂ) (hc : c ≠ 0) : MobiusMatrix :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![c, 0; 0, 1]
    (by simpa [Matrix.det_fin_two] using hc)

/-- The matrix `!![0, c; 1, 0]` of the inversion `z ↦ c / z`. -/
def inversionMatrix (c : ℂ) (hc : c ≠ 0) : MobiusMatrix :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, c; 1, 0]
    (by simpa [Matrix.det_fin_two] using hc)

/-- The dilation `z ↦ c z` as a permutation of the sphere. -/
def sphereDilationPerm (c : ℂ) (hc : c ≠ 0) : Equiv.Perm Sphere :=
  sphereMobiusHom (dilationMatrix c hc)

/-- The inversion `z ↦ c / z` as a permutation of the sphere. -/
def sphereInversionPerm (c : ℂ) (hc : c ≠ 0) : Equiv.Perm Sphere :=
  sphereMobiusHom (inversionMatrix c hc)

theorem sphereDilationPerm_apply (c : ℂ) (hc : c ≠ 0) (p : Sphere) :
    sphereDilationPerm c hc p = sphereDilation c p := by
  exact (mobius_diagonal_action (dilationMatrix c hc) rfl rfl).2 p |>.trans
    (by simp [dilationMatrix, Matrix.GeneralLinearGroup.mkOfDetNeZero])

theorem sphereInversionPerm_apply (c : ℂ) (hc : c ≠ 0) (p : Sphere) :
    sphereInversionPerm c hc p = sphereInversion c p := by
  exact (mobius_antidiagonal_action (inversionMatrix c hc) rfl rfl).2 p |>.trans
    (by simp [inversionMatrix, Matrix.GeneralLinearGroup.mkOfDetNeZero])

theorem sphereDilationPerm_injective {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : sphereDilationPerm a ha = sphereDilationPerm b hb) : a = b := by
  have he := congrArg (fun f : Equiv.Perm Sphere => f ((1 : ℂ) : Sphere)) h
  simpa [sphereDilationPerm_apply, sphereDilation] using he

theorem sphereInversionPerm_injective {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : sphereInversionPerm a ha = sphereInversionPerm b hb) : a = b := by
  have he := congrArg (fun f : Equiv.Perm Sphere => f ((1 : ℂ) : Sphere)) h
  simpa [sphereInversionPerm_apply, sphereInversion] using he

theorem sphereDilationPerm_ne_inversion (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    sphereDilationPerm a ha ≠ sphereInversionPerm b hb := by
  intro h
  have he := congrArg (fun f : Equiv.Perm Sphere => f ((0 : ℂ) : Sphere)) h
  simp [sphereDilationPerm_apply, sphereInversionPerm_apply, sphereDilation, sphereInversion]
    at he

end
end CurveSymmetry

namespace MoebiusSymmetry

open CurveSymmetry (Sphere)

/-- Complex conjugation on the sphere, fixing `∞`. -/
noncomputable def sphereConjPerm : Equiv.Perm Sphere :=
  Function.Involutive.toPerm (OnePoint.map (star : ℂ → ℂ))
    (fun p => by cases p using OnePoint.rec <;> simp)

namespace Sharp

open CurveSymmetry (MobiusMatrix mobius_fixes_zero_iff mobius_diagonal_action
  sphereDilation sphereMobiusHom)
open OnePoint

@[simp] lemma sphereConjPerm_apply (p : Sphere) :
    sphereConjPerm p = OnePoint.map (star : ℂ → ℂ) p := rfl

lemma sphereConjPerm_mul_self : sphereConjPerm * sphereConjPerm = 1 := by
  ext p; cases p using OnePoint.rec <;> simp

/-- Complex conjugation is outside the Möbius action's image. -/
lemma conj_not_mobius : sphereConjPerm ∉ sphereMobiusHom.range := by
  rintro ⟨g, hg⟩
  have hact : ∀ p : Sphere, g • p = sphereConjPerm p :=
    fun p => congrArg (fun f : Equiv.Perm Sphere => f p) hg
  have h10 : g 1 0 = 0 :=
    OnePoint.smul_infty_eq_self_iff.mp (by simpa using hact ∞)
  have h01 := (mobius_fixes_zero_iff g).mp (by simpa using hact ((0 : ℂ) : Sphere))
  obtain ⟨-, hd⟩ := mobius_diagonal_action g h01 h10
  have h1 := (hd ((1 : ℂ) : Sphere)).symm.trans (hact ((1 : ℂ) : Sphere))
  have hI := (hd ((Complex.I : ℂ) : Sphere)).symm.trans (hact ((Complex.I : ℂ) : Sphere))
  simp only [sphereDilation, OnePoint.map_some, sphereConjPerm_apply, star_one, mul_one] at h1 hI
  have h1' := OnePoint.coe_injective h1
  have hI' := OnePoint.coe_injective hI
  rw [h1', one_mul, Complex.star_def, Complex.conj_I] at hI'
  have him : (1 : ℝ) = -1 := by
    simpa only [Complex.I_im, Complex.neg_im] using congrArg Complex.im hI'
  exact (ne_of_gt ((neg_lt_zero.mpr zero_lt_one).trans zero_lt_one)) him

end Sharp
end MoebiusSymmetry
