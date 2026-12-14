/-
Copyright (c) 2026 Michel Hua, GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua, GrothendieckArchivesProofs contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# A real matrix with a complex eigenvector for a non-real eigenvalue

Adapted and generalized from GrothendieckArchivesProofs.

Let `M` be a real square matrix and `v = x + i y` a complex eigenvector of `M` for the eigenvalue
`ζ = a + b i`. Taking real and imaginary parts of `M v = ζ v` gives `M x = a x − b y` and
`M y = b x + a y`. When `b ≠ 0`, the vectors `x` and `y` are linearly independent: they span a
plane, stable under `M`, on which `M` acts in the basis `(x, y)` by the matrix `[[a, b], [−b, a]]`.
For `ζ = e^{iθ}` this is the rotation matrix `[[cos θ, sin θ], [−sin θ, cos θ]]`, and the rotation
through `2π / h` has order `h`.

For a module with the same action equations, span preservation works over any ring and the
matrix calculation over any commutative ring. Linear independence holds for a torsion-free
module over a linearly ordered commutative ring. The rotation laws follow from Tau Ceti’s
special linear group rotation. Its order follows from Mathlib’s primitive-root theorem.

## Main definitions

* `Matrix.planeRotation θ`: the matrix `[[cos θ, sin θ], [−sin θ, cos θ]]`.

## Main statements

* `Matrix.mulVec_re_of_mulVec_eq_smul`, `Matrix.mulVec_im_of_mulVec_eq_smul`: the real and
  imaginary parts `x`, `y` of a complex eigenvector of a real matrix `M` for `ζ` satisfy
  `M x = Re ζ • x − Im ζ • y` and `M y = Im ζ • x + Re ζ • y`.
* `LinearMap.linearIndependent_pair_of_rotation`: if `c x = a x − b y`, `c y = b x + a y`,
  `b ≠ 0` and `x, y` are not both zero, then `x` and `y` are linearly independent.
* `LinearMap.mapsTo_span_pair_of_rotation`, `LinearMap.toMatrix_restrict_span_pair_of_rotation`:
  `c` preserves the span of `x, y`, and acts on it by `[[a, b], [−b, a]]` in the basis `(x, y)`.
* `Matrix.linearIndependent_re_im_of_mulVec_eq_smul`: the real and imaginary parts of a complex
  eigenvector of a real matrix for a non-real eigenvalue are linearly independent.
* `Matrix.planeRotation_pow_eq_one_iff`, `Matrix.orderOf_planeRotation_two_pi_div`: the rotation
  through `2π / h` has order `h`.
-/

@[expose] public section

open Complex
open scoped Real

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The real part `x` and imaginary part `y` of a complex eigenvector `v` of a real matrix `M` for
`ζ` satisfy `M x = Re ζ • x − Im ζ • y`. -/
theorem mulVec_re_of_mulVec_eq_smul (M : Matrix n n ℝ) {v : n → ℂ} {ζ : ℂ}
    (hv : (M.map ((↑) : ℝ → ℂ)).mulVec v = ζ • v) :
    M.mulVec (fun i ↦ (v i).re) = ζ.re • (fun i ↦ (v i).re) - ζ.im • (fun i ↦ (v i).im) := by
  ext i
  have := congrArg re (congrFun hv i)
  simpa [Matrix.mulVec, dotProduct, re_sum] using this

/-- The real part `x` and imaginary part `y` of a complex eigenvector `v` of a real matrix `M` for
`ζ` satisfy `M y = Im ζ • x + Re ζ • y`. -/
theorem mulVec_im_of_mulVec_eq_smul (M : Matrix n n ℝ) {v : n → ℂ} {ζ : ℂ}
    (hv : (M.map ((↑) : ℝ → ℂ)).mulVec v = ζ • v) :
    M.mulVec (fun i ↦ (v i).im) = ζ.im • (fun i ↦ (v i).re) + ζ.re • (fun i ↦ (v i).im) := by
  ext i
  have := congrArg im (congrFun hv i)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, im_sum, Pi.smul_apply, smul_eq_mul,
    mul_im] at this
  simpa [Matrix.mulVec, dotProduct, add_comm] using this

end Matrix

namespace LinearMap

variable {K V : Type*}

/-- If `c x = a x − b y` and `c y = b x + a y` with `b ≠ 0`, and `x`, `y` are not both zero, then
`x` and `y` are linearly independent. -/
theorem linearIndependent_pair_of_rotation [CommRing K] [AddCommGroup V] [Module K V]
    [LinearOrder K] [IsStrictOrderedRing K] [Module.IsTorsionFree K V]
    (c : V →ₗ[K] V) {x y : V} {a b : K} (hb : b ≠ 0) (hx : c x = a • x - b • y)
    (hy : c y = b • x + a • y) (hxy : x ≠ 0 ∨ y ≠ 0) :
    LinearIndependent K ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : c (s • x + t • y) = 0 := by rw [hst, map_zero]
  rw [map_add, map_smul, map_smul, hx, hy] at h1
  have h2 : b • (t • x - s • y) = 0 := by
    have : b • (t • x - s • y) =
        (s • (a • x - b • y) + t • (b • x + a • y)) - a • (s • x + t • y) := by module
    rw [this, h1, hst, smul_zero, sub_zero]
  have h3 : t • x - s • y = 0 := (smul_eq_zero.mp h2).resolve_left hb
  have hx0 : (s ^ 2 + t ^ 2) • x = 0 := by
    have : (s ^ 2 + t ^ 2) • x = s • (s • x + t • y) + t • (t • x - s • y) := by module
    rw [this, hst, h3, smul_zero, smul_zero, add_zero]
  have hy0 : (s ^ 2 + t ^ 2) • y = 0 := by
    have : (s ^ 2 + t ^ 2) • y = t • (s • x + t • y) - s • (t • x - s • y) := by module
    rw [this, hst, h3, smul_zero, smul_zero, sub_zero]
  have hst0 : s ^ 2 + t ^ 2 = 0 := by
    rcases hxy with h | h
    · exact (smul_eq_zero.mp hx0).resolve_right h
    · exact (smul_eq_zero.mp hy0).resolve_right h
  constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]

/-- If `c x = a x − b y` and `c y = b x + a y`, then `c` maps the span of `x` and `y` into
itself. -/
theorem mapsTo_span_pair_of_rotation [Ring K] [AddCommGroup V] [Module K V]
    (c : V →ₗ[K] V) {x y : V} {a b : K}
    (hx : c x = a • x - b • y) (hy : c y = b • x + a • y) :
    Set.MapsTo c (Submodule.span K (Set.range ![x, y])) (Submodule.span K (Set.range ![x, y])) := by
  intro v hv
  have hxm : x ∈ Submodule.span K (Set.range ![x, y]) := Submodule.subset_span ⟨0, rfl⟩
  have hym : y ∈ Submodule.span K (Set.range ![x, y]) := Submodule.subset_span ⟨1, rfl⟩
  have hImage := (Submodule.image_span_subset c (Set.range ![x, y])
    (Submodule.span K (Set.range ![x, y]))).2 (by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change c x ∈ Submodule.span K (Set.range ![x, y])
      rw [hx]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hxm) (Submodule.smul_mem _ _ hym)
    · change c y ∈ Submodule.span K (Set.range ![x, y])
      rw [hy]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hxm) (Submodule.smul_mem _ _ hym))
  exact hImage ⟨v, hv, rfl⟩

/-- If `c x = a x − b y` and `c y = b x + a y` with `x`, `y` linearly independent, the matrix of
`c` on the plane spanned by `x` and `y`, in the basis `(x, y)`, is `[[a, b], [−b, a]]`. -/
theorem toMatrix_restrict_span_pair_of_rotation [CommRing K] [AddCommGroup V] [Module K V]
    (c : V →ₗ[K] V) {x y : V} {a b : K}
    (hx : c x = a • x - b • y) (hy : c y = b • x + a • y) (hli : LinearIndependent K ![x, y]) :
    LinearMap.toMatrix (Module.Basis.span hli) (Module.Basis.span hli)
        (c.restrict (mapsTo_span_pair_of_rotation c hx hy)) = !![a, b; -b, a] := by
  set B := Module.Basis.span hli
  have e0 : c.restrict (mapsTo_span_pair_of_rotation c hx hy) (B 0) = a • B 0 - b • B 1 := by
    apply Subtype.ext
    simp only [B, Module.Basis.span_apply]
    exact hx
  have e1 : c.restrict (mapsTo_span_pair_of_rotation c hx hy) (B 1) = b • B 0 + a • B 1 := by
    apply Subtype.ext
    simp only [B, Module.Basis.span_apply]
    exact hy
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, e0, e1]

end LinearMap

namespace Matrix

variable {n : Type*} [Fintype n]

/-- **A complex eigenvector of a real matrix for a non-real eigenvalue spans a real plane.** If
`v` is a nonzero complex eigenvector of a real matrix `M` for an eigenvalue `ζ` with `Im ζ ≠ 0`,
then the real and imaginary parts of `v` are linearly independent over `ℝ`. -/
theorem linearIndependent_re_im_of_mulVec_eq_smul (M : Matrix n n ℝ) {v : n → ℂ} {ζ : ℂ}
    (hv : (M.map ((↑) : ℝ → ℂ)).mulVec v = ζ • v) (hv0 : v ≠ 0) (hζ : ζ.im ≠ 0) :
    LinearIndependent ℝ ![fun i ↦ (v i).re, fun i ↦ (v i).im] := by
  classical
  refine LinearMap.linearIndependent_pair_of_rotation (Matrix.toLin' M) (a := ζ.re) hζ
    (by simpa using mulVec_re_of_mulVec_eq_smul M hv)
    (by simpa using mulVec_im_of_mulVec_eq_smul M hv) ?_
  by_contra! h
  apply hv0
  funext i
  apply Complex.ext
  · simpa using congrFun h.1 i
  · simpa using congrFun h.2 i

/-- The rotation matrix `[[cos θ, sin θ], [−sin θ, cos θ]]`. -/
noncomputable def planeRotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

private theorem planeRotation_eq_coe_rotation (θ : ℝ) :
    planeRotation θ = (SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) :=
  (SpecialLinearGroup.coe_rotation θ).symm

theorem planeRotation_mul (θ φ : ℝ) :
    planeRotation θ * planeRotation φ = planeRotation (θ + φ) := by
  simp only [planeRotation_eq_coe_rotation, ← SpecialLinearGroup.coe_mul,
    ← SpecialLinearGroup.rotation_add]

theorem planeRotation_zero : planeRotation 0 = 1 := by
  rw [planeRotation_eq_coe_rotation, SpecialLinearGroup.rotation_zero, SpecialLinearGroup.coe_one]

theorem planeRotation_pow (θ : ℝ) (k : ℕ) : planeRotation θ ^ k = planeRotation (k * θ) := by
  induction k with
  | zero => simp [planeRotation_zero]
  | succ k ih => rw [pow_succ, ih, planeRotation_mul]; push_cast; ring_nf

theorem planeRotation_eq_one_iff {θ : ℝ} (h₁ : -(2 * π) < θ) (h₂ : θ < 2 * π) :
    planeRotation θ = 1 ↔ θ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ planeRotation_zero⟩
  have hEntry := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ ↦ m 0 0) h
  exact (Real.cos_eq_one_iff_of_lt_of_lt h₁ h₂).mp (by simpa [planeRotation] using hEntry)

/-- The rotation through `2π / h` has order `h`. -/
theorem orderOf_planeRotation_two_pi_div {h : ℕ} (hh : 0 < h) :
    orderOf (planeRotation (2 * π / h)) = h := by
  have hMatrix (θ : ℝ) : planeRotation θ = Algebra.leftMulMatrix Complex.basisOneI
      (Complex.exp (((-θ : ℝ) : ℂ) * I)) := by
    rw [planeRotation, Algebra.leftMulMatrix_complex,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp
  have hAngle : (((-(2 * π / h) : ℝ) : ℂ) * I) = -(2 * π * I / h) := by
    push_cast
    ring
  rw [hMatrix, hAngle, Complex.exp_neg]
  change orderOf ((Algebra.leftMulMatrix Complex.basisOneI).toMonoidHom
    (Complex.exp (2 * π * I / h))⁻¹) = h
  rw [orderOf_injective _ (Algebra.leftMulMatrix_injective _)]
  exact (Complex.isPrimitiveRoot_exp h hh.ne').inv.eq_orderOf.symm

/-- The `k`-th power of the rotation through `2π / h`, for `k ≤ h`, is the identity exactly when
`k = 0` or `k = h`. -/
theorem planeRotation_pow_eq_one_iff {h k : ℕ} (hh : 0 < h) (hk : k ≤ h) :
    planeRotation (2 * π / h) ^ k = 1 ↔ k = 0 ∨ k = h := by
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_planeRotation_two_pi_div hh]
  constructor
  · intro hDvd
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · exact Or.inr (hk.antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hDvd))
  · rintro (rfl | rfl) <;> simp

end Matrix
