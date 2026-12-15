/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeFiniteCoordinateCurry
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.NormNum

/-! # Parameterized local normal-coordinate chart for the exact two score columns -/
@[expose] public section
noncomputable section

open Filter Set
open scoped Topology InnerProductSpace ContDiff

namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Appendix F's two score pairings. The vectors are root tangent
columns, so the original density scores are exactly twice them. -/
def nativeRegularReadout (x y : F) : F →L[ℝ] ℝ × ℝ :=
  (innerSL ℝ ((2 : ℝ) • x)).prod (innerSL ℝ ((2 : ℝ) • y))

/-- The extended matching map keeps the original spring coordinate
unchanged between the two score pairings. -/
def nativeRegularMatching (x y : F) (f : NativeGraphParams → F)
    (z : NativeGraphParams) : NativeGraphParams :=
  ((nativeRegularReadout x y (f z)).1, z.2.1, (nativeRegularReadout x y (f z)).2)

/-- Differential of the native two-score readback with fixed spring. -/
def nativeRegularMatchingDeriv (x y : F) (D : NativeGraphParams →L[ℝ] F) :
    NativeGraphParams →L[ℝ] NativeGraphParams :=
  ((innerSL ℝ ((2 : ℝ) • x)).comp D).prod
    ((nativeGraphCoord 1).prod ((innerSL ℝ ((2 : ℝ) • y)).comp D))

private theorem matching_contDiffAt {r : ℕ∞ω} {z : NativeGraphParams}
    {f : NativeGraphParams → F} (x y : F) (hf : ContDiffAt ℝ r f z) :
    ContDiffAt ℝ r (nativeRegularMatching x y f) z :=
  (((innerSL ℝ ((2 : ℝ) • x)).contDiff.contDiffAt).comp z hf).prodMk
    ((nativeGraphCoord 1).contDiff.contDiffAt.prodMk
      (((innerSL ℝ ((2 : ℝ) • y)).contDiff.contDiffAt).comp z hf))

private theorem matching_hasFDerivAt {z : NativeGraphParams} {f : NativeGraphParams → F}
    {D : NativeGraphParams →L[ℝ] F} (x y : F) (hf : HasFDerivAt f D z) :
    HasFDerivAt (nativeRegularMatching x y f) (nativeRegularMatchingDeriv x y D) z :=
  ((innerSL ℝ ((2 : ℝ) • x)).hasFDerivAt.comp z hf).prodMk
    ((nativeGraphCoord 1).hasFDerivAt.prodMk ((innerSL ℝ ((2 : ℝ) • y)).hasFDerivAt.comp z hf))

/-- The auxiliary spring-preserving Jacobian is invertible if the trap
and quartic columns have independent actual root tangents. The spring
column need not be zero for this linear argument. -/
theorem nativeRegularMatchingDeriv_injective {x y : F} {D : NativeGraphParams →L[ℝ] F}
    (hx : D (nativeGraphBasis 0) = x) (hy : D (nativeGraphBasis 2) = y)
    (hRank : ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    Function.Injective (nativeRegularMatchingDeriv x y D) := by
  let A := nativeRegularMatchingDeriv x y D
  have hZero (v : NativeGraphParams) (hv : A v = 0) : v = 0 := by
    have hk : nativeGraphCoord 1 v = 0 := congrArg (fun r ↦ r.2.1) hv
    have hX : ⟪x, D v⟫_ℝ = 0 := by
      have h : ⟪(2 : ℝ) • x, D v⟫_ℝ = 0 := congrArg (fun r ↦ r.1) hv
      rw [real_inner_smul_left, mul_eq_zero] at h
      exact h.resolve_left (by norm_num)
    have hY : ⟪y, D v⟫_ℝ = 0 := by
      have h : ⟪(2 : ℝ) • y, D v⟫_ℝ = 0 := congrArg (fun r ↦ r.2.2) hv
      rw [real_inner_smul_left, mul_eq_zero] at h
      exact h.resolve_left (by norm_num)
    have hvD : D v = nativeGraphCoord 0 v • x + nativeGraphCoord 2 v • y := by
      conv_lhs => rw [← nativeGraphBasis_expansion v]
      rw [map_sum, Fin.sum_univ_three]
      simp only [map_smul, hx, hy, hk, zero_smul, map_zero, add_zero]
    have hnorm : ⟪D v, D v⟫_ℝ = 0 := by
      conv_lhs => lhs; rw [hvD]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hX, hY, mul_zero,
        mul_zero, add_zero]
    have hDz : D v = 0 := by simpa only [inner_self_eq_zero] using hnorm
    have hcoeff := hRank _ _ (hvD.symm.trans hDz)
    rw [← nativeGraphBasis_expansion v]
    rw [Fin.sum_univ_three, hcoeff.1, hcoeff.2, hk]
    simp only [zero_smul, add_zero]
  intro u v h
  apply sub_eq_zero.1
  apply hZero
  rw [map_sub, h, sub_self]

/-- The exact local, spring-parameterized branch of the two-score matching
equation. This is a local inverse, not a claim about optimality or any
competitive sequence on the full fixed box. -/
theorem nativeRegularMatching_local_chart {f : NativeGraphParams → F} {g : ℝ → F}
    {D : NativeGraphParams →L[ℝ] F} {α κ : ℝ} (x y : F)
    (hf : ContDiffAt ℝ 5 f (α, κ, 0)) (hD : HasFDerivAt f D (α, κ, 0))
    (hg : ContDiffAt ℝ 5 g 0) (hbase : g 0 = f (α, κ, 0))
    (hx : D (nativeGraphBasis 0) = x) (hy : D (nativeGraphBasis 2) = y)
    (hRank : ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    ∃ χ : ℝ × ℝ → NativeGraphParams,
      χ (0, κ) = (α, κ, 0) ∧ ContDiffAt ℝ 5 χ (0, κ) ∧
      ∀ᶠ z in 𝓝 ((0, κ) : ℝ × ℝ),
        (χ z).2.1 = z.2 ∧ nativeRegularReadout x y (f (χ z)) = nativeRegularReadout x y (g
          z.1) := by
  let b : NativeGraphParams := (α, κ, 0)
  let Φ := nativeRegularMatching x y f
  let DΦ := nativeRegularMatchingDeriv x y D
  let M (z : ℝ × ℝ) : NativeGraphParams :=
    ((nativeRegularReadout x y (g z.1)).1, z.2, (nativeRegularReadout x y (g z.1)).2)
  let b₀ : ℝ × ℝ := (0, κ)
  have hI : Function.Injective DΦ := nativeRegularMatchingDeriv_injective hx hy hRank
  have hS : Function.Surjective DΦ :=
    (LinearMap.injective_iff_surjective (f := DΦ.toLinearMap)).1 hI
  let e : NativeGraphParams ≃L[ℝ] NativeGraphParams :=
    (LinearEquiv.ofBijective DΦ.toLinearMap ⟨hI, hS⟩).toContinuousLinearEquiv
  have hΦ : ContDiffAt ℝ 5 Φ b := matching_contDiffAt x y hf
  have hΦ' : HasFDerivAt Φ (e : NativeGraphParams →L[ℝ] NativeGraphParams) b :=
    matching_hasFDerivAt x y hD
  have h5 : (5 : ℕ∞ω) ≠ 0 := by decide
  let eΦ := hΦ.toOpenPartialHomeomorph Φ hΦ' h5
  let χ : ℝ × ℝ → NativeGraphParams := fun z ↦ eΦ.symm (M z)
  have hb₀ : M b₀ = Φ b := by
    change ((nativeRegularReadout x y (g 0)).1, κ, (nativeRegularReadout x y (g 0)).2) =
      ((nativeRegularReadout x y (f b)).1, κ, (nativeRegularReadout x y (f b)).2)
    rw [hbase]
  have hsource : b ∈ eΦ.source := hΦ.mem_toOpenPartialHomeomorph_source hΦ' h5
  have htarget : Φ b ∈ eΦ.target := hΦ.image_mem_toOpenPartialHomeomorph_target hΦ' h5
  have hg' : ContDiffAt ℝ 5 (fun z : ℝ × ℝ ↦ g z.1) b₀ := hg.comp b₀ contDiffAt_fst
  have hM : ContDiffAt ℝ 5 M b₀ :=
    (((innerSL ℝ ((2 : ℝ) • x)).contDiff.contDiffAt).comp b₀ hg').prodMk
      (contDiffAt_snd.prodMk (((innerSL ℝ ((2 : ℝ) • y)).contDiff.contDiffAt).comp b₀ hg'))
  have hInv : ContDiffAt ℝ 5 (⇑eΦ.symm) (M b₀) := hb₀ ▸ hΦ.to_localInverse hΦ' h5
  have hmem : ∀ᶠ z in 𝓝 b₀, M z ∈ eΦ.target := by
    apply hM.continuousAt.tendsto
    exact eΦ.open_target.mem_nhds (hb₀ ▸ htarget)
  refine ⟨χ, ?_, hInv.comp b₀ hM, ?_⟩
  · exact congrArg eΦ.symm hb₀ |>.trans (eΦ.left_inv hsource)
  · filter_upwards [hmem] with z hz
    have h : Φ (χ z) = M z := eΦ.right_inv hz
    exact ⟨congrArg (fun q ↦ q.2.1) h,
      Prod.ext (congrArg (fun q ↦ q.1) h) (congrArg (fun q ↦ q.2.2) h)⟩

end C173.Call47
