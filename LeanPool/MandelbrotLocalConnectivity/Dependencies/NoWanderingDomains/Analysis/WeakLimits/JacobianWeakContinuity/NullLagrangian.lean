/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
-- Adapted from No Wandering Domains by Ziang Li and Yusheng Luo via
-- Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.LengthArea.Mollification
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.WeakLimits.WeakCompactness
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Null-Lagrangian structure of the Jacobian

The real Jacobian determinant of a planar map `f : ℂ → ℂ` is a *null Lagrangian*: tested
against a smooth compactly supported function it integrates by parts into an expression
that is first order in `f`, linear in `Re f` against the gradient of the test function.
This file fixes the vocabulary for that identity — the coordinate partials `partialX`,
`partialY`, the Jacobian `jacobianWeak` of a pair of (weak) partials, and the
integral-pairing forms `TendstoWeaklyL2` / `TendstoWeaklyL2Loc` of weak `L²` convergence —
and then proves the identity twice: for a `C²` map, and by mollification for a continuous
map with `L²_loc` weak partials. The weak-continuity half of the cluster — the limit passage
`tendsto_integral_jacobianWeak_smul`, the only consumer of the `W^{1,2}` identity, together
with the weighted lower-semicontinuity and weak-derivative limit results — lives in
`NoWanderingDomains.Analysis.WeakLimits.JacobianWeakContinuity.WeakContinuity`.

## Main definitions

* `NoWanderingDomains.partialX` — the partial `∂ₓ h z`, defined as the Fréchet directional
  derivative `(fderiv ℝ h z) 1`. No differentiability is assumed anywhere: at points where
  `h` is not differentiable Mathlib's `fderiv` is `0`, hence so is `partialX h z`.
* `NoWanderingDomains.partialY` — the partial `∂ᵧ h z`, the same construction in the direction
  `Complex.I`: `(fderiv ℝ h z) Complex.I`.
* `NoWanderingDomains.jacobianWeak` — the Jacobian written in a pair `(gx, gy)` standing for
  `(∂ₓf, ∂ᵧf)`: `(gx z).re * (gy z).im − (gy z).re * (gx z).im`. Note the order in the
  subtracted term: it is `Re gy` times `Im gx`.
* `NoWanderingDomains.TendstoWeaklyL2` — weak `L²(volume)` convergence `hₙ ⇀ h`, phrased as
  convergence of the bilinear pairings `∫ hₙ z * ψ z → ∫ h z * ψ z` (a plain complex
  product, no conjugation) for every test function `ψ` with `MemLp ψ 2 volume`.
* `NoWanderingDomains.TendstoWeaklyL2Loc` — the same pairing convergence, but demanded only for
  test functions that are `MemLp ψ 2 volume` *and* `HasCompactSupport ψ`. This is the notion
  used throughout, since a merely locally square-integrable sequence has no global pairing.

## Main results

* `NoWanderingDomains.det_fderiv_eq_partials` — for every `f` and `z`, with no hypotheses,
  `(fderiv ℝ f z).det = (∂ₓf z).re * (∂ᵧf z).im − (∂ᵧf z).re * (∂ₓf z).im`; that is, the
  determinant of the differential is `jacobianWeak (partialX f) (partialY f) z`.
* `NoWanderingDomains.integral_jacobian_smul_eq` — the null-Lagrangian integration-by-parts
  identity in the `C²` case. For `f` with `ContDiff ℝ 2 f` and a real test function `φ` with
  `ContDiff ℝ ∞ φ` and `HasCompactSupport φ`,
  `∫ (fderiv ℝ f z).det * φ z = ∫ (f z).re * ((∂ₓf z).im * ∂ᵧφ z − (∂ᵧf z).im * ∂ₓφ z)`,
  where `∂ₓφ z = (fderiv ℝ φ z) 1` and `∂ᵧφ z = (fderiv ℝ φ z) Complex.I`. The `C²`
  hypothesis is used exactly to cancel the mixed second partials of `Im f` (Clairaut).
* `NoWanderingDomains.integral_jacobianWeak_smul_eq` — the same identity with the weak
  partials in place of the classical ones. For `f` continuous, a.e. differentiable and in
  `MemW12loc`, with `HasWeakGradient gx gy f Set.univ` and both `MemLpLocOn gx 2 Set.univ`,
  `MemLpLocOn gy 2 Set.univ`, and for `φ` smooth with compact support,
  `∫ jacobianWeak gx gy z * φ z = ∫ (f z).re * ((gx z).im * ∂ᵧφ z − (gy z).im * ∂ₓφ z)`.
  Proved by mollifying with normed `ContDiffBump`s: each mollification is `C²`, so the `C²`
  identity applies to it, and its partials are the mollified `gx`, `gy`. Continuity of `f` and
  the two `L²_loc` bounds give `L²`-convergence on `tsupport φ` of the mollifications of `f`,
  `gx`, `gy`, which is what carries both sides of that identity to the limit.

## Unfolding and plumbing lemmas

* `NoWanderingDomains.partialX_def`, `NoWanderingDomains.partialY_def` — the two `rfl` unfolding
  lemmas. `partialX` and `partialY` are marked `attribute [irreducible]` right after they are
  defined, so these lemmas are the intended route back to `fderiv`.
* `NoWanderingDomains.jacobianWeak_def` — the `rfl` unfolding lemma for `jacobianWeak`.
* `NoWanderingDomains.TendstoWeaklyL2.tendstoWeaklyL2Loc` — global weak `L²` convergence implies
  the compactly-supported-test form, by restricting the class of test functions.
* `NoWanderingDomains.TendstoWeaklyL2Loc.comp_strictMono` — local weak `L²` convergence is
  inherited by any subsequence `fun k => hₙ (φ k)` with `StrictMono φ`; this is what lets two
  successive weak-compactness extractions be combined.
-/

@[expose] public section

open MeasureTheory Complex
open scoped ContDiff ENNReal NNReal

namespace NoWanderingDomains

variable {f : ℂ → ℂ} {φ : ℂ → ℝ}

/-- The coordinate partial derivative `∂ₓ h` as the Fréchet directional derivative in
the direction `1`. -/
noncomputable def partialX (h : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ h z) 1

/-- The coordinate partial derivative `∂ᵧ h` as the Fréchet directional derivative in
the direction `I`. -/
noncomputable def partialY (h : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ h z) Complex.I

/-- Unfolding lemma for `partialX`: `∂ₓ h z = (Df z) 1`. -/
theorem partialX_def (h : ℂ → ℂ) (z : ℂ) : partialX h z = (fderiv ℝ h z) 1 := rfl

/-- Unfolding lemma for `partialY`: `∂ᵧ h z = (Df z) I`. -/
theorem partialY_def (h : ℂ → ℂ) (z : ℂ) : partialY h z = (fderiv ℝ h z) Complex.I := rfl

attribute [irreducible] partialX partialY

/-- The Jacobian determinant written in a pair of weak partial derivatives
`(gx, gy)` standing for `(∂ₓf, ∂ᵧf)`: `(Re gx)(Im gy) − (Re gy)(Im gx)`. When
`gx = ∂ₓf` and `gy = ∂ᵧf` this equals the real determinant of the differential
`Df`. -/
def jacobianWeak (gx gy : ℂ → ℂ) (z : ℂ) : ℝ :=
  (gx z).re * (gy z).im - (gy z).re * (gx z).im

/-- Unfolding lemma for `jacobianWeak`: `J gx gy z = (gx z).re·(gy z).im − (gy z).re·(gx z).im`. -/
theorem jacobianWeak_def (gx gy : ℂ → ℂ) (z : ℂ) :
    jacobianWeak gx gy z = (gx z).re * (gy z).im - (gy z).re * (gx z).im := rfl

/-- **Weak `L²` convergence tested against `L²` functions.** The sequence `hₙ`
converges weakly in `L²(volume)` to `h` if the pairing `∫ (hₙ z) * ψ z` converges to
`∫ (h z) * ψ z` for every complex `L²(volume)` test function `ψ`. This is the concrete
integral-pairing form of weak `L²` convergence; the Hilbert inner-product convergence
of `exists_weak_subseq_of_bounded` specializes to it. -/
def TendstoWeaklyL2 (hₙ : ℕ → ℂ → ℂ) (h : ℂ → ℂ) : Prop :=
  ∀ ψ : ℂ → ℂ, MemLp ψ 2 volume →
    Filter.Tendsto (fun n => ∫ z, hₙ n z * ψ z) Filter.atTop (nhds (∫ z, h z * ψ z))

/-- **Local weak `L²` convergence tested against compactly supported `L²` functions.**
The sequence `hₙ` converges weakly in `L²_loc` to `h` if the pairing `∫ (hₙ z) * ψ z`
converges to `∫ (h z) * ψ z` for every complex `L²(volume)` test function `ψ` with
compact support. This is the correct notion for sequences that are only locally
square-integrable (a globally `L²` pairing need not even be defined for them): every
divergence-structure test that arises from a compactly supported smooth weight is of
this compactly-supported form, so the null-Lagrangian cluster below runs on it. -/
def TendstoWeaklyL2Loc (hₙ : ℕ → ℂ → ℂ) (h : ℂ → ℂ) : Prop :=
  ∀ ψ : ℂ → ℂ, MemLp ψ 2 volume → HasCompactSupport ψ →
    Filter.Tendsto (fun n => ∫ z, hₙ n z * ψ z) Filter.atTop (nhds (∫ z, h z * ψ z))

/-- Global weak `L²` convergence implies the compactly-supported-test form. -/
theorem TendstoWeaklyL2.tendstoWeaklyL2Loc {hₙ : ℕ → ℂ → ℂ} {h : ℂ → ℂ}
    (hw : TendstoWeaklyL2 hₙ h) : TendstoWeaklyL2Loc hₙ h :=
  fun ψ hψ _ => hw ψ hψ

/-- Local weak `L²` convergence passes to subsequences. -/
theorem TendstoWeaklyL2Loc.comp_strictMono {hₙ : ℕ → ℂ → ℂ} {h : ℂ → ℂ}
    (hw : TendstoWeaklyL2Loc hₙ h) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoWeaklyL2Loc (fun k => hₙ (φ k)) h :=
  fun ψ hψ hcs => (hw ψ hψ hcs).comp hφ.tendsto_atTop

/-- The real determinant of the differential in the two coordinate partial
derivatives: `det (Df) = (∂ₓ(Re f))(∂ᵧ(Im f)) − (∂ᵧ(Re f))(∂ₓ(Im f))`. Equivalently,
in terms of the complex partials `∂ₓf`, `∂ᵧf` this is
`(∂ₓf).re·(∂ᵧf).im − (∂ᵧf).re·(∂ₓf).im`. -/
theorem det_fderiv_eq_partials (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = (partialX f z).re * (partialY f z).im
      - (partialY f z).re * (partialX f z).im := by
  set A : ℂ →L[ℝ] ℂ := fderiv ℝ f z with hA
  have key : ∀ M : ℂ →ₗ[ℝ] ℂ, LinearMap.det M
      = (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI M).det := fun M =>
    (LinearMap.det_toMatrix Complex.basisOneI M).symm
  have hdet : A.det = (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re := by
    rw [ContinuousLinearMap.det, key]
    have hb0 : (Complex.basisOneI : Module.Basis (Fin 2) ℝ ℂ) 0 = (1 : ℂ) := by
      simp [Complex.coe_basisOneI]
    have hb1 : (Complex.basisOneI : Module.Basis (Fin 2) ℝ ℂ) 1 = Complex.I := by
      simp [Complex.coe_basisOneI]
    have c00 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        (↑A : ℂ →ₗ[ℝ] ℂ)) 0 0 = (A 1).re := by
      rw [LinearMap.toMatrix_apply, hb0, Complex.coe_basisOneI_repr]
      rfl
    have c10 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        (↑A : ℂ →ₗ[ℝ] ℂ)) 1 0 = (A 1).im := by
      rw [LinearMap.toMatrix_apply, hb0, Complex.coe_basisOneI_repr]
      rfl
    have c01 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        (↑A : ℂ →ₗ[ℝ] ℂ)) 0 1 = (A Complex.I).re := by
      rw [LinearMap.toMatrix_apply, hb1, Complex.coe_basisOneI_repr]
      rfl
    have c11 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        (↑A : ℂ →ₗ[ℝ] ℂ)) 1 1 = (A Complex.I).im := by
      rw [LinearMap.toMatrix_apply, hb1, Complex.coe_basisOneI_repr]
      rfl
    have h0 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        (↑A : ℂ →ₗ[ℝ] ℂ))
        = !![(A 1).re, (A Complex.I).re; (A 1).im, (A Complex.I).im] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
          Matrix.cons_val_fin_one] <;>
        first | exact c00 | exact c01 | exact c10 | exact c11
    rw [h0, Matrix.det_fin_two_of]; ring
  have hx : partialX f z = A 1 := by rw [partialX_def, hA]
  have hy : partialY f z = A Complex.I := by rw [partialY_def, hA]
  rw [hx, hy, hdet]; ring

/-- **Null-Lagrangian integration-by-parts identity, `C²` case.** For a
twice–continuously-differentiable `f : ℂ → ℂ` and a smooth compactly supported real
test function `φ`, the Jacobian determinant integrates by parts to a first-order
expression against `Re f`:
`∫ (J f)·φ = ∫ (Re f)·(∂ₓ(Im f)·∂ᵧφ − ∂ᵧ(Im f)·∂ₓφ)`.

The `C²` hypothesis is used exactly to cancel the mixed second partials
`∂ᵧ∂ₓ(Im f) = ∂ₓ∂ᵧ(Im f)` (Clairaut / `second_derivative_symmetric`). -/
theorem integral_jacobian_smul_eq (hf : ContDiff ℝ 2 f)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ z, (fderiv ℝ f z).det * φ z
      = ∫ z, (f z).re * ((partialX f z).im * (fderiv ℝ φ z) Complex.I
          - (partialY f z).im * (fderiv ℝ φ z) 1) := by
  -- Real components of `f`; both are `C²`.
  set u : ℂ → ℝ := fun z => (f z).re with hu_def
  set p : ℂ → ℝ := fun z => (f z).im with hp_def
  have hu_c2 : ContDiff ℝ 2 u := by
    rw [hu_def]
    have := Complex.reCLM.contDiff.comp hf
    simpa [Function.comp] using! this
  have hp_c2 : ContDiff ℝ 2 p := by
    rw [hp_def]
    have := Complex.imCLM.contDiff.comp hf
    simpa [Function.comp] using! this
  have hu_diff : Differentiable ℝ u := hu_c2.differentiable (by norm_num)
  have hp_diff : Differentiable ℝ p := hp_c2.differentiable (by norm_num)
  -- `fderiv ℝ p` is `C¹`, hence differentiable.
  have hfp_c1 : ContDiff ℝ 1 (fderiv ℝ p) := hp_c2.fderiv_right (by norm_num)
  have hfp_diff : Differentiable ℝ (fderiv ℝ p) := hfp_c1.differentiable (by norm_num)
  -- The two first partials of `p`, with their smoothness.
  set px : ℂ → ℝ := fun z => (fderiv ℝ p z) 1 with hpx_def
  set py : ℂ → ℝ := fun z => (fderiv ℝ p z) Complex.I with hpy_def
  have hpx_c1 : ContDiff ℝ 1 px := by
    rw [hpx_def]; exact hfp_c1.clm_apply contDiff_const
  have hpy_c1 : ContDiff ℝ 1 py := by
    rw [hpy_def]; exact hfp_c1.clm_apply contDiff_const
  have hpx_diff : Differentiable ℝ px := by
    rw [hpx_def]; exact fun z => (hfp_diff z).clm_apply (differentiableAt_const _)
  have hpy_diff : Differentiable ℝ py := by
    rw [hpy_def]; exact fun z => (hfp_diff z).clm_apply (differentiableAt_const _)
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hu_c1 : ContDiff ℝ 1 u := hu_c2.of_le (by norm_num)
  -- Bridge: directional partials of `u`, `p` are the components of those of `f`.
  have hbridge_re : ∀ (z w : ℂ), (fderiv ℝ u z) w = ((fderiv ℝ f z) w).re := by
    intro z w
    have hfd : HasFDerivAt f (fderiv ℝ f z) z := (hf.differentiable (by norm_num) z).hasFDerivAt
    have hcomp : HasFDerivAt u (Complex.reCLM.comp (fderiv ℝ f z)) z := by
      rw [hu_def]
      have := (Complex.reCLM.hasFDerivAt (x := f z)).comp z hfd
      simpa [Function.comp] using! this
    rw [hcomp.fderiv]
    simp [ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  have hbridge_im : ∀ (z w : ℂ), (fderiv ℝ p z) w = ((fderiv ℝ f z) w).im := by
    intro z w
    have hfd : HasFDerivAt f (fderiv ℝ f z) z := (hf.differentiable (by norm_num) z).hasFDerivAt
    have hcomp : HasFDerivAt p (Complex.imCLM.comp (fderiv ℝ f z)) z := by
      rw [hp_def]
      have := (Complex.imCLM.hasFDerivAt (x := f z)).comp z hfd
      simpa [Function.comp] using! this
    rw [hcomp.fderiv]
    simp [ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
  -- Differentiating the evaluation of `fderiv ℝ p` at a constant direction.
  have hclm_apply : ∀ (c d z : ℂ),
      (fderiv ℝ (fun w => (fderiv ℝ p w) c) z) d = ((fderiv ℝ (fderiv ℝ p) z) d) c := by
    intro c d z
    have hc : HasFDerivAt (fderiv ℝ p) (fderiv ℝ (fderiv ℝ p) z) z := (hfp_diff z).hasFDerivAt
    have hcst : HasFDerivAt (fun _ : ℂ => c) (0 : ℂ →L[ℝ] ℂ) z := hasFDerivAt_const c z
    rw [(hc.clm_apply hcst).fderiv]
    simp
  -- A coordinate partial of a compactly supported `C¹` real function integrates to `0`.
  have hvanish : ∀ (G : ℂ → ℝ) (w : ℂ), ContDiff ℝ 1 G → HasCompactSupport G →
      ∫ z, (fderiv ℝ G z) w = 0 := by
    intro G w hG hGc
    set cf : ℂ → ℝ := fun _ => (1 : ℝ) with hcf
    have hGcont : Continuous G := hG.continuous
    have hdcont : Continuous (fun z => (fderiv ℝ G z) w) :=
      (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hdcs : HasCompactSupport (fun z => (fderiv ℝ G z) w) :=
      HasCompactSupport.fderiv_apply ℝ hGc w
    have h1 : Integrable (fun z => (fderiv ℝ cf z) w • G z) volume := by
      have he : (fun z => (fderiv ℝ cf z) w • G z) = fun _ => (0 : ℝ) := by
        funext z; simp [hcf]
      rw [he]; exact integrable_zero _ _ _
    have h2 : Integrable (fun z => cf z • (fderiv ℝ G z) w) volume := by
      have he : (fun z => cf z • (fderiv ℝ G z) w) = fun z => (fderiv ℝ G z) w := by
        funext z; simp [hcf]
      rw [he]; exact hdcont.integrable_of_hasCompactSupport hdcs
    have h3 : Integrable (fun z => cf z • G z) volume := by
      have he : (fun z => cf z • G z) = G := by funext z; simp [hcf]
      rw [he]; exact hGcont.integrable_of_hasCompactSupport hGc
    have hdf1 : ∀ x ∈ tsupport G, DifferentiableAt ℝ cf x :=
      fun x _ => (differentiable_const (1 : ℝ)).differentiableAt
    have hdf2 : ∀ x ∈ tsupport cf, DifferentiableAt ℝ G x :=
      fun x _ => (hG.differentiable (by norm_num)).differentiableAt
    have L := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h1 h2 h3 hdf1 hdf2
    have hrw1 : (fun z => cf z • (fderiv ℝ G z) w) = fun z => (fderiv ℝ G z) w := by
      funext z; simp [hcf]
    have hrw2 : (fun z => (fderiv ℝ cf z) w • G z) = fun _ => (0 : ℝ) := by
      funext z; simp [hcf]
    rw [hrw1, hrw2] at L
    simpa using L
  -- The two divergence fluxes: `P` is differentiated in `x`, `Q` in `y`.
  set P : ℂ → ℝ := fun z => u z * py z * φ z with hP_def
  set Q : ℂ → ℝ := fun z => u z * px z * φ z with hQ_def
  have hP_c1 : ContDiff ℝ 1 P := by
    rw [hP_def]; exact (hu_c1.mul hpy_c1).mul hφ_c1
  have hQ_c1 : ContDiff ℝ 1 Q := by
    rw [hQ_def]; exact (hu_c1.mul hpx_c1).mul hφ_c1
  have hP_cs : HasCompactSupport P := by
    rw [hP_def]; exact hφc.mul_left
  have hQ_cs : HasCompactSupport Q := by
    rw [hQ_def]; exact hφc.mul_left
  -- Product rule for a triple product, evaluated at a direction `v`.
  have htriple : ∀ (a b c : ℂ → ℝ) (z v : ℂ), DifferentiableAt ℝ a z → DifferentiableAt ℝ b z →
      DifferentiableAt ℝ c z →
      (fderiv ℝ (fun z => a z * b z * c z) z) v
        = (fderiv ℝ a z) v * b z * c z + a z * (fderiv ℝ b z) v * c z
          + a z * b z * (fderiv ℝ c z) v := by
    intro a b c z v ha hb hc
    have hab : DifferentiableAt ℝ (fun z => a z * b z) z := ha.mul hb
    rw [show (fun z => a z * b z * c z) = (fun z => a z * b z) * c from rfl]
    rw [fderiv_mul hab hc]
    rw [show (fun z => a z * b z) = a * b from rfl, fderiv_mul ha hb]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  -- Pointwise divergence identity: the second derivatives of `p` cancel by Clairaut.
  have hpt : ∀ z, ((fderiv ℝ u z) 1 * py z - (fderiv ℝ u z) Complex.I * px z) * φ z
      = ((fderiv ℝ P z) 1 - (fderiv ℝ Q z) Complex.I)
        + u z * (px z * (fderiv ℝ φ z) Complex.I - py z * (fderiv ℝ φ z) 1) := by
    intro z
    have hdP := htriple u py φ z 1 (hu_diff z) (hpy_diff z) (hφ_diff z)
    have hdQ := htriple u px φ z Complex.I (hu_diff z) (hpx_diff z) (hφ_diff z)
    rw [hP_def, hQ_def, hdP, hdQ]
    have hmix1 : (fderiv ℝ py z) 1 = ((fderiv ℝ (fderiv ℝ p) z) 1) Complex.I := by
      rw [hpy_def]; exact hclm_apply Complex.I 1 z
    have hmix2 : (fderiv ℝ px z) Complex.I = ((fderiv ℝ (fderiv ℝ p) z) Complex.I) 1 := by
      rw [hpx_def]; exact hclm_apply 1 Complex.I z
    have hclairaut : ((fderiv ℝ (fderiv ℝ p) z) 1) Complex.I
        = ((fderiv ℝ (fderiv ℝ p) z) Complex.I) 1 := by
      have hff : ∀ y, HasFDerivAt p (fderiv ℝ p y) y := fun y => (hp_diff y).hasFDerivAt
      have hff' : HasFDerivAt (fderiv ℝ p) (fderiv ℝ (fderiv ℝ p) z) z :=
        (hfp_diff z).hasFDerivAt
      exact second_derivative_symmetric hff hff' 1 Complex.I
    rw [hmix1, hmix2, hclairaut]
    ring
  -- The determinant integrand in terms of the real partials.
  have hdet_eq : ∀ z, (fderiv ℝ f z).det * φ z
      = ((fderiv ℝ u z) 1 * py z - (fderiv ℝ u z) Complex.I * px z) * φ z := by
    intro z
    rw [det_fderiv_eq_partials f z]
    have h1 : (partialX f z).re = (fderiv ℝ u z) 1 := by
      simp only [partialX_def]; exact (hbridge_re z 1).symm
    have h2 : (partialY f z).im = py z := by
      simp only [partialY_def, hpy_def]; exact (hbridge_im z Complex.I).symm
    have h3 : (partialY f z).re = (fderiv ℝ u z) Complex.I := by
      simp only [partialY_def]; exact (hbridge_re z Complex.I).symm
    have h4 : (partialX f z).im = px z := by
      simp only [partialX_def, hpx_def]; exact (hbridge_im z 1).symm
    rw [h1, h2, h3, h4]
  -- The target right-hand integrand in terms of the real partials.
  have hrhs_eq : ∀ z, (f z).re * ((partialX f z).im * (fderiv ℝ φ z) Complex.I
        - (partialY f z).im * (fderiv ℝ φ z) 1)
      = u z * (px z * (fderiv ℝ φ z) Complex.I - py z * (fderiv ℝ φ z) 1) := by
    intro z
    have h4 : (partialX f z).im = px z := by
      simp only [partialX_def, hpx_def]; exact (hbridge_im z 1).symm
    have h2 : (partialY f z).im = py z := by
      simp only [partialY_def, hpy_def]; exact (hbridge_im z Complex.I).symm
    rw [h4, h2, hu_def]
  -- Integrability of the flux divergence and of the first-order remainder.
  have hintP : Integrable (fun z => (fderiv ℝ P z) 1) volume := by
    have hcP : Continuous (fun z => (fderiv ℝ P z) 1) :=
      (hP_c1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact hcP.integrable_of_hasCompactSupport (HasCompactSupport.fderiv_apply ℝ hP_cs 1)
  have hintQ : Integrable (fun z => (fderiv ℝ Q z) Complex.I) volume := by
    have hcQ : Continuous (fun z => (fderiv ℝ Q z) Complex.I) :=
      (hQ_c1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact hcQ.integrable_of_hasCompactSupport (HasCompactSupport.fderiv_apply ℝ hQ_cs Complex.I)
  have hintR : Integrable (fun z =>
      u z * (px z * (fderiv ℝ φ z) Complex.I - py z * (fderiv ℝ φ z) 1)) volume := by
    have hcφI : Continuous (fun z => (fderiv ℝ φ z) Complex.I) :=
      (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hcφ1 : Continuous (fun z => (fderiv ℝ φ z) 1) :=
      (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hcont : Continuous (fun z =>
        u z * (px z * (fderiv ℝ φ z) Complex.I - py z * (fderiv ℝ φ z) 1)) :=
      hu_c2.continuous.mul ((hpx_c1.continuous.mul hcφI).sub (hpy_c1.continuous.mul hcφ1))
    have hcs : HasCompactSupport (fun z =>
        u z * (px z * (fderiv ℝ φ z) Complex.I - py z * (fderiv ℝ φ z) 1)) := by
      have hsI : HasCompactSupport (fun z => px z * (fderiv ℝ φ z) Complex.I) :=
        (HasCompactSupport.fderiv_apply ℝ hφc Complex.I).mul_left
      have hs1 : HasCompactSupport (fun z => py z * (fderiv ℝ φ z) 1) :=
        (HasCompactSupport.fderiv_apply ℝ hφc 1).mul_left
      have hsub : HasCompactSupport (fun z =>
          px z * (fderiv ℝ φ z) Complex.I - py z * (fderiv ℝ φ z) 1) := by
        simpa [sub_eq_add_neg] using! hsI.add hs1.neg
      exact hsub.mul_left
    exact hcont.integrable_of_hasCompactSupport hcs
  -- Assemble: integrate the pointwise identity; the flux terms vanish.
  calc ∫ z, (fderiv ℝ f z).det * φ z
      = ∫ z, (((fderiv ℝ P z) 1 - (fderiv ℝ Q z) Complex.I)
          + u z * (px z * (fderiv ℝ φ z) Complex.I - py z * (fderiv ℝ φ z) 1)) := by
        apply integral_congr_ae
        filter_upwards with z
        rw [hdet_eq z, hpt z]
    _ = (∫ z, ((fderiv ℝ P z) 1 - (fderiv ℝ Q z) Complex.I))
          + ∫ z, u z * (px z * (fderiv ℝ φ z) Complex.I - py z * (fderiv ℝ φ z) 1) :=
        integral_add (hintP.sub hintQ) hintR
    _ = ∫ z, u z * (px z * (fderiv ℝ φ z) Complex.I - py z * (fderiv ℝ φ z) 1) := by
        have hsplit : (∫ z, ((fderiv ℝ P z) 1 - (fderiv ℝ Q z) Complex.I))
            = (∫ z, (fderiv ℝ P z) 1) - ∫ z, (fderiv ℝ Q z) Complex.I :=
          integral_sub hintP hintQ
        rw [hsplit, hvanish P 1 hP_c1 hP_cs, hvanish Q Complex.I hQ_c1 hQ_cs]
        simp
    _ = ∫ z, (f z).re * ((partialX f z).im * (fderiv ℝ φ z) Complex.I
          - (partialY f z).im * (fderiv ℝ φ z) 1) := by
        apply integral_congr_ae
        filter_upwards with z
        exact (hrhs_eq z).symm
private lemma eLpNorm_product_le_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    eLpNorm (u * v) 1 μ ≤ eLpNorm u 2 μ * eLpNorm v 2 μ := by
  have : ENNReal.HolderTriple 2 2 1 := ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩
  exact eLpNorm_smul_le_mul_eLpNorm hu hv

private lemma tendsto_weighted_integral_product {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {w : α → ℝ} (hw : MemLp w ∞ (μ.restrict s))
    (hwzero : ∀ z ∉ s, w z = 0) {f g : α → ℝ} {F G : ℕ → α → ℝ}
    (hf : MemLp f 2 (μ.restrict s)) (hg : MemLp g 2 (μ.restrict s))
    (hF : ∀ n, MemLp (F n) 2 (μ.restrict s)) (hG : ∀ n, MemLp (G n) 2 (μ.restrict s))
    (hfconv : Filter.Tendsto (fun n => eLpNorm (F n - f) 2 (μ.restrict s)) Filter.atTop (nhds 0))
    (hgconv : Filter.Tendsto (fun n => eLpNorm (G n - g) 2 (μ.restrict s)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ∫ z, F n z * G n z * w z ∂μ) Filter.atTop
      (nhds (∫ z, f z * g z * w z ∂μ)) := by
  have : ENNReal.HolderTriple 2 2 1 := ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩
  let ν := μ.restrict s
  have restrict_integral (a b : α → ℝ) :
      (∫ z, a z * b z * w z ∂μ) = ∫ z, w z * (a z * b z) ∂ν := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ s
    · simp only [Set.indicator_of_mem hz, mul_comm (w z)]
    · simp only [Set.indicator_of_notMem hz, hwzero z hz, mul_zero]
  simp only [restrict_integral]
  refine tendsto_integral_of_L1' (w * (f * g))
    (Filter.Eventually.of_forall fun n =>
      memLp_one_iff_integrable.1 (hw.smul (r := 1) ((hF n).mul (r := 1) (hG n)))) ?_
  have hGbound : ∀ᶠ n in Filter.atTop, eLpNorm (G n) 2 ν ≤ 1 + eLpNorm g 2 ν := by
    filter_upwards [hgconv.eventually (eventually_le_nhds (by norm_num : (0 : ℝ≥0∞) < 1))]
      with n hn
    calc eLpNorm (G n) 2 ν = eLpNorm ((G n - g) + g) 2 ν := by rw [sub_add_cancel]
      _ ≤ eLpNorm (G n - g) 2 ν + eLpNorm g 2 ν := eLpNorm_add_le (by norm_num)
      _ ≤ _ := add_le_add hn le_rfl
  have hprod : Filter.Tendsto (fun n => eLpNorm (F n * G n - f * g) 1 ν) Filter.atTop (nhds 0) := by
    have hbound : ∀ᶠ n in Filter.atTop, eLpNorm (F n * G n - f * g) 1 ν ≤
        eLpNorm (F n - f) 2 ν * (1 + eLpNorm g 2 ν) +
          eLpNorm f 2 ν * eLpNorm (G n - g) 2 ν := by
      filter_upwards [hGbound] with n hn
      rw [show F n * G n - f * g = (F n - f) * G n + f * (G n - g) by ring]
      exact (eLpNorm_add_le le_rfl).trans (add_le_add
        ((eLpNorm_product_le_l2 ((hF n).sub hf).aestronglyMeasurable
          (hG n).aestronglyMeasurable).trans (mul_le_mul' le_rfl hn))
        (eLpNorm_product_le_l2 hf.aestronglyMeasurable ((hG n).sub hg).aestronglyMeasurable))
    have hfinite : 1 + eLpNorm g 2 ν ≠ (⊤ : ℝ≥0∞) :=
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hg.eLpNorm_lt_top⟩).ne
    have hlim := (ENNReal.Tendsto.mul_const hfconv (Or.inr hfinite)).add
      (ENNReal.Tendsto.const_mul hgconv (Or.inr hf.eLpNorm_lt_top.ne))
    simp only [zero_mul, mul_zero, add_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ => zero_le) hbound
  have hwlim := ENNReal.Tendsto.const_mul hprod (Or.inr hw.eLpNorm_lt_top.ne)
  rw [mul_zero] at hwlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hwlim
    (Filter.Eventually.of_forall fun _ => zero_le) (Filter.Eventually.of_forall fun n => ?_)
  change eLpNorm (w * (F n * G n) - w * (f * g)) 1 ν ≤ _
  rw [← mul_sub]
  exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 1 hw.aestronglyMeasurable

private lemma integrable_weighted_product {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {w a b : α → ℝ} (hw : MemLp w ∞ (μ.restrict s))
    (hwzero : ∀ z ∉ s, w z = 0) (ha : MemLp a 2 (μ.restrict s))
    (hb : MemLp b 2 (μ.restrict s)) : Integrable (fun z => a z * b z * w z) μ := by
  have : ENNReal.HolderTriple 2 2 1 := ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩
  have hi : Integrable (w * (a * b)) (μ.restrict s) :=
    memLp_one_iff_integrable.1 (hw.smul (r := 1) (ha.mul (r := 1) hb))
  have h := (integrable_indicator_iff hs).2 hi
  convert h using 1
  funext z
  by_cases hz : z ∈ s
  · simp only [Set.indicator_of_mem hz, Pi.mul_apply, mul_comm (w z)]
  · simp only [Set.indicator_of_notMem hz, hwzero z hz, mul_zero]

private lemma memLp_two_restrict_of_continuous {K : Set ℂ} (hK : IsCompact K)
    {f : ℂ → ℂ} (hf : Continuous f) : MemLp f 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable.restrict C ?_
  rw [ae_restrict_iff' hK.isClosed.measurableSet]
  exact ae_of_all _ hC

private lemma eLpNorm_projected_sub_le {μ : Measure ℂ} (P : ℂ →L[ℝ] ℝ)
    (hP : ∀ z, ‖P z‖ ≤ ‖z‖) {a b : ℂ → ℂ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    eLpNorm ((P ∘ a) - (P ∘ b)) 2 μ ≤ eLpNorm (a - b) 2 μ := by
  refine eLpNorm_mono
    ((P.continuous.comp_aestronglyMeasurable ha).sub
      (P.continuous.comp_aestronglyMeasurable hb)) fun z => ?_
  change ‖P (a z) - P (b z)‖ ≤ ‖a z - b z‖
  rw [← map_sub]
  exact hP _

private lemma tendsto_projected_sub_eLpNorm {μ : Measure ℂ} (P : ℂ →L[ℝ] ℝ)
    (hP : ∀ z, ‖P z‖ ≤ ‖z‖) {a : ℂ → ℂ} {A : ℕ → ℂ → ℂ}
    (ha : AEStronglyMeasurable a μ) (hA : ∀ n, AEStronglyMeasurable (A n) μ)
    (hconv : Filter.Tendsto (fun n => eLpNorm (A n - a) 2 μ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => eLpNorm ((P ∘ A n) - (P ∘ a)) 2 μ) Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
    (fun _ => zero_le) (fun n => eLpNorm_projected_sub_le P hP (hA n) ha)
private lemma tendsto_mollification_sub_eLpNorm_on_compact {K : Set ℂ} (hKc : IsCompact K)
    (φb : ℕ → ContDiffBump (0 : ℂ))
    (hrout : Filter.Tendsto (fun n => (φb n).rOut) Filter.atTop (nhds 0))
    {h : ℂ → ℂ} (hLp : MemLpLocOn h 2 Set.univ) :
    Filter.Tendsto (fun n => eLpNorm
      (convolution ((φb n).normed volume) h (ContinuousLinearMap.lsmul ℝ ℝ) volume - h)
      2 (volume.restrict K)) Filter.atTop (nhds 0) := by
  classical
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  obtain ⟨R, hKR⟩ := hKc.isBounded.subset_ball (0 : ℂ)
  have hK2 : K ⊆ Metric.ball (0 : ℂ) (R + 2) :=
    hKR.trans (Metric.ball_subset_ball (by linarith))
  set ρ : ℕ → ℂ → ℝ := fun n => (φb n).normed volume with hρ_def
  -- Truncation of a locally-`L²` function to a global `L²` function.
  have htrunc : ∀ {h : ℂ → ℂ}, MemLpLocOn h 2 Set.univ →
      MemLp ((Metric.ball (0 : ℂ) (R + 2)).indicator h) 2 volume := by
    intro h hh
    rw [memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet]
    exact (hh (Metric.closedBall 0 (R + 2)) (Set.subset_univ _)
      (isCompact_closedBall _ _)).mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
  -- Convolution on `K` only sees the truncation once the bump radius is `≤ 1`.
  have hconv_trunc : ∀ (h : ℂ → ℂ), ∀ n, (φb n).rOut ≤ 1 → ∀ z ∈ K,
      convolution (ρ n) h (ContinuousLinearMap.lsmul ℝ ℝ) volume z
        = convolution (ρ n) ((Metric.ball (0 : ℂ) (R + 2)).indicator h)
            (ContinuousLinearMap.lsmul ℝ ℝ) volume z := by
    intro h n hr1 z hz
    rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    by_cases ht : ρ n t = 0
    · simp [ht]
    · have htsupp : t ∈ Function.support (ρ n) := ht
      simp only [hρ_def] at htsupp
      rw [(φb n).support_normed_eq] at htsupp
      rw [Metric.mem_ball, dist_zero_right] at htsupp
      have hzR : ‖z‖ < R := by
        have := hKR hz
        rwa [Metric.mem_ball, dist_zero_right] at this
      have hmem : z - t ∈ Metric.ball (0 : ℂ) (R + 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        have ht1 : ‖t‖ < 1 := lt_of_lt_of_le htsupp hr1
        calc ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le _ _
          _ < R + 2 := by linarith
      rw [Set.indicator_of_mem hmem]
  let hT := (Metric.ball (0 : ℂ) (R + 2)).indicator h
  have hT2 : MemLp hT 2 volume := htrunc hLp
  have hconv := eLpNorm_convolution_normed_sub_tendsto_zero hT2 φb hrout
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv
    (Filter.Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hrout.eventually (eventually_le_nhds one_pos)] with n hn
  have heq : (convolution (ρ n) h (ContinuousLinearMap.lsmul ℝ ℝ) volume - h) =ᵐ[volume.restrict K]
      (convolution (ρ n) hT (ContinuousLinearMap.lsmul ℝ ℝ) volume - hT) := by
    filter_upwards [ae_restrict_mem hKm] with z hz
    change convolution (ρ n) h (ContinuousLinearMap.lsmul ℝ ℝ) volume z - h z =
      convolution (ρ n) hT (ContinuousLinearMap.lsmul ℝ ℝ) volume z - hT z
    rw [hconv_trunc h n hn z hz]
    change _ - h z = _ - (Metric.ball (0 : ℂ) (R + 2)).indicator h z
    rw [Set.indicator_of_mem (hK2 hz)]
  rw [eLpNorm_congr_ae heq]
  exact eLpNorm_restrict_le _ _ _ _

/-- **Null-Lagrangian identity, `W^{1,2}` case.** For a continuous `W^{1,2}_loc`
map `f` with weak partial derivatives `gx` (direction `1`) and `gy` (direction `I`),
both locally `L²`, the weak Jacobian integrates by parts against a smooth compactly
supported real test function `φ`:
`∫ (jacobianWeak gx gy)·φ = ∫ (Re f)·((Im gx)·∂ᵧφ − (Im gy)·∂ₓφ)`.

Obtained from `integral_jacobian_smul_eq` by mollification: the mollifications `fε` are
`C^∞`, converge locally uniformly to `f`, and their differentials converge to `(gx, gy)`
in `L²_loc`; the quadratic left-hand side and the bilinear right-hand side both pass to
the limit. -/
theorem integral_jacobianWeak_smul_eq (hfcont : Continuous f)
    (_hdiff : ∀ᵐ z, DifferentiableAt ℝ f z) (_hW12 : MemW12loc f)
    {gx gy : ℂ → ℂ} (hg : HasWeakGradient gx gy f Set.univ)
    (hgx : MemLpLocOn gx 2 Set.univ) (hgy : MemLpLocOn gy 2 Set.univ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ z, jacobianWeak gx gy z * φ z
      = ∫ z, (f z).re * ((gx z).im * (fderiv ℝ φ z) Complex.I
          - (gy z).im * (fderiv ℝ φ z) 1) := by
  classical
  -- The support of the test function and an enclosing ball.
  set K : Set ℂ := tsupport φ with hK_def
  have hKc : IsCompact K := hφc
  have hKm : MeasurableSet K := (isClosed_tsupport φ).measurableSet
  -- Local integrability of `f`, `gx`, `gy`.
  have hfLI : LocallyIntegrable f := hfcont.locallyIntegrable
  have memLpLoc_to_loc : ∀ {g : ℂ → ℂ}, MemLpLocOn g 2 Set.univ → LocallyIntegrable g := by
    intro g hgl
    rw [← locallyIntegrableOn_univ, locallyIntegrableOn_univ, locallyIntegrable_iff]
    intro k hk
    have : IsFiniteMeasure (volume.restrict k) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
    exact memLp_one_iff_integrable.mp
      ((hgl k (Set.subset_univ _) hk).mono_exponent (by norm_num))
  have hgxLI : LocallyIntegrable gx := memLpLoc_to_loc hgx
  have hgyLI : LocallyIntegrable gy := memLpLoc_to_loc hgy
  have hfLp : MemLpLocOn f 2 Set.univ := fun _ _ hK => memLp_two_restrict_of_continuous hK hfcont
  -- The mollifier sequence, with outer radius tending to `0`.
  set φb : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨((n : ℝ) + 2)⁻¹, 2 * ((n : ℝ) + 2)⁻¹, by positivity, by
      have h2 : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      linarith⟩ with hφb_def
  have hrout : Filter.Tendsto (fun n => (φb n).rOut) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    have h3 := h1.inv_tendsto_atTop.const_mul (2 : ℝ)
    have he : (fun n => (φb n).rOut) = fun n : ℕ => 2 * ((n : ℝ) + 2)⁻¹ := rfl
    rw [he]
    simpa using h3
  set ρ : ℕ → ℂ → ℝ := fun n => (φb n).normed volume with hρ_def
  have hρsm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρ n) := fun n =>
    (φb n).contDiff_normed (n := ⊤)
  have hρcs : ∀ n, HasCompactSupport (ρ n) := fun n => (φb n).hasCompactSupport_normed
  -- Smoothness and continuity of the mollifications.
  have hFC2 : ∀ n, ContDiff ℝ 2
      (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume) := fun n => by
    have := HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hρcs n) ((φb n).contDiff_normed (n := 2)) hfLI
    exact_mod_cast this
  have hXc : ∀ n, Continuous
      (convolution (ρ n) gx (ContinuousLinearMap.lsmul ℝ ℝ) volume) := fun n =>
    HasCompactSupport.continuous_convolution_left _ (hρcs n)
      ((φb n).contDiff_normed (n := 0)).continuous hgxLI
  have hYc : ∀ n, Continuous
      (convolution (ρ n) gy (ContinuousLinearMap.lsmul ℝ ℝ) volume) := fun n =>
    HasCompactSupport.continuous_convolution_left _ (hρcs n)
      ((φb n).contDiff_normed (n := 0)).continuous hgyLI
  have hFc : ∀ n, Continuous
      (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume) := fun n =>
    (hFC2 n).continuous
  -- The two partial derivatives of the mollification are the mollified weak partials.
  have hpx : ∀ n z, partialX (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume) z
      = convolution (ρ n) gx (ContinuousLinearMap.lsmul ℝ ℝ) volume z := fun n z => by
    rw [partialX_def]
    exact fderiv_convolution_normed_apply_eq hg.1 hfLI hgxLI (hρsm n) (hρcs n) z
  have hpy : ∀ n z, partialY (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume) z
      = convolution (ρ n) gy (ContinuousLinearMap.lsmul ℝ ℝ) volume z := fun n z => by
    rw [partialY_def]
    exact fderiv_convolution_normed_apply_eq hg.2 hfLI hgyLI (hρsm n) (hρcs n) z
  -- The `C²` identity applied to each mollification, rewritten through the identified partials.
  have hJ1 : ∀ n, ∫ z, (fderiv ℝ (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ)
        volume) z).det * φ z
      = ∫ z, (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume z).re
          * ((partialX (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume) z).im
              * (fderiv ℝ φ z) Complex.I
            - (partialY (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume) z).im
              * (fderiv ℝ φ z) 1) := fun n =>
    integral_jacobian_smul_eq (hFC2 n) hφ hφc
  have hAB : ∀ n, ∫ z, jacobianWeak
        (convolution (ρ n) gx (ContinuousLinearMap.lsmul ℝ ℝ) volume)
        (convolution (ρ n) gy (ContinuousLinearMap.lsmul ℝ ℝ) volume) z * φ z
      = ∫ z, (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume z).re
          * ((convolution (ρ n) gx (ContinuousLinearMap.lsmul ℝ ℝ) volume z).im
              * (fderiv ℝ φ z) Complex.I
            - (convolution (ρ n) gy (ContinuousLinearMap.lsmul ℝ ℝ) volume z).im
              * (fderiv ℝ φ z) 1) := by
    intro n
    have h1 : (fun z => jacobianWeak
          (convolution (ρ n) gx (ContinuousLinearMap.lsmul ℝ ℝ) volume)
          (convolution (ρ n) gy (ContinuousLinearMap.lsmul ℝ ℝ) volume) z * φ z)
        = fun z => (fderiv ℝ (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ)
            volume) z).det * φ z := by
      funext z
      rw [det_fderiv_eq_partials (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ)
        volume) z, hpx n z, hpy n z, jacobianWeak_def]
    have h2 : (fun z => (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume z).re
          * ((partialX (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume) z).im
              * (fderiv ℝ φ z) Complex.I
            - (partialY (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume) z).im
              * (fderiv ℝ φ z) 1))
        = fun z => (convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume z).re
          * ((convolution (ρ n) gx (ContinuousLinearMap.lsmul ℝ ℝ) volume z).im
              * (fderiv ℝ φ z) Complex.I
            - (convolution (ρ n) gy (ContinuousLinearMap.lsmul ℝ ℝ) volume z).im
              * (fderiv ℝ φ z) 1) := by
      funext z; rw [hpx n z, hpy n z]
    rw [h1, hJ1 n, h2]
  let smooth (u : ℂ → ℂ) (n : ℕ) :=
    convolution (ρ n) u (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hweight (w : ℂ → ℝ) (hc : Continuous w) (hs : HasCompactSupport w) :
      MemLp w ∞ (volume.restrict K) := by
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
    exact memLp_top_of_bound hc.aestronglyMeasurable C (ae_of_all _ hC)
  have hφzero : ∀ z ∉ K, φ z = 0 := fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have hφLp := hweight φ hφ.continuous hφc
  let dφ (v : ℂ) (z : ℂ) := (fderiv ℝ φ z) v
  have hdφLp (v : ℂ) : MemLp (dφ v) ∞ (volume.restrict K) :=
    hweight _ ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      (HasCompactSupport.fderiv_apply ℝ hφc v)
  have hdφzero (v : ℂ) : ∀ z ∉ K, dφ v z = 0 := by
    intro z hz
    change (fderiv ℝ φ z) v = 0
    rw [fderiv_of_notMem_tsupport ℝ hz, zero_apply]
  have hre (z : ℂ) : ‖Complex.reCLM z‖ ≤ ‖z‖ := Complex.abs_re_le_norm z
  have him (z : ℂ) : ‖Complex.imCLM z‖ ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hL2 (u : ℂ → ℂ) (hu : MemLpLocOn u 2 Set.univ) :
      MemLp u 2 (volume.restrict K) :=
    hu K (Set.subset_univ K) hKc
  have hSmooth (u : ℂ → ℂ) (hu : ∀ n, Continuous (smooth u n)) (n : ℕ) :
      MemLp (smooth u n) 2 (volume.restrict K) :=
    memLp_two_restrict_of_continuous hKc (hu n)
  have hLimit (P : ℂ →L[ℝ] ℝ) (hP : ∀ z, ‖P z‖ ≤ ‖z‖)
      {u : ℂ → ℂ} (hu : MemLpLocOn u 2 Set.univ) (huC : ∀ n, Continuous (smooth u n)) :
      Filter.Tendsto
        (fun n => eLpNorm ((P ∘ smooth u n) - (P ∘ u)) 2 (volume.restrict K))
        Filter.atTop (nhds 0) :=
    tendsto_projected_sub_eLpNorm P hP (hL2 u hu).aestronglyMeasurable
      (fun n => (hSmooth u huC n).aestronglyMeasurable)
      (tendsto_mollification_sub_eLpNorm_on_compact hKc φb hrout hu)
  have hPair {u v : ℂ → ℂ} (hu : MemLpLocOn u 2 Set.univ) (hv : MemLpLocOn v 2 Set.univ)
      (huC : ∀ n, Continuous (smooth u n)) (hvC : ∀ n, Continuous (smooth v n))
      {w : ℂ → ℝ} (hw : MemLp w ∞ (volume.restrict K)) (hw0 : ∀ z ∉ K, w z = 0) :
      Filter.Tendsto (fun n => ∫ z, (smooth u n z).re * (smooth v n z).im * w z)
        Filter.atTop (nhds (∫ z, (u z).re * (v z).im * w z)) :=
    tendsto_weighted_integral_product hKm hw hw0
      (Complex.reCLM.comp_memLp' (hL2 u hu)) (Complex.imCLM.comp_memLp' (hL2 v hv))
      (fun n => Complex.reCLM.comp_memLp' (hSmooth u huC n))
      (fun n => Complex.imCLM.comp_memLp' (hSmooth v hvC n))
      (hLimit Complex.reCLM hre hu huC) (hLimit Complex.imCLM him hv hvC)
  have hInt {u v : ℂ → ℂ} (hu : MemLp u 2 (volume.restrict K))
      (hv : MemLp v 2 (volume.restrict K)) {w : ℂ → ℝ}
      (hw : MemLp w ∞ (volume.restrict K)) (hw0 : ∀ z ∉ K, w z = 0) :
      Integrable (fun z => (u z).re * (v z).im * w z) :=
    integrable_weighted_product hKm hw hw0
      (Complex.reCLM.comp_memLp' hu) (Complex.imCLM.comp_memLp' hv)
  have hAtend := (hPair hgx hgy hXc hYc hφLp hφzero).sub (hPair hgy hgx hYc hXc hφLp hφzero)
  have hBtend := (hPair hfLp hgx hFc hXc (hdφLp Complex.I) (hdφzero Complex.I)).sub
    (hPair hfLp hgy hFc hYc (hdφLp 1) (hdφzero 1))
  have hAe {u v : ℂ → ℂ} (hu : MemLp u 2 (volume.restrict K))
      (hv : MemLp v 2 (volume.restrict K)) :
      (∫ z, (u z).re * (v z).im * φ z) - (∫ z, (v z).re * (u z).im * φ z) =
        ∫ z, jacobianWeak u v z * φ z := by
    rw [← integral_sub (hInt hu hv hφLp hφzero) (hInt hv hu hφLp hφzero)]
    congr 1
    funext z
    simp only [jacobianWeak]
    ring
  have hBe {u v w : ℂ → ℂ} (hu : MemLp u 2 (volume.restrict K))
      (hv : MemLp v 2 (volume.restrict K)) (hw : MemLp w 2 (volume.restrict K)) :
      (∫ z, (u z).re * (v z).im * dφ Complex.I z)
          - (∫ z, (u z).re * (w z).im * dφ 1 z) =
        ∫ z, (u z).re * ((v z).im * dφ Complex.I z - (w z).im * dφ 1 z) := by
    rw [← integral_sub (hInt hu hv (hdφLp Complex.I) (hdφzero Complex.I))
      (hInt hu hw (hdφLp 1) (hdφzero 1))]
    congr 1
    funext z
    ring
  rw [hAe (hL2 gx hgx) (hL2 gy hgy)] at hAtend
  rw [hBe (hL2 f hfLp) (hL2 gx hgx) (hL2 gy hgy)] at hBtend
  apply tendsto_nhds_unique (l := Filter.atTop) (f := fun n =>
    ∫ z, jacobianWeak (smooth gx n) (smooth gy n) z * φ z)
  · exact hAtend.congr (fun n => hAe (hSmooth gx hXc n) (hSmooth gy hYc n))
  · refine hBtend.congr fun n => ?_
    rw [hBe (hSmooth f hFc n) (hSmooth gx hXc n) (hSmooth gy hYc n)]
    exact (hAB n).symm

end NoWanderingDomains
