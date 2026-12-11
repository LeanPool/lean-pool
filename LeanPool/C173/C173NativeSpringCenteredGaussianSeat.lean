/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringJointBridgeGaussian
public import LeanPool.C173.C173NativeGaussianWick
public import LeanPool.C173.C173HarmonicGaussianLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Centered Gaussian Seat -/

public section
noncomputable section
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace Topology ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity

/-- An actual finite centered Gaussian vector has the multivariate law
with its measured covariance, including singular repeated-date cases.
The parent native Gaussian identification is specialized to a constant
approximating sequence: no new limit or covariance is posited. -/
theorem actual_centered_gaussian_covariance_seat
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → EuclideanSpace ℝ I) (hG : HasGaussianLaw Y P)
    (h0 : ∀ i : I, (∫ w, Y w i ∂P) = 0) :
    let S := Matrix.of (fun i j => cov[fun w => Y w i, fun w => Y w j; P])
    S.PosSemidef ∧ HasLaw Y (multivariateGaussian 0 S) P := by
  let S : Matrix I I ℝ := Matrix.of
    (fun i j => cov[fun w => Y w i, fun w => Y w j; P])
  have hPi : HasGaussianLaw (fun w (j : I) => Y w j) P :=
    hG.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ))
  have hLp (j : I) : MemLp (fun w => Y w j) 2 P := (hPi.eval j).memLp_two
  have hInner (u : EuclideanSpace ℝ I) (w : Ω) : ⟪u, Y w⟫ = ∑ j, u j * Y w j := by
    simp [PiLp.inner_apply, mul_comm]
  have hMean (u : EuclideanSpace ℝ I) : (∫ w, ⟪u, Y w⟫ ∂P) = 0 := by
    simp_rw [hInner]
    rw [integral_finsetSum _ (fun j _ =>
      ((hLp j).const_mul (u j)).integrable (by norm_num))]
    simp_rw [integral_const_mul, h0, mul_zero]
    exact Finset.sum_const_zero
  have hVar (u : EuclideanSpace ℝ I) :
      Var[fun w => ⟪u, Y w⟫; P] = dotProduct u.ofLp (S.mulVec u.ofLp) := by
    simp_rw [hInner]
    rw [variance_fun_sum (fun j => (hLp j).const_mul (u j))]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, S, Matrix.of_apply]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hS : S.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.isHermitian_iff_isSymm.mpr
      apply Matrix.IsSymm.ext
      intro p q
      exact covariance_comm _ _
    · intro u
      have hz : 0 ≤ dotProduct (WithLp.toLp 2 u).ofLp (S.mulVec (WithLp.toLp 2 u).ofLp) :=
        (hVar (WithLp.toLp 2 u)) ▸ variance_nonneg _ _
      simpa only [star_trivial, WithLp.ofLp_toLp] using hz
  refine ⟨hS, ?_⟩
  exact C173.gaussian_hasLaw_of_ae_of_directionalVariance hS
    (fun _ => hG) hG.aemeasurable (Eventually.of_forall (fun _ => tendsto_const_nhds))
    (fun _ u => hMean u) (fun u => by rw [← hVar u]; exact tendsto_const_nhds)

/-- Exact measured centering of each original unweighted harmonic
evaluation, from its proved finite physical Gaussian law. -/
theorem actual_bright_finite_window_mean_zero
    {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Finite J] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : NNReal} (hH : 0 < H)
    (d : J → Horizon (H : ℝ)) (j : J) :
    (∫ w, C173.Call34.observe (path.stateSegment H w) (d j) ∂P) = 0 := by
  classical
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨hS, hLaw⟩ := actual_bright_finite_window_gaussian_psd G h16 hα hκ hT path hind hH d
  have h := hLaw.integral_eq
  have hc := congrArg (fun v : EuclideanSpace ℝ J => v j) h
  rw [integral_id_multivariateGaussian] at hc
  have hProj := (EuclideanSpace.proj (𝕜:=ℝ) j).integral_comp_comm hLaw.hasGaussianLaw.integrable
  exact hProj.trans hc

end C173.SpringBridge
