/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ClosedFormGraph
public import LeanPool.C187.C187WeakTestExtension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Convert a smooth strong oscillator eigenfunction to an exact weak
eigenvector of the saved physical form, against its whole form domain. -/

@[expose] public section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace C187

variable {ι : Type*} [Fintype ι]

/-- The smooth coordinate derivatives are also the distributional derivatives
when the function and its first coordinate derivatives lie in L². -/
theorem hasWeakPartials_of_contDiff_of_memLp
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ ∞ f) (hf₂ : MemLp f 2 volume)
    (hD : ∀ i, MemLp (fun x ↦ fderiv ℝ f x (EuclideanSpace.basisFun ι ℝ i)) 2 volume) :
    HasWeakPartials f (fun i x ↦ fderiv ℝ f x (EuclideanSpace.basisFun ι ℝ i)) := by
  intro i φ hs hc
  have hφ := hs.continuous.memLp_of_hasCompactSupport hc (p := 2) (μ := volume)
  have hφ' : MemLp (fun x ↦ fderiv ℝ φ x (EuclideanSpace.basisFun ι ℝ i)) 2 volume :=
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hD i).integrable_mul hφ) (hf₂.integrable_mul hφ') (hf₂.integrable_mul hφ)
    (fun x _ ↦ hf.differentiable (by simp) x) (fun x _ ↦ hs.differentiable (by simp) x)

end C187

namespace C187.PassB

variable {N M : ℕ}

local notation "X" => Configuration N M
local notation "I" => (Fin (N + M) × Fin 2)
local notation "e" => EuclideanSpace.basisFun I ℝ

/-- A particular smooth sector state satisfying the pointwise oscillator
equation gives an eigenvector for the actual physical form at zero coupling.
The smoothness and L² premises concern the state alone. The weak identity
holds against every vector of the actual oscillator form domain. -/
theorem smooth_oscillator_eigenform
    {ωx ωy E : ℝ} (w : KatoPlane → ℝ) {f : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₂ : MemLp f 2 volume)
    (hf₁ : ∀ i : I, MemLp (fun x ↦ fderiv ℝ f x (e i)) 2 volume)
    (hf₁₁ : ∀ i : I,
      MemLp (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (e i)) x (e i)) 2 volume)
    (hweight : WeightFinite (oscillatorWeight ωx ωy) f)
    (hsector : SeparatelyAntisymmetric f)
    (hstrong : ∀ x : X,
      -(1 / 2 : ℝ) * (∑ i : I, fderiv ℝ (fun y ↦ fderiv ℝ f y (e i)) x (e i)) +
        oscillatorWeight ωx ωy x * f x = E * f x) :
    hf₂.toLp f ∈ oscillatorFormDomain ωx ωy ∧
      ∀ u ∈ oscillatorFormDomain ωx ωy,
        physicalForm ωx ωy 0 w (hf₂.toLp f) u = E * ⟪hf₂.toLp f, u⟫_ℝ := by
  let d (i : I) (x : X) := fderiv ℝ f x (e i)
  let dd (i : I) (x : X) := fderiv ℝ (d i) x (e i)
  let U : X → ℝ := oscillatorWeight ωx ωy
  have hwf : HasWeakPartials f d := hasWeakPartials_of_contDiff_of_memLp hf hf₂ hf₁
  refine ⟨⟨⟨d, hwf.congr hf₂.coeFn_toLp, hf₁⟩, hweight.congr hf₂.coeFn_toLp,
    by simp [WeightFinite], separatelyAntisymmetric_congr hsector hf₂.coeFn_toLp⟩, ?_⟩
  intro u hu
  obtain ⟨D, hw, hD⟩ := hu.1
  have hkin (i : I) :
      (∫ x, formPartials (hf₂.toLp f) i x * formPartials u i x) =
        -(∫ x, dd i x * u x) := by
    have hd : ContDiff ℝ ∞ (d i) := (hf.fderiv_right (by simp)).clm_apply contDiff_const
    have htest := weakDirection_test_smooth (e i) (hw i) hd
      ((Lp.memLp u).integrable_mul (hf₁ i)) ((Lp.memLp u).integrable_mul (hf₁₁ i))
      ((hD i).integrable_mul (hf₁ i))
    have htest' : (∫ x, u x * dd i x) = -(∫ x, D i x * d i x) := htest
    calc
      _ = ∫ x, D i x * d i x := by
        apply integral_congr_ae
        filter_upwards [formPartials_ae_eq hf₂.coeFn_toLp hwf hf₁ i,
          formPartials_ae_eq (ae_eq_refl (⇑u)) hw hD i] with x ha hb
        rw [ha, hb, mul_comm]
      _ = -(∫ x, u x * dd i x) := by linarith
      _ = _ := congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _))
  have hdd (i : I) : Integrable (fun x ↦ dd i x * u x) :=
    (hf₁₁ i).integrable_mul (Lp.memLp u)
  have hV : Integrable (fun x ↦ U x * f x * u x) :=
    hweight.integrable_mul hu.2.1 (continuous_oscillatorWeight ωx ωy).aemeasurable hf₂
      (Lp.memLp u)
  have hpotential : (∫ x, U x * hf₂.toLp f x * u x) = ∫ x, U x * f x * u x := by
    apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp] with x hx
    rw [hx]
  have hmass : ⟪hf₂.toLp f, u⟫_ℝ = ∫ x, f x * u x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp] with x hx
    simp [hx, mul_comm]
  unfold physicalForm weightedSchrodingerForm
  rw [zero_mul, add_zero, hmass]
  change (1 / 2 : ℝ) * (∑ i, ∫ x, formPartials (hf₂.toLp f) i x * formPartials u i x) +
    (∫ x, U x * hf₂.toLp f x * u x) = E * (∫ x, f x * u x)
  simp only [hkin, Finset.sum_neg_distrib, hpotential]
  have hadd : Integrable (fun x ↦ ∑ i : I, dd i x * u x) :=
    integrable_finsetSum _ fun i _ ↦ hdd i
  calc
    _ = ∫ x, (-(1 / 2 : ℝ) * ∑ i : I, dd i x * u x) + U x * f x * u x := by
      rw [integral_add (hadd.const_mul _) hV, integral_const_mul,
        integral_finsetSum _ (fun i _ ↦ hdd i)]
      ring
    _ = ∫ x, E * (f x * u x) := by
      apply integral_congr_ae
      refine ae_of_all _ fun x ↦ ?_
      change -(1 / 2 : ℝ) * (∑ i : I, dd i x * u x) + U x * f x * u x =
        E * (f x * u x)
      rw [← Finset.sum_mul]
      calc
        _ = (-(1 / 2 : ℝ) * (∑ i : I, dd i x) + U x * f x) * u x := by ring
        _ = _ := by rw [show -(1 / 2 : ℝ) * (∑ i : I, dd i x) + U x * f x = E * f x
                       from hstrong x, mul_assoc]
    _ = _ := integral_const_mul _ _


end C187.PassB

end
