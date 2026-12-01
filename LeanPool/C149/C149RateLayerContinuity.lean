/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41NativeSupport
public import Mathlib.Topology.Instances.Matrix

/-! Continuity of finite inverse-dual rate layers through fixed-prefix projectors. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators Topology

namespace C149.DRE44.RateLayerContinuity
open C149.DRE41.OutputLog C149.DRE41.NativeSupport
open C149.DRE41.RateLayerIntegral C149.DRE43ThresholdSupport
open C149.OrderedTriangular C149.InverseDualQR
variable {n : ℕ}

/-- The coordinate indices at or below the fixed cut index. -/
def prefixSet (j : ℕ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => i.val ≤ j

/-- The support projector of the inverse-dual image of the fixed unitary prefix. -/
def prefixDualProjection
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (j : ℕ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  C149.SpectralGapConcrete.gramSupportProjection
    ((Vᴴ)⁻¹ * ((E : Matrix _ _ ℂ) * (1-tailProjection n j) *
      (E : Matrix _ _ ℂ)ᴴ))

/-- Fixed-prefix expression for the finite layer operator. Its projectors
are independent of the rates. Zero adjacent gaps remove tie discontinuities. -/
theorem rateLayerOperator_eq_prefix (rho : Fin (n + 1) → ℝ) (hrho : Antitone rho)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    rateLayerOperator rho E V =
      diagonalSequence rho n • (1 : Matrix _ _ ℂ) +
        ∑ j ∈ Finset.range n, rateGap rho j • prefixDualProjection E V j := by
  unfold rateLayerOperator
  apply congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ =>
    diagonalSequence rho n • (1 : Matrix _ _ ℂ) + A)
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hz : rateGap rho j = 0
  · simp [hz]
  · have hp : rateProjection rho (diagonalSequence rho j) = 1-tailProjection n j :=
      (smul_right_injective (Matrix (Fin (n+1)) (Fin (n+1)) ℂ) hz)
        (weighted_rateProjection_eq_prefix rho hrho j (Finset.mem_range.mp hj))
    simp only [dualRateProjection, prefixDualProjection, hp]

lemma prefix_projector (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (j : ℕ) :
    cutFrame E (prefixSet (n:=n) j) * (cutFrame E (prefixSet (n:=n) j))ᴴ =
      (E : Matrix _ _ ℂ) * (1-tailProjection n j) * (E : Matrix _ _ ℂ)ᴴ := by
  rw [cutFrame_projector]
  congr 2
  ext i l
  by_cases hil : i=l
  · subst l
    by_cases hj : i.val ≤ j <;> simp [prefixSet, tailProjection, hj, not_lt.mpr, not_le.mp]
  · simp [tailProjection, hil]

/-- A fixed prefix inverse-dual support is its ordinary full-column-rank
Gram formula, including full or empty fixed selections. -/
theorem prefixDualProjection_eq_rangeProjection
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V) (j : ℕ) :
    prefixDualProjection E V j = C149.ThresholdMass.rangeProjection
      ((Vᴴ)⁻¹ * cutFrame E (prefixSet (n:=n) j)) := by
  unfold prefixDualProjection
  rw [← prefix_projector E j]
  exact gramSupport_mul_isometry (Vᴴ)⁻¹
    (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_conjTranspose V).mpr hV))
    _ (cutFrame_isometry E _)

variable {I J K : Type*} [Fintype J]

lemma matrix_mul_tendsto
    (A : ℕ → Matrix I J ℂ) (B : ℕ → Matrix J K ℂ)
    (AInf : Matrix I J ℂ) (BInf : Matrix J K ℂ)
    (hA : Tendsto A atTop (𝓝 AInf)) (hB : Tendsto B atTop (𝓝 BInf)) :
    Tendsto (fun k => A k * B k) atTop (𝓝 (AInf*BInf)) := by
  have hc : Continuous (fun p : Matrix I J ℂ × Matrix J K ℂ => p.1*p.2) :=
    continuous_fst.matrix_mul continuous_snd
  exact (hc.tendsto (AInf,BInf)).comp (hA.prodMk_nhds hB)

variable [Fintype I] [DecidableEq I] [DecidableEq J]

lemma matrix_inv_tendsto
    (A : ℕ → Matrix I I ℂ) (AInf : Matrix I I ℂ)
    (hA : Tendsto A atTop (𝓝 AInf)) (hunit : IsUnit AInf) :
    Tendsto (fun k => (A k)⁻¹) atTop (𝓝 (AInf⁻¹)) := by
  have hd : IsUnit AInf.det := (Matrix.isUnit_iff_isUnit_det AInf).mp hunit
  have hc : ContinuousAt Ring.inverse AInf.det := by
    simpa only [hd.unit_spec] using NormedRing.inverse_continuousAt hd.unit
  exact (continuousAt_matrix_inv AInf hc).tendsto.comp hA

omit [DecidableEq I] in
/-- Rectangular Gram range projectors are continuous at full-column-rank
limits. No arbitrary support-projector continuity is asserted. -/
theorem rangeProjection_tendsto
    (W : ℕ → Matrix I J ℂ) (WInf : Matrix I J ℂ)
    (hW : Tendsto W atTop (𝓝 WInf)) (hGram : IsUnit (WInfᴴ * WInf)) :
    Tendsto (fun k => C149.ThresholdMass.rangeProjection (W k))
      atTop (𝓝 (C149.ThresholdMass.rangeProjection WInf)) := by
  have hs : Tendsto (fun k => (W k)ᴴ) atTop (𝓝 WInfᴴ) :=
    (continuous_id.matrix_conjTranspose.tendsto WInf).comp hW
  have hg := matrix_mul_tendsto _ _ _ _ hs hW
  have hi := matrix_inv_tendsto _ _ hg hGram
  exact matrix_mul_tendsto _ _ _ _ (matrix_mul_tendsto _ _ _ _ hW hi) hs


/-- A fixed-prefix inverse-dual projector varies continuously with its full
unitary frame and invertible ambient congruence. -/
theorem prefixDualProjection_tendsto
    (E : ℕ → Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (EInf : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (VInf : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hV : ∀ k, IsUnit (V k)) (hVInf : IsUnit VInf)
    (hELim : Tendsto (fun k => (E k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) atTop
      (𝓝 (EInf : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)))
    (hVLim : Tendsto V atTop (𝓝 VInf)) (j : ℕ) :
    Tendsto (fun k => prefixDualProjection (E k) (V k) j)
      atTop (𝓝 (prefixDualProjection EInf VInf j)) := by
  have hs : Tendsto (fun k => (V k)ᴴ) atTop (𝓝 VInfᴴ) :=
    (continuous_id.matrix_conjTranspose.tendsto VInf).comp hVLim
  have hd := matrix_inv_tendsto _ _ hs ((Matrix.isUnit_conjTranspose VInf).mpr hVInf)
  have hx : Tendsto (fun k => cutFrame (E k) (prefixSet (n:=n) j)) atTop
      (𝓝 (cutFrame EInf (prefixSet (n:=n) j))) := by
    exact ((continuous_id.matrix_submatrix id Subtype.val).tendsto
      (EInf : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)).comp hELim
  have hw := matrix_mul_tendsto _ _ _ _ hd hx
  have hg := isometric_image_gram_isUnit (VInfᴴ)⁻¹
    (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_conjTranspose VInf).mpr hVInf))
    (cutFrame EInf (prefixSet (n:=n) j)) (cutFrame_isometry EInf _)
  have hp := rangeProjection_tendsto _ _ hw hg
  have heq : (fun k => prefixDualProjection (E k) (V k) j) =
      (fun k => C149.ThresholdMass.rangeProjection
        (((V k)ᴴ)⁻¹ * cutFrame (E k) (prefixSet (n:=n) j))) := by
    funext k
    exact prefixDualProjection_eq_rangeProjection (E k) (V k) (hV k) j
  rw [heq, prefixDualProjection_eq_rangeProjection EInf VInf hVInf j]
  exact hp

/-- Joint sequential continuity of the finite inverse-dual layer operator.
Rates may meet, split, vanish or be negative. The full unitary frames need
only converge along the selected sequence; no globally continuous spectral
basis selection is assumed. -/
theorem rateLayerOperator_tendsto
    (rho : ℕ → Fin (n + 1) → ℝ) (rhoInf : Fin (n + 1) → ℝ)
    (E : ℕ → Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (EInf : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (VInf : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hrho : ∀ k, Antitone (rho k)) (hrhoInf : Antitone rhoInf)
    (hV : ∀ k, IsUnit (V k)) (hVInf : IsUnit VInf)
    (hrhoLim : Tendsto rho atTop (𝓝 rhoInf))
    (hELim : Tendsto (fun k => (E k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) atTop
      (𝓝 (EInf : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)))
    (hVLim : Tendsto V atTop (𝓝 VInf)) :
    Tendsto (fun k => rateLayerOperator (rho k) (E k) (V k))
      atTop (𝓝 (rateLayerOperator rhoInf EInf VInf)) := by
  have hv (j : ℕ) : Tendsto (fun k => diagonalSequence (rho k) j) atTop
      (𝓝 (diagonalSequence rhoInf j)) := by
    exact (continuous_apply
      (⟨min j n, Nat.lt_succ_of_le (Nat.min_le_right j n)⟩ : Fin (n+1))).tendsto
        rhoInf |>.comp hrhoLim
  have hbase := (hv n).smul
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
      atTop (𝓝 1))
  have hterm (j : ℕ) : Tendsto
      (fun k => rateGap (rho k) j • prefixDualProjection (E k) (V k) j)
      atTop (𝓝 (rateGap rhoInf j • prefixDualProjection EInf VInf j)) := by
    exact ((hv j).sub (hv (j+1))).smul
      (prefixDualProjection_tendsto E EInf V VInf hV hVInf hELim hVLim j)
  have hsum := tendsto_finsetSum (Finset.range n) (fun j _ => hterm j)
  have hjoin := hbase.add hsum
  have heq : (fun k => rateLayerOperator (rho k) (E k) (V k)) =
      (fun k => diagonalSequence (rho k) n • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) +
        ∑ j ∈ Finset.range n, rateGap (rho k) j • prefixDualProjection (E k) (V k) j) := by
    funext k
    exact rateLayerOperator_eq_prefix (rho k) (hrho k) (E k) (V k)
  rw [heq, rateLayerOperator_eq_prefix rhoInf hrhoInf EInf VInf]
  exact hjoin

end C149.DRE44.RateLayerContinuity
