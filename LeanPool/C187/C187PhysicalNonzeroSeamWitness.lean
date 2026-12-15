/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ConfluentResponseRectangle
public import LeanPool.C187.C187FiniteSeamTransfer
public import LeanPool.C187.C187OrderedSeamGeometry
public import LeanPool.C187.C187MehlerNonzeroRectangle

/-! # Physical nonzero seam witness -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace C187.PassB

open C187.Occupation

noncomputable section

variable {n m : ℕ}
local notation "N" => (n + 1)
local notation "M" => (m + 1)
local notation "X" => Configuration N M

private def positiveInterpolationNodes (k : ℕ) (i : Fin (k + 1)) : ℝ := (i.val : ℝ) + 1

private theorem positiveInterpolationNodes_pos {k : ℕ} (i : Fin (k + 1)) :
    0 < positiveInterpolationNodes k i := by
  unfold positiveInterpolationNodes
  positivity

private theorem positiveInterpolationNodes_injective (k : ℕ) :
    Function.Injective (positiveInterpolationNodes k) := by
  intro i j h
  apply Fin.ext
  apply Nat.cast_injective (R := ℝ)
  exact add_right_cancel h

private theorem antisymmetric_rectangle_swap (F : KatoPlane → ℝ) (hF : Continuous F)
    (h z d : ℝ) :
    (∫ u in centeredInterval d, ∫ v in centeredInterval d, F (h, z + u - v)) =
      ∫ u in centeredInterval d, ∫ v in centeredInterval d, F (h, z + v - u) := by
  let μ := (volume : Measure ℝ).restrict (centeredInterval d)
  have h : Integrable (fun uv : ℝ × ℝ => F (h, z + uv.1 - uv.2)) (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact (hF.comp (by fun_prop)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
  exact integral_integral_swap h

/-- The literal nonadditive rough response forces a nonzero physical first
variation at a finite ordered double seam for every pair of adjacent labels. -/
theorem exists_physical_nonzero_seam_of_nonadditive {ωx ωy : ℝ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hNon : ¬ ∃ f h : ℝ → ℝ, LocallyIntegrable f volume ∧ LocallyIntegrable h volume ∧
      ∀ᵐ z ∂volume, w z = f z.1 + h z.2)
    (c : ℝ) (drep : X → ℝ)
    (hEq11 : ∀ x : X,
      let E := sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)
      let P t := @groundSubtractedMehlerRow N M ωx ωy w E c (zeroCouplingWavefunction ωx ωy) t x
      IntegrableOn P (Ioi (0 : ℝ)) ∧ drep x = -(∫ t in Ioi (0 : ℝ), P t))
    (i : Fin n) (j : Fin m) :
    ∃ x : X, IsSingleTie i (longitudinalFirst x) ∧ IsSingleTie j (longitudinalSecond x) ∧
      drep x ≠ 0 := by
  let k := n + m
  let δ := 2 * ωy - (k : ℝ) * ωx
  have hNat : N + M - 2 = k := by unfold k; omega
  have hy₀ : 0 < ωy := lt_of_le_of_lt (mul_nonneg (by positivity) hx.le) hy
  have hk : 2 ≤ k := by unfold k; omega
  have hk' : (k : ℝ) ≤ 2 * ((max N M - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ 2 * (max N M - 1) by unfold k; omega)
  have hδ : 0 < δ := by
    have hh := mul_le_mul_of_nonneg_right hk' hx.le
    unfold δ
    linarith
  obtain ⟨a,d,hd,hrect⟩ := exists_nonzero_passB_response_rectangle hN hM hx hy hw hKato hNon
  simp only [hNat] at hrect
  have hRect : (∫ u in centeredInterval d, ∫ v in centeredInterval d,
      roughMehlerResponse ωx ωy δ k w (a.1, a.2 + u - v)) ≠ 0 := by
    rw [antisymmetric_rectangle_swap _ (continuous_roughMehlerResponse hx hy₀ hδ k hk hw hKato)]
    exact hrect
  let s := adjacentSpectatorSlope i
  let l := adjacentSpectatorSlope j
  let α := positiveInterpolationNodes n
  let β := positiveInterpolationNodes m
  let y (p : Fin N) := if p = i.succ then a.2 + d / 2 else a.2 - d / 2
  let z (p : Fin M) := if p = j.succ then d / 2 else -d / 2
  have hys : y i.castSucc = a.2 - d / 2 := ite_eq_right (adjacent_positions_ne i)
  have hyt : y i.succ = a.2 + d / 2 := ite_eq_left rfl
  have hzs : z j.castSucc = -(d / 2) := by simp [z, adjacent_positions_ne, neg_div]
  have hzt : z j.succ = d / 2 := ite_eq_left rfl
  have hsi := adjacentSpectatorSlope_injective i
  have hlj := adjacentSpectatorSlope_injective j
  have hs0 : ∃ p : Fin n, i.succ.succAbove p = i.castSucc ∧ s p = 0 :=
    ⟨i, deleted_adjacent_succAbove i, by simp [s, adjacentSpectatorSlope]⟩
  have hl0 : ∃ p : Fin m, j.succ.succAbove p = j.castSucc ∧ l p = 0 :=
    ⟨j, deleted_adjacent_succAbove j, by simp [l, adjacentSpectatorSlope]⟩
  have hα (p : Fin N) : α p ≠ 0 := (positiveInterpolationNodes_pos p).ne'
  have hβ (p : Fin M) : β p ≠ 0 := (positiveInterpolationNodes_pos p).ne'
  have hTransfer := interpolatedSeams_integrable_and_nonzero_transfer hx hy₀ hw hKato c drep hEq11
    (adjacent_positions_ne i) (adjacent_positions_ne j) a.1 0 s hsi l hlj hs0 hl0 y z α hα β hβ
  let C := interpolatedSeamCofactor ωx i.succ a.1 s y α
  let D := interpolatedSeamCofactor ωx j.succ 0 l z β
  let F (t : ℝ) := seamDensityFromCoefficients ωx ωy t a.1 (y i.castSucc) (y i.succ) C
  let G (t : ℝ) := seamDensityFromCoefficients ωx ωy t 0 (z j.castSucc) (z j.succ) D
  have hF (t : ℝ) (ht : 0 < t) (r : KatoPlane) :
      F t r = confluentSeamProfile n ωx ωy t a.1 (a.2 - d / 2) (a.2 + d / 2) r := by
    unfold F
    rw [seamDensityFromCoefficients_eq_confluentProfile hx hy₀ ht, hys, hyt]
    exact fun x => interpolatedSeamCofactor_eq_confluent_power hx i.succ a.1 x hsi y
      (positiveInterpolationNodes_injective n) hα
  have hG (t : ℝ) (ht : 0 < t) (r : KatoPlane) :
      G t r = confluentSeamProfile m ωx ωy t 0 (0 - d / 2) (0 + d / 2) r := by
    unfold G
    rw [seamDensityFromCoefficients_eq_confluentProfile hx hy₀ ht, hzs, hzt, zero_sub, zero_add]
    exact fun x => interpolatedSeamCofactor_eq_confluent_power hx j.succ 0 x hlj z
      (positiveInterpolationNodes_injective m) hβ
  let Q := (-1 : ℝ) ^ (n + 1) * confluentSeamAmplitude n ωx a.1 * confluentSeamAmplitude m ωx 0
  have hQ : Q ≠ 0 := mul_ne_zero
    (mul_ne_zero (by positivity) (confluentSeamAmplitude_pos n hx a.1).ne')
    (confluentSeamAmplitude_pos m hx 0).ne'
  have hSlice (t : ℝ) (ht : 0 < t) :
      (∫ r : KatoPlane × KatoPlane, w (r.1 - r.2) * (F t r.1 * G t r.2)) =
        Q * ∫ u in centeredInterval d, ∫ v in centeredInterval d,
          roughMehlerTimeIntegrand ωx ωy δ k w t (a.1, a.2 + u - v) := by
    have hInt : Integrable (fun r : KatoPlane × KatoPlane => w (r.1 - r.2) * (F t r.1 * G t r.2)) :=
      hTransfer.1 t ht
    simp only [hF t ht, hG t ht] at hInt ⊢
    simpa only [sub_zero] using
      confluentSeam_fixedTime_rectangle hx hy₀ ht n m hw hKato a.1 0 a.2 0 d hd.le hInt
  have hIntegrated :
      (∫ t in Ioi (0 : ℝ), ∫ r : KatoPlane × KatoPlane, w (r.1 - r.2) * (F t r.1 * G t r.2)) =
      Q * (∫ u in centeredInterval d, ∫ v in centeredInterval d,
        roughMehlerResponse ωx ωy δ k w (a.1, a.2 + u - v)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (show ∀ t ∈ Ioi (0 : ℝ), _ from hSlice),
      integral_const_mul, integral_time_rectangle_response hx hy₀ hδ k hk hw hKato]
  obtain ⟨p,q,hxval⟩ := hTransfer.2 (hIntegrated ▸ mul_ne_zero hQ hRect)
  let A := affineSeamGeometry i.succ a.1 (α p) s y
  let B := affineSeamGeometry j.succ 0 (β q) l z
  let x := (configurationPopulationEquiv N M).symm (A,B)
  have hxy : configurationPopulationEquiv N M x = (A,B) :=
    (configurationPopulationEquiv N M).apply_symm_apply _
  have hx₁ : longitudinalFirst x = fun i => (A i).1 := by
    funext r
    have h := congrFun (congrArg Prod.fst hxy) r
    rw [configurationPopulationEquiv_apply] at h
    exact congrArg Prod.fst h
  have hx₂ : longitudinalSecond x = fun j => (B j).1 := by
    funext r
    have h := congrFun (congrArg Prod.snd hxy) r
    rw [configurationPopulationEquiv_apply] at h
    exact congrArg Prod.fst h
  refine ⟨x, ?_, ?_, hxval⟩
  · rw [hx₁]
    exact adjacentAffineSeamGeometry_singleTie i a.1 (positiveInterpolationNodes_pos p) y
  · rw [hx₂]
    exact adjacentAffineSeamGeometry_singleTie j 0 (positiveInterpolationNodes_pos q) z

end

end C187.PassB
