/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.ExactNormalMatch
public import LeanPool.C182DirectionalRank.U22P.NormalBudgetRates
public import LeanPool.C182DirectionalRank.U22P.TensorExterior

/-! All four row certificates for the *same* physical normal packet, plus
the exact frequency-support representative of its inverse clip. Quantifiers
allow atom-free superposition in a finite transverse Hilbert basis. -/

@[expose] public section
noncomputable section
namespace U22P
open Set MeasureTheory Complex U22V.Laguerre
open scoped FourierTransform
/-- The complex L² space for Lebesgue measure on the normal coordinate line. -/
abbrev NormalL2 := Lp ℂ 2 (volume : Measure ℝ)
/-- The normal target interval open at `η` and closed at the scaled upper endpoint. -/
def targetWindow (n : ℕ) (R b η : ℝ) := Ioc η (η+window n/(2*b*R))

theorem window_energy_eq {n : ℕ} (c : Fin (n + 1) → ℂ) (R b η : ℝ) :
    massOn volume (targetWindow n R b η) (normalTarget c R b η) = windowEnergy c R b η := by
  apply integral_congr_ae; filter_upwards with x
  change ‖Complex.exp (-(R:ℂ)/2*((x:ℂ)+b)^2)*_‖^2 = _
  rw [norm_mul,mul_pow,←Complex.ofReal_add,←Complex.ofReal_pow,←Complex.ofReal_neg,
    ←Complex.ofReal_ofNat (n:=2),←Complex.ofReal_div,←Complex.ofReal_mul,←Complex.ofReal_exp,
    Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,sq,←Real.exp_add]
  change Real.exp _ * _ = Real.exp _ * _
  congr 2; ring

theorem massOn_norm_diff {v g : NormalL2} {f : ℝ → ℂ} (hg : ⇑g =ᵐ[volume] f) :
    massOn volume univ (fun x => v x-f x) = ‖v-g‖^2 := by
  rw [massOn,setIntegral_univ,InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,
    ←integral_re (L2.integrable_inner (𝕜:=ℂ) (v-g) (v-g))]
  apply integral_congr_ae; filter_upwards [hg,Lp.coeFn_sub v g] with x hx hd
  rw [hd]; change ‖v x-f x‖^2=RCLike.re (inner ℂ (v x-g x) (v x-g x))
  rw [hx]; exact InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) _

theorem normal_row_cert {n : ℕ} (c : Fin (n + 1) → ℂ) (N : ℕ) (σ : ℝ) {R b η r H S e : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hη : 0 ≤ η) (hr : 0 < r) (h1 : r < 1) (hH : 0 < H) (hS : b < S)
    (cr : cropRelative n N R b η r H ≤ e) (de : deepRelative n N R b η r S ≤ e)
    (pos : (∫ x in Ioi (0 : ℝ), Real.exp (-R * (x + b) ^ 2) * ‖lagResidual c σ (2 * b * R * η) N
        (2 *
        b * R * x)‖ ^ 2) ≤ e * windowEnergy c R b η) :
    let k := 2*b*R
    let g := normalField (selected c σ (k*η) N) R b (k*σ)
    let h := normalTarget c R b η
    let W := targetWindow n R b η
    ∃ v : NormalL2,
      (⇑(𝓕 v : NormalL2) =ᵐ[volume] (cycleBand (k*σ) (R*H)).indicator (𝓕 g)) ∧
      MemLp g 2 (volume : Measure ℝ) ∧ MemLp h 2 (volume : Measure ℝ) ∧
      massOn volume univ (fun x => v x-g x) ≤ e*massOn volume W h ∧
      massOn volume (Ioi 0) (fun x => g x-h x) ≤ e*massOn volume W h ∧
      massOn volume (Iic (-S)) g ≤ e*massOn volume W h ∧
      massOn volume univ g ≤ fullRelative n N R b η r*massOn volume W h := by
  dsimp only
  let k := 2*b*R
  let q := selected c σ (k*η) N
  obtain ⟨g,v,hg,hv,ct⟩ := physicalNormalBand q (k*σ) hR hb.le hr h1 hH (mul_nonneg hR.le hH.le)
  have w : 0≤windowEnergy c R b η := integral_nonneg fun _ => by positivity
  have z := (crop_relative_energy c N σ hR hb hη hr h1 hH).trans (mul_le_mul_of_nonneg_right cr w)
  have d := (deep_relative_energy c N σ (k*σ) hR hb hη hr h1 hS).trans (mul_le_mul_of_nonneg_right
      de w)
  refine ⟨v,hv,(normalField_L1_L2 q (k*σ) hR hb.le hr h1).2,?_,?_,?_,?_,?_⟩
  · rw [←funext (normalTarget_eq c R b η)]
    exact (normalField_L1_L2 _ 0 hR hb.le hr h1).2
  · rw [massOn_norm_diff hg,window_energy_eq]; exact ct.trans z
  · rw [window_energy_eq,massOn]
    simp_rw [normalDifference]
    exact pos
  · rw [window_energy_eq]; exact d
  · rw [window_energy_eq,massOn,setIntegral_univ]; exact full_relative_energy c N σ (k*σ) hR hb hη
      hr h1

end U22P
