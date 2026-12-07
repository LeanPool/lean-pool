/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.CropExponent
public import LeanPool.C182DirectionalRank.U22P.ExponentialNormalMatch

/-! Actual band-limited one-dimensional matching. The inverse-clipped
spatial vector, with the full unitary normalization, approximates the same
positive half-line normal target on every input coefficient vector. -/

@[expose] public section
noncomputable section
namespace U22P
open U22V.Laguerre MeasureTheory Set Complex Filter
open scoped Topology FourierTransform
/-- The complex L² space on the real normal coordinate with Lebesgue measure. -/
abbrev normalL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- The scaled Laguerre packet translated by `η` and multiplied by the Gaussian centered at `-b`. -/
def normalTarget {n : ℕ} (c : Fin (n + 1) → ℂ) (R b η x : ℝ) :=
  Complex.exp (-(R:ℂ)/2*((x:ℂ)+b)^2) * packet c (2*b*R*(x-η))

theorem normalTarget_eq {n : ℕ} (c : Fin (n + 1) → ℂ) (R b η x : ℝ) :
    normalField (translated (2*b*R*η) c) R b 0 x = normalTarget c R b η x := by
  simp only [normalField,gaussPacket,normalTarget,Complex.ofReal_zero,mul_zero,zero_mul,
    Complex.exp_zero,one_mul,←Complex.ofReal_mul,complexPacket,entireLag_real]
  rw [←packet,packet_translated]
  congr 2; ring

theorem normalDifference {n : ℕ} (c : Fin (n + 1) → ℂ) (N : ℕ) (R b η σ x : ℝ) :
    let k := 2*b*R
    ‖normalField (selected c σ (k*η) N) R b (k*σ) x - normalTarget c R b η x‖^2 =
      Real.exp (-R*(x+b)^2) * ‖lagResidual c σ (k*η) N (k*x)‖^2 := by
  dsimp only
  let k := 2*b*R
  let z := Complex.exp (I*((k*σ:ℝ):ℂ)*x)
  let a := Complex.exp (-(R:ℂ)/2*((x:ℂ)+b)^2)
  have he : z*Complex.exp (-I*σ*((k*x:ℝ):ℂ))=1 := by
    dsimp only [z]; rw [←Complex.exp_add,←Complex.exp_zero]; congr 1; push_cast; ring
  have zn : ‖z‖=1 := by simp [z,Complex.norm_exp,mul_re,mul_im]
  have an : ‖a‖^2=Real.exp (-R*(x+b)^2) := by
    dsimp only [a]; rw [←Complex.ofReal_add,←Complex.ofReal_pow,←Complex.ofReal_neg,
      ←Complex.ofReal_ofNat (n:=2),←Complex.ofReal_div,←Complex.ofReal_mul,←Complex.ofReal_exp,
      Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,sq,←Real.exp_add]; congr 1; ring
  have diff : normalField (selected c σ (k*η) N) R b (k*σ) x - normalTarget c R b η x =
      -(a*z*lagResidual c σ (k*η) N (k*x)) := by
    simp only [normalField,gaussPacket,normalTarget,←Complex.ofReal_mul,lagResidual]
    rw [show complexPacket (selected c σ (k*η) N) ↑(2*b*R*x) = _ from projected_extension σ
        (translated (k*η) c) N (k*x)]
    change z*(a*projected σ (translated (k*η) c) N (k*x))-a*packet c (k*(x-η)) =
      -(a*z*(Complex.exp (-I*σ*(↑(k*x):ℂ))*packet c (k*x-k*η)-projected σ (translated (k*η) c) N
          (k*x)))
    rw [mul_sub k x η]
    linear_combination (a*packet c (k*x-k*η))*he
  rw [diff,norm_neg,norm_mul,norm_mul,mul_pow,mul_pow,zn,an,one_pow,mul_one]

private theorem restrict_triangle (v g T : normalL2) (S : Set ℝ) :
    (∫ x in S, ‖v x-T x‖^2) ≤ 2*‖v-g‖^2+2*∫ x in S, ‖g x-T x‖^2 := by
  have intD (p q : normalL2) : Integrable (fun x => ‖p x-q
      x‖^2) := by
    have a := (memLp_two_iff_integrable_sq_norm (Lp.memLp
        (p-q)).aestronglyMeasurable).mp (Lp.memLp (p-q))
    apply a.congr
    filter_upwards [Lp.coeFn_sub p q] with x hx; rw [hx]; rfl
  have full : (∫ x, ‖v x-g x‖^2) = ‖v-g‖^2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,
        ←integral_re (L2.integrable_inner (𝕜:=ℂ) (v-g) (v-g))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub v g] with x hx
    rw [hx]; exact InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) _
  have le := setIntegral_le_integral (s:=S) (intD v g) (.of_forall (fun x => sq_nonneg _))
  rw [full] at le
  have bnd : (∫ x in S, ‖v x-T x‖^2) ≤ ∫ x in S, 2*‖v x-g x‖^2+2*‖g x-T x‖^2 := by
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (((intD v g).integrableOn.const_mul 2).add ((intD g T).integrableOn.const_mul 2))
    filter_upwards with x
    change ‖v x-T x‖^2 ≤ 2*‖v x-g x‖^2+2*‖g x-T x‖^2
    have h' := norm_add_le (v x-g x) (g x-T x)
    rw [sub_add_sub_cancel] at h'
    nlinarith only [(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h',
        sq_nonneg (‖v x-g x‖-‖g x-T x‖)]
  rw [integral_add ((intD v g).integrableOn.const_mul _) ((intD g T).integrableOn.const_mul _),
    integral_const_mul,integral_const_mul] at bnd
  linarith

theorem exactlyBandedNormalMatch {K b δ ρ η σ r H : ℝ} (hK : 1 + |σ| ≤ K) (hb : 0 < b)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hη : 0 ≤ η) (hr : 0 < r) (h1 : r < 1) (hH : 0 < H)
    (hn : normalExponent K b δ ρ η < 0) (hc : cropExp b η r H δ ρ < 0) :
    ∃ γ : ℝ, 0<γ ∧ ∀ᶠ R : ℝ in atTop, ∀ c : Fin (⌊δ*R⌋₊+1) → ℂ,
      let k := 2*b*R
      let q := selected c σ (k*η) ⌊ρ*R⌋₊
      ∃ v : normalL2, (⇑(𝓕 v :
          normalL2) =ᵐ[volume] (cycleBand (k*σ) (R*H)).indicator
        (𝓕 (normalField q R b (k*σ)))) ∧
      (∫ x in Ioi (0:ℝ), ‖v x-normalTarget c R b η x‖^2) ≤
        4*(Real.exp (-γ*R))^2 * windowEnergy c R b η := by
  obtain ⟨γ₁,hγ₁,z₁⟩ := exponentialNormalMatch hK hb hδ hρ hη hn
  obtain ⟨γ₂,hγ₂,z₂⟩ := exp_crop_relative hb hη hr h1 hH hδ hρ hc
  refine ⟨min γ₁ γ₂,lt_min hγ₁ hγ₂,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),z₁,z₂] with R hR hmatch hcrop
  intro c
  let n := ⌊δ*R⌋₊
  let N := ⌊ρ*R⌋₊
  let k := 2*b*R
  let q := selected c σ (k*η) N
  obtain ⟨g,v,hg,hv,err⟩ := physicalNormalBand q (k*σ) hR hb.le hr h1 hH (mul_nonneg hR.le hH.le)
  refine ⟨v,hv,?_⟩
  have crop := err.trans (crop_relative_energy c N σ hR hb hη hr h1 hH)
  have hW : 0 ≤ windowEnergy c R b η := integral_nonneg fun _ => by positivity
  have c2 := crop.trans (mul_le_mul_of_nonneg_right hcrop hW)
  let T := (normalField_L1_L2 (translated (k*η) c) 0 hR hb.le hr h1).2.toLp _
  have hT : ⇑T =ᵐ[volume] normalTarget c R b η :=
    (normalField_L1_L2 (translated (k*η) c) 0 hR hb.le hr h1).2.coeFn_toLp.trans (.of_forall
        (normalTarget_eq c R b η))
  have tri := restrict_triangle v g T (Ioi 0)
  have re (a : normalL2) : (∫ x in Ioi (0:ℝ),
      ‖a x-T x‖^2) = ∫ x in Ioi (0:ℝ), ‖a x-normalTarget c R b η x‖^2 := by
    apply integral_congr_ae; filter_upwards [ae_restrict_of_ae hT] with x hx; rw [hx]
  rw [re v] at tri
  have eq : (∫ x in Ioi (0:ℝ), ‖g x-T x‖^2) = ∫ x in Ioi (0:ℝ),
      Real.exp (-R*(x+b)^2)*‖lagResidual c σ (k*η) N (k*x)‖^2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hg,ae_restrict_of_ae hT] with x hx hy
    rw [hx,hy]; exact normalDifference c N R b η σ x
  rw [eq] at tri
  have hpos := hmatch c
  change _ ≤ (Real.exp (-γ₁*R))^2*windowEnergy c R b η at hpos
  have up (j : ℝ) (hj : min γ₁ γ₂≤j) : (Real.exp (-j*R))^2*windowEnergy c R b η ≤
      (Real.exp (-(min γ₁ γ₂)*R))^2*windowEnergy c R b η :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hj) hR.le)) 2) hW
  linarith only [tri,c2.trans (up _ (min_le_right ..)),hpos.trans (up _ (min_le_left ..))]

end U22P
