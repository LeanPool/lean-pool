/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.CommonTargetMap

/-! The normal approximant is one fixed linear operator on the coefficient
space. No basis-by-basis choice or assumed coefficient-linearity; the exact
spatial inverse crop is the conjugated band projection of the modulated
Gaussian field. This allows applying the common-target trial constructor. -/

@[expose] public section
noncomputable section
namespace U22P
open U22V.Laguerre MeasureTheory Set FourierTransform
open scoped FourierTransform
/-- The complex-linear map implementing translation by `Y` on packet coefficients. -/
def translateMap (Y : ℝ) (n : ℕ) : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ) where
  toFun := translated Y
  map_add' c d := by
    ext i; simp only [translated,Pi.add_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
  map_smul' a c := by
    ext i; simp only [translated,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring

/-- The linear map to the first `N + 1` coefficients of the modulated packet. -/
def modProjectionMap (σ : ℝ) (n N : ℕ) : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin (N+1) → ℂ) where
  toFun c i := packetCoeff σ c i
  map_add' c d := by ext i; simp [packetCoeff,add_mul,Finset.sum_add_distrib]
  map_smul' a c := by ext i; simp [packetCoeff,mul_assoc,Finset.mul_sum]

/-- The linear map from coefficients to a modulated Gaussian normal field. -/
def gaussRawMap (R b p : ℝ) (n : ℕ) : (Fin (n+1) → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun c := normalField c R b p
  map_add' c d := by
    ext x; simp [normalField,gaussPacket,complexPacket,add_mul,mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    ext x; simp only [normalField,gaussPacket,complexPacket,RingHom.id_apply,Pi.smul_apply,
        smul_eq_mul]
    simp_rw [mul_assoc a,←Finset.mul_sum,mul_left_comm _ a]

/-- The linear L² endomorphism given by multiplication by the indicator of `S`. -/
def lpMask {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) (hS : MeasurableSet S) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp _
  map_add' f g := by
    rw [←MemLp.toLp_add]; apply MemLp.toLp_congr
    filter_upwards [Lp.coeFn_add f g] with x hx
    by_cases hs : x∈S
    · simpa only [Set.indicator_of_mem hs,Pi.add_apply] using hx
    · simp [hs]
  map_smul' a f := by
    rw [RingHom.id_apply,←MemLp.toLp_const_smul]; apply MemLp.toLp_congr
    filter_upwards [Lp.coeFn_smul a f] with x hx
    by_cases hs : x∈S <;> simp [hs,hx]

/-- Translate and project the coefficients, then Fourier-crop the Gaussian normal field. -/
def normalCropMap (n N : ℕ) {R b : ℝ} (hR : 0 < R) (hb : 0 < b)
    (η σ H : ℝ) : (Fin (n+1) → ℂ) →ₗ[ℂ] NormalL2 :=
  let k := 2*b*R
  let G := (gaussRawMap R b (k*σ) N).comp ((modProjectionMap σ n N).comp (translateMap (k*η) n))
  let z := intoL2 G fun c => (normalField_L1_L2 _ (k*σ) hR hb.le (r:=1/2) (by norm_num)
      (by norm_num)).2
  let U := (Lp.fourierTransformₗᵢ ℝ ℂ)
  U.symm.toLinearEquiv.toLinearMap.comp ((lpMask volume (cycleBand (k*σ) (R*H))
    (cycleBand_measurable _ _)).comp (U.toLinearEquiv.toLinearMap.comp z))

theorem normalCrop_unique {n N : ℕ} {R b η σ H : ℝ} (hR : 0 < R) (hb : 0 < b)
    (c : Fin (n + 1) → ℂ) (v : NormalL2)
    (hv : ⇑(𝓕 v : NormalL2) =ᵐ[volume] (cycleBand (2 * b * R * σ) (R * H)).indicator
      (𝓕 (normalField (selected c σ (2 * b * R * η) N) R b (2 * b * R * σ)))) :
    v = normalCropMap n N hR hb η σ H c := by
  let q := selected c σ (2*b*R*η) N
  let g := normalField q R b (2*b*R*σ)
  let S := cycleBand (2*b*R*σ) (R*H)
  have hS := cycleBand_measurable (2*b*R*σ) (R*H)
  let U := Lp.fourierTransformₗᵢ ℝ ℂ
  obtain ⟨hi,h2⟩ := normalField_L1_L2 q (2*b*R*σ) hR hb.le (r:=1/2) (by norm_num) (by norm_num)
  have hp : MemLp (𝓕 g) 2 (volume : Measure ℝ) := by
    let F := rawFourier (gaussPacket q R b)
    have eqf : (𝓕 g : ℝ → ℂ) = (fun x : ℝ => F ((2*Real.pi)*x-2*b*R*σ)) := funext
        (normalField_fourier q R b _)
    rw [eqf]; apply (memLp_two_iff_integrable_sq_norm ?_).mpr
      (((rawFourier_sq_integrable q hR hb.le (r:=1/2) (by norm_num) (by norm_num) (H:=1)
          one_pos).comp_sub_right _).comp_mul_left' (show 2*Real.pi≠0 by positivity))
    exact ((rawFourier_measurable _ (gaussPacket_diff q R b).continuous).comp
        (by fun_prop)).aestronglyMeasurable
  apply U.injective
  change U v = U (U.symm ((lpMask volume S hS) (U (h2.toLp g))))
  rw [U.apply_symm_apply]
  apply Lp.ext
  have hu : ⇑(U (h2.toLp g)) =ᵐ[volume] (𝓕 g : ℝ → ℂ) := by
    change ⇑(𝓕 (h2.toLp g) : NormalL2) =ᵐ[volume] _
    rw [classicalLpFourier hi h2 hp]; exact hp.coeFn_toLp
  have hm := ((Lp.memLp (U (h2.toLp g))).indicator hS.nullMeasurableSet).coeFn_toLp
  filter_upwards [hu,hv,hm] with x hx hy hz
  change (𝓕 v : NormalL2) x = ((Lp.memLp (U (h2.toLp g))).indicator hS.nullMeasurableSet).toLp _ x
  rw [hz,hy]
  change S.indicator (𝓕 g) x = S.indicator (⇑(U (h2.toLp g))) x
  by_cases h : x∈S <;> simp [h,hx]

end U22P
