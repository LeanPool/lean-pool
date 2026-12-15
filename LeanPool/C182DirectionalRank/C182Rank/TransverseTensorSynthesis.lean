/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.TransverseBandwidth
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Product Fourier synthesis in any finite number of transverse coordinates.
The tensor frequency amplitudes are explicit, with true box support. -/

@[expose] public section
noncomputable section
namespace C182Rank
open MeasureTheory FourierTransform Set
open scoped FourierTransform ENNReal
/-- Real Euclidean space with `d` coordinates for the tensor construction. -/
abbrev TensorSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem tensor_integral {𝕜 : Type*} [RCLike 𝕜] (d : ℕ) (f : Fin d → ℝ → 𝕜) :
    (∫ x : TensorSpace d, ∏ i, f i (x i)) = ∏ i, ∫ r, f i r := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hm : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  calc
    _ = ∫ x : Fin d → ℝ, ∏ i, f i ((e x).ofLp i) := (hm.integral_comp' (fun x : TensorSpace d => ∏
        i, f i (x i))).symm
    _ = _ := integral_fintype_prod_volume_eq_prod f

theorem tensor_integrable {𝕜 : Type*} [NormedCommRing 𝕜] (d : ℕ) (f : Fin d → ℝ → 𝕜)
    (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x : TensorSpace d => ∏ i, f i (x i)) := by
  apply ((PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mp
  exact Integrable.fintype_prod hf

theorem tensor_memLp (d : ℕ) (f : Fin d → ℝ → ℂ) (hf : ∀ i, MemLp (f i) 2) :
    MemLp (fun x : TensorSpace d => ∏ i, f i (x i)) 2 := by
  have hm : AEStronglyMeasurable (fun x : TensorSpace d => ∏ i, f i (x i)) volume := by
    apply ((PiLp.volume_preserving_toLp (Fin d)).aestronglyMeasurable_comp_iff
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mp
    change AEStronglyMeasurable (fun x : Fin d → ℝ => ∏ i, f i (x i)) volume
    apply Finset.aestronglyMeasurable_fun_prod
    intro i _
    exact (hf i).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval _ i)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [norm_prod,Finset.prod_pow] using tensor_integrable d (fun i r => ‖f i r‖^2)
    (fun i => (memLp_two_iff_integrable_sq_norm (hf i).aestronglyMeasurable).mp (hf i))

theorem tensor_inverse_product (d : ℕ) (f : Fin d → ℝ → ℂ) (y : TensorSpace d) :
    (𝓕⁻ (fun x : TensorSpace d => ∏ i, f i (x i)) : TensorSpace d → ℂ) y =
      ∏ i, (𝓕⁻ (f i) : ℝ → ℂ) (y i) := by
  simp only [Real.fourierInv_eq',Real.inner_apply,smul_eq_mul,PiLp.inner_apply]
  have he (x : TensorSpace d) :
      Complex.exp (((2*Real.pi*∑ i, x i*y i : ℝ):ℂ)*Complex.I) *
      (∏ i, f i (x i)) =
      ∏ i, Complex.exp (((2*Real.pi*(x i*y i) : ℝ):ℂ)*Complex.I) * f i (x i) := by
    simp only [Finset.mul_sum,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,
      Complex.exp_sum,Finset.prod_mul_distrib]
  simp_rw [he]
  exact tensor_integral d (fun i r => Complex.exp (((2*Real.pi*(r*y i) : ℝ):ℂ)*Complex.I) * f i r)

/-- Finite synthesis from products of one-variable frequency profiles with arbitrary
coefficients. -/
def tensorFrequency (d J : ℕ) (f : Fin J → ℝ → ℂ) (c : (Fin d → Fin J) → ℂ)
    (x : TensorSpace d) : ℂ := ∑ j, c j * ∏ i, f (j i) (x i)

/-- Finite synthesis from products of one-variable spatial profiles with arbitrary coefficients. -/
def tensorSpatial (d J : ℕ) (w : Fin J → ℝ → ℂ) (c : (Fin d → Fin J) → ℂ)
    (x : TensorSpace d) : ℂ := ∑ j, c j * ∏ i, w (j i) (x i)

theorem tensor_frequency_L1 (d J : ℕ) (f : Fin J → ℝ → ℂ) (hf : ∀ j, Integrable (f j))
    (c : (Fin d → Fin J) → ℂ) : Integrable (tensorFrequency d J f c) :=
  integrable_finsetSum _ (fun j _ => (tensor_integrable d _ (fun i => hf (j i))).const_mul _)

theorem tensor_frequency_L2 (d J : ℕ) (f : Fin J → ℝ → ℂ) (hf : ∀ j, MemLp (f j) 2)
    (c : (Fin d → Fin J) → ℂ) : MemLp (tensorFrequency d J f c) 2 :=
  memLp_finsetSum _ (fun j _ => (tensor_memLp d _ (fun i => hf (j i))).const_mul _)

theorem tensor_frequency_support (d J : ℕ) (f : Fin J → ℝ → ℂ) {B : ℝ}
    (hf : ∀ j ξ, ξ ∉ Icc (-B) B → f j ξ = 0)
    (c : (Fin d → Fin J) → ℂ) (x : TensorSpace d)
    (hx : ∃ i, x i ∉ Icc (-B) B) : tensorFrequency d J f c x = 0 := by
  obtain ⟨i,hi⟩ := hx
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (hf (j i) _ hi),mul_zero]

theorem inverse_integrable_finset_sum {α : Type*} [Fintype α]
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (f : α → X → ℂ) (hf : ∀ i, Integrable (f i)) (y : X) :
    (𝓕⁻ (fun x => ∑ i, f i x) : X → ℂ) y = ∑ i, (𝓕⁻ (f i) : X → ℂ) y := by
  simp only [Real.fourierInv_eq',smul_eq_mul,Finset.mul_sum]
  apply integral_finsetSum
  intro i _
  apply (hf i).bdd_mul (c := 1)
  · apply Continuous.aestronglyMeasurable
    fun_prop
  · exact ae_of_all _ (fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

theorem tensor_frequency_inverse (d J : ℕ) (f : Fin J → ℝ → ℂ) (hf : ∀ j, Integrable (f j))
    (c : (Fin d → Fin J) → ℂ) (y : TensorSpace d) :
    (𝓕⁻ (tensorFrequency d J f c) : TensorSpace d → ℂ) y =
       tensorSpatial d J (fun j => 𝓕⁻ (f j)) c y := by
  unfold tensorFrequency tensorSpatial
  rw [inverse_integrable_finset_sum
    (fun (j : Fin d → Fin J) (x : TensorSpace d) => c j * ∏ i, f (j i) (x i))
    (fun j => (tensor_integrable d _ (fun i => hf (j i))).const_mul (c j)) y]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (𝓕⁻ (fun x : TensorSpace d => c j * ∏ i, f (j i) (x i)) : TensorSpace d → ℂ) y =
      c j * (𝓕⁻ (fun x : TensorSpace d => ∏ i, f (j i) (x i)) : TensorSpace d → ℂ) y from by
    simp only [Real.fourierInv_eq',smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring]
  rw [tensor_inverse_product]

end C182Rank
