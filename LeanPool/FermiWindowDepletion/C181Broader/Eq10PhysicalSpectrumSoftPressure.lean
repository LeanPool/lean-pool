/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10SynthesisConcentration
public import LeanPool.C182DirectionalRank.C182Rank.CompactDiagonalization
public import LeanPool.C182DirectionalRank.C182Rank.HilbertSchmidtCompact
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Actual normalized aperture-kernel concentration spectrum and soft log pressure.
No supplied eigenlist, assumed gap, numerical rank cutoff or free trace parameter.
The discount argument is strictly less than one; this is not the hard endpoint. -/
public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise
namespace C181Broader

private theorem soft_bound {a x : ℝ} (a0 : 0 ≤ a) (a1 : a < 1) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    0 ≤ -Real.log (1-a * x) ∧ -Real.log (1-a * x) ≤ (a / (1-a)) * x := by
  have ax0 := mul_nonneg a0 x0
  have axa : a * x ≤ a := by simpa using mul_le_mul_of_nonneg_left x1 a0
  have g0 : 0 < 1-a := sub_pos.mpr a1
  have gg : 1-a ≤ 1-a * x := sub_le_sub_left axa 1
  have gt : 0 < 1-a * x := g0.trans_le gg
  refine ⟨neg_nonneg.mpr (Real.log_nonpos gt.le (sub_le_self _ ax0)), ?_⟩
  have lu := Real.log_le_sub_one_of_pos (inv_pos.mpr gt)
  rw [Real.log_inv] at lu
  calc
    _ ≤ (1-a * x)⁻¹ - 1 := lu
    _ = (a * x) / (1-a * x) := by field_simp; ring
    _ ≤ (a * x) / (1-a) := div_le_div_of_nonneg_left ax0 g0 gg
    _ = _ := by ring

private theorem gram_eigenvalue_sq {H Y : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] (G : H →L[ℂ] Y) (v : H) {t : ℝ}
    (hv : ‖v‖ = 1) (he : (G.adjoint ∘L G) v = (t : ℂ) • v) : t = ‖G v‖^2 := by
  have hn := G.apply_norm_sq_eq_inner_adjoint_right v
  change _ = (inner ℂ v ((G.adjoint ∘L G) v)).re at hn
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hv] at hn
  simpa using hn.symm

universe u
private theorem actualGramModes {H : Type u} {Y : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] (G : H →L[ℂ] Y) (B : ℝ)
    (cap : ‖G‖ ≤ 1)
    (budget : ∀ {I : Type u} (v : I → H), Orthonormal ℂ v → ∀ s : Finset I,
       ∑ i ∈ s, ‖G (v i)‖^2 ≤ B) :
    ∃ (I : Type u) (b : HilbertBasis I ℂ H) (x : I → ℝ),
      (∀ i, (G.adjoint ∘L G) (b i) = (x i : ℂ) • b i) ∧
      (∀ i, x i = ‖G (b i)‖^2) ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      Summable x ∧ (∑' i, x i) ≤ B ∧
      ∀ a : ℝ, 0 ≤ a → a < 1 →
        Summable (fun i => -Real.log (1-a * x i)) ∧
        (∑' i, -Real.log (1-a * x i)) ≤ (a / (1-a)) * B := by
  classical
  obtain ⟨J, u, _⟩ := exists_hilbertBasis ℂ H
  have sumv {I : Type u} (v : I → H) (h : Orthonormal ℂ v) :
      Summable (fun i => ‖G (v i)‖^2) := summable_of_sum_le (fun _ => sq_nonneg _) (budget v h)
  let P := G.adjoint ∘L G
  have hc := C182Rank.isCompactOperator_of_hilbertBasis_sq_summable G u (sumv u u.orthonormal)
  have hcP : IsCompactOperator P := hc.clm_comp G.adjoint
  have hs : P.IsSymmetric := by
    intro v w
    change inner ℂ (G.adjoint (G v)) w = inner ℂ v (G.adjoint (G w))
    rw [adjoint_inner_left, adjoint_inner_right]
  obtain ⟨I, b, x, hx⟩ := C182Rank.compact_real_eigenbasis P hcP hs
  have hread (i) : x i = ‖G (b i)‖^2 :=
    gram_eigenvalue_sq G (b i) (b.orthonormal.norm_eq_one i) (hx i)
  have band (i) : 0 ≤ x i ∧ x i ≤ 1 := by
    have hni : ‖G (b i)‖ ≤ 1 := by
      exact (by simpa [b.orthonormal.norm_eq_one] using G.le_opNorm (b i) : ‖G (b i)‖ ≤
        ‖G‖).trans cap
    rw [hread]
    exact ⟨sq_nonneg _, by simpa using pow_le_pow_left₀ (norm_nonneg _) hni 2⟩
  have hsum : Summable x := by simpa only [← hread] using sumv b b.orthonormal
  have htrace : ∑' i, x i ≤ B := hsum.tsum_le_of_sum_le
    (fun s => by simpa only [hread] using budget b b.orthonormal s)
  refine ⟨I, b, x, hx, hread, band, hsum, htrace, ?_⟩
  intro a a0 a1
  let c := a / (1-a)
  have c0 : 0 ≤ c := div_nonneg a0 (sub_pos.mpr a1).le
  have cb (i : I) := soft_bound a0 a1 (band i).1 (band i).2
  have hcS := hsum.mul_left c
  have hlog : Summable (fun i => -Real.log (1-a * x i)) :=
    hcS.of_norm_bounded (fun i => by rw [Real.norm_of_nonneg (cb i).1]; exact (cb i).2)
  refine ⟨hlog, ?_⟩
  calc
    _ ≤ ∑' i, c * x i := hlog.tsum_le_tsum (fun i => (cb i).2) hcS
    _ = c * ∑' i, x i := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left htrace c0


/-- On the true dilated spatial aperture the Gram of the fixed synthesis operator
has a complete orthonormal eigenbasis with λ in [0,1], trace budget
`|A||F|R^d/(2π)^d`, and a finite discounted log action for every 0≤a<1.
The eigenbasis is constructed from the compact operator, not assumed. -/
theorem eq10Synthesis_dilated_spectrum_soft {d : ℕ} {F A : Set (PhysicalSpace d)}
    {R : ℝ} (hR : 0 ≤ R) (hF : MeasurableSet F) (hH : MeasurableSet (R • A))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict (R • A))] :
    let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict (R • A))
    let B := (volume.real A * volume.real F / (2 * Real.pi)^d) * R^d
    ∃ (I : Type) (b : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (eq10CycleBand F)))) (x : I → ℝ),
      (∀ i, (G.adjoint ∘L G) (b i) = (x i : ℂ) • b i) ∧
      (∀ i, x i = ‖G (b i)‖^2) ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      Summable x ∧ (∑' i, x i) ≤ B ∧
      ∀ a : ℝ, 0 ≤ a → a < 1 →
        Summable (fun i => -Real.log (1-a * x i)) ∧
        (∑' i, -Real.log (1-a * x i)) ≤ (a / (1-a)) * B := by
  classical
  let Q := eq10CycleBand F
  let H := R • A
  let K := eq10PhysicalSynthesis d
  let G := K.operator (volume.restrict Q) (volume.restrict H)
  let B := (volume.real A * volume.real F / (2 * Real.pi)^d) * R^d
  have budget {I : Type} (v : I → Lp ℂ 2 (volume.restrict Q))
      (hv : Orthonormal ℂ v) (s : Finset I) : ∑ i ∈ s, ‖G (v i)‖^2 ≤ B := by
    apply (K.finite_HS_energy (μ := volume.restrict Q) (ν := volume.restrict H) v hv s).trans_eq
    have one (p x : PhysicalSpace d) : ‖K.amp p x‖^2 = 1 := by
      change ‖Complex.exp (↑(2 * Real.pi * inner ℝ p x) * Complex.I)‖^2 = 1
      rw [Complex.norm_exp_ofReal_mul_I, one_pow]
    simp_rw [one]
    simp only [integral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      Measure.restrict_apply_univ, mul_one]
    exact eq10CycleBand_dilatedHaarProduct A F hR
  exact actualGramModes G B (eq10Synthesis_opNorm_le_one hF hH) budget

end C181Broader
