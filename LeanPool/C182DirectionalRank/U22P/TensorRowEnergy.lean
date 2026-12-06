/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw

/-! Finite row expansion of actual scalar L² fields on a product. Rectangular
mass bounds tensorize for arbitrary coefficient rows, not just decomposable
pure tensors. A single scalar transverse concentration estimate is enough. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory Set Complex
open scoped BigOperators ComplexConjugate
variable {Y Z ι : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [Fintype ι]
variable {μ : Measure Y} {ν : Measure Z} [SFinite μ] [SFinite ν]

/-- The integrated squared amplitude of a function on the set `S`. -/
def massOn {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) (f : X → ℂ) :=
  ∫ x in S, ‖f x‖^2 ∂μ

/-- The pointwise linear combination of the given row functions. -/
def rowMix (u : ι → Lp ℂ 2 μ) (a : ι → ℂ) (y : Y) := ∑ j, a j * u j y

/-- The field formed by mixing the row functions with coefficients from the second coordinate. -/
def rowField (u : ι → Lp ℂ 2 μ) (z : ι → Z → ℂ) (p : Y × Z) := rowMix u (fun j => z j p.2) p.1

omit [SFinite μ] in
theorem rowMix_energy (u : ι → Lp ℂ 2 μ) (ho : Orthonormal ℂ u) (a : ι → ℂ) :
    massOn μ univ (rowMix u a) = ∑ j, ‖a j‖^2 := by
  let v : Lp ℂ 2 μ := ∑ j, a j • u j
  have rep : ⇑v =ᵐ[μ] rowMix u a := by
    have hh := Lp.coeFn_fun_finsetSum Finset.univ (fun i => a i • u i)
    have hs : ∀ᵐ y ∂μ, ∀ i, (a i • u i) y = a i * u i y :=
      ae_all_iff.mpr fun i => Lp.coeFn_smul (a i) (u i)
    filter_upwards [hh,hs] with y hy hz
    change (∑ j, a j • u j) y = ∑ j, a j * u j y
    rw [hy]; simp only [hz]
  have n : massOn μ univ (rowMix u a) = ‖v‖^2 := by
    rw [massOn,setIntegral_univ,InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,
      ←integral_re (L2.integrable_inner (𝕜:=ℂ) v v)]
    apply integral_congr_ae
    filter_upwards [rep] with y hy
    rw [hy]; exact InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) _
  rw [n,InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]; dsimp only [v]; rw [ho.inner_sum a a]
  change (∑ j, conj (a j)*a j).re=_
  simp [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,-Complex.ofReal_pow]

omit [SFinite μ] [SFinite ν] in
theorem rowField_memLp (u : ι → Lp ℂ 2 μ) {z : ι → Z → ℂ} (hz : ∀ j, MemLp (z j) 2 ν) :
    MemLp (rowField u z) 2 (μ.prod ν) := by
  unfold rowField rowMix
  apply memLp_finsetSum Finset.univ (f:=fun i (p : Y × Z) => z i p.2 * u i p.1)
  intro i _
  let f := u i
  have h1 := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
  have h2 := (memLp_two_iff_integrable_sq_norm (hz i).aestronglyMeasurable).mp (hz i)
  apply (memLp_two_iff_integrable_sq_norm ?_).mpr
  · have h := h1.mul_prod h2
    apply h.congr; filter_upwards with p
    simp only [norm_mul,mul_pow]; ring
  · exact (hz i).aestronglyMeasurable.comp_snd.mul (Lp.memLp f).aestronglyMeasurable.comp_fst

theorem rowField_rect (u : ι → Lp ℂ 2 μ) {z : ι → Z → ℂ} (hz : ∀ j, MemLp (z j) 2 ν)
    (B : Set Y) (D : Set Z) :
    massOn (μ.prod ν) (B ×ˢ D) (rowField u z) =
      ∫ s in D, massOn μ B (rowMix u (fun i => z i s)) ∂ν := by
  let F := fun p : Y × Z => ‖rowField u z p‖^2
  have h := rowField_memLp u hz
  have hi : Integrable F (μ.prod ν) := (memLp_two_iff_integrable_sq_norm
      h.aestronglyMeasurable).mp h
  have hres : Integrable F ((μ.restrict B).prod (ν.restrict D)) := by
    rw [Measure.prod_restrict]; exact hi.integrableOn
  unfold massOn; rw [←Measure.prod_restrict]; exact integral_prod_symm F hres

theorem rowField_rect_iso (u : ι → Lp ℂ 2 μ) (ho : Orthonormal ℂ u)
    {z : ι → Z → ℂ} (hz : ∀ j, MemLp (z j) 2 ν) (D : Set Z) :
    massOn (μ.prod ν) (univ ×ˢ D) (rowField u z) = ∑ j, massOn ν D (z j) := by
  rw [rowField_rect u hz]
  simp_rw [rowMix_energy u ho]
  apply integral_finsetSum
  intro i _; exact ((memLp_two_iff_integrable_sq_norm (hz i).aestronglyMeasurable).mp (hz
      i)).integrableOn

theorem rowField_rect_leak (u : ι → Lp ℂ 2 μ) (B : Set Y) {e : ℝ} (_he : 0 ≤ e)
    (leak : ∀ a : ι → ℂ, massOn μ B (rowMix u a) ≤ e*∑ j, ‖a j‖^2)
    {z : ι → Z → ℂ} (hz : ∀ j, MemLp (z j) 2 ν) (D : Set Z) :
    massOn (μ.prod ν) (B ×ˢ D) (rowField u z) ≤ e*∑ j, massOn ν D (z j) := by
  rw [rowField_rect u hz]
  have hi (i : ι) : IntegrableOn (fun s => ‖z i s‖^2) D ν :=
    ((memLp_two_iff_integrable_sq_norm (hz i).aestronglyMeasurable).mp (hz i)).integrableOn
  have bnd : (∫ s in D, massOn μ B (rowMix u (fun i => z i s)) ∂ν) ≤
      ∫ s in D, e*(∑ i, ‖z i s‖^2) ∂ν := by
    apply integral_mono_of_nonneg (.of_forall (fun _ => integral_nonneg fun _ => sq_nonneg _))
      ((integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul e) (.of_forall (fun s =>
          leak _))
  rwa [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hi i)] at bnd

end U22P
