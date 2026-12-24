/-
Adapted from gpartin/C19Core at commit 08d4e14fc0b26857a08f631224cb58794a5abeae.
The upstream source is MIT-licensed; this downstream copy preserves the source attribution.
-/

/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.PhaseModulation
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! LeanPool C19Core coarse-graining module. -/

set_option linter.style.longLine false

@[expose] public section
namespace C19Core.CoarseGraining
open LeanDirac Complex
noncomputable section

variable {Site : Type}

/-- Exported C19Core declaration: populationVariation. -/
def populationVariation (z dz : ℂ) : ℝ := (dz*star z+z*star dz).re

/-- Exported C19Core declaration: wellSlope. -/
def wellSlope (s : ℝ) : ℝ := 15*(s-19^2)^4/19^8

/-- Exported C19Core declaration: areaVariation. -/
def areaVariation (g : C19Lattice Site) (v u dv du : Site → ℂ) (i : Site) : ℂ :=
  star (dv i)*spectralRulerForce g (v*u) i +
    star (v i)*spectralRulerForce g (dv*u+v*du) i

/-- Exported C19Core declaration: psiForceVariation. -/
def psiForceVariation (g : C19Lattice Site) (a b c da db dc : Site → ℂ) (i : Site) : ℂ :=
  let p := normSq (a i)
  let s := normSq (b i)+normSq (c i)
  let dp := populationVariation (a i) (da i)
  let ds := populationVariation (b i) (db i)+populationVariation (c i) (dc i)
  (-(↑(dp+ds) : ℂ)*a i-(↑(p+s) : ℂ)*da i +
    (areaVariation g b a db da i+areaVariation g c a dc da i)/361)

/-- Exported C19Core declaration: chiForceVariation. -/
def chiForceVariation (g : C19Lattice Site) (a b c da db dc : Site → ℂ) (i : Site) : ℂ :=
  let p := normSq (a i)
  let s := normSq (b i)+normSq (c i)
  let dp := populationVariation (a i) (da i)
  let ds := populationVariation (b i) (db i)+populationVariation (c i) (dc i)
  (-(↑(dp+wellSlope s*ds) : ℂ)*b i-(↑(p+calibrationWell s) : ℂ)*db i +
    spectralRulerForce g db i+areaVariation g a b da db i/361)

/-- Exported C19Core declaration: conjugate_derivative. -/
private theorem conjugate_derivative {f : ℝ → ℂ} {df : ℂ} {t : ℝ}
    (hf : HasDerivAt f df t) : HasDerivAt (fun u => star (f u)) (star df) t := by
  exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hf

/-- Exported C19Core declaration: population_derivative. -/
theorem population_derivative {f : ℝ → ℂ} {df : ℂ} {t : ℝ}
    (hf : HasDerivAt f df t) :
    HasDerivAt (fun u => normSq (f u)) (populationVariation (f t) df) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf.mul (conjugate_derivative hf))
  convert h using 1
  · funext u
    change normSq (f u) = (f u*star (f u)).re
    have he : f u*star (f u) = (normSq (f u):ℂ) := Complex.mul_conj _
    rw [he, Complex.ofReal_re]
  · rfl

/-- Exported C19Core declaration: stencil_derivative. -/
private theorem stencil_derivative (g : C19Lattice Site) {f : ℝ → Site → ℂ} {df : Site → ℂ}
    {t : ℝ} (hf : ∀ j, HasDerivAt (fun u => f u j) (df j) t) (i : Site) :
    HasDerivAt (fun u => spectralRulerForce g (f u) i) (spectralRulerForce g df i) t := by
  let A (n : C19Neighbor) (u : ℝ) : ℂ :=
    ((2*c19Weight n : ℝ):ℂ)*(f u (g.neighbor i n)-f u i)
  let d (n : C19Neighbor) : ℂ := ((2*c19Weight n : ℝ):ℂ)*(df (g.neighbor i n)-df i)
  simp only [spectralRulerForce, Complex.real_smul]
  change HasDerivAt (fun u => ∑ n, A n u) (∑ n, d n) t
  rw [show (fun u => ∑ n, A n u) = ∑ n, A n by funext u; rw [Finset.sum_apply]]
  exact HasDerivAt.sum fun n _ => ((hf (g.neighbor i n)).sub (hf i)).const_mul _

/-- Exported C19Core declaration: area_derivative. -/
private theorem area_derivative (g : C19Lattice Site) {v u : ℝ → Site → ℂ} {dv du : Site → ℂ}
    {t : ℝ} (hv : ∀ j, HasDerivAt (fun x => v x j) (dv j) t)
    (hu : ∀ j, HasDerivAt (fun x => u x j) (du j) t) (i : Site) :
    HasDerivAt (fun x => star (v x i)*spectralRulerForce g (v x*u x) i)
      (areaVariation g (v t) (u t) dv du i) t := by
  have hw (j : Site) : HasDerivAt (fun x => (v x*u x) j)
      ((dv*u t+v t*du) j) t := (hv j).mul (hu j)
  exact (conjugate_derivative (hv i)).mul (stencil_derivative g hw i)

/-- Exported C19Core declaration: well_derivative. -/
private theorem well_derivative {f : ℝ → ℝ} {df t : ℝ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun x => calibrationWell (f x)) (wellSlope (f t)*df) t := by
  have h := (((hf.sub_const (19^2)).pow 5).const_mul 3).div_const (19^8)
  convert h using 1
  · rfl
  · unfold wellSlope
    ring

/-- Exact first variation on the live polarized sector. No density or
carrier phase is projected away. -/
theorem polarized_force_derivative (g : C19Lattice Site) {a b c : ℝ → Site → ℂ}
    {da db dc : Site → ℂ} {t : ℝ}
    (ha : ∀ j, HasDerivAt (fun x => a x j) (da j) t)
    (hb : ∀ j, HasDerivAt (fun x => b x j) (db j) t)
    (hc : ∀ j, HasDerivAt (fun x => c x j) (dc j) t) (i : Site) :
    HasDerivAt (fun x => polarizedPsiForce g (a x) (b x) (c x) i)
      (psiForceVariation g (a t) (b t) (c t) da db dc i) t ∧
    HasDerivAt (fun x => polarizedChiForce g (a x) (b x) (c x) i)
      (chiForceVariation g (a t) (b t) (c t) da db dc i) t ∧
    HasDerivAt (fun x => polarizedChiForce g (a x) (c x) (b x) i)
      (chiForceVariation g (a t) (c t) (b t) da dc db i) t := by
  have hp := population_derivative (ha i)
  have hs := (population_derivative (hb i)).add (population_derivative (hc i))
  have hψ := (((hp.add hs).ofReal_comp).neg).mul (ha i)
  have hψ' := hψ.add (((area_derivative g hb ha i).add (area_derivative g hc ha i)).div_const 361)
  have hb₁ := (((hp.add (well_derivative hs)).ofReal_comp).neg).mul (hb i)
  have hb₂ := (hb₁.add (stencil_derivative g hb i)).add ((area_derivative g ha hb i).div_const 361)
  have hc₁ := (((hp.add (well_derivative ((population_derivative (hc i)).add
    (population_derivative (hb i))))).ofReal_comp).neg).mul (hc i)
  have hc₂ := (hc₁.add (stencil_derivative g hc i)).add ((area_derivative g ha hc i).div_const 361)
  constructor
  · convert hψ' using 1
    · rfl
    · unfold psiForceVariation
      simp only [Pi.neg_apply, Pi.add_apply]
      push_cast
      ring
  constructor
  · have hcomm (x : ℝ) : a x*b x = b x*a x := mul_comm _ _
    simp only [hcomm] at hb₂
    convert hb₂ using 1
    · rfl
    · unfold chiForceVariation
      simp only [Pi.neg_apply, Pi.add_apply]
      push_cast
      ring
  · have hcomm (x : ℝ) : a x*c x = c x*a x := mul_comm _ _
    simp only [hcomm] at hc₂
    convert hc₂ using 1
    · rfl
    · unfold chiForceVariation
      simp only [Pi.neg_apply, Pi.add_apply]
      push_cast
      ring

/-- Exported C19Core declaration: scalarCenteredStep. -/
def scalarCenteredStep (h : ℝ) (old now force : ℂ) : ℂ := 2*now-old+(h:ℂ)^2*force

/-- Exported C19Core declaration: polarized_centered_step. -/
theorem polarized_centered_step [Fintype Site] (g : C19Lattice Site) (h : ℝ)
    (a₀ b₀ c₀ a b c : Site → ℂ) :
    vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (polarizedLayer a₀ b₀ c₀)) (stateOfLayer (polarizedLayer a b c))) =
      polarizedLayer (fun i => scalarCenteredStep h (a₀ i) (a i) (polarizedPsiForce g a b c i))
        (fun i => scalarCenteredStep h (b₀ i) (b i) (polarizedChiForce g a b c i))
        (fun i => scalarCenteredStep h (c₀ i) (c i) (polarizedChiForce g a c b i)) := by
  rw [native_vector_step, vectorLayer_stateOfLayer, vectorLayer_stateOfLayer, polarized_vector_force]
  funext i
  apply Prod.ext <;> funext j <;>
    simp only [Pi.add_apply, Pi.sub_apply, two_nsmul, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Pi.smul_apply] <;> fin_cases j <;>
    simp [polarizedLayer, scalarCenteredStep, Complex.real_smul, ← ofReal_pow] <;> ring

/-- Exported C19Core declaration: centered_step_derivative. -/
theorem centered_step_derivative (h : ℝ) {old now force : ℝ → ℂ} {dold dnow dforce : ℂ} {t : ℝ}
    (ho : HasDerivAt old dold t) (hn : HasDerivAt now dnow t) (hf : HasDerivAt force dforce t) :
    HasDerivAt (fun x => scalarCenteredStep h (old x) (now x) (force x))
      (scalarCenteredStep h dold dnow dforce) t :=
  ((hn.const_mul 2).sub ho).add (hf.const_mul ((h:ℂ)^2))

/-- The complete six-real-component first variation of one native step,
on the invariant polarization. Input curves may come from previous exact
steps, so the same formula composes over any finite history. -/
theorem polarized_native_step_derivative [Fintype Site] (g : C19Lattice Site) (h : ℝ)
    {old now : Fin 3 → ℝ → Site → ℂ} {dold dnow : Fin 3 → Site → ℂ} {t : ℝ}
    (ho : ∀ k i, HasDerivAt (fun x => old k x i) (dold k i) t)
    (hn : ∀ k i, HasDerivAt (fun x => now k x i) (dnow k i) t) (i : Site) :
    let next := fun x => vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (polarizedLayer (old 0 x) (old 1 x) (old 2 x)))
      (stateOfLayer (polarizedLayer (now 0 x) (now 1 x) (now 2 x))))
    HasDerivAt (fun x => (next x i).1 0)
      (scalarCenteredStep h (dold 0 i) (dnow 0 i)
        (psiForceVariation g (now 0 t) (now 1 t) (now 2 t) (dnow 0) (dnow 1) (dnow 2) i)) t ∧
    HasDerivAt (fun x => (next x i).2 1)
      (scalarCenteredStep h (dold 1 i) (dnow 1 i)
        (chiForceVariation g (now 0 t) (now 1 t) (now 2 t) (dnow 0) (dnow 1) (dnow 2) i)) t ∧
    HasDerivAt (fun x => (next x i).2 2)
      (scalarCenteredStep h (dold 2 i) (dnow 2 i)
        (chiForceVariation g (now 0 t) (now 2 t) (now 1 t) (dnow 0) (dnow 2) (dnow 1) i)) t := by
  dsimp only
  simp_rw [polarized_centered_step]
  obtain ⟨ha,hb,hc⟩ := polarized_force_derivative g (hn 0) (hn 1) (hn 2) i
  exact ⟨centered_step_derivative h (ho 0 i) (hn 0 i) ha,
    centered_step_derivative h (ho 1 i) (hn 1 i) hb,
    centered_step_derivative h (ho 2 i) (hn 2 i) hc⟩

/-- The two local density multipliers have an indefinite variation matrix
at the replay density. This statement concerns the onsite force, before
adding spatial transport and the time-step dynamics. -/
theorem occupied_local_density_curvature_negative :
    let dp : ℝ := -1
    let ds : ℝ := 1
    dp*(dp+ds)+ds*(dp+wellSlope 256*ds) < 0 := by
  norm_num [wellSlope]

end
end C19Core.CoarseGraining
