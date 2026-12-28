/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.AmplitudeTangent

/-! # The polarized live C19 update -/

@[expose] public section

namespace C19SchrodingerPoisson

open LeanDirac C19Core.CoarseGraining
noncomputable section

variable {Site : Type}

/-- A complex scalar component indexed by lattice sites. -/
abbrev Profile (Site : Type) := Site → ℂ

/-- Native polarized field layer associated with the two scalar profiles. -/
def layer (p c : Profile Site) : VectorLayer Site :=
  polarizedLayer p c 0

/-- Matter acceleration restricted to the polarized native field sector. -/
def psiForce (g : C19Lattice Site) (p c : Profile Site) (i : Site) : ℂ :=
  polarizedPsiForce g p c 0 i

/-- Regulator acceleration restricted to the polarized native field sector. -/
def chiForce (g : C19Lattice Site) (p c : Profile Site) (i : Site) : ℂ :=
  polarizedChiForce g p c 0 i

/-- Both scalar rows in this polarization use the unrestricted native step.
The unpopulated polarization stays zero under that same step. -/
theorem native_step [Fintype Site] (g : C19Lattice Site) (h : ℝ)
    (pOld cOld p c : Profile Site) :
    vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (layer pOld cOld)) (stateOfLayer (layer p c))) =
      layer (fun i => scalarCenteredStep h (pOld i) (p i) (psiForce g p c i))
        (fun i => scalarCenteredStep h (cOld i) (c i) (chiForce g p c i)) := by
  simp only [layer]
  rw [polarized_centered_step]
  congr 1
  funext i
  simp [scalarCenteredStep, polarizedChiForce, spectralRulerForce]

/-- The factor two accounts for the two orientations of every directed bond. -/
abbrev stencil (g : C19Lattice Site) (p : Profile Site) (i : Site) : ℂ :=
  spectralRulerForce g p i

theorem stencil_add (g : C19Lattice Site) (a b : Profile Site) (i : Site) :
    stencil g (fun j => a j + b j) i = stencil g a i + stencil g b i := by
  simp only [spectralRulerForce, Complex.real_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem stencil_scale (g : C19Lattice Site) (k : ℂ) (a : Profile Site) (i : Site) :
    stencil g (fun j => k * a j) i = k * stencil g a i := by
  simp only [spectralRulerForce, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

@[simp] theorem stencil_const (g : C19Lattice Site) (k : ℂ) (i : Site) :
    stencil g (fun _ => k) i = 0 := by
  simp [spectralRulerForce]

theorem psiForce_explicit (g : C19Lattice Site) (p c : Profile Site) (i : Site) :
    psiForce g p c i =
      -((Complex.normSq (p i) + Complex.normSq (c i) : ℝ) : ℂ) * p i +
      star (c i) * stencil g (fun j => c j * p j) i / 361 := by
  simp [psiForce, polarizedPsiForce, Pi.mul_apply, spectralRulerForce]

theorem chiForce_explicit (g : C19Lattice Site) (p c : Profile Site) (i : Site) :
    chiForce g p c i =
      -((Complex.normSq (p i) + calibrationWell (Complex.normSq (c i)) : ℝ) : ℂ) * c i +
      stencil g c i + star (p i) * stencil g (fun j => c j * p j) i / 361 := by
  have hproduct : c * p = fun j => c j * p j := rfl
  simp [chiForce, polarizedChiForce, hproduct, stencil]

/-- Matter profile obtained by multiplying the envelope by the weak-field scale. -/
def matter (e : ℝ) (A : Profile Site) : Profile Site :=
  fun i => (e : ℂ) * A i

/-- Regulator profile obtained by adding a scaled real deviation to the vacuum level. -/
def regulator (e : ℝ) (V : Site → ℝ) : Profile Site :=
  fun i => ((19 + e * V i : ℝ) : ℂ)

theorem stencil_regulator (g : C19Lattice Site) (e : ℝ) (V : Site → ℝ) (i : Site) :
    stencil g (regulator e V) i = (e : ℂ) * stencil g (fun j => (V j : ℂ)) i := by
  have hc : regulator e V = fun j => (19 : ℂ) + (e : ℂ) * (V j : ℂ) := by
    funext j
    simp [regulator]
  rw [hc, stencil_add, stencil_const, zero_add, stencil_scale]

/-- Exact weighted area row. The product derivative, including neighboring
values of the live regulator, occurs one order after the free stencil. -/
theorem stencil_weighted_matter (g : C19Lattice Site) (e : ℝ)
    (A : Profile Site) (V : Site → ℝ) (i : Site) :
    stencil g (fun j => regulator e V j * matter e A j) i =
      (19 : ℂ) * e * stencil g A i + (e : ℂ) ^ 2 * stencil g (fun j => V j * A j) i := by
  have h : (fun j => regulator e V j * matter e A j) =
      fun j => (19 : ℂ) * e * A j + (e : ℂ) ^ 2 * ((V j : ℂ) * A j) := by
    funext j
    push_cast [regulator, matter]
    ring
  rw [h, stencil_add, stencil_scale, stencil_scale]

end
end C19SchrodingerPoisson
