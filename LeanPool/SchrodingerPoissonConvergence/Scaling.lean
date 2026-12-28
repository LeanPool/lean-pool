/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.Native

/-! # Exact force expansion on the weak matter scale -/

@[expose] public section

namespace C19SchrodingerPoisson

open LeanDirac C19Core.CoarseGraining
noncomputable section

variable {Site : Type}

/-- The retained matter terms are the free stencil and the local rest-energy
shift. This coefficient collects everything multiplying the next power. -/
def psiTail (e V : ℝ) (A K P : ℂ) : ℂ :=
  V * K / 19 + ((19 + e * V : ℝ) : ℂ) * P / 361 -
    ((V ^ 2 + Complex.normSq A : ℝ) : ℂ) * A

/-- This coefficient retains the density load at the next order, the
reciprocal area force, and the full flat-well force. -/
def chiTail (e V : ℝ) (A K P : ℂ) : ℂ :=
  -((Complex.normSq A * V : ℝ) : ℂ) +
    star A * (19 * K + (e : ℂ) * P) / 361 -
    ((3 * e ^ 2 * (38 * V + e * V ^ 2) ^ 5 * (19 + e * V) / 19 ^ 8 : ℝ) : ℂ)

theorem normSq_matter (e : ℝ) (A : Profile Site) (i : Site) :
    Complex.normSq (matter e A i) = e ^ 2 * Complex.normSq (A i) := by
  rw [matter, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

theorem normSq_regulator (e : ℝ) (V : Site → ℝ) (i : Site) :
    Complex.normSq (regulator e V i) = (19 + e * V i) ^ 2 := by
  rw [regulator, Complex.normSq_ofReal]
  ring

theorem psi_force_expansion (g : C19Lattice Site) (e : ℝ)
    (A : Profile Site) (V : Site → ℝ) (i : Site) (K P : ℂ)
    (hK : stencil g A i = (e : ℂ) * K)
    (hP : stencil g (fun j => V j * A j) i = (e : ℂ) * P) :
    psiForce g (matter e A) (regulator e V) i =
      -(361 : ℂ) * e * A i +
        (e : ℂ) ^ 2 * (K - 38 * V i * A i) +
        (e : ℂ) ^ 3 * psiTail e (V i) (A i) K P := by
  rw [psiForce_explicit, stencil_weighted_matter, hK, hP,
    normSq_matter, normSq_regulator]
  have hc : star (regulator e V i) = regulator e V i := by
    rw [regulator, Complex.star_def, Complex.conj_ofReal]
  rw [hc]
  simp only [regulator, matter, psiTail]
  push_cast
  ring

theorem chi_force_expansion (g : C19Lattice Site) (e : ℝ)
    (A : Profile Site) (V : Site → ℝ) (i : Site) (K P U : ℂ)
    (hK : stencil g A i = (e : ℂ) * K)
    (hP : stencil g (fun j => V j * A j) i = (e : ℂ) * P)
    (hU : stencil g (fun j => (V j : ℂ)) i = (e : ℂ) * U) :
    chiForce g (matter e A) (regulator e V) i =
      (e : ℂ) ^ 2 * (U - 19 * (Complex.normSq (A i) : ℂ)) +
        (e : ℂ) ^ 3 * chiTail e (V i) (A i) K P := by
  have well : calibrationWell ((19 + e * V i) ^ 2) =
      3 * e ^ 5 * (38 * V i + e * (V i) ^ 2) ^ 5 / 19 ^ 8 := by
    unfold calibrationWell
    have h : (19 + e * V i) ^ 2 - (19 : ℝ) ^ 2 =
        e * (38 * V i + e * (V i) ^ 2) := by ring
    rw [h, mul_pow]
    ring
  rw [chiForce_explicit, stencil_regulator, stencil_weighted_matter, hK, hP, hU,
    normSq_matter, normSq_regulator, well]
  have he : star (e : ℂ) = (e : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  simp only [regulator, matter, star_mul, he, chiTail]
  push_cast
  ring

end
end C19SchrodingerPoisson
