/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179.PrivateRotation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

/-! # Clock Sieve

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179
open Matrix
variable {K F : Type*} [Field K] [Field F]
theorem quartet_map (ι : K →+* F) (U : Cell → K) :
    ι.mapMatrix (quartet U) = quartet (ι ∘ U) := by
  ext r c; fin_cases c <;> simp [quartet, RingHom.mapMatrix_apply, Matrix.map_apply]
theorem exp_pivots_nonsingular (U : Cell → K) (z : K) (R : PivotRotations U z)
    (ι : K →+* ℂ) (slope : ℝ) (hs : 0 < slope) (a : Cell → ℝ) (ha : StrictMono a)
    (evalU : ∀ i, ι (U i) = ((Real.exp (slope * a i) : ℝ) : ℂ)) :
    (quartet (fun i => Real.exp (slope*a i))).det ≠ 0 := by
  let E := fun i => Real.exp (slope*a i)
  have mono : StrictMono E := fun i j h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (ha h) hs)
  have sep (i j : Cell) (hij : i < j) : U i * (U j)⁻¹ ≠ U j * (U i)⁻¹ := by
    intro h
    have hc := congrArg ι h
    simp only [map_mul,map_inv₀,evalU,←Complex.ofReal_inv,←Complex.ofReal_mul,Complex.ofReal_inj]
      at hc
    change E i * (E j)⁻¹ = E j * (E i)⁻¹ at hc
    have hi : 0<E i := Real.exp_pos _
    have hj : 0<E j := Real.exp_pos _
    field_simp [hi.ne',hj.ne'] at hc
    exact (ne_of_lt (mono hij)) (by nlinarith)
  have hdet := private_quartet_nonsingular U z R (sep 0 5 (by decide)) (sep 7 10 (by decide))
  have he : ι ∘ U = Complex.ofRealHom ∘ E := funext evalU
  intro hz;apply hdet;apply ι.injective
  rw [map_zero,ι.map_det,quartet_map,he,←quartet_map,←Complex.ofRealHom.map_det,show (quartet
    E).det=0 from hz,map_zero]
/-- The cell at a given offset from the start of a sampled quartet. -/
def atRow (r : Rows) (n : ℕ) : Cell := Fin.ofNat 12 (starts r+n)
/-- The common outer-to-middle difference relation on the four sampled rows. -/
def fourRowTrace (g : Cell → ℝ) (τ : ℝ) : Prop :=
  ∀ r, g (atRow r 3)-g (atRow r 0)=τ*(g (atRow r 2)-g (atRow r 1))
/-- The offset h and common trace τ are arbitrary physical reals, not elements
on which any of the rotation automorphisms need to act. -/
theorem excludes_shifted_trace (slope : ℝ) (a : Cell → ℝ)
    (nonsing : (quartet (fun i => Real.exp (slope * a i))).det ≠ 0) (h τ : ℝ) :
    ¬ fourRowTrace (fun i => Real.cosh (slope*a i+h)) τ := by
  intro fit
  let E := fun i => Real.exp (slope*a i)
  let v : Rows → ℝ := ![Real.exp h,Real.exp (-h), -τ*Real.exp h,-τ*Real.exp (-h)]
  have double (i : Cell) : 2*Real.cosh (slope*a i+h)=E i*Real.exp h+(E i)⁻¹*Real.exp (-h) := by
    simp [E,Real.cosh_eq,Real.exp_add,Real.exp_neg];ring
  have ker : quartet E *ᵥ v=0 := by
    funext r
    change (∑ j, quartet E r j*v j) = 0
    simp [Fin.sum_univ_four,quartet,v]
    have eqn := fit r
    linear_combination (norm := (simp [atRow]; ring)) 2*eqn - double (atRow r 3) + double (atRow r
      0) +
      τ*double (atRow r 2) - τ*double (atRow r 1)
  have z := congrFun (Matrix.eq_zero_of_mulVec_eq_zero nonsing ker) 0
  exact (Real.exp_ne_zero h) z
end C179
