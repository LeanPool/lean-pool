/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Realizes

/-! # Uniqueness for maps with the same left-trivialized derivative -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Integration
open Weighted Large
omit [Fintype ι]

variable {S A B : E →L[ℝ] E} {P Q F G : E → X} {u : E}
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)

variable {m n : X → X}

local notation "φ" => extChartAt I (1:X)
omit [I.Boundaryless] [FiniteDimensional ℝ E]


theorem compare (a : Body I P u A) (b : Body I Q u A) (d : MDifferentiableAt 𝓘(ℝ, E) I F u)
    {w : X} (p : P u = w) (q : Q u = w)
    (j : w * F u ∈ (φ).source) :
    fderiv ℝ (fun z => φ (P z * F z)) u = fderiv ℝ (fun z => φ (Q z * F z)) u := by
  let L : X × X → E := fun z => φ (z.1*z.2)
  have c : MDifferentiableAt (I.prod I) 𝓘(ℝ,E) L (w,F u) :=
    ((contMDiffAt_extChartAt' (I:=I) (n:=∞) (x:=(1:X)) (by simpa using j)).comp _
      ((contMDiff_fst.mul contMDiff_snd : ContMDiff (I.prod I) I ∞ (fun z : X × X => z.1*z.2))
      (w,F u))).mdifferentiableAt (by simp)
  have h {R : E → X} (k : Body I R u A) (e : R u = w) (v : E) :
      fderiv ℝ (fun z => φ (R z * F z)) u v = mfderiv (I.prod I) 𝓘(ℝ,E) L (w,F u)
        (mulInvariantVectorField ((T).symm (A v)) w,mfderiv 𝓘(ℝ,E) I F u v) := by
    clear p q; subst w
    have m := k.1.prodMk d
    have t := mfderiv_comp_apply u c m v
    erw [mfderiv_prodMk k.1 d,ContinuousLinearMap.prod_apply,k.2,mfderiv_eq_fderiv] at t
    exact t
  ext v
  exact (h a p v).trans (h b q v).symm

theorem equal_on {ρ : ℝ} (i : P 0 = Q 0) (o : 0 < ρ)
    (j : ∀ u ∈ ball (0 : E) ρ, P u * (Q u)⁻¹ ∈ (φ).source ∧
      ∃ A, Body I P u A ∧ Body I Q u A) (k : u ∈ ball (0 : E) ρ) : P u = Q u := by
  let R := fun z => φ (P z * (Q z)⁻¹)
  have a (z) (l : z ∈ ball (0:E) ρ) : HasFDerivAt R (0:Op) z := by
    obtain ⟨e,A,p,q⟩ := j z l
    let x := P z * (Q z)⁻¹
    have b : Body I (fun t => x*Q t) z A := by
      simpa using (body_const z x).mul q
    have iq : MDifferentiableAt 𝓘(ℝ,E) I (fun t => (Q t)⁻¹) z :=
      ((contMDiff_inv (I:=I) (n:=∞) (Q z)).mdifferentiableAt (by simp)).comp z q.1
    have d := compare (F:=fun t => (Q t)⁻¹) p b iq rfl (by simp [x]) e
    rw [show (fun t => φ (x * Q t * (Q t)⁻¹)) = fun _ => φ x by ext; simp,fderiv_fun_const] at d
    change fderiv ℝ R z = 0 at d
    rw [← d]
    have c := (((contMDiff_fst.mul contMDiff_snd : ContMDiff (I.prod I) I ∞
      (fun z : X × X => z.1*z.2)) (P z,(Q z)⁻¹)).mdifferentiableAt (by simp)).comp z
        (p.1.prodMk iq)
    have m : MDifferentiableAt I 𝓘(ℝ,E) φ (P z * (Q z)⁻¹) :=
      (contMDiffAt_extChartAt' (n:=∞) (by simpa using e)).mdifferentiableAt (by simp)
    exact (m.comp z c).hasMFDerivAt.hasFDerivAt.differentiableAt.hasFDerivAt
  have t := (convex_ball (0:E) ρ).is_const_of_fderivWithin_eq_zero
    (fun s p => (a s p).differentiableAt.differentiableWithinAt)
    (fun s p => by rw [fderivWithin_of_isOpen isOpen_ball p,(a s p).fderiv]) k (mem_ball_self o)
  have e := (φ).injOn (j _ k).1 (j _ (mem_ball_self o)).1 t
  exact mul_inv_eq_one.mp (by simpa [i] using e)

end Integration
end Horizontal
end
end LiYau
