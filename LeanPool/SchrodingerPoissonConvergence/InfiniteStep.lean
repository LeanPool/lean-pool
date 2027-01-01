/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.PoissonReference
public import LeanPool.C19Core.Extensions.InfiniteDynamics

/-! # Both residuals also belong to the unrestricted infinite C19 recurrence -/

@[expose] public section

namespace C19SchrodingerPoisson

open LeanDirac C19Core.CoarseGraining LeanEinstein.Stage1.InfiniteDynamics
open Stage1Native.SharedAction
open scoped ComplexConjugate
noncomputable section

/-- Embedding of the two scalar profiles in the native three-component fields. -/
def infiniteState (p c : Profile CubicSite) : Field :=
  ⟨fun i => ![0, p i, 0], fun i => ![c i, 0, 0]⟩

private theorem area_infinite (p c : Profile CubicSite) (i : CubicSite) :
    W (infiniteState p c) i = ![c i * p i, 0, 0] := by
  funext j
  fin_cases j <;> simp [infiniteState, LeanEinstein.V37Substrate.wedge]

private theorem lap_first_component (v : Profile CubicSite) (i : CubicSite) :
    lap (fun j => ![v j, 0, 0]) i = ![-stencil infiniteC19 v i / 2, 0, 0] := by
  funext k
  fin_cases k
  · change Stage1Native.scalarC19Laplacian infiniteGeometry v i =
      -stencil infiniteC19 v i / 2
    rw [infinite_stencil_eq]
    ring
  · simp [lap, Stage1Native.scalarC19Laplacian]
  · simp [lap, Stage1Native.scalarC19Laplacian]

private theorem area_lap_infinite (p c : Profile CubicSite) (i : CubicSite) :
    areaLap (infiniteState p c) i =
      ![-stencil infiniteC19 (fun j => c j * p j) i / 2, 0, 0] := by
  have h : W (infiniteState p c) = fun j => ![c j * p j, 0, 0] :=
    funext (area_infinite p c)
  rw [areaLap, h]
  exact lap_first_component _ i

theorem infinite_matter_gradient (p c : Profile CubicSite) (i : CubicSite) :
    gradP (infiniteState p c) i = ![0, -psiForce infiniteC19 p c i, 0] := by
  unfold gradP
  rw [area_lap_infinite, psiForce_explicit]
  unfold matterGradient
  funext k
  fin_cases k <;>
    simp [infiniteState, adj, Stage1Native.c3Add, Stage1Native.c3ScaleReal,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal,
      LeanEinstein.V37Substrate.density, Fin.sum_univ_three]
  ring

theorem infinite_regulator_gradient (p c : Profile CubicSite) (i : CubicSite) :
    gradC (infiniteState p c) i = ![-chiForce infiniteC19 p c i, 0, 0] := by
  unfold gradC
  rw [area_lap_infinite, chiForce_explicit]
  change regulatorGradient _ _ _ (lap (fun j => ![c j, 0, 0]) i) = _
  rw [lap_first_component]
  unfold regulatorGradient
  funext k
  fin_cases k <;>
    simp [infiniteState, adj, Stage1Native.c3Add, Stage1Native.c3ScaleReal,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal,
      LeanEinstein.V37Substrate.density, Fin.sum_univ_three, calibrationWell]
  ring

/-- The actual infinite action evolves both scalar profiles. No spatial
boundary, prescribed regulator, or projection is part of the update. -/
theorem infinite_native_step (h : ℝ) (pOld cOld p c : Profile CubicSite) :
    next h (infiniteState pOld cOld) (infiniteState p c) =
      infiniteState
        (fun i => scalarCenteredStep h (pOld i) (p i) (psiForce infiniteC19 p c i))
        (fun i => scalarCenteredStep h (cOld i) (c i) (chiForce infiniteC19 p c i)) := by
  unfold next
  conv_rhs => unfold infiniteState
  apply congrArg₂ LeanEinstein.V37Substrate.State.mk
  · funext i k
    simp only [advance, infinite_matter_gradient]
    fin_cases k <;> simp [infiniteState, scalarCenteredStep]
  · funext i k
    simp only [advance, infinite_regulator_gradient]
    fin_cases k <;> simp [infiniteState, scalarCenteredStep]

/-- Both profiles in a free history are determined by the two native layers. -/
def polarizedHistory (h : ℝ) (pOld cOld p c : Profile CubicSite) :
    ℕ → Profile CubicSite × Profile CubicSite
  | 0 => (pOld, cOld)
  | 1 => (p, c)
  | n + 2 =>
    let old := polarizedHistory h pOld cOld p c n
    let now := polarizedHistory h pOld cOld p c (n + 1)
    (fun i => scalarCenteredStep h (old.1 i) (now.1 i) (psiForce infiniteC19 now.1 now.2 i),
     fun i => scalarCenteredStep h (old.2 i) (now.2 i) (chiForce infiniteC19 now.1 now.2 i))

theorem infinite_history_eq (h : ℝ) (pOld cOld p c : Profile CubicSite) (n : ℕ) :
    evolve h (infiniteState pOld cOld) (infiniteState p c) n =
      infiniteState (polarizedHistory h pOld cOld p c n).1
        (polarizedHistory h pOld cOld p c n).2 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 =>
    rw [evolve, ih0, ih1, infinite_native_step, polarizedHistory]

theorem infinite_defects_from_native_step (h e : ℝ) (z : ℂ)
    (prev A future : Profile CubicSite) (oldV V newV : CubicSite → ℝ) (i : CubicSite) :
    let old := infiniteState (fun j => (e : ℂ) * star z * prev j) (regulator e oldV)
    let now := infiniteState (matter e A) (regulator e V)
    let proposed := infiniteState (fun j => (e : ℂ) * z * future j) (regulator e newV)
    let advanced := next h old now
    (proposed.psi i 1 - advanced.psi i 1, proposed.chi i 0 - advanced.chi i 0) =
      (psiDefect infiniteC19 h e z prev A future V i, chiDefect infiniteC19 h e A oldV V newV i)
        := by
  dsimp only
  rw [infinite_native_step]
  rfl

end
end C19SchrodingerPoisson
