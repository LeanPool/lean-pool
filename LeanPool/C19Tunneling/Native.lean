/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Core.Extensions.InfiniteDynamics

/-! # Exact planar reduction of the coupled V40.5 action -/

@[expose] public section
namespace Tunneling

noncomputable section

open Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage1.InfiniteDynamics
open scoped ComplexConjugate BigOperators

/-- A complex scalar amplitude indexed by the longitudinal plane number. -/
abbrev Profile := ℤ → ℂ

/-- Positive C19 difference on the planar quotient, including both directed incidences. -/
def lineLap (u : Profile) (i : ℤ) : ℂ := 12 * (2 * u i - u (i + 1) - u (i - 1))

theorem plane_laplacian (u : Profile) (i : CubicSite) :
    scalarC19Laplacian infiniteGeometry (fun x => u (x 2)) i = lineLap u (i 2) / 2 := by
  norm_num [lineLap, scalarC19Laplacian, infiniteGeometry, c19Coord, c19Weight,
    LeanDirac.c19Coord, LeanDirac.c19Weight,
    Fin.sum_univ_succ, sub_eq_add_neg]
  ring

/-- Both native triplets remain variables on this invariant planar sector. -/
def planarState (p a : Profile) : Field :=
  ⟨fun x => ![0, p (x 2), 0], fun x => ![a (x 2), 0, 0]⟩

/-- The exterior-area amplitude in the selected transverse polarization. -/
def weighted (p a : Profile) : Profile := fun i => a i * p i

/-- Radial well force coefficient at the supplied squared regulator magnitude. -/
def wellSlope (u : ℝ) : ℝ := 3 * (u - 361) ^ 5 / 19 ^ 8

/-- The onsite and exterior-area matter gradient in the planar action reduction. -/
def matterGrad (p a : Profile) (i : ℤ) : ℂ :=
  ((Complex.normSq (a i) + Complex.normSq (p i) : ℝ) : ℂ) * p i +
    conj (a i) * lineLap (weighted p a) i / 361

/-- The reciprocal chi gradient, including the radial well and both bond terms. -/
def regulatorGrad (p a : Profile) (i : ℤ) : ℂ :=
  ((Complex.normSq (p i) + wellSlope (Complex.normSq (a i)) : ℝ) : ℂ) * a i +
    lineLap a i + conj (p i) * lineLap (weighted p a) i / 361

private theorem area_planar (p a : Profile) (x : CubicSite) :
    W (planarState p a) x = ![weighted p a (x 2), 0, 0] := by
  funext j
  fin_cases j <;> simp [planarState, weighted, wedge]

private theorem area_difference_planar (p a : Profile) (x : CubicSite) :
    areaLap (planarState p a) x = ![lineLap (weighted p a) (x 2) / 2, 0, 0] := by
  funext j
  fin_cases j
  · unfold areaLap lap
    simp_rw [area_planar]
    exact plane_laplacian (weighted p a) x
  · simp [areaLap, lap, area_planar, scalarC19Laplacian]
  · simp [areaLap, lap, area_planar, scalarC19Laplacian]

private theorem regulator_difference_planar (a : Profile) (x : CubicSite) :
    lap (fun y => ![a (y 2), 0, 0]) x = ![lineLap a (x 2) / 2, 0, 0] := by
  funext j
  fin_cases j
  · exact plane_laplacian a x
  · simp [lap, scalarC19Laplacian]
  · simp [lap, scalarC19Laplacian]

theorem matter_gradient_planar (p a : Profile) (x : CubicSite) :
    gradP (planarState p a) x = ![0, matterGrad p a (x 2), 0] := by
  unfold gradP
  rw [area_difference_planar]
  unfold matterGradient
  funext j
  fin_cases j <;>
    simp [planarState, adj, c3Add, c3ScaleReal,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal,
      matterGrad, density, Fin.sum_univ_succ]
  ring

theorem regulator_gradient_planar (p a : Profile) (x : CubicSite) :
    gradC (planarState p a) x = ![regulatorGrad p a (x 2), 0, 0] := by
  unfold gradC
  rw [area_difference_planar]
  change regulatorGradient _ _ _ (lap (fun y => ![a (y 2), 0, 0]) x) = _
  rw [regulator_difference_planar]
  unfold regulatorGradient
  funext j
  fin_cases j <;>
    simp [planarState, adj, c3Add, c3ScaleReal,
      LeanDirac.c3Add, LeanDirac.c3ScaleReal, regulatorGrad, wellSlope, density,
      Fin.sum_univ_succ]
  ring

/-- One centered update for a planar component with its native gradient. -/
def step (h : ℝ) (old now force : Profile) : Profile :=
  fun i => 2 * now i - old i - (h : ℂ) ^ 2 * force i

/-- No component projection is applied during evolution. -/
theorem native_planar_step (h : ℝ) (p₀ p a₀ a : Profile) :
    next h (planarState p₀ a₀) (planarState p a) =
      planarState (step h p₀ p (matterGrad p a)) (step h a₀ a (regulatorGrad p a)) := by
  unfold next
  conv_rhs => unfold planarState
  apply congrArg₂ LeanEinstein.V37Substrate.State.mk
  · funext x j
    simp only [advance, matter_gradient_planar]
    fin_cases j <;> simp [planarState, step]
  · funext x j
    simp only [advance, regulator_gradient_planar]
    fin_cases j <;> simp [planarState, step]

/-- A compiled application to the canonical variational step with arbitrary tests. -/
theorem native_planar_variation (h : ℝ) (p₀ p a₀ a : Profile) :
    Step h (planarState p₀ a₀) (planarState p a)
      (planarState (step h p₀ p (matterGrad p a)) (step h a₀ a (regulatorGrad p a))) := by
  rw [← native_planar_step]
  exact next_step h _ _

end

end Tunneling
