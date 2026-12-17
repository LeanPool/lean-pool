/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.StencilLimit
public import LeanPool.LatticeDiracDerivation.Gauge.Obstruction

/-! # Transverse stiffness and inertia from the two-field action -/

@[expose] public section
namespace LeanMetric
open LeanDirac LeanGauge
noncomputable section

/-- Both backgrounds along component 2. The jump is transverse in component 0. -/
def pair (r p u v : ℂ) : State Bool :=
  ⟨fun b => ![if b then v else 0, 0, p], fun b => ![if b then u else 0, 0, r]⟩

theorem bond (w : ℝ) (r p u v : ℂ) :
    substrateChiSpringBond (pair r p u v) (edge w) +
    exteriorAreaBond 19 (pair r p u v) (edge w) =
      w / 2 * (Complex.normSq u + Complex.normSq (u * p - r * v) / 361) := by
  simp [substrateChiSpringBond, exteriorAreaBond, pair, edge, density, difference,
    wedge, Fin.sum_univ_succ]
  ring

/-- Transverse bond stiffness from the spring and exterior-area terms on an aligned background. -/
def stiffness (r p u v : ℝ) := u ^ 2 + (p * u - r * v) ^ 2 / 361

/-- Independent background phases, with each perturbation in its own field's phase. -/
theorem phased (w r p u v : ℝ) (a b : ℂ) (ha : Complex.normSq a = 1)
    (hb : Complex.normSq b = 1) :
    let s := pair (a * r) (b * p) (a * u) (b * v)
    substrateChiSpringBond s (edge w) + exteriorAreaBond 19 s (edge w) =
      w / 2 * stiffness r p u v := by
  dsimp only
  rw [bond, show a*u*(b*p)-a*r*(b*v) = (a*b)*((↑(p*u-r*v) : ℂ)) by push_cast; ring]
  simp only [stiffness, map_mul, ha, hb, Complex.normSq_ofReal, one_mul, sq]

theorem inertia (u v : ℝ) :
    kinetic 1 (⟨fun _ : Unit => ![v, 0, 0], fun _ => ![u, 0, 0]⟩ : Velocity Unit)
      = (u ^ 2 + v ^ 2) / 2 := by
  simp [kinetic, density, Fin.sum_univ_succ, Complex.normSq_ofReal]
  ring

/-- All eighteen bonds, for a single linear spatial profile in lattice units. -/
theorem weighted (r p u v x y z : ℝ) :
    (∑ n : C19Neighbor, c19Weight n / 2 *
      stiffness r p (u * (x * c19Coord 0 n + y * c19Coord 1 n + z * c19Coord 2 n))
        (v * (x * c19Coord 0 n + y * c19Coord 1 n + z * c19Coord 2 n))) =
    6 * (x ^ 2 + y ^ 2 + z ^ 2) * stiffness r p u v := by
  rw [← Face.gradient_weight, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  unfold stiffness
  ring

/-- A common scalar multiple of the kinetic form exists precisely on the
vacuum-amplitude locus in this two-dimensional slice. -/
theorem scalar_iff (r p : ℝ) :
    (∃ c : ℝ, ∀ u v : ℝ, stiffness r p u v = c * (u ^ 2 + v ^ 2)) ↔
      p = 0 ∧ r ^ 2 = 361 := by
  constructor
  · rintro ⟨c,h⟩
    have a := h 1 0
    have b := h 0 1
    have d := h 1 1
    unfold stiffness at a b d
    have e : p*r = 0 := by linarith
    rcases mul_eq_zero.mp e with hp|hr
    · subst p
      exact ⟨rfl, by linarith⟩
    · subst r
      nlinarith [sq_nonneg p]
  · rintro ⟨rfl,h⟩
    refine ⟨1, fun u v => ?_⟩
    unfold stiffness
    linear_combination v^2/361 * h

/-- First diagonal coefficient of the transverse spatial response at background amplitude `p`. -/
def m11 (p : ℝ) := 1 + p ^ 2 / 361

/-- Second diagonal coefficient of the transverse spatial response at background amplitude `r`. -/
def m22 (r : ℝ) := r ^ 2 / 361

/-- Coupling coefficient of the transverse spatial response at background amplitudes `r` and `p`. -/
def mix (r p : ℝ) := p * r / 361

/-- Characteristic determinant of the stiffness matrix relative to unit inertia. -/
def poly (r p s : ℝ) := (m11 p - s) * (m22 r - s) - (mix r p) ^ 2

theorem straddle (r p : ℝ) (hr : r ≠ 0) (hp : p ≠ 0) :
    0 < poly r p 0 ∧ poly r p 1 < 0 ∧ 0 < poly r p (1 + (p ^ 2 + r ^ 2) / 361) := by
  have a : 0 < r^2 := sq_pos_of_ne_zero hr
  have b : 0 < p^2 := sq_pos_of_ne_zero hp
  unfold poly m11 m22 mix
  constructor
  · linarith
  constructor <;> linarith

theorem matrix_form (r p u v : ℝ) :
    stiffness r p u v =
      m11 p * u ^ 2 - 2 * mix r p * u * v + m22 r * v ^ 2 := by
  unfold stiffness m11 m22 mix
  ring

theorem spectrum (r p : ℝ) (hr : r ≠ 0) (hp : p ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ poly r p a = 0 ∧ poly r p b = 0 ∧
      a * b = (r / 19) ^ 2 := by
  obtain ⟨h0,h1,_⟩ := straddle r p hr hp
  have hc : Continuous (poly r p) := by unfold poly; fun_prop
  obtain ⟨a,⟨ha,ha'⟩,ea⟩ := intermediate_value_Ioo' (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (poly r p 1) (poly r p 0) from ⟨h1,h0⟩)
  let b := 1+(p^2+r^2)/361-a
  have factor (s : ℝ) : poly r p s = (s-a)*(s-b) := by
    unfold poly m11 m22 mix at ea ⊢
    unfold b
    linear_combination ea
  rw [factor] at h1
  have hb : 1 < b := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr ha'.le) (sub_nonneg.mpr h))) h1
  refine ⟨a,b,ha,ha',hb,ea,?_,?_⟩
  · rw [factor, sub_self, mul_zero]
  · have e := factor 0
    unfold poly m11 m22 mix at e
    linarith

end
end LeanMetric
