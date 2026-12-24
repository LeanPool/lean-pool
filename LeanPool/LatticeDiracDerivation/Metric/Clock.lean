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
public import LeanPool.LatticeDiracDerivation.Metric.Response

/-! # Aligned clock and matter backgrounds -/

@[expose] public section
namespace LeanMetric
open LeanDirac Filter Topology
noncomputable section

/-- Varying aligned backgrounds along component 2 and one transverse component. -/
def fields {S : Type} (r p u v : S → ℂ) : State S :=
  ⟨fun i => ![v i, 0, p i], fun i => ![u i, 0, r i]⟩

/-- Combined spring and exterior-area energy on a directed C19 bond. -/
def cost {S : Type} (s : State S) (e : Bond S) :=
  substrateChiSpringBond s e + exteriorAreaBond 19 s e

/-- Exact spatial excess even when the background varies across the bond. -/
theorem excess {S : Type} (r p u v : S → ℂ) (e : Bond S) :
    let j := fun i => u i * p i - r i * v i
    cost (fields r p u v) e - cost (fields r p 0 0) e =
      e.weight / 2 * (Complex.normSq (u e.target - u e.source) +
        Complex.normSq (j e.target - j e.source) / 361) := by
  simp [cost, fields, substrateChiSpringBond, exteriorAreaBond, density, difference,
    wedge, Fin.sum_univ_succ]
  ring

/-- Algebraic clock readout matching the sphere's radius/19 convention. -/
def clock (r : ℝ) := r / 19

theorem determinant_clock (r p : ℝ) : poly r p 0 = clock r ^ 2 := by
  unfold poly m11 m22 mix clock
  ring

/-- Any two distinct roots, independent of their labeling. -/
theorem product_clock {r p a b : ℝ} (ha : poly r p a = 0)
    (hb : poly r p b = 0) (hne : a ≠ b) : a * b = clock r ^ 2 := by
  have h : (a-b)*(a*b-clock r^2) = 0 := by
    rw [← determinant_clock r p]
    unfold poly at ha hb ⊢
    linear_combination b*ha - a*hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))

/-- A clock deficit d relative to the asymptotic reference. -/
theorem normalized (r p R P d : ℝ) (hR : R ≠ 0) (h : r = R * (1 - d)) :
    poly r p 0 / poly R P 0 = (1 - d) ^ 2 := by
  rw [determinant_clock, determinant_clock, h]
  unfold clock
  field_simp

/-- Transfer only a supplied far-field asymptotic. No exchange of mesh and distance limits. -/
theorem tail (d L : ℕ → ℝ) (m : ℝ) (hd : Tendsto d atTop (𝓝 0))
    (h : Tendsto (fun n => L n * d n) atTop (𝓝 m)) :
    Tendsto (fun n => L n * (1 - (1 - d n) ^ 2)) atTop (𝓝 (2 * m)) := by
  have e : (fun n => L n * (1-(1-d n)^2)) = fun n => (2-d n)*(L n*d n) := by
    funext n
    ring
  rw [e]
  simpa using ((tendsto_const_nhds (x := (2:ℝ))).sub hd).mul h

/-- Sensitivity test for interpreting both normalized roots as squared speeds.
The deficit d is dimensionless. No such interpretation is assumed by the action. -/
theorem slopes (a b : ℝ → ℝ) (x y : ℝ)
    (ha : HasDerivAt a x 0) (hb : HasDerivAt b y 0)
    (a0 : a 0 = 1) (b0 : b 0 = 1)
    (h : ∀ᶠ d in 𝓝 (0 : ℝ), a d * b d = (1 - d) ^ 2) : x + y = -2 := by
  have k : HasDerivAt (fun d : ℝ => (1-d)^2) (-2) 0 := by
    convert ((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2 using 1
    norm_num
  have e := (ha.mul hb).unique (k.congr_of_eventuallyEq h)
  simpa [a0,b0] using e

theorem gr_test (a b : ℝ → ℝ) (ha : HasDerivAt a (-4) 0)
    (hb : HasDerivAt b (-4) 0) (a0 : a 0 = 1) (b0 : b 0 = 1)
    (h : ∀ᶠ d in 𝓝 (0 : ℝ), a d * b d = (1 - d) ^ 2) : False := by
  linarith [slopes a b _ _ ha hb a0 b0 h]

end
end LeanMetric
