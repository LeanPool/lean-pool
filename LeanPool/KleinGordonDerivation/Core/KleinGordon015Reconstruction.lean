/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon014EvolutionConvergence
public import Mathlib.Algebra.Order.Floor.Ring

/-! Piecewise constant reconstruction at physical points. The spatial scale is
part of the readout. The underlying scalar step and the reference equations
are exactly those used for the stage 14 estimate. -/

@[expose] public section
namespace KleinGordonFormal
noncomputable section
open Filter
open scoped Topology

/-- Continuum position expressed as three real coordinates. -/
abbrev Location := ℝ × ℝ × ℝ

/-- Index of the mesh cell containing the point. -/
def cell (h : ℝ) (x : Location) : Site :=
  (⌊x.1/h⌋, ⌊x.2.1/h⌋, ⌊x.2.2/h⌋)

/-- Continuum location of the indexed lower corner. -/
def corner (h : ℝ) (i : Site) : Location :=
  (h * i.1, h * i.2.1, h * i.2.2)

/-- Sum of the absolute coordinate differences. -/
def separation (x y : Location) :=
  |x.1-y.1| + |x.2.1-y.2.1| + |x.2.2-y.2.2|

theorem cell_error {h : ℝ} (hh : 0 < h) (x : Location) :
    separation x (corner h (cell h x)) ≤ 3 * h := by
  have axis (r : ℝ) : |r - h * ⌊r/h⌋| ≤ h := by
    have lo := (le_div_iff₀ hh).mp (Int.floor_le (r/h))
    have hi := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (r/h))
    rw [abs_of_nonneg (by nlinarith : 0 ≤ r - h * ⌊r/h⌋)]
    nlinarith
  unfold separation corner cell
  dsimp
  linarith [axis x.1,axis x.2.1,axis x.2.2]

/-- A physical-coordinate reference with the indicated samples and a spatial
Lipschitz constant. This condition is independent of the computed solution. -/
structure Reference (h L : ℝ) (u : Site → ℝ) where
  /-- Function on continuous spatial coordinates. -/
  value : Location → ℝ
  /-- Agreement with the given site values at mesh corners. -/
  samples : ∀ i, value (corner h i) = u i
  /-- Lipschitz estimate in the coordinate sum distance. -/
  lipschitz : ∀ x y, |value x - value y| ≤ L * separation x y

theorem reconstruction_error {h L E : ℝ} {u v : Site → ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (r : Reference h L u) (hv : ∀ i, |u i - v i| ≤ E) (x : Location) :
    |r.value x - v (cell h x)| ≤ E + L * (3 * h) := by
  let i := cell h x
  have hz := (r.lipschitz x (corner h i)).trans
    (mul_le_mul_of_nonneg_left (cell_error hh x) hL)
  rw [r.samples] at hz
  exact (abs_sub_le _ (u i) _).trans ((add_le_add hz (hv i)).trans_eq (add_comm _ _))

theorem reconstruction_converges
    {α : Type*} {l : Filter α}
    (T Mt : ℝ)
    (dt E0 Ms : α → ℝ) (steps : α → ℕ)
    (f : α → Wave) (initial : α → ScalarPhase)
    (hMt : 0 ≤ Mt)
    (hdtPos : ∀ a, 0 < dt a) (hdtOne : ∀ a, dt a ≤ 1)
    (hE0 : ∀ a, 0 ≤ E0 a) (hMs : ∀ a, 0 ≤ Ms a)
    (horizon : ∀ a, (steps a : ℝ) * dt a ≤ T)
    (hKG : ∀ a t x,
      kgOperator speedSq (square chi0) (f a) t
        (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2 = 0)
    (isotropic : ∀ a, C19IsotropicWave (f a))
    (htsmooth : ∀ a x, ContDiff ℝ 4 (timeLine (f a) x))
    (htfourth : ∀ a x s,
      |iteratedDeriv 4 (timeLine (f a) x) s| ≤ Mt)
    (hssmooth : ∀ a t x b, b ∈ positiveBonds →
      ContDiff ℝ 4 (bondLine (f a) t x b))
    (hsfourth : ∀ a t x b, b ∈ positiveBonds → ∀ s,
      |iteratedDeriv 4 (bondLine (f a) t x b) s| ≤ Ms a)
    (hinitial : ∀ a, PhaseErrorBound
      (phaseFromLayers (dt a) (sampledTrajectory (dt a) (f a)) 0)
      (initial a) (E0 a))
    (hdtLimit : Tendsto dt l (𝓝 0))
    (hE0Limit : Tendsto E0 l (𝓝 0))
    (hMsLimit : Tendsto Ms l (𝓝 0))
    (h : α → ℝ) (L : ℝ) (hh : ∀ a, 0 < h a) (hL : 0 ≤ L)
    (hlim : Tendsto h l (𝓝 0))
    (p : ∀ a, Reference (h a) L
      (phaseFromLayers (dt a) (sampledTrajectory (dt a) (f a)) (steps a)).position)
    (v : ∀ a, Reference (h a) L
      (phaseFromLayers (dt a) (sampledTrajectory (dt a) (f a)) (steps a)).velocity)
    (x : α → Location) :
    Tendsto (fun a => (p a).value (x a) -
      (nativePhaseEvolution (dt a) (initial a) (steps a)).position (cell (h a) (x a))) l (𝓝 0) ∧
    Tendsto (fun a => (v a).value (x a) -
      (nativePhaseEvolution (dt a) (initial a) (steps a)).velocity (cell (h a) (x a))) l (𝓝 0) := by
  have bound (a : α) := smooth_standard_KG_native_evolution_bound
      (dt a) (E0 a) Mt (Ms a) T (steps a) (f a) (initial a)
      (hdtPos a) (hdtOne a) (hE0 a) hMt (hMs a) (horizon a)
      (hKG a) (isotropic a) (htsmooth a) (htfourth a)
      (hssmooth a) (hsfourth a) (hinitial a)
  have he : Tendsto (fun a => smoothErrorEnvelope T Mt (dt a) (E0 a) (Ms a) +
      L * (3 * h a)) l (𝓝 0) := by
    simpa using (smoothErrorEnvelope_tendsto_zero T Mt dt E0 Ms
      hdtLimit hE0Limit hMsLimit).add ((hlim.const_mul 3).const_mul L)
  constructor
  · exact squeeze_zero_norm (fun a => by
      rw [Real.norm_eq_abs]
      exact reconstruction_error (hh a) hL (p a) (bound a).1 (x a)) he
  · exact squeeze_zero_norm (fun a => by
      rw [Real.norm_eq_abs]
      exact reconstruction_error (hh a) hL (v a) (bound a).2 (x a)) he

end
end KleinGordonFormal
