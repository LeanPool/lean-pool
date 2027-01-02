/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Compass
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Route
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Dial and fleet of a compass -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

open Square Igneous Freeze VF ScaleSeq Assembly Por

/-- Origin arc grove. -/
def canopy (D : Dial) (p : Nat.Primes) (a : D.Arc) : Grove where
  prime := p
  a := hexp ((D.shell p).left a)
  b := hexp ((D.shell p).left a + (D.shell p).ℓ)

theorem canopy_well (D : Dial) {ξ : ℝˢ} (sx : Size ξ (D.n : ℝˢ)⁻¹)
    (p : Nat.Primes) (a : D.Arc) :
    (canopy D p a).Well ξ := by
  dsimp only [canopy,Grove.Well,Grove.ell]
  let P := D.shell p
  have hs := P.short
  have h := P.hd
  shadow_part ℝˢ at h
  have sz : Size P.ℓ ξ := by
    change Size (std P.d / (D.n:ℝˢ)) ξ
    trop +ring only [sx,h,D.large]
  refine ⟨?_, ?_, ?_⟩
  · change Size (hexp (P.left a)) 1
    have := P.placement a
    have hl : 1 ≤ hexp (P.left a) ∧ hexp (P.left a) ≤ std (Real.exp P.d) := by
      have k := hs.1
      standardize with k this; exact ⟨Real.one_le_exp this.1, Real.exp_le_exp.mpr (by linarith)⟩
    trop only [hl]
  · change hexp (P.left a) < hexp (P.left a + P.ℓ)
    have := hs.1
    standardize with this
    exact Real.exp_strictMono (lt_add_of_pos_right _ this)
  · convert sz using 1
    change hlog (hexp (P.left a + P.ℓ) / hexp (P.left a)) = P.ℓ
    standardize
    rw [← Real.exp_sub,Real.log_exp]
    ring

variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ}

namespace Compass
variable (R : Compass F ξ ε)

include R in
private lemma arc_round : ξ⁻¹ ≤ (hnceil ξ⁻¹ : ℝˢ) ∧ (hnceil ξ⁻¹ : ℝˢ) ≤ ξ⁻¹+1 := by
  have h : 0 ≤ ξ⁻¹ := by trop only [R.arc]
  standardize with h; exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one h).le⟩

/-- The dial with `⌈1/ξ⌉` arcs, large and testable by the arc estimates of the compass. -/
def dial (R : Compass F ξ ε) : Dial where
  n := hnceil ξ⁻¹
  large := by trop only [R.arc,R.arc_round]

  test := by rw [testable_iff_card,hcard_hFin]; trop only [R.arc,R.arc_round]

lemma arc_size : Size ξ (R.dial.n:ℝˢ)⁻¹ := by
  dsimp only [dial]; trop only [R.arc,R.arc_round]

lemma well (p : Nat.Primes) (a : R.dial.Arc) :
    (canopy R.dial p a).Well ξ := canopy_well _ R.arc_size _ _

/-- The fleet of ribs on the dial whose vanes are read from the hot table at each canopy. -/
def fleet : Fleet R.dial (airspace z) z.E.θ where
  rib p hp := {
    wind a := (R.table.hot (canopy R.dial p a) hp (R.well _ _)).vane
    sin_ne := R.sharp p hp }

/-- The tracks of the fleet of the compass. -/
def tracks (R : Compass F ξ ε) : Window.Tracks (airspace z) z.E.θ := R.fleet.tracks

end Compass
end OAI.NumberTheory.RankCircuits.Collision
