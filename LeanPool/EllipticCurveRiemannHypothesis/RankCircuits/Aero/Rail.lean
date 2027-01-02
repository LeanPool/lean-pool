/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Car
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Bias
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.PriceGeometry.Landscape

/-! # Rent drift along rails -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector
    Bose Device

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}

open Geo PF
namespace Truss
variable {T : Truss K α}

open scoped Classical in
/-- Three clock points on train. -/
structure Rail (T : Truss K α) (S : Scene) where
  /-- The train of cars on the truss in the scene. -/
  train : T.Train S
  /-- The first real clock point `x`. -/
  x : ℝ
  /-- The second real clock point `y`. -/
  y : ℝ
  /-- The third real clock point `r`. -/
  r : ℝ

namespace Rail

variable (g : T.Rail S)

open scoped Classical in
/-- The affine interpolation between `g.x` and `g.y` at the coordinate of the knot `u`. -/
def clock (u : Knot) := (1-coord g.r u)*g.x + coord g.r u*g.y
open scoped Classical in
/-- The site of leg `d` at the time given by the knot `u`. -/
def site (d) (u) := g.train.site d (g.clock u)
open scoped Classical in
/-- The train position with each leg at the time given by its grid coordinate. -/
def pos (z : Grid T.Leg) := g.train.park (g.clock ∘ z)

open scoped Classical in
lemma placement (z : Grid T.Leg) : place g.site z = seat (g.pos z) := by
  rw [pos,Train.seat_park]; rfl

open scoped Classical in
/-- The speed of leg `d` times `g.y - g.x`. -/
def diff (d) := g.train.speed d * (g.y-g.x)
open scoped Classical in
/-- The absolute value of `diff d`. -/
def length (d) := |g.diff d|
open scoped Classical in
/-- The election grade, negated when `diff d` is negative. -/
def pitch (e : T.Election n) (t d) :=
  if 0 ≤ g.diff d then e.grade t d else -e.grade t d

variable (e : T.Election n)

open scoped Classical in
lemma pitch_abs (t d) : |g.pitch e t d| = |e.grade t d| := by
  unfold pitch; split <;> simp

open scoped Classical in
lemma pitch_mul (t d) :
    g.length d * g.pitch e t d = g.diff d * e.grade t d := by
  unfold length pitch
  split
  · rw [abs_of_nonneg ‹_›]
  · rw [abs_of_neg (lt_of_not_ge ‹_›),neg_mul_neg]

open scoped Classical in
lemma rent_park (t : ℝ) (a : T.Leg → ℝ) :
    (e.script t).rent (g.train.park a) =
      (e.script t).rent (g.train.ride 0) +
        ∑ d, a d * g.train.speed d * e.grade t d := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Train.park, Train.plusAt, Train.minusAt, Script.rent_eq, Train.ride, mul_zero,
      add_zero, sub_zero, Train.speed, Sum.elim_inl, Election.grade, Finset.sum_const_zero,
      Sum.elim_inr, id_eq, ← Finset.sum_add_distrib, zero_add]
  exact Finset.sum_congr rfl fun i _ => by
      unfold Election.gap Election.script Script.gap
      dsimp
      ring

open scoped Classical in
lemma drift (t : ℝ) :
    Drift g.r g.length (g.pitch e t) (fun z => (e.script t).rent (g.pos z)) := by
  intro z d u
  dsimp only [pos]
  rw [pitch_mul,rent_park,rent_park,add_assoc,add_right_inj]
  rw [← sub_eq_iff_eq_add',← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · simp [clock,diff]
    ring
  · intro d' _ hne; simp [hne]

open scoped Classical in
lemma pitch_cap [Finite α] [Nonempty α] :
    ∃ C, ∀ t, 1 ≤ t → ∀ d, mass ((e.script t).layout.Leg d) ≤ C + |g.pitch e t d| := by
  choose c hc using e.leg_grade
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C,fun t ht d => ?_⟩
  rw [pitch_abs]
  exact (hc d t ht).trans (add_le_add (hC (Set.mem_range_self _)) (le_abs_self _))

variable {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ} (p : Rep S v na k)

open scoped Classical in
lemma error (d : T.Leg) (x y : ℝ) :
    Tendsto (fun i : State S v na k =>
      abs (i.price.dist (g.train.site d x) (g.train.site d y) - |g.train.speed d * (x-y)|) *
        (1 + |e.grade i.t d|)) p.f (𝓝 0) := by
  cases d
  · rename_i d
    simp [Election.grade]
    simpa using! ((p.good.step ((g.train.car d).step x y)).sub_const |(g.train.car d).rate *
        (x-y)|).abs
  · rename_i d
    obtain ⟨a,b,ha,hb,h⟩ := g.train.faster d x y
    simp_rw [ha,hb,← h]
    simp_rw [mul_add,mul_one,← abs_mul]
    have hnorm := (p.good.step (.core a b)).sub_const (dist a b)
    obtain ⟨w,hw⟩ := e.grade_affine (.inr d)
    have hadd := ((p.good.core_fast a b).mul_const w).add
      (hnorm.mul_const (e.grade 1 (.inr d)))
    convert hnorm.abs.add hadd.abs using 2
    · rw [hw]
      congr 2; ring
    · simp

open scoped Classical in
lemma near {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in p.f, ∀ d,
      Near i.price.dist (g.site d) g.r (g.length d) (g.pitch e i.t d) η := by
  simp only [Near,eventually_all]
  intro d a b
  have he : |coord g.r a - coord g.r b| * g.length d =
      |g.train.speed d * (g.clock a - g.clock b)| := by
    rw [length,diff,← abs_mul]
    congr 1
    unfold clock
    ring
  simp_rw [pitch_abs,he]
  exact (g.error e p d ..).eventually (ge_mem_nhds hη)

open scoped Classical in
lemma site_cap :
    ∃ C, ∀ᶠ i in p.f, i.price.dist 0 0 ≤ C ∧ ∀ d u, i.price.dist 0 (g.site d u) ≤ C := by
  let f : Option (T.Leg × Knot) → S.Site := fun x =>
    Option.elim x 0 (fun y => g.site y.1 y.2)
  have hb x : ∃ c, ∀ᶠ i in p.f, i.price.dist 0 (f x) ≤ c := by
    obtain ⟨d,h⟩ := step_zero (f x)
    exact (p.good.step h).isBoundedUnder_le
  choose c hc using hb
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C,(eventually_all.mpr hc).mono fun i hi => ⟨(hi none).trans (hC (Set.mem_range_self _)),
    fun d u => (hi (some (d,u))).trans (hC (Set.mem_range_self _))⟩⟩

end Rail
end Truss
end OAI.NumberTheory.RankCircuits.Aero
