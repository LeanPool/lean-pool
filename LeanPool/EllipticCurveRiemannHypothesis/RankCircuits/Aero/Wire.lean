/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Hub
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Copy
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bose.Assembly

/-! # Wire routing -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector
    Bose Device

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]

namespace Inner
open scoped Classical in
/-- Classical decidability of equality of sites of the scene `S`. -/
scoped instance decSite : DecidableEq S.Site := fun _ _ => Classical.propDecidable _
variable (d : Inner K L) (m : Mean (d.Rep S))

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Classical in
/-- The `Air` structure of an apartment, with floor metric given by the representative's price. -/
def air (p : d.Rep S) (a : S.Apt E) :
    Air (d.State S) (FloorSpace E) L S.Site where
  u := p.u
  site _ := a.site
  av := d.w
  width i := i.price.width
  price := d.price
  metric x y := p.good.step (.apt a x y)

open scoped Classical in
lemma limit_width [MeasurableSpace E] [BorelSpace E] (p : d.Rep S)
    (a : S.Apt E) {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    Tendsto (fun i => i.price.width (s.image a.site)) p.f (𝓝 (gwidth s)) :=
  (d.air p a).width_limit s hs

end

variable [Finite α] [Nonempty α]

open scoped Classical in
lemma toll_wire {I : Type} [Fintype I] [Nonempty I] (a : I → S.Site)
    {w} (hw : Quote m (fun i => i.price.width (Finset.univ.image a)) w) :
    d.toll m (∑ j, record (a j) (@id α)) = w * Real.log (Nat.card α) := by
  refine (Quote.rate ?_)
  refine (hw.mul_const _).congr (fun i => ?_)
  simp only [spot,map_sum,raw_record,cost_stamps,EReal.toReal_coe]
  exact congrArg (· * _) (d.width i (Finset.univ_nonempty.image a)).symm

open scoped Classical in
lemma toll_pair {p q : S.Site} {w} (h : Scene.Step p q w) :
    d.toll m (record p (@id α) + record q id) = w * Real.log (Nat.card α) := by
  let a (b : Bool) := if b then p else q
  have hw : Quote m (fun i => i.price.width (Finset.univ.image a)) w := by
    simpa [a,QPrice.dist] using step_quote m h
  simpa [a] using d.toll_wire (α:=α) m a hw

open scoped Classical in
lemma raw_copy (i : d.State S) {x : Config S K α} {I : Type} (a : I → S.Site)
    {s r : Finset I} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ j ∈ s, x.Holds (a j) f) :
    d.raw i (x + ∑ j ∈ r, record (a j) f) ≤ d.raw i x +
      coin ((i.price.width (r.image a) - i.price.width (s.image a)) * rangeLog f) := by
  have := d.algClosed
  have hh : Hand (d.raw i x) (∑ k ∈ s.image a, stamp _ k f) := by
    refine hand_sum fun k hk => ?_
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    exact d.raw_hand i (h j hj)
  simp only [map_add,map_sum,raw_record]
  refine hh.pay (le_trans ?_ (stamps_copy (d.price i) (hs.image a)
    (Finset.image_subset_image hr) f))
  exact (stock_sum (fun _ _ => stock_stamp ..)).gather (fun _ hj =>
    Finset.single_le_sum (f:=fun k => stamp (d.market i) k f) (fun _ _ => (stock_stamp ..).pos)
        (Finset.mem_image_of_mem a hj))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (a : S.Apt E)

open scoped Classical in
lemma toll_diag {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    d.toll m (∑ j ∈ s, record (a.site j) (@id α)) =
      gwidth s * Real.log (Nat.card α) := by
  have := hs.to_subtype
  rw [← Finset.sum_coe_sort]
  apply d.toll_wire
  refine quote m (fun p => ?_)
  rw [show Finset.univ.image (fun j : s => a.site j) = s.image a.site by ext; simp]
  exact d.limit_width p a hs

open scoped Classical in
lemma toll_copy {x : Config S K α} (hx : x.Valid)
    {s r : Finset (FloorSpace E)} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ j ∈ s, x.Holds (a.site j) f) :
    d.toll m (x + ∑ j ∈ r, record (a.site j) f)
      ≤ d.toll m x + (gwidth r - gwidth s) * rangeLog f :=
  d.toll_le_pay m (hx.add (by simp)) hx
    (quote m fun p => ((d.limit_width p a (hs.mono hr)).sub (d.limit_width p a hs)).mul_const _)
    (fun i => d.raw_copy i a.site hs hr h)

end Inner
end OAI.NumberTheory.RankCircuits.Aero
