/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Strict
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Case

/-! # Configuration fixture with sliders -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector
    Bose Device

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}

open scoped Classical in
/-- Indexing, separating position-dependent data. -/
structure Truss (K α : Type) [Field K] where
  /-- The finite type `R` indexing the runners of the truss. -/
  R : Type
  /-- The finite type `I` of indices carrying bands and readings. -/
  I : Type
  [finiteR : Fintype R]
  [finiteI : Fintype I]
  /-- The equivalence relation on `α` attached to each element of `R`. -/
  rel : R → Setoid α
  /-- The band attached to each index. -/
  band : I → Band
  /-- The algebraic integer reading of each element of `α` at each index. -/
  read : I → α → 𝓞 K

open scoped Classical in
attribute [instance] Truss.finiteR Truss.finiteI

namespace Truss
variable (T : Truss K α)

open scoped Classical in
/-- Sliders. -/
@[ext] structure Pos (S : Scene) where
  /-- The site of the scene assigned to each element of `T.R` by the slider position. -/
  point : T.R → S.Site
  /-- The real slider value at the plus end of each index. -/
  plus : T.I → ℝ
  /-- The real slider value at the minus end of each index. -/
  minus : T.I → ℝ

open scoped Classical in
/-- Legs: records + (plus,minus). -/
abbrev Leg := T.R ⊕ (T.I ⊕ T.I)

open scoped Classical in
/-- The class map of the relation of `r`. -/
def label (r : T.R) := Quotient.mk (T.rel r)

variable {T} (p : T.Pos S)

open scoped Classical in
/-- The site of each leg: a point, or the core of a plus or minus position. -/
def seat : T.Leg → S.Site :=
  Sum.elim p.point (Sum.elim (S.core ∘ p.plus) (S.core ∘ p.minus))

open scoped Classical in
/-- The sensor of index `i`, centred at the midpoint of its plus and minus positions with half their
difference as size. -/
def unit (i : T.I) : Sensor K α where
  band := T.band i
  read := T.read i
  center := (p.plus i + p.minus i) / 2
  size := (p.plus i - p.minus i) / 2

open scoped Classical in
@[simp] lemma unit_plus (i) : (unit p i).plus = p.plus i := by
  simp [Sensor.plus,unit]; ring

open scoped Classical in
@[simp] lemma unit_minus (i) : (unit p i).minus = p.minus i := by
  simp [Sensor.minus,unit]; ring

open scoped Classical in
/-- The configuration of records at the points and sensors for all units. -/
def showAt : Config S K α :=
  ∑ r, record (p.point r) (T.label r) + ∑ i, sensor (unit p i)

open scoped Classical in
/-- The labels of all relations jointly distinguish elements. -/
def Separates (T : Truss K α) : Prop :=
  ∀ a b, (∀ r, T.label r a = T.label r b) → a = b

open scoped Classical in
lemma sep_iff : (showAt p).Sep ↔ T.Separates := by
  simp [Config.Sep,showAt,Separates,Multiset.mem_sum]

open scoped Classical in
lemma good_iff : (showAt p).Good ↔ ∀ i, p.minus i ≤ p.plus i := by
  simp [showAt,unit, le_div_iff₀ (by norm_num : (0:ℝ)<2)]

open scoped Classical in
lemma strict_iff : Strict (showAt p) ↔ ∀ i, p.minus i < p.plus i := by
  simp [showAt,Strict,unit,Multiset.mem_sum]

open scoped Classical in
/-- The position scaled by `r`. -/
def magnify (r : ℝ) : T.Pos S where
  point x := r • p.point x
  plus i := r * p.plus i
  minus i := r * p.minus i

open scoped Classical in
lemma seat_magnify {r : ℝ} (hr : 0 ≤ r) :
    seat (magnify p r) = fun d => r • seat p d := by
  funext d; rcases d with _ | _ | _ <;> simp [seat,magnify,Scene.smul_core hr]

open scoped Classical in
lemma show_magnify (r : ℝ) :
    showAt (magnify p r) = Config.scale r (showAt p) := by
  simp [showAt,unit,magnify,← Config.mask.eq_def, ← mul_add,← mul_sub,mul_div_assoc]

variable {x y z : Config S K α} {t : ℝ}

open scoped Classical in
/-- The position `r` is the mixture of `p` and `q` with parameter `t`. -/
structure Lerp (t : ℝ) (p q r : T.Pos S) : Prop where
  point (d) : Scene.Mix t (p.point d) (q.point d) (r.point d)
  plus (i) : r.plus i = (1-t)*p.plus i + t*q.plus i
  minus (i) : r.minus i = (1-t)*p.minus i + t*q.minus i

open scoped Classical in
private def join (T U : Truss K α) : Truss K α where
  R := T.R ⊕ U.R
  I := T.I ⊕ U.I
  rel := Sum.elim T.rel U.rel
  band := Sum.elim T.band U.band
  read := Sum.elim T.read U.read

open scoped Classical in
private def glue {U : Truss K α} (q : U.Pos S) : (T.join U).Pos S where
  point := Sum.elim p.point q.point
  plus := Sum.elim p.plus q.plus
  minus := Sum.elim p.minus q.minus

open scoped Classical in
private lemma glue_show {U : Truss K α} (q : U.Pos S) :
    showAt (glue p q) = showAt p + showAt q := by
  dsimp [showAt,glue,join]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,add_add_add_comm]
  rfl

open scoped Classical in
private def Handles (t : ℝ) (x y z : Config S K α) : Prop :=
  ∃ (T : Truss K α) (p q r : T.Pos S),
    showAt p = x ∧ showAt q = y ∧ showAt r = z ∧ Lerp t p q r

open scoped Classical in
private lemma handles_add {x' y' z' : Config S K α}
    (h : Handles t x y z) (g : Handles t x' y' z') :
    Handles t (x+x') (y+y') (z+z') := by
  obtain ⟨_,_,_,_,rfl,rfl,rfl,h⟩ := h
  obtain ⟨_,_,_,_,rfl,rfl,rfl,g⟩ := g
  refine ⟨_,_,_,_,glue_show ..,glue_show ..,glue_show ..,?_⟩
  constructor
  · rintro (_|_)
    · exact h.point _
    · exact g.point _
  · rintro (_|_)
    · exact h.plus _
    · exact g.plus _
  · rintro (_|_)
    · exact h.minus _
    · exact g.minus _

open scoped Classical in
private lemma handles_record {p q r : S.Site} {B : Type} (f : α → B)
    (h : Scene.Mix t p q r) :
    Handles (K:=K) t (record p f) (record q f) (record r f) := by
  let T : Truss K α := {
    R := Unit, I := Empty, rel := fun _ => Setoid.ker f,
    band := Empty.elim, read := Empty.elim }
  let atPos (u) : T.Pos S := ⟨fun _ => u,Empty.elim,Empty.elim⟩
  have ha (u) : showAt (atPos u) = record u f := by
    simp only [showAt, Finset.univ_unique, PUnit.default_eq_unit, label, Finset.sum_const,
        Finset.card_singleton, one_smul, Finset.univ_eq_empty, Finset.sum_empty, add_zero, T,
        atPos]
    exact record_congr f (by simp [Quotient.eq])
  exact ⟨T,_,_,_,ha _,ha _,ha _,fun _ => h,by rintro ⟨⟩, by rintro ⟨⟩⟩

open scoped Classical in
private lemma handles_mask (b : Band) (f : α → 𝓞 K) (c s c' s') :
    Handles (S:=S) t (Config.mask b f c s) (Config.mask b f c' s')
      (Config.mask b f ((1-t)*c+t*c') ((1-t)*s+t*s')) := by
  let T : Truss K α := {
    R := Empty, I := Unit, rel := Empty.elim, band := fun _ => b, read := fun _ => f }
  let p (c s) : T.Pos S := ⟨Empty.elim,fun _ => c+s, fun _ => c-s⟩
  have h (c s) : showAt (p c s) = Config.mask b f c s := by
    simp [showAt,p,T,unit,Config.mask]
  refine ⟨T,_,_,_,h ..,h ..,h ..,by rintro ⟨⟩,fun _ => ?_,fun _ => ?_⟩ <;> dsimp [p] <;> ring

open scoped Classical in
lemma represent (h : Mix t x y z) :
    ∃ (T : Truss K α) (p q r : T.Pos S),
      showAt p = x ∧ showAt q = y ∧ showAt r = z ∧ Lerp t p q r := by
  change Handles ..
  induction h with
  | add _ _ hx hy => exact handles_add hx hy
  | record f h => exact handles_record f h
  | mask => exact handles_mask ..
  | refl x =>
    induction x using Config.induction_on
    case add h g => exact handles_add h g
    case record => exact handles_record _ (.refl ..)
    case mask b f c s =>
      convert handles_mask (S:=S) (t:=t) b f c s c s using 1
      ring_nf
    case zero =>
      let T : Truss K α := {
        R := Empty, I := Empty, rel := Empty.elim, band := Empty.elim, read := Empty.elim }
      let p : T.Pos S := ⟨Empty.elim,Empty.elim,Empty.elim⟩
      have h : showAt p = 0 := by simp [showAt,T]
      exact ⟨T,p,p,p,h,h,h,by rintro ⟨⟩,by rintro ⟨⟩,by rintro ⟨⟩⟩

open scoped Classical in
lemma exists_show (x : Config S K α) :
    ∃ (T : Truss K α) (p : T.Pos S), showAt p = x := by
  obtain ⟨_,_,_,_,e,_⟩ := represent (t:=0) (.refl x)
  exact ⟨_,_,e⟩

end Truss
end OAI.NumberTheory.RankCircuits.Aero
