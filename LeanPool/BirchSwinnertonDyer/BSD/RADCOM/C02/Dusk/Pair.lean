/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Sat
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Trim

/-! # Two-port masks -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk
open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology

variable {S : Scene} {p : Nat.Primes} {A B : Type}
  [CommRing A] [Algebra (Cp p) A] [CommRing B] [Algebra (Cp p) B]

open Polynomial

open scoped Classical in
/-- Pair of low and high ports. -/
structure Duo (X : Type) where
  /-- The low port pair. -/
  lo : Pair X
  /-- The high port pair. -/
  hi : Pair X
  ok : Aero.Low lo hi

namespace Duo
variable {X : Type} (d : Duo X)

open scoped Classical in
/-- The shape with upper book the single pair `d.hi` and lower pair `d.lo`. -/
def shape : Shape X := ⟨Book.single d.hi,d.lo,d.ok⟩
open scoped Classical in
/-- The constant tool with shape `d.shape`. -/
def tool : Tool X := fun _ => d.shape
open scoped Classical in
/-- The constant line at the high pair. -/
abbrev left : Line X := fun _ => d.hi
open scoped Classical in
/-- The constant line at the low pair. -/
abbrev right : Line X := fun _ => d.lo

end Duo

namespace State

variable (i : State S p) (d : Duo S.Site)

open scoped Classical in
lemma web_single (m : Pair S.Site) :
    i.web (Book.single m) = {i.warm m} := by simp [web,Book.single,Book.pairs]

open scoped Classical in
lemma bank_single (m : Pair S.Site) (x : A) :
    i.bank (Book.single m) x = i.port m x := by
  rw [bank,web_single,Aero.bank_singleton]; rfl

open scoped Classical in
lemma row_port (m : Pair S.Site) (z : Aero.Asset i.market A[X]) :
    i.row m (z + i.port m X) = i.row m z := by
  obtain ⟨D,rfl⟩ := Aero.mint_surj _ z
  rw [port, Aero.port, ← Aero.mint_prod, row_mint,row_mint]
  exact Aero.same (Device.row_tap ..)

open scoped Classical in
/-- The `Aero.pulse` of the two warmed pairs `lo` and `hi`. -/
def pulse (lo hi : Pair S.Site) := Aero.pulse i.price (i.warm lo) (i.warm hi)

open scoped Classical in
lemma warm_low : Aero.Low (i.warm d.lo) (i.warm d.hi) :=
  d.ok.imp (fun h => div_lt_div_of_pos_right h i.t_pos) (congrArg _)

open scoped Classical in
lemma rent_pulse : i.rent d.shape = i.pulse d.lo d.hi := by
  apply EReal.coe_injective
  rw [← rent_eq]
  change model i.price (i.warm d.hi) (i.web (Book.single d.hi) ∪ {i.warm d.lo}) = _
  rw [web_single, Finset.singleton_union, model_insert]
  simpa [pulse] using Aero.model_pulse i.price (i.warm_low d)

open scoped Classical in
lemma expose_duo (z : A) :
    i.expose d.shape z =
      i.port d.hi X + i.port d.lo (C z + X) := by
  simp [expose,Duo.shape,bank_single]

open scoped Classical in
lemma mask_scope (z : A) :
    i.mask d.shape z =
      Aero.scope i.price (i.warm d.lo) (i.warm d.hi) z + Aero.coin (-i.pulse d.lo d.hi) := by
  rw [mask,close,expose_duo,rent_pulse, add_comm (i.port d.hi X)]
  change i.row d.hi _ + _ = _
  rw [row_port, port, Aero.port, row_mint]
  rfl

end State

namespace Duo

variable (d : Duo S.Site)

open scoped Classical in
lemma pieces_taps (x y : A) :
    pieces p d.tool x y = tap p d.left x + tap p d.right y := by
  rw [pieces,bank,tap_pack (l:=d.left)]
  simp [Tool.upper,tool,shape,State.bank_single]; rfl

open scoped Classical in
lemma mask_le_left (x : A) : mask p d.tool x ≤ tap p d.left x := by
  simpa [d.pieces_taps] using mask_le (p:=p) d.tool x 0

open scoped Classical in
lemma mask_le_right (x : A) : mask p d.tool x ≤ tap p d.right x :=
  mask_right d.tool x

open scoped Classical in
lemma mask_scope (z : A) :
    mask p d.tool z = pack (fun i =>
      Aero.scope i.price (i.warm d.lo) (i.warm d.hi) z + Aero.coin (-i.pulse d.lo d.hi)) := by
  simp only [mask_pack, tool, State.mask_scope]

open scoped Classical in
lemma split {u : Store S p A} (s : Sat u) {z : u.B}
    (h : Free (mask p d.tool z) u.r) :
    ∃ x y, s.of z = x+y ∧ s.Tapped d.left x ∧ s.Tapped d.right y := by
  obtain ⟨x,h⟩ := s.solve (t:=d.tool) (x:=s.of z) (.of_forall fun i => by
    rw [s.get_of, ← issue_mask]; exact (s.path i).extd.free h)
  simp only [d.pieces_taps] at h
  exact ⟨x,s.of z - x, by abel,
    h.mono fun _ h => h.weaken (le_add_of_nonneg_right (token_nn _)),
    h.mono fun _ h => h.weaken (le_add_of_nonneg_left (token_nn _))⟩

end Duo

/-! ## Pulse asymptotics -/

variable (p)

open scoped Classical in
lemma metric_speed {x y : S.Site} {d} (h : Scene.Step x y d) :
    Tendsto (fun i => (i.q.dist x y - d) * Real.log i.t) (dawn S p) (𝓝 0) := by
  refine tendsto_dawn S p (.of_forall fun n u hu => ?_)
  obtain ⟨a,ha,g⟩ := hu.width {x,y} (by simp)
  have E : ∀ i : Tick S p, i.price.width {x,y} = i.price.dist x y := by
    intro i
    unfold QPrice.dist
    congr; exact Subsingleton.elim ..
  simp only [E] at ha g
  have e : d = a := tendsto_nhds_unique (hu.step h) ha
  subst a; exact g

open scoped Classical in
lemma pulse_limit (lo hi : Pair S.Site) {d} (h : Scene.Step lo.site hi.site d)
    (hd : 0 < d) (hg : lo.score < hi.score) :
    Tendsto (fun i => i.pulse lo hi - d * Real.log i.t) (dawn S p)
      (𝓝 (d * Real.log (d / (hi.score - lo.score)))) := by
  have g : Tendsto (fun i => i.q.dist lo.site hi.site) (dawn S p) (𝓝 d) :=
    tendsto_dawn S p (.of_forall fun _ _ hu => hu.step h)
  have ht := (Aero.hinge_limit (tendsto_t_real S p) g hd (sub_pos.mpr hg)).add (metric_speed p h)
  rw [add_zero] at ht
  refine ht.congr (fun i => ?_)
  change _ = hingeCost (i.q.dist _ _) (_/_ - _/_) - _
  rw [sub_div]; ring

variable {p}

open scoped Classical in
lemma State.pulse_self (i : State S p) (m : Pair S.Site) : i.pulse m m = 0 := by
  rw [pulse,Aero.pulse,i.price.d_self, hingeCost]; simp

end OAI.NumberTheory.BSD.RADCOM.Dusk
