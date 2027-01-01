/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Codiag
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-! # Reels and cables over a tape object -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

/-- A chosen bijection between pairs of germ-kit dynamics objects and single ones, obtained by
cardinality. -/
def stdPair : GermKit.D.{1} × GermKit.D.{1} ≃ GermKit.D.{1} := by
  have : Infinite GermKit.D.{1} := Infinite.of_injective
    (fun x : ULift.{1} ℕ => GermKit.D.mk _ x)
    GermKit.dyn_inj
  exact Classical.choice <| Cardinal.eq.mp <|
    Cardinal.mul_eq_self (Cardinal.aleph0_le_mk GermKit.D.{1})

/-- The internal pairing of two dynamic objects into one, using `stdPair`. -/
@[internal] def zip (x y : Dyn.{1}) : Dyn.{1} :=
  ★(stdPair (x,y))

private theorem zip_internal {P : Probe} {x y : P → Dyn.{1}} :
    IsInternal (fun p => zip (x p) (y p)) ↔ IsInternal x ∧ IsInternal y := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨⟨★(fun p => (stdPair.symm (f p)).1), funext fun p => ?_⟩,
      ⟨★(fun p => (stdPair.symm (f p)).2), funext fun p => ?_⟩⟩
    all_goals
      have e : zip (x p) (y p) = f p := congrFun h p
      generalize x p = a, y p = b at *
      standardize with e
      simp [← e]
  · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    refine ⟨★(fun p => stdPair (x p,y p)), funext fun p => ?_⟩
    standardize; rfl

/-- Data of two scales `L ≤ G`, a signature at scale `G`, a complex `C` over it and a tape object of
`C`. -/
structure Reel where
  /-- The larger of the two scales of the reel. -/
  G : Scale
  /-- The smaller of the two scales, at most `G`. -/
  L : Scale
  le : L ≤ G
  /-- The signature at scale `G` underlying the reel. -/
  K : Sig G
  /-- The complex over the signature `K`. -/
  C : HX G K
  /-- The distinguished tape object of the complex `C`. -/
  tape : C.Obj

variable {r : Reel}

scoped instance (priority := low) reelSmall {I : NSA.Obj} [h : r.L.Small I] : r.G.Small I :=
    h.mono r.le

/-- A wire `w` with a map into it from the power of the tape wire indexed by an `L`-small type `J`.
-/
structure Cable (r : Reel) where
  /-- The target wire of the cable. -/
  w : r.K.Wire
  /-- The `L`-small index type of the power of the tape wire. -/
  J : NSA.Obj.{0}
  /-- The map from the `J`-indexed power of the tape wire into the wire `w`. -/
  plug : r.K.Arr (Knobs.pi (fun _ : J => r.tape.wire)) w
  [small : r.L.Small J]

namespace Cable

attribute [instance] small

instance : Law (Cable r) (internalSpace Dyn.{1}) :=
  ⟨fun a => zip (Law.code a.w) <| zip (Law.code a.J) <|
    ibox (A := Dyn.{0}) (Law.code a.plug)⟩

theorem plot_iff {P : Probe} (a : P → Cable r) :
    Plot a ↔ Plot (fun p => (a p).w) ∧ Plot (fun p => (a p).J) ∧
      Plot (fun p => (a p).plug) :=
  zip_internal.trans <| and_congr_right fun _ =>
  zip_internal.trans <| and_congr_right fun _ =>
  plot_internal (A := Dyn.{0}) _

instance : AllLegal (Cable r) :=
  ⟨fun _ P => isInternal_const P (B := Dyn.{1}) _⟩

@[legal] theorem legal_w : Legal (@w r) := legal_fun fun _ _ h => ((plot_iff _).mp h).1
@[legal] theorem legal_J : Legal (@J r) := legal_fun fun _ _ h => ((plot_iff _).mp h).2.1
@[legal] theorem legal_plug : Legal (@plug r) := legal_fun fun _ _ h => ((plot_iff _).mp h).2.2

@[legal] theorem legal_mk : Legal (@mk r) := by
  legal_intro T w hw J hJ p hp _s _hs
  rw [plot_iff]
  constructor
  · assumption
  constructor <;> assumption

/-- The image under `a.plug` of the constant product of the zone `Z` over the index type of `a`. -/
def edge (a : Cable r) (Z : r.C.Zone r.tape.wire) : r.C.Zone a.w :=
  (Zone.pi (fun _ : a.J => Z)).image a.plug

@[legal] theorem legal_edge : Legal (@edge r) := by unfold edge; legal

theorem edge_mono (a : Cable r) {U V} (h : U ≤ V) : a.edge U ≤ a.edge V :=
  Zone.image_mono _ (Zone.pi_mono fun _ => h)

/-- The cable on the tape wire itself, with one-point index and plug given by evaluation. -/
def tin (r : Reel) : Cable r where
  w := r.tape.wire
  J := fixed Unit
  plug := Knobs.eval _ (std ())

@[simp] theorem tin_edge (Z) : (tin r).edge Z = Z := by
  change (Zone.pi (fun _ : fixed Unit => Z)).image (Knobs.eval _ (std ())) = _
  ext x
  simp (disch := licit) only [Zone.mem_image,Zone.mem_pi,Pin.act_eval]
  refine ⟨?_,?_⟩
  · rintro ⟨y,hy,rfl⟩; exact hy _
  · exact fun hx => ⟨Pin.pi (fun _ => x),by simp (disch := licit) [hx],
      by simp (disch := licit)⟩

end Cable

end OAI.NumberTheory.EllipticRank.Low
