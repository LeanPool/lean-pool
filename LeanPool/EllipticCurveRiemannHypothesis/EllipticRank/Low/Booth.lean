/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.Minted
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.Spins
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.QBar.Flat
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.BarProduct
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.BarExact

/-! # Booths: reels, hot halls and labelled reductions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

open Obj Cable

/-- Data of two scales, a complex with a tape object, labels, a `QGauge`, a pairing and a shoot,
used to build reels and hot halls. -/
structure Booth where
  /-- The larger of the two scales of the booth. -/
  G : Scale
  /-- The smaller of the two scales, at most `G`. -/
  L : Scale
  le : L ≤ G
  /-- The signature at scale `G`. -/
  K : Sig G
  /-- The object `P` on which the finite set of labels is taken. -/
  P : NSA.Obj.{0}
  /-- The finite set of labels in `P`, light for both scales. -/
  labels : HFinset P
  [high : G.Light labels]
  [light : L.Light labels]
  /-- The element of `G.R` giving the large-scale depth parameter, approximated by `d`. -/
  D : G.R
  /-- The element of `L.R` approximating `D` in value at the valuation of `L`. -/
  d : L.R
  approx : D.val =ₐ[L.v] d.val
  /-- The `QGauge` built from the scale `G`, labels, depth `D` and signature `K`. -/
  Q : QGauge G P labels D K
  /-- The pairing between the complexes `Q.C` and `Q.H` with reduction `Q.red` and height `Q.ht`. -/
  pair : Pairing Q.C Q.H Q.red Q.ht
  /-- The tape object of the complex `Q.C`, whose denominator has height zero. -/
  tape : Q.C.Obj
  floor : Q.ht tape.den = 0
  discount : L.Mod Q.δ.val
  /-- The shoot over the reel formed from `G`, `L`, `K`, `Q.C` and `tape`, for the cold compiler. -/
  shoot : Shoot (r := ⟨G,L,le,K,Q.C,tape⟩) pair.cold

namespace Booth

attribute [instance] high light

variable (b : Booth)

/-- The reel formed from the scales, signature, complex and tape of the booth `b`. -/
abbrev reel : Reel := ⟨b.G,b.L,b.le,b.K,b.Q.C,b.tape⟩
/-- The shoot of the booth, typed over its reel and the cold part of its pairing. -/
abbrev s : Shoot (r := b.reel) b.pair.cold := b.shoot
/-- The wire type of the signature of the booth's reel. -/
abbrev W := b.reel.sig.Wire
/-- The finite index type `J` of the booth's shoot. -/
abbrev J := b.s.J
/-- The tuning given by the meter of the booth's shoot. -/
abbrev t := b.s.meter
/-- The cold hall of the booth's shoot. -/
abbrev cold := b.s.hall
/-- The low-scale complex `ice` attached to the booth's shoot. -/
abbrev C := b.s.ice

theorem money : b.t.Fix b.D b.d := b.approx

/-- Active labels. -/
abbrev I := ISub (HFinset.pred b.labels)
scoped instance (priority := low) big {T : NSA.Obj} [h : b.L.Small T] : b.G.Small T :=
  h.mono b.le

instance : b.L.Small b.I := Scale.light_small _ _

instance : b.G.Small b.J := b.s.small

section
private theorem oldTC {r : Reel} {q : Cold r.C} (s : Shoot q) :
    Sized s.hall s.meter ∧ s.spool.Ready s.meter ∧ s.ice.FullStock :=
  ⟨inferInstance,inferInstance,inferInstance⟩
end

instance : Sized b.cold b.t := (oldTC b.s).1
instance : b.s.spool.Ready b.t := (oldTC b.s).2.1
instance : b.C.FullStock := (oldTC b.s).2.2

/-- The product index of the label indices `b.I` with the shoot indices `b.J`. -/
abbrev Kicks := b.I ×ᵢ b.J

/-- The label in `b.P` of a pair index, read from its first component. -/
def label (k : b.Kicks) : b.P := ival (ifst k)

@[legal] theorem legal_label : Legal b.label := by unfold label; legal

theorem active (k) : b.label k ∈ b.labels := HFinset.mem_pred.mp (ival_mem _)

/-- The object of `b.Q.H` obtained by applying the reduction at label `p` to numerator and
denominator of `X`. -/
abbrev oven (p : b.P) (X : b.Q.C.Obj) : b.Q.H.Obj :=
  ⟨X.wire,b.Q.red p X.num,b.Q.red p X.den,b.Q.red_mono p X.le⟩

@[legal] theorem legal_oven : Legal b.oven := by unfold oven; legal

/-- Wall of reduced intervals. -/
abbrev redWall (w : Wall b.reel b.Q.C b.J) : Wall b.reel b.Q.H b.Kicks where
  get a k := b.Q.red (b.label k) (w.get a (isnd k))
  legal_get := by legal
  image f k := b.Q.red_carries _ _ _ _ (w.image f (isnd k))
  prod a z k := by rw [w.prod]; exact b.Q.red_prod ..
  pi k hA := by rw [w.pi _ hA]; exact b.Q.red_pi ..

/-- The hall over the booth's reel in `b.Q.H` whose walls are reductions of the cold walls, indexed
by `b.Kicks`. -/
abbrev hot : Hall b.reel where
  B := b.Q.H
  J := b.Kicks
  n := b.redWall b.cold.n
  d := b.redWall b.cold.d
  le a k := (b.oven (b.label k) (bay a)).le

theorem oven_free {p} (hp : p ∈ b.labels) (X : b.Q.C.Obj) :
    (b.oven p X).Free b.D X.dim :=
  let o := b.oven p X
  let V : o.num.obj.Sub := ⟨_, bot_le,o.le⟩
  have d : V.obj.Free b.D X.den.dim := b.Q.free_red hp _
  (Sub.free_obj.mp d).quo (b.Q.free_red hp _)

/-- The number of labels indices, rescaled to `b.G`, times the dimension of the cold box at wire
`a`. -/
def mass (a : b.W) := b.G.res (hcard b.I) * (b.cold.box a).dim

theorem free (a : b.W) : (b.hot.box a).Free b.D (b.mass a) := by
  have plan (k : b.hot.J) : (b.hot.room a k).Free b.D (bay a).dim :=
    b.oven_free (b.active k) (bay a)
  have u := Obj.free_pi b.Q.depth_nonneg plan
  have e : Scale.sum (fun _ : b.hot.J => (bay a).dim) = b.mass a := by
    rw [Scale.sum_prod]
    · unfold mass
      rw [Hall.box,Obj.dim_pi (b.cold.room a)]
      exact Scale.sum_const _
    · legal
  rwa [e] at u

theorem fits_mass (a : b.W) : b.t.Fits (b.mass a) :=
  ((b.t.fix_res (b.L.small_mod b.I)).times ((Sized.fits a).span)).fits

instance : Sized b.hot b.t where
  fits a := by
    rw [(b.free a).dim]
    exact (b.money.times (b.fits_mass a).span).fits

instance : Steady b.hot b.t where
  free a := ⟨_, _, b.free a, b.fits_mass a,
    mul_nonneg (by rtrop [b.G.small_mod b.I]) (b.cold.box a).dim_nonneg⟩

/-- The hot compiler data of the booth's pairing, over the hot hall. -/
abbrev q : Hot b.hot.B := b.pair.hot

/-- The low-scale complex obtained by firing `b.q` on the hot hall with tuning `b.t`. -/
abbrev H := Hot.fire (h := b.hot) b.q b.t

instance : b.H.Wealth := Spool.wealth _ _ b.s.low

end Booth

end OAI.NumberTheory.EllipticRank.Low
