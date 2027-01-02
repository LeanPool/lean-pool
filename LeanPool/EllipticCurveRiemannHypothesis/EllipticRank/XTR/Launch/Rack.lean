/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Launch.Stock
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Grade
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Dither.Rank
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Lab.Tray

/-! # Rack parameters and sample space -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
open Dither
open HX.Obj Tally

/-- The natural number `QN 509400000`, the height of the rack. -/
abbrev height := QN 509400000
/-- The number of courses `height - 1`. -/
abbrev courses := height-1
/-- The natural number `QN 509600000`, the breadth. -/
abbrev breadth := QN 509600000
/-- The real number `(Q 509200000)⁻¹`, the tread. -/
abbrev tread := (Q 509200000)⁻¹
/-- The depth `courses * tread / 2`. -/
abbrev depth := courses * tread / 2
/-- The natural number `QN 509050000`, the number of skips. -/
abbrev skips := QN 509050000

attribute [scoped trop_unfold] height breadth tread depth skips

/-- The finite type `HFin breadth` of throws. -/
abbrev Throw := HFin breadth
/-- The finite type `HFin (courses + 1)` of levels. -/
abbrev Level := HFin (courses+1)
/-- The finite type `HFin skips` of jogs. -/
abbrev Jog := HFin skips
/-- The type `Throw ×ᵢ Level ×ᵢ Jog` of rain samples. -/
abbrev Rain := Throw ×ᵢ Level ×ᵢ Jog
/-- The sample type `T ×ᵢ Rain` of a point of `T` with a rain sample. -/
abbrev Samples (T : NSA.Obj.{0}) := T ×ᵢ Rain

theorem count : courses+1=height := by unfold courses; xtrop +cash

@[scoped trop_trigger hnatCast] theorem cast_courses :
    (courses:ℝˢ) = height - (1:ℝˢ) := by xtrop +cash [count]

scoped instance : Nonempty Level := by standardize; infer_instance
scoped instance : Nonempty Jog := by
  have : 0 < skips := by xtrop +cash
  standardize with this; exact Fin.pos_iff_nonempty.mp this
scoped instance : Nonempty Throw := by
  have : 0 < breadth := by xtrop +cash
  standardize with this; exact Fin.pos_iff_nonempty.mp this

variable (G : Scale) [Deep G]

scoped instance : G.Small Level := Scale.small_hFin (by xtrop +cash)
scoped instance : G.Small Jog := Scale.small_hFin (by trop)
scoped instance : G.Small Throw := Scale.small_hFin (by trop)

scoped instance : Testable Level := Fits.test (.of (by xtrop +cash))
scoped instance : Testable Jog := Fits.test (.of (by trop))
scoped instance : Testable Throw := Fits.test (.of (by trop))

/-- The binning of `G` with `n := courses`, `k := breadth`, lower end `-depth` and step `tread`. -/
abbrev bins : Bins G where
  n := courses
  k := breadth
  a := -depth
  h := tread
  mn := by trop
  mk' := by trop
  ma := by trop
  mh := by trop
  pos := by xtrop +cash
  nn := by trop

theorem right_edge : (bins G).b = depth := by simp only [Bins.b,depth]; ring
@[scoped trop_trigger Bins.ht] theorem ht : (bins G).ht = G.res tread := rfl
@[scoped trop_trigger Bins.err] theorem err :
    (bins G).err = G.res (tread / breadth) := rfl

/-- The element `G.res height` of `G.R`. -/
@[scoped trop_unfold] abbrev countR := G.res height

variable {G} {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]

/-- Pay for all layers. -/
theorem pay_layers (f : Samples T → G.R) (l : Legal f := by legal) :
    countR G * ravg f =
      ravg (fun t => ravg (fun i : Throw => Scale.sum (fun j : Level =>
        ravg (fun k : Jog => f (ipair t (ipair i (ipair j k))))))) := by
  rw [ravg_prod l]
  focus_sum; intro t
  rw [ravg_prod (by legal)]
  focus_sum; intro i
  rw [ravg_prod (by legal),ravg,rexpect_unif (by legal)]
  rw [hcard_hFin,count]
  exact mul_div_cancel₀ _ (by rtrop)

/-- The value of `f` at the four components (throw, level, jog and the point of `T`) of the sample
`w`. -/
abbrev At (f : T → Throw → Level → Jog → G.R) (w : Samples T) :=
  f (ifst w) (ifst (isnd w)) (ifst (isnd (isnd w))) (isnd (isnd (isnd w)))

theorem pay_at (f : T → Throw → Level → Jog → G.R) (l : Legal f := by legal) :
    countR G * ravg (At f) =
      ravg (fun t => ravg (fun i => Scale.sum (fun j => ravg (f t i j)))) := by
  rw [pay_layers (At f) (by unfold At; legal)]
  simp only [At,ifst_ipair,isnd_ipair]

namespace Stock

variable {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
    {pos : 0 < V.dim} (z : Stock T pos)

/-- Sector: layer j at shift i. -/
abbrev part (t : T) (i : Throw) (j : Level) : V.Sector :=
  (bins G).part i (z.X full t) j
@[legal] theorem legal_part : Legal z.part := by unfold part; legal

/-- The piece `z.part` selected by the sample `w` from its first three components. -/
abbrev piece (w : Samples T) :=
  z.part (ifst w) (ifst (isnd w)) (ifst (isnd (isnd w)))

@[legal] theorem legal_piece : Legal z.piece := by unfold piece; legal

theorem capacity : countR G * ravg (fun w => (z.piece w).obj.dim) = V.dim := by
  refine (pay_at (fun t i j _ => (z.part t i j).obj.dim)).trans ?_
  focus_sum; intro t; focus_sum; intro i
  simp only [ravg_const]
  exact Slices.dim ((bins G).slices i (z.X full t))

/-- The tray on `room (Samples T) pos` whose box at the sample `w` is `z.piece w`. -/
abbrev tray : Tray (room (Samples T) pos) where
  box := z.piece
  legal := by legal
  pos := by
    change 0 < ravg (fun w => (z.piece w).obj.dim)
    rtrop only [z.capacity,pos]

/-- Average sector length fraction is inverse layer count. -/
@[scoped trop_trigger Tray.share] theorem share :
    z.tray.share = (countR G)⁻¹ := by
  unfold Tray.share; rw [room_mass]
  change ravg (fun w => (z.piece w).obj.dim) / _ = _
  rw [div_eq_iff pos.ne',← z.capacity, inv_mul_cancel_left₀ (by rtrop)]

theorem pay_room (pos : 0 < V.dim) (f : T → Throw → Level → Jog → G.R)
    (l : Legal f := by legal) :
    countR G * (room (Samples T) pos).mean (At f) =
      (room T pos).stat (fun t => ravg (fun i => Scale.sum (fun j => ravg (f t i j))))
          (by have h : Legal f := l; legal) := by
  unfold stat mean; rw [room_mass,room_mass,←mul_div_assoc,pay_at f]

/-- Tray lab statistics: instead of uniform average over layers
normalized by expected layer mass, sum over layers normalized by ambient mass. -/
theorem pay_tray (f : T → Throw → Level → Jog → G.R) (l : Legal f := by legal) :
    z.tray.lab.mean (At f) =
      (room T pos).stat (fun t => ravg (fun i => Scale.sum (fun j => ravg (f t i j))))
          (by have h : Legal f := l; legal) := by
  have h := z.tray.rebase (At f)
  rw [z.share] at h
  refine Eq.trans ?_ (pay_room pos f)
  rw [← h,mul_inv_cancel_left₀ (by rtrop)]

theorem pay_tray_const (f : T → Throw → Level → G.R) (l : Legal f := by legal) :
    z.tray.lab.mean (At (fun t i j _ => f t i j)) =
      (room T pos).stat (fun t => ravg (fun i => Scale.sum (f t i))) (by
        have h : Legal f := l
        legal) := by
  rw [pay_tray z (fun t i j _ => f t i j)]
  simp only [ravg_const]

end Stock

end OAI.NumberTheory.RankCircuits.XTR.Player
