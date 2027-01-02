/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Breeze.Unit
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Coupon
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Seats for thread and boot stages -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Breeze
open NSA Growth ScaleSeq HX HX.Obj Square Igneous Freeze

open Assembly VF
open scoped Square.CastFees
variable {z : Archive}

/-- Slot and units for vertical pricing. -/
structure Seat (z : Archive) where
  /-- The stage of `z.main` used for vertical pricing, with rate equal to `deskScale`. -/
  desk : Stage z.main
  rate : desk.r = deskScale
  shine : desk.s.Good gS
  /-- The positive unit `u`, normalized so that `u * desk.u` has standard part `1`. -/
  u : ℝˢ
  pos : 0 < u
  width : HasSt (u * desk.u) 1
  /-- The element `N` of `z.main.G.R` that divides the torque degree in the invoice formula `fee`.
  -/
  N : z.main.G.R
  fee (F : desk.V.Flag) :
    desk.invoice F = -(z.torque.body desk.s 0).dg F / N

namespace Seat

/-- The stage on `z.main` with level `z.torque`, slot `s`, unit `s.nu / s.mu` and rate `deskScale`.
-/
abbrev threadStage (z : Archive) {s} (h : Needle s) : Stage z.main where
  k := z.torque
  s := s
  u := s.nu / s.mu
  r := deskScale
  gaps := by trop
  good := by trop
  unit := by trop
  thin := by trop [h.tiny]

/-- The seat of `z` on the thread stage of the needle slot `s`, with `u := s.a` and volume unit of
`z.main.X s`. -/
abbrev needle (z : Archive) {s} (h : Needle s) : Seat z where
  desk := threadStage z h
  rate := rfl
  shine := by change s.Good gS; trop
  u := s.a
  pos := by trop
  width := slot_ratio (threadStage z h)
  N := (z.main.X s).volumeUnit
  fee F := by
    have e := invoice_mu (S:=threadStage z h) rfl F
    rw [←Stage.unit_def,←Stage.dim,←Stage.volume] at e
    exact e

/-- The stage on `z.main` with level `z.torque`, slot `boot`, unit `1` and rate `deskScale`. -/
abbrev bootStage (z : Archive) : Stage z.main where
  k := z.torque
  s := boot
  u := 1
  r := deskScale
  gaps := by trop
  good := by trop [boot_spec]
  unit := by trop
  thin := by trop [boot_spec,boot_small]

/-- The seat of `z` on the boot stage, with `u := 1` and `N := z.main.G.res boot.nu`. -/
abbrev shoe (z : Archive) : Seat z where
  desk := bootStage z
  rate := rfl
  shine := by change boot.Good gS; trop [boot_spec]
  u := 1
  pos := by trop
  width := by change HasSt ((1 : ℝˢ)*1) 1; rw [mul_one]; exact .one
  N := z.main.G.res boot.nu
  fee F := by
    rw [invoice_div, show (bootStage z).u = 1 from rfl, div_one]

variable (D : Seat z) (F : Cab z)

/-- The rotor on the booth of `F.torch` over `D.desk`, with bound `QS 1500` and `η := F.torch.eta`.
-/
abbrev rod : Rotor (booth F.torch) D.desk where
  b := QS 1500
  η := F.torch.eta
  below := by rw [D.rate]; trop
  price := by rw [D.rate]; trop
  grid := by rw [D.rate]; trop

theorem cap : (D.rod F).Cap couponCap := by unfold Rotor.Cap; trop

/-- The kiwi on `D.rod F` with `c := F.torch.c`, phase index `j` and `ρ := θ^2`. -/
abbrev fruit {j θ} (h : HasSt (phase D.u j) θ) : Kiwi (D.rod F) where
  c := F.torch.c
  j := j
  ρ := θ^2
  dvd := F.torch.c_dvd
  nn := sq_nonneg _
  peg := by
    rw [Torch.c,labelCost_ver]
    have e : (D.rod F).η = levelPrice z.E F.torch.level ver := rfl
    rw [←e]
    have p := (D.rod F).price.1.ne'
    have v := D.pos
    have r : hsqrt D.u ^ 2 = D.u := by standardize with v; exact Real.sq_sqrt v.le
    convert (h.pow 2).mul D.width using 1
    · rw [phase,div_pow,r,div_pow]
      field_simp
    · exact (mul_one _).symm

end Seat
end OAI.NumberTheory.RankCircuits.MW.Breeze
