/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Heave
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Quoin
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Honor

/-! # Clipped indices, meters and ladders -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable {z : Archive}

open Param St ScaleSeq Filter

namespace Cab

local notation "V" => z.main.X boot
local notation "ν" => z.main.G.res boot.nu
local notation "body" => z.torque.body boot 0
local notation "m" => deskScale

variable {F : Cab z}

/-- The index `j` if `|phase 1 j| ≤ 1`, and `0` otherwise. -/
@[internal] def clipBoot (j : ℤˢ) : ℤˢ :=
  if |phase 1 j| ≤ 1 then j else 0

lemma clipBoot_ok (j) : phase 1 (clipBoot j) ≼ 1 := by
  rw [clipBoot]
  split
  · trop
  · rw [show phase 1 0 = 0 by unfold phase; standardize; simp]; trop

/-- The boot lamp at `p` acted on by the rod of `F` at `j`. -/
def mastLamp (F : Cab z) (p : Param) (j : ℤˢ) : (V).Flag :=
  F.rod boot j • F.lamp boot (std p)

@[legal] lemma legal_mastLamp (p : Param) : Legal (F.mastLamp p) := by unfold mastLamp; legal

/-- Target fee. -/
def meter (z : Archive) (p : Param) (j : ℤˢ) :=
  z.main.G.ofReal (rate z p) *
    z.main.G.res (phase 1 j) ^ 2

/-- The square root of `b rankR`, embedded in the main scale. -/
def incline (z : Archive) :=
  z.main.G.ofReal (Real.sqrt (b z.rankR))

lemma legal_meter_clip (z : Archive) (p : Param) :
    Legal (fun j => meter z p (clipBoot j)) := by
  have sub (f : ℤˢ → z.main.G.R) (h : Legal f) :
      Legal (fun j => z.main.G.ofReal (rate z p) * f j ^ 2) := by legal
  exact sub _ (z.main.G.legal_res_of_mod (f:=fun j => phase 1 (clipBoot j))
    (by legal) (fun j => by trop only [clipBoot_ok j]))

/-- A chosen quoin of cap `couponCap`. -/
@[no_expose] def lowGrid (z : Archive) : Quoin z.main.G couponCap :=
  (Quoin.nonempty (by trop) (by trop)).some

/-- A chosen quoin of cap `testCap`. -/
@[no_expose] def topGrid (z : Archive) : Quoin z.main.G testCap :=
  (Quoin.nonempty (by trop) (by trop)).some

/-- Minus the degree of the flag `A` times the inverse of `ν`. -/
def rentBoot (A : (V).Flag) := -(body).dg A * (ν)⁻¹

@[legal] lemma legal_rentBoot : Legal (@rentBoot z) := by
  have := (body).legal_hot
  unfold rentBoot
  legal

/-- Upper bounds for the meter on all flags of the top grid, attained approximately on the low grid,
for small phases. -/
structure Ladder (F : Cab z) (p : Param) (ε : ℝˢ) : Prop where
  top (j : ℤˢ) : |phase 1 j| ≤ 1 →
    ∀ A : (V).Flag, A.On (topGrid z).mesh →
      meter z p j ≤ rentBoot A +
        meter z p j * incline z * A.nd (F.mastLamp p j) + z.main.G.res ε ^ 10
  low (j : ℤˢ) : |phase 1 j| ≤ 1 →
    ∃ A : (V).Flag, A.On (lowGrid z).mesh ∧
      rentBoot A ≤ meter z p j + z.main.G.res ε ^ 10 ∧
      A.nd (F.mastLamp p j) ≤ z.main.G.res ε ^ 10

lemma Lit.approx_top (r : F.Lit) (p : Param) (hp : p.θ = 0) (j : ℤˢ)
    (h : phase 1 j ≼ 1) {A : (V).Flag} (hw : A.box testCap) :
    meter z p j ≤ₐ[2] rentBoot A + meter z p j * incline z * A.nd (F.mastLamp p j) := by
  rw [rentBoot, ←div_eq_mul_inv]
  exact (r.boot_scalar p hp h).2 A hw

lemma Lit.approx_low (r : F.Lit) (p : Param) (hp : p.θ = 0) (j : ℤˢ)
    (h : phase 1 j ≼ 1) (δ : z.main.G.R) (pd : 0 < δ) (md : 1 ≼ δ) :
    ∃ A : (V).Flag, A.On (lowGrid z).mesh ∧
      rentBoot A ≤ₐ[2] meter z p j + δ ∧ A.nd (F.mastLamp p j) ≤ₐ[2] δ := by
  let e := sts (min δ 1)
  have s : HasSt (min δ 1) e := has_sts (by trop)
  have pe : 0 < e := by shadow_part z.main.G.R [s]; trop
  obtain ⟨Y,st,recov⟩ := (r.boot_scalar p hp h).1
  obtain ⟨B,hb,d,c⟩ := recov e pe
  change Capped (- (body).dg B / (ν)) _ at c
  rw [zero_add] at d
  have price : rentBoot B ≤ₐ[2] meter z p j + δ := by
    rw [rentBoot, ←div_eq_mul_inv]
    change HasSt (meter z p j) Y at st
    unfold Capped at c
    trop only [c,st.add s]
  have small : B.nd (F.mastLamp p j) ≤ₐ[2] δ := by
    change Capped (B.nd (F.mastLamp p j)) e at d
    trop only [d,s]
  obtain ⟨A,g,n,k⟩ := (lowGrid z).snap (body) hb
  have w := nudged_nd n (by trop only) (by trop only)
  refine ⟨A,g, (AlmostLE.of_le (mul_le_mul_of_nonneg_right (neg_le_neg k) ?_)).trans price,?_⟩
  · rtrop only [boot_good]
  · rtrop only [w,small,A.nd_triangle B (F.mastLamp p j)]

lemma Lit.ladder (r : F.Lit) (p : Param) (hp : p.θ = 0) :
    ∀ᶠ ε in Slow, Ladder F p ε := by
  let y : ℤˢ → z.main.G.R := fun j => meter z p (clipBoot j)
  have ly : Legal y := legal_meter_clip z p
  let d : ℤˢ → (V).Flag → z.main.G.R :=
    fun j A => A.nd (F.mastLamp p (clipBoot j))
  have ld : Legal d := by unfold d; legal
  suffices ∀ᶠ ε in Slow, ∀ j : ℤˢ, |phase 1 j| ≤ 1 →
    (∀ A : (V).Flag, A.On (topGrid z).mesh →
      meter z p j ≤ rentBoot A +
        meter z p j * incline z * A.nd (F.mastLamp p j) + z.main.G.res ε ^ 10) ∧
    (∃ A : (V).Flag, A.On (lowGrid z).mesh ∧
      rentBoot A ≤ meter z p j + z.main.G.res ε ^ 10 ∧
      A.nd (F.mastLamp p j) ≤ z.main.G.res ε ^ 10) from
    this.mono (fun _ h => ⟨fun j k => (h j k).1,fun j k => (h j k).2⟩)
  apply slowIntro
  intro f
  have cn (j) : 0 ≤ y j * incline z := mul_nonneg
    (mul_nonneg ((cast_lt ..).mpr (rate_pos ..)).le (sq_nonneg _))
    ((cast_le ..).mpr (Real.sqrt_nonneg _))
  have np : 0 ≤ (ν)⁻¹ := by rtrop only [boot_good]
  have hot := (body).legal_hot
  have hi := uniform_max_slack (G:=z.main.G) (by trop only)
    (Flag.stocked_on (fun _ : ShelfGrid => V) (fun _ => (topGrid z).mesh))
    (fun j A => y (f j) - (rentBoot A + y (f j) * incline z * d (f j) A))
    (by legal) (by unfold rentBoot d Flag.nd Flag.unitPt; rich) (by
    intro j A
    have k : y (f j) ≤ₐ[2] rentBoot A + y (f j) * incline z * d (f j) A :=
      r.approx_top p hp _ (clipBoot_ok (f j)) ((topGrid z).box A.property)
    trop only [k])
  have lo := uniform_min_slack (G:=z.main.G) (by trop only)
    (Flag.stocked_on (fun _ : ShelfGrid => V) (fun _ => (lowGrid z).mesh))
    (fun j A => rentBoot A - y (f j)) (fun j A => d (f j) A) (fun j => y (f j) * incline z)
    (by legal) (by legal) (by unfold rentBoot d Flag.nd Flag.unitPt; rich)
    (fun j => ⟨cn _,by unfold y meter incline; rtrop only [clipBoot_ok (f j)]⟩)
    (fun _ A => A.val.nd_nonneg _) (fun j A => by
      have k : y (f j) ≤ₐ[2] rentBoot A + y (f j) * incline z * d (f j) A :=
        r.approx_top p hp _ (clipBoot_ok (f j)) (((lowGrid z).box A.property).mono (by trop only))
      trop only [k]) (by
    intro j δ n a
    obtain ⟨A,b,c,e⟩ := r.approx_low p hp _ (clipBoot_ok (f j)) δ n a
    refine ⟨⟨A,b⟩,?_⟩
    unfold y d
    trop only [c,e])
  filter_upwards [hi,lo,slow_pos,slow_tiny,slow_lt z.main.G (by trop only)]
    with ε u v n t g
  have ps : 0 < z.main.G.res ε ∧ 1 ≼ₐ[z.main.G.res ε⁻¹] z.main.G.res ε := by rtrop only [n,t,g]
  unfold d y at u v
  intro j k
  constructor
  · intro A bA
    have eq := u j ⟨A,bA⟩
    rw [clipBoot, ite_eq_left k] at eq
    trop only [ps,eq]
  · obtain ⟨⟨A,b⟩,e⟩ := v j
    rw [clipBoot, ite_eq_left k] at e
    exact ⟨A,b,by trop only [ps,e],by trop only [ps,e]⟩

end Cab
end OAI.NumberTheory.RankCircuits.Assembly
