/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Wheel.Surf
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Ring panels -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Assembly
open Tango hiding Panel
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

variable
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

open Real (exp)
open Tango.Panel (straight)

/-- Recenter Tango panels for use at a scalar center with vertical clock b,
marker log c. -/
def ring (b c : ℝ) (q : Tango.Panel ι) (x : Cell ι) : Panel ι :=
  ⟨x.u,b+x.v,(marker q x.c).scale c⟩

/-- The diagonal panel with entries `a`, `b` and the constant `c`. -/
def scalar (a b c : ℝ) : Panel ι := Panel.diag a b (fun _ => c)

/-- The scalar panel with parameters `a`, `b + t * card ι` and `c + 2*t`. -/
def spin (a b c t : ℝ) : Panel ι := scalar a (b+t*Fintype.card ι) (c+2*t)

section
variable (b c : ℝ) (q : Tango.Panel ι) (x : Cell ι)

theorem ring_price (i : ι) :
    (ring b c q x).price (q.pole i).real = exp (b+c)*rate q x i := by
  simp only [ring,Panel.price,SPD.eval_scale,marker_eval,rate,Real.exp_add]
  ring

theorem ring_charge : (ring b c q x).charge = rent (exp c) x := by
  simp only [ring,Panel.charge,SPD.mat_scale,Matrix.trace_smul,marker_trace,
    smul_eq_mul,rent,Real.exp_add,← Finset.mul_sum]
  ring

theorem ring_straight :
    ring b c straight x = Panel.diag x.u (b+x.v) (fun i => c+x.c i) := by
  rw [ring,marker_straight,SPD.scale_diagE]; rfl

theorem ring_center (a : ℝ) :
    ring b c q (center a) = scalar a b c := by
  trans ring b c straight (center a)
  · simp only [ring,center,marker_zero]
  rw [ring_straight]
  simp only [center,scalar,Pi.zero_apply,add_zero]

theorem ring_axis (a t : ℝ) (i : ι) :
    ring b c straight (flow a {i} t) =
      (ring b c straight (center a)).flow (Pole.single i).real t := by
  rw [ring_straight,ring_center,single_real,scalar,Panel.flow_diag]
  simp only [flow, Finset.card_singleton, Nat.cast_one, mul_one, pick, Finset.mem_singleton,
    mul_ite, mul_zero]
  congr 1
  ext
  simp [Pi.single_apply,mul_comm t]

theorem ring_spin (a t : ℝ) :
    ring b c straight (flow a (Finset.univ : Finset ι) t) = spin a b c t := by
  rw [ring_straight]
  simp [flow,pick,spin,scalar,mul_comm t]

end

/-- Uniform loose rent. -/
def Lets {z : Station} (S : Stage z) (c : ℝˢ) (Y : Panel ι → S.V.Flag) (k : ℝ) :=
  0 ≤ k ∧ ∀ p, S.Lease c (Y p) (k*p.charge)

namespace Surf
variable {P} {B : Basin R} {Y : Panel ι → B.Pt} (l : P.Surf Y)
include l

theorem geometry (b c : ℝ) : Geometry (fun q x => Y (ring b c q x)) where
  hub q a := by simp only [ring_center]
  chart q q' x x' := by
    rw [l.iso]
    simp only [Panel.dsq,ring,SPD.dsq_scale,sub_self]
    ring

/-- Wheel inputs in the recentered chart. -/
theorem wheel (b c : ℝ) (f : P.Fair B (exp (b + c))) {k}
    (r : Lets S B.c (fun p => (Y p).flag) k) :
    Wheel f.market (fun q x => Y (ring b c q x)) (k*exp c/B.rate) where
  hub := (l.geometry b c).hub
  tangent := (l.geometry b c).tangent
  panel q := {
    nn := div_nonneg (mul_nonneg r.1 (Real.exp_pos _).le) B.pos.le
    iso := (l.geometry b c).iso q
    reg x := l.reg _
    free x := free (by
      have e : B.rate*rent (k*exp c/B.rate) x = k*(ring b c q x).charge := by
        rw [ring_charge]
        cash only [B.pos] unfold [rent]
      rw [e]
      exact r.2 _)
    post x i := l.post f _ _ _ (ring_price ..)
  }
  energy i a t ht := by
    rw [ring_axis]
    refine l.supports _ _ ?_ ht
    have e := ring_price b c straight (center a) i
    simpa [rate,Tango.Panel.pole,Pole.size,center] using e.symm

end Surf
end OAI.NumberTheory.RankCircuits.MW.Palette
