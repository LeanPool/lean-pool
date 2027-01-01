/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Zephyr
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.ShelterBar
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.BarSlot
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Cockpit.Taxi
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Honor

/-! # Standard primes and test conditions for the main station -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable {z : Archive}

section

theorem std_has (z : Archive) (p : Nat.Primes) : z.main.Has (std p) :=
  Camp.main.standard_mem p

theorem std_pays (z : Archive) (p : Nat.Primes) : std p ∈ z.torque.roof.pays :=
  (z.torque.pays_iff _).mpr ⟨std_has _ _,fun h => h.not_small (Archive.numStd p)⟩

variable {p : Nat.Primes} (h : p ∉ z.E.bad)
include h

theorem clean_test : TestPrime z.E (std p) := by
  have cap : std (p.val : ℝ) ≤ master z.E := by trop
  standardize with cap
  exact ⟨h, by exact_mod_cast cap⟩

theorem clean_separate (q : Nat.Primes) (w : q.val < 11) : std p ≠ std q :=
  Archive.sepStd _ _ (w.trans_le (z.E.clean_large _ h)).ne'

theorem clean_not₀ : std p ≠ z.torque.p₀ :=
  clean_separate h _ (by decide)

theorem clean_coat : z.torque.coat (std p) = .canon := by
  have n₁ : std p ≠ z.torque.p₁ := clean_separate h _ (by decide)
  have n₂ : std p ≠ z.torque.p₂ := clean_separate h _ (by decide)
  have g : ¬ z.main.k.Ram (std p) := by
    intro r
    have i := z.staff.ram _ r
    standardize with i; exact h i
  rw [z.torque.coat_off (clean_not₀ h), z.torque.base_at]
  simp [clean_not₀ h, n₁,n₂,g]

theorem clean_landing {s} (l : z.main.Live s) :
    Landing z s (std p) .canon :=
  ⟨l,std_has _ _,clean_test h,by unfold Station.PilotMode; rw [show Mode.canon.shift = 0 by
      standardize; rfl, Params.load_zero]; trop⟩

end

variable {s : Slot}

lemma coat_barDy (hs : z.main.Live s) {p} (hp : z.main.Has p) (h) :
    (z.torque.body s 0).barDy p h = z.main.barDy s p (z.torque.coat p) h := by
  have hm := z.torque.ready_coat.worn p hp
  funext X
  ext1
  rw [Curve.Bundle.cut_barDy _ _ _ hp,z.main.cut_barDy hp,Curve.Bundle.barRed,
    z.torque.slot_red hs hp _ hm]
  rfl

/-- Admissible depth, bounded below appreciably. -/
@[trop_unfold] def Thick (z : Archive) (h : Camp.main.G.R) :=
  0 < h ∧ h ≤ z.main.G.res z.main.bar ∧ 1 ≼ h

variable {p : HPrime} {h : Camp.main.G.R}

lemma thick_volume (hp : z.main.Has p) (hs : s.Good gS) (d : Thick z h) (m : Mode) :
    ((z.main.Y s p m).bar h).volumeUnit = h * (z.main.X s).volumeUnit := by
  have a : s.Good z.main.u := by trop
  have eq := (z.main.barDye_homothetic (s:=s) hp d.1.le d.2.1 m).total
  rw [z.main.volumeUnit_X_eq_dim a, ← eq]
  apply volumeUnit_eq
  rw [eq,← z.main.volumeUnit_X_eq_dim a,z.main.volumeUnit_X a]
  rtrop

lemma thick_nd (hp : z.main.Has p) (hs : s.Good gS) (d : Thick z h) (m : Mode)
    (X Y : (z.main.X s).Flag) :
    (z.main.barDy s p m h X).nd (z.main.barDy s p m h Y) ≤ X.nd Y := by
  have hm := z.main.barDye_homothetic (s:=s) hp d.1.le d.2.1 m
  unfold Station.barDy
  rw [(z.main.home s m).barDy_eq _ _ hp,(z.main.home s m).barDy_eq _ _ hp]
  apply Arena.Pt.d_le_of_owe_le <;> intro a _
  · exact hm.nowe (thick_volume hp hs d m) X Y a
  · exact hm.nowe (thick_volume hp hs d m) Y X a

namespace Cab

variable {F : Cab z}

/-- The unit point of the canonical `p`-dye on slot `s` applied to the orbit of `F` at `a`. -/
def afterglow (F : Cab z) (s) (p : HPrime) (h) (a : Param) :=
  (z.main.barDy s p .canon h (F.orbit s (std a))).unitPt

theorem PAS.afterglow_slip (r : F.PAS) (land : Landing z s p .canon)
    (hs : s.Good gS) (d : Thick z h) :
    Slip (F.afterglow s p h) := by
  intro a b k
  let w := std k * hsqrt s.a
  let i := land.deck.swing F.torch F.air.home (iconst _ w)
  let j := view (i.bar h)
  let u := F.afterglow s p h
  have taxi : land.Taxi (F.glide s w) i :=
    land.taxi_swing_const _ Pas.vol_volLong (by unfold w; trop)
  have n (x : Param) : (j (u x)).d (u (x.shear k)) ≺ 1 := by
    have cold := r.glide hs x k
    rw [sky,sky,view_unitPt] at cold
    unfold j u afterglow
    rw [view_unitPt,Station.barDy, ← taxi.spec.barDy_move]
    apply Grow.trans_much _ cold
    apply Grow.of_abs_le
    rw [abs_of_nonneg (Arena.Pt.d_nonneg ..), abs_of_nonneg (Arena.Pt.d_nonneg ..)]
    exact thick_nd land.prime hs d _ _ _
  change (u _).d (u _) =ₐ[2] (u a).d (u b)
  rw [← j.d (u a)]
  trop [n a,n b,Arena.Pt.abs_d_sub_pair (j (u a)) (u (a.shear k)) (j (u b)) (u (b.shear k))]

theorem Lit.afterglow (r : F.Lit)
    {P : Nat.Primes} (hp : P ∉ z.E.bad) (hs : Limp s) (d : Thick z h)
    (sh : Sheet z.rankR (F.sky s)) :
    Sheet z.rankR (F.afterglow s (std P) h) := by
  have band : LeanBand s := by trop
  have l := clean_landing hp (show z.main.Live s by trop)
  have k := Shelter.hot (a:=z.torque.body s 0) (std_pays z P) d.1 d.2.1 d.2.2
    (fun a => F.orbit s (std a)) (shelter r.gauges hs sh) (r.pas.ui band)
  rw [coat_barDy l.slot l.prime, clean_coat hp] at k
  exact k (r.pas.afterglow_slip l band.1 d)

end Cab
end OAI.NumberTheory.RankCircuits.Assembly
