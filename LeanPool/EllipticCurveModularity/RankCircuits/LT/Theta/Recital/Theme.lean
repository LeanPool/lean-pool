/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Theta.Recital.Rush
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Theta.Recital.Tempo
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Done
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Local.Done

/-! # The gain character and theta harp series -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)

open scoped Classical in
/-- The character `h ↦ sqrt (mass h) * χ h` of the ideles of `L`. -/
def gain : (Ade L)ˣ →* ℂ where
  toFun h := Real.sqrt (Ade.mass h) * b.χ h
  map_one' := by simp
  map_mul' x y := by
    rw [Ade.mass_mul,Real.sqrt_mul (Ade.mass_pos _).le,map_mul,Complex.ofReal_mul]
    ring

open scoped Classical in
lemma gain_def (h : (Ade L)ˣ) : b.gain h = Real.sqrt (Ade.mass h) * b.χ h := by rfl

open scoped Classical in
@[fun_prop] lemma continuous_gain : Continuous b.gain :=
  (Complex.continuous_ofReal.comp Ade.continuous_mass.sqrt).mul b.cont

open scoped Classical in
lemma gain_prin (a : Lˣ) : b.gain (Ade.diagU a) = 1 := by
  simp [gain_def,Ade.mass_diag,b.prin]

open scoped Classical in
lemma gain_ne (h : (Ade L)ˣ) : b.gain h ≠ 0 :=
  ((Group.isUnit _).map b.gain).ne_zero

open scoped Classical in
/-- The summand at a single rational point. -/
@[no_expose] def string (g : GL2 (Ade K)) (h : (Ade L)ˣ) (x : L) :=
  b.gain h * b.packet g (h.val * Ade.diag x)

open scoped Classical in
lemma string_def (g : GL2 (Ade K)) (h : (Ade L)ˣ) (x : L) :
    b.string g h x = b.gain h * b.packet g (h.val * Ade.diag x) := by rfl

open scoped Classical in
/-- The sum over `x` of `b.string g h x`. -/
@[no_expose] def harp (g : GL2 (Ade K)) (h : (Ade L)ˣ) :=
  ∑' x, b.string g h x

open scoped Classical in
lemma harp_def (g : GL2 (Ade K)) (h : (Ade L)ˣ) :
    b.harp g h = ∑' x, b.string g h x := by rfl

open scoped Classical in
lemma score {X : Type} [TopologicalSpace X] {g : X → GL2 (Ade K)} {h : X → (Ade L)ˣ}
    (cg : Continuous g) (ch : Continuous h) :
    Score (fun x z => b.string (g z) (h z) x) :=
  ((b.feather.comp cg).scale ch).score.mul (b.continuous_gain.comp ch)

open scoped Classical in
lemma summable_string (g : GL2 (Ade K)) (h : (Ade L)ˣ) :
    Summable (b.string g h) :=
  (b.score continuous_fst continuous_snd).summable (g,h)

open scoped Classical in
lemma cont_harp : Continuous (Function.uncurry b.harp) :=
  (b.score continuous_fst continuous_snd).continuous

open scoped Classical in
@[fun_prop] lemma continuous_harp {X : Type} [TopologicalSpace X]
    {g : X → GL2 (Ade K)} {h : X → (Ade L)ˣ} (cg : Continuous g) (ch : Continuous h) :
    Continuous fun z => b.harp (g z) (h z) :=
  b.cont_harp.comp (cg.prodMk ch)

open scoped Classical in
lemma harp_prin (g : GL2 (Ade K)) (h : (Ade L)ˣ) (a : Lˣ) :
    b.harp g (h * Ade.diagU a) = b.harp g h := by
  rw [harp_def,harp_def,← (Equiv.mulLeft₀ a.val a.ne_zero).tsum_eq (b.string g h)]
  refine tsum_congr fun x => ?_
  rw [string_def,string_def,map_mul,gain_prin,mul_one]
  change _ = _ * b.packet g (h.val * Ade.diag (a.val * x))
  rw [map_mul,← mul_assoc]
  rfl

open scoped Classical in
/-- Dihedral theta function. -/
@[no_expose] def theta (g : GL2 (Ade K)) :=
  t.pickup (det g) (b.harp g)

variable {g : GL2 (Ade K)} {h : (Ade L)ˣ}

open scoped Classical in
@[fun_prop] lemma continuous_theta : Continuous b.theta :=
  t.continuous_pickup b.cont_harp b.harp_prin (by fun_prop)

open scoped Classical in
lemma hit (m : t.Hit (det g) h) :
    b.theta g = t.beat (fun u => b.harp g (h * u.val)) :=
  t.pickup_hit (b.continuous_harp continuous_const continuous_id') (b.harp_prin g) m

open scoped Classical in
lemma miss (n : ¬ ∃ h, t.Hit (det g) h) : b.theta g = 0 :=
  t.pickup_miss n _

open scoped Classical in
lemma together {j : GL2 (Ade K)} {ε : (Ade K)ˣ} {u : (Ade L)ˣ}
    (d : det j = det g * ε) (m : t.Hit ε u)
    (H : ∀ h, t.Hit (det g) h → b.harp j (u * h) = b.harp g h) :
    b.theta j = b.theta g := by
  by_cases e : ∃ h, t.Hit (det g) h
  · obtain ⟨h,n⟩ := e
    rw [b.hit n,b.hit (d.symm ▸ n.mul m),mul_comm h u]
    congr 1; funext z
    rw [mul_assoc,H _ (n.right z)]
  · rw [b.miss e,b.miss]
    rwa [d,m.exists_mul_iff]

open scoped Classical in
lemma together_det {j : GL2 (Ade K)} (d : det j = det g)
    (H : ∀ h, t.Hit (det g) h → b.harp j h = b.harp g h) :
    b.theta j = b.theta g :=
  b.together (by rw [d,map_one,mul_one]) (t.hit_norm 1) (by simpa)

open scoped Classical in
lemma together_packet {j : GL2 (Ade K)} {u : (Ade L)ˣ}
    (d : det j = det g * t.NAU u)
    (H : ∀ x, b.gain u * b.packet j (u.val * x) = b.packet g x) :
    b.theta j = b.theta g := by
  refine b.together d (t.hit_norm u) (fun h _ => ?_)
  rw [harp_def,harp_def]
  refine tsum_congr fun x => ?_
  rw [string_def,string_def,map_mul,Units.val_mul,mul_assoc u.val,← H]
  ring

end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
