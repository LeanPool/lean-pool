/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Gliss
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Voice
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.WidthAPI
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Playback
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Width
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Cross.FanProof
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Quasi.Library
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.WidthAPI.Consequences

/-! Voice via fixed level tile testing. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto Cross
open Analytic North

open Music Gliss

private theorem drowned {p r : Primes} {t : Primes → ℤ_[p]} {s : SymH p t}
    (h : IsUnit (t r - (r.val + 1 : ℤ_[p]))) (hn : nilAt p t r s)
    (e : Hec r s - (r.val + 1 : ℕ) • s = 0) : s = 0 := by
  have eig : deviation p t r s = - (t r - (r.val+1 : ℤ_[p])) • s := by
    rw [deviation_apply, sub_eq_zero.mp e, neg_sub, sub_smul,
      ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_add, Nat.cast_one]
  obtain ⟨n,hn⟩ := hn
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, eig, map_smul] at hn
    exact ih (h.neg.smul_eq_zero.mp hn)

instance voice : Voice := by
  constructor
  · intro p N r t _ hd hN h
    let : NeZero N := ⟨hN⟩
    exact h.detect hd ⟨(fun s _ => Width.torsion_symbol p s),
      Width.finite_symbol p (Level.good_gamma0 N)⟩
  intro p t L hp hd hl
  obtain ⟨M,hM,le⟩ := hl.exists_full
  obtain ⟨J,hJ⟩ := large_iff.mp (large_not_dvd hM)
  let B := max p.val J
  obtain ⟨N,hN,F⟩ := Fan.detect hp M (show p.val ≤ B from le_max_left ..)
  obtain ⟨K,hK,st⟩ := stage p t M B N (fun q hq => hJ q (lt_of_le_of_lt (le_max_right ..) hq))
    (Nat.pos_of_ne_zero hN)
  let : NeZero K := ⟨hK.ne'⟩
  filter_upwards [large_val B, crisp K] with q hq c a x y hx hy tx ty
  apply LinearMap.ext
  intro i
  obtain ⟨r,⟨hm,u⟩,hr,ha,n⟩ := ((hd K hK.ne').and_eventually
    ((large_val B).and ((large_not_dvd hK.ne').and (y i).localized))).exists
  refine drowned u n ?_
  by_contra ne
  obtain ⟨P,np⟩ := F hd _ ne
  exact np (washed P st (fun i => (hx i).mono le) (fun i => (hy i).mono le)
    hq c tx ty hr ha hm i)

end OAI.NumberTheory.RankCircuits.XL.Classic
