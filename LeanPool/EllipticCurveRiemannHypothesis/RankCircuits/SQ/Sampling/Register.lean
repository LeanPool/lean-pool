/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Pouch

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Geometry
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Sampling.Window
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Correction.Data
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Fare
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Scalar

/-! # Moduli, agreement and registers over remote primes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve

variable {z : Station} (k : Setup z)

open scoped Classical in
/-- Fare J suffices to annihilate lens, while small enough to
preserve scalar-stable global cuts. -/
@[internal] def depth (p : HPrime) : ℕˢ := z.step p k.J.v

open scoped Classical in
/-- The internal natural number `p ^ k.depth p`. -/
@[internal] def modulus (p : HPrime) : ℕˢ := p.nat ^ k.depth p

open scoped Classical in
theorem depth_lower (p : HPrime) : k.J.v ≤ z.fare p (k.depth p) :=
  (z.fare_step p _).1

open scoped Classical in
theorem depth_mod {p : HPrime} (hp : z.Has p) : k.J.Mod (z.fare p (k.depth p)) := by
  unfold depth
  rtrop only [z.fare_step p k.J.v,hp]

open scoped Classical in
/-- The internal statement that `a` and `b` agree modulo the modulus at `p`. -/
@[internal] def agrees (p : HPrime) (a b : z.k.K) : Prop :=
  ★[k₀ := z.k, N := k.modulus p](Agrees k₀.K N a b)

open scoped Classical in
/-- The index type of remote primes. -/
abbrev Idx := ISub (HFinset.pred k.remote)
open scoped Classical in
instance : k.R.Small k.Idx := Scale.light_small _ _
open scoped Classical in
instance : HFinite k.Idx := k.R.small_hFinite _

open scoped Classical in
/-- The modulus of the prime attached to the index `i`. -/
abbrev dialN (i : k.Idx) := k.modulus (ival i)
open scoped Classical in
theorem modulus_log (p : HPrime) : hlog (k.modulus p) / z.n = z.fare p (k.depth p) := by
  standardize
  rw [Nat.cast_pow, Real.log_pow]
  push_cast; rfl

open Sampling

open scoped Classical in
theorem idx_card : (hcard k.Idx : ℝˢ) ≤ k.R.v^2 + 1 := by
  rw [show hcard k.Idx = HFinset.card k.remote by
    unfold Idx
    standardize
    simp]
  exact k.remote_card

open scoped Classical in
private theorem aux {n d r : ℝ} (a : 1 ≤ n) (b : 1 ≤ d) (c : 1 ≤ r) :
    ∃ k : ℕ, (0:ℝ) ≤ k ∧
      (k:ℝ) ≤ (Real.log n + Real.log d + 5*Real.log r) / Real.log 2 + 1 ∧
      n*d*r^5 ≤ 2^k := by
  have hn : 0 < n := by linarith
  have hd : 0 < d := by linarith
  have hr : 0 < r := by linarith
  have t := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨_, Nat.cast_nonneg _, (Nat.ceil_lt_add_one ?_).le, ?_⟩
  · have := Real.log_nonneg a
    have := Real.log_nonneg b
    have := Real.log_nonneg c
    positivity
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul hn.ne' hd.ne', Real.log_pow, Real.log_pow, ← div_le_iff₀ t]
    push_cast
    exact Nat.le_ceil _

open scoped Classical in
private theorem budget :
    ∃ b : ℕˢ, k.g.Mod b ∧ z.n * z.k.dg * k.R.v^5 ≤ (2 : ℝˢ)^b := by
  have d : 1 ≤ z.k.dg := NF.dg_ge _
  have r : 1 ≤ k.R.v := by trop
  have n : (1 : ℝˢ) ≤ z.n := by trop
  have : ∃ b : ℕˢ,
      0 ≤ (b : ℝˢ) ∧
      (b : ℝˢ) ≤ (hlog z.n + hlog z.k.dg + 5*hlog k.R.v) / std (Real.log 2) + 1 ∧
      z.n * z.k.dg * k.R.v^5 ≤ (2 : ℝˢ)^b := by
    standardize with d r n
    exact aux n d r
  obtain ⟨b,h,g,m⟩ := this
  exact ⟨b, by trop only [h,g,k.logn,k.logdg,k.logR, Real.log_pos (by norm_num : (1:ℝ)<2)], m⟩

open scoped Classical in
private theorem fill (b : ℕˢ) (small : k.g.Mod b)
    (big : z.n * z.k.dg * k.R.v ^ 5 ≤ (2 : ℝˢ) ^ b) :
    ∃ p : Panel, ∃ f : p.hue ⟶ᵢ k.Idx ⟶ᵢ z.k.K, p.d = 8*b ∧
      p.vivid ∧
      (∀ a : ℕˢ, 0 < a → a < p.m → p.unit (p.nat a)) ∧
      (∀ a i, NF.Whole (f a i)) ∧
      (∀ a i, NF.home (f a i) ≤ hlog z.k.dg + z.k.kitCost z.kit + hlog (k.dialN i)) ∧
      (∀ i, k.agrees (ival i) (f 1 i) 1) ∧
      (∀ a d i, k.agrees (ival i) (f (a+d) i) (f a i + f d i)) ∧
      (∀ a d i, k.agrees (ival i) (f (a*d) i) (f a i * f d i)) ∧
      (∀ x : z.k.K, NF.Whole x → ∃ a, ∀ i, k.agrees (ival i) x (f a i)) := by
  have pos : ∀ i, 0 < k.dialN i := by
    unfold dialN
    standardize
    exact fun i => pow_pos i.val.property.pos _
  have remote (i : k.Idx) : k.Remote (ival i) := mem_remote.mp (HFinset.mem_pred.mp (ival_mem i))
  have bound : ∀ i, (hcard k.Idx) * (z.k.dg * hlog (k.dialN i)) ≤
      (2:ℝˢ)^b * std (Real.log 2) := by
    intro i
    unfold dialN
    have nn : 0 ≤ (hcard k.Idx : ℝˢ) := by standardize; positivity
    have lt : 0 < (std (Real.log 2) : ℝˢ) := by standardize; exact Real.log_pos (by norm_num)
    trop only [nn,lt,big,k.idx_card,k.depth_mod (remote i).has,k.modulus_log (ival i),
      Real.log_pos (by norm_num : (1:ℝ)<2)]
  have far : ∀ i : k.Idx, 2*(8*b)+4 ≤ HPrime.nat (ival i) := by
    intro i
    have h : 2*(8*(b:ℝˢ))+4 ≤ HPrime.num (ival i) := by trop only [remote i,small]
    standardize with h
    exact_mod_cast h
  have fin : HFinite k.Idx := inferInstance
  unfold dialN at *
  standardize with pos bound far fin
  let := fin
  refine window _ _ pos bound fun i a ha h => ?_
  exact Nat.Coprime.pow_right _ (i.val.property.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt ha (h.trans_le (far i)))).symm

open scoped Classical in
/-- Simultaneous panel window on remote prime powers. -/
structure Register where
  /-- The panel underlying the register. -/
  panel : Panel
  /-- The internal lift of each hue of the panel and index to an element of `z.k.K`. -/
  lift : panel.hue ⟶ᵢ k.Idx ⟶ᵢ z.k.K
  small : k.g.Mod panel.d
  vivid : panel.vivid
  clean (a : ℕˢ) : 0 < a → a < panel.m → panel.unit (panel.nat a)
  whole (a i) : NF.Whole (lift a i)
  height (a i) : k.J.Mod (NF.home (lift a i) / z.n)
  one (i) : k.agrees (ival i) (lift 1 i) 1
  add (a d i) : k.agrees (ival i) (lift (a+d) i) (lift a i + lift d i)
  mul (a d i) : k.agrees (ival i) (lift (a*d) i) (lift a i * lift d i)
  capture (x : z.k.K) : NF.Whole x → ∃ a, ∀ i, k.agrees (ival i) x (lift a i)

open scoped Classical in
theorem registered : Nonempty k.Register := by
  obtain ⟨b,sm,big⟩ := budget k
  obtain ⟨p,f,len,v,c,w,h,o,a,m,t⟩ := fill k b sm big
  refine ⟨p,f,?_,v,c,w,?_,o,a,m,t⟩
  · have e : (p.d:ℝˢ) = 8*b := by standardize with len; exact_mod_cast len
    rw [e]
    trop only [sm]
  · intro x i
    have r : k.Remote (ival i) := mem_remote.mp (HFinset.mem_pred.mp (ival_mem i))
    unfold dialN at h
    trop only [h x i,k.depth_mod r.has,k.modulus_log (ival i),k.logdg,z.fits.kit]

open scoped Classical in
/-- A register chosen from the fact that `k` is registered. -/
def reg : k.Register := Classical.choice k.registered

end OAI.NumberTheory.RankCircuits.SQ.Setup
