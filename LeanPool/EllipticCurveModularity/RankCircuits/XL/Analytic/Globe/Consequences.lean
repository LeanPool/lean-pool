/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Actions
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Coast
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Degree
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Globe
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Pattern
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Spool

/-! # Consequences of `Globe`, `ReturnLaw` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open Filter Topology

variable {p : Primes} {N n k : ℕ} {x y z : X} {w : V p}

section
lemma Rep.smul (h : Rep n w x) (a : CX) :
    Rep n (cxCV a • w) (a • x) :=
  Globe.respects p h a

lemma Rep.rat (h : Rep n w x) (g : QG) :
    Rep n (g • w) (Duo.rat cyclC g • x) := by
  simpa only [cxCV_rat, rat_smul] using h.smul (Duo.rat cyclC g)

lemma At.move (h : At N w) {a : CV} (ha : a.ga ∈ Set.range ig) :
    At N (a • w) := by
  obtain ⟨b,rfl⟩ := surjective_cxCV a
  obtain ⟨k,x,hx,hx'⟩ := h
  exact ⟨k,b • x,hx.smul b,hx'.smul_full ha⟩

lemma At.fixed [NeZero N] (h : At N w) {a : CV}
    (ha : a.ga ∈ (Level.full N).ga) (hb : a.base = 1) : a • w = w := by
  obtain ⟨g,rfl⟩ := Duo.exists_incl hb
  obtain ⟨k,x,hx,hx'⟩ := h
  have h' := hx.smul (Duo.incl cyclC g)
  rw [cxCV_incl, full_fixed hx'.mem ha rfl] at h'
  exact h'.unique hx (pow_ne_zero k p.property.ne_zero)

lemma scalar_V (u : ℚˣ) (w : V p) : QG.scalar u • w = w := by
  obtain ⟨N,_,k,x,hx,_⟩ := at_cover w
  have h := hx.rat (QG.scalar u)
  rw [scalar_X] at h
  exact h.unique hx (pow_ne_zero k p.property.ne_zero)

lemma linked (p : Primes) : Sect.Linked cyclHat (V p) :=
  Sect.linked_of_smooth rat_smul Globe.smooth

lemma sect_action (a : CV) (s : Sect (V p)) (g : GA) :
    (a.base • s) (a.ga * g) = a • s g :=
  Sect.act_mul_apply ℤ_[p] (linked p) ..

lemma sect_smooth (s : Sect (V p)) : ∀ᶠ σ : GQ in 𝓝 1, σ • s = s :=
  Sect.act_smooth ℤ_[p] continuous_cyclHat Globe.smooth s

end

section
lemma descent_prime (p : Primes) (hN : 3 ≤ N)
    (hz : Horiz (full N) p.val (z ^ p.val)) : z ∈ full N :=
  ReturnLaw.descent p (k := 1) hN (by rw [pow_one]; exact hz)

lemma At.rep (h : At N w) (hN : 3 ≤ N) (hk : (p.val ^ k : ℕ) • w = 0) :
    ∃ x, Rep (p.val ^ k) w x ∧ Horiz (full N) (p.val ^ k) x := by
  obtain ⟨m,z,hz,hz'⟩ := h
  have hx := hz.raise (p.val ^ k)
  have hx' := hz'.raise (p.val ^ k)
  obtain ⟨x,e⟩ := (hk ▸ hx.lower : Rep (p.val ^ m) (0 : V p) _).of_zero
  rw [← e] at hx hx'
  have hm := ReturnLaw.descent p hN hx'.lower
  rw [Nat.mul_comm] at hx hx'
  have ne i := pow_ne_zero i p.property.ne_zero
  have hh := hx'.unraise (ne m) hm
  obtain ⟨v,hv⟩ := Horiz.exists_rep p hh (by omega)
  obtain rfl := hx.unique (hv.raise _) (mul_ne_zero (ne k) (ne m))
  exact ⟨x,hv,hh⟩

lemma At.rep_prime (h : At N w) (hN : 3 ≤ N) (hk : p.val • w = 0) :
    ∃ x, Rep p.val w x ∧ Horiz (full N) p.val x := by
  simpa only [pow_one] using h.rep (k := 1) hN (by rwa [pow_one])

end

open FieldChart HahnSeries

end OAI.NumberTheory.RankCircuits.XL.Analytic
