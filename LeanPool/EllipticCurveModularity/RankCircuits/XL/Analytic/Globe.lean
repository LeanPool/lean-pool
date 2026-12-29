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
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Quasi.Weights

/-!
# Globe: coupled action compatibility and level descent for roots

This file records some analytic goals (`Globe`) and provides some immediate
consequences as API.

Imports:

* Coast: fixed-field criteria and smoothness on X (cyclotomic part).
* Degree: algebraicity of X (`FieldChart.degree`).
* Actions: compatibility-friendly actions on X and V.

All three files are part of the Globe API. A user of `[Globe]` automatically
has the simple analytic hypothesis `[Weighted]` (Weierstrass-function input)
used in Coast etc. The targets here are the action on V working as intended
and horizontal Kummer theory behaving well at principal levels ≥ 3.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open Filter Topology

/-- Roots descend to the level if horizontal. -/
class ReturnLaw : Prop extends OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted where
  descent (p : Primes) {k N : ℕ} (hN : 3 ≤ N) {z : X}
    (hz : Horiz (full N) (p.val ^ k) (z ^ (p.val ^ k))) : z ∈ full N

/-- Coupled action and descent targets. -/
class Globe : Prop extends ReturnLaw where
  respects (p : Primes) : Respects (companionV p)
  smooth {p : Primes} (w : V p) : ∀ᶠ a : CV in 𝓝 1, a • w = w

variable {p : Primes} {N n k : ℕ} {x y z : X} {w : V p}

lemma Horiz.lower {L : Subfield X} {m : ℕ}
    (h : Horiz L (n * m) x) : Horiz L n x where
  mem := h.mem
  ne := h.ne
  unit v hv := by
    obtain ⟨z,hz,e⟩ := h.unit v hv
    exact ⟨z^m, L.pow_mem hz _, by rw [← pow_mul', e]⟩

lemma Horiz.unraise {L : Subfield X} {m : ℕ}
    (h : Horiz L (n * m) (x ^ m)) (hm : m ≠ 0) (hx : x ∈ L) : Horiz L n x where
  mem := hx
  ne := by rintro rfl; exact h.ne (zero_pow hm)
  unit v hv := by
    obtain ⟨z,hz,e⟩ := h.unit v hv
    rw [pow_mul, ← div_pow, map_pow] at e
    exact ⟨z,hz,(pow_left_inj₀ (v.nonneg _) zero_le_one hm).mp (by rw [one_pow,e])⟩

open FieldChart HahnSeries

/-- Leading coefficient of q expansion. -/
def shine : X →*₀ ℂ where
  toFun x := (qxp x).leadingCoeff
  map_zero' := by simp
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, leadingCoeff_mul]

lemma shine_apply (x) : shine x = (qxp x).leadingCoeff := rfl

lemma shine_const (c) : shine (constX c) = c := by
  rw [shine_apply, qxp_constX]
  simp

lemma shine_mem {K : Subfield ℂ} (hx : x ∈ based K) : shine x ∈ K := by
  rw [shine_apply, leadingCoeff_eq]
  exact mem_based.mp hx _

lemma shine_ext (hy : y ≠ 0) (hn : n ≠ 0)
    (e : x ^ n = y ^ n) (h : shine x = shine y) : x = y := by
  have ho : (x/y)^n = 1 := by rw [div_pow, e, div_self (pow_ne_zero _ hy)]
  obtain ⟨c,hc⟩ := const_of_alg (x := x/y) (IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn)
    (by rw [ho]; exact isAlgebraic_one))
  have hc' := congrArg shine hc
  rw [shine_const, map_div₀, h, div_self ((map_ne_zero shine).mpr hy)] at hc'
  rw [hc', map_one] at hc
  exact (div_eq_one_iff_eq hy).mp hc.symm

section

variable {K : Subfield ℂ}

lemma shine_diag (σ) (x) : shine (diagAct σ x) = σ (shine x) := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := (map_ne_zero (diagAct σ)).mpr hx
  have o : (qxp (diagAct σ x)).order = (qxp x).order := by
    apply le_antisymm <;> apply order_le_of_coeff_ne_zero
    · rw [diagAct_coeff]
      exact (map_ne_zero _).mpr (coeff_order_eq_zero.not.mpr ((map_ne_zero _).mpr hx))
    · apply (map_ne_zero σ).mp
      rw [← diagAct_coeff]
      exact coeff_order_eq_zero.not.mpr ((map_ne_zero _).mpr hx')
  rw [shine_apply, shine_apply, leadingCoeff_eq, leadingCoeff_eq, o, diagAct_coeff]

lemma root_based (hn : n ≠ 0) (hx : x ^ n ∈ based K) (h : shine x ∈ K) :
    x ∈ based K := by
  by_cases he : x = 0
  · simp [he]
  exact based_of_fixed fun σ hσ => shine_ext he hn (by
    rw [← map_pow, diagAct_fixed hx hσ]) (by rw [shine_diag, hσ _ h])

lemma fiber_power_const (hn : n ≠ 0) (hx : x ∈ based K)
    (r : ∃ y ∈ full N, y ^ n = x) :
    ∃ c ∈ K, ∃ z ∈ fiber N K, constX c * z ^ n = x := by
  obtain ⟨y,hy,rfl⟩ := r
  by_cases e : y = 0
  · subst y; exact ⟨1,one_mem _,0,zero_mem _,by rw [map_one, one_mul]⟩
  have hy' := (map_ne_zero shine).mpr e
  have hc := shine_mem hx
  rw [map_pow] at hc
  refine ⟨_,hc,y / constX (shine y),
      ⟨(full N).div_mem hy (constX_mem_full ..), root_based hn ?_ ?_⟩, ?_⟩
  · rw [div_pow, ← map_pow]
    exact div_mem hx (constX_mem_based.mpr hc)
  · rw [map_div₀, shine_const, div_self hy']
    exact one_mem _
  · rw [map_pow, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ ((map_ne_zero _).mpr hy'))]

end

end OAI.NumberTheory.RankCircuits.XL.Analytic
