/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.GK.Puff
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.GK.UFD
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.GK.Room
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Kummer

/-! # Interface for series realizing torsion classes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

/-- The map sending a power series over a subring of `ℂ` into `Series` through `puff N`. -/
def port (N : ℕ) [NeZero N] (R : Subring ℂ) : R⟦X⟧ →+* Series :=
  (puff N).comp (PowerSeries.map R.subtype)

lemma port_inj {N} [NeZero N] {R} : Function.Injective (port N R) :=
  puff_inj.comp (map_injective R.subtype Subtype.val_injective)

/-- The two valuation/expansion inputs for local reading. -/
class Canvas : Prop where
  frac {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {L} [NumberField (↥(L : Subfield ℂ))] (hL : HasRoots L N)
    (q : Primes) {f : X} (hf : f ∈ fiber N L) :
    fraction (port N (stock L q)) (qxp f)
  horizontal {N : ℕ} (hN : 3 ≤ N)
    {L} [NumberField (↥(L : Subfield ℂ))] (hL : HasRoots L N)
    (v : ValuationSubring (fiber N L))
    (h : ∀ c : ℂ, ∀ hc : c ∈ L,
      (⟨constX c, (constX_mem_fiber (N:=N)).mpr hc⟩ : fiber N L) ∈ v)
    {n} (f : fiber N L) (hf : Horiz (fiber N L) n f) :
    ∃ z : fiber N L, z ≠ 0 ∧ (f / z^n) ∈ v ∧ (f / z^n)⁻¹ ∈ v

/-- Series G encodes class w: G^p expands a representative at width N.
Not requiring exact-level membership makes transport easy. -/
def Mark (N : ℕ) [NeZero N] {p : Primes} (w : V p) (G : ℂ⟦X⟧) : Prop :=
  ∃ f, Rep p.val w f ∧ qxp f = (puff N G)^p.val

/-- A particularly well-behaved name for a class. -/
structure Fine (L : Subfield ℂ) (N : ℕ) [NeZero N] {p : Primes}
    (w : V p) (G : ℂ⟦X⟧) : Prop where
  ink_mem : G ∈ ink L.toSubring
  integral : ∀ i, IsIntegral ℤ (coeff i (G^p.val))
  witness : ∃ f, Rep p.val w f ∧ qxp f = (puff N G)^p.val ∧ Horiz (fiber N L) p.val f

variable {N : ℕ} [NeZero N] {p : Primes} {w : V p} {G : ℂ⟦X⟧} {L : Subfield ℂ}

lemma Fine.mark (h : Fine L N w G) : Mark N w G :=
  let ⟨f,hf,e,_⟩ := h.witness
  ⟨f,hf,e⟩

lemma Mark.ne (h : Mark N w G) : G ≠ 0 := by
  obtain ⟨f,hf,e⟩ := h
  rintro rfl
  rw [map_zero,zero_pow p.prop.ne_zero] at e
  exact (map_ne_zero qxp).mpr hf.ne e

lemma Mark.kill (h : Mark N w G) : p.val • w = 0 :=
  let ⟨_,hf,_⟩ := h
  hf.kill

open NumberField in
lemma constant_apart [NumberField L] {q}
    {P : (stock L q)⟦X⟧} (hP : Prime P) (hs : slanted P)
    {c : ℂ} (hc : c ∈ L) : qxp (constX c) ∈ apart (port N (stock L q)) hP := by
  obtain ⟨x,y,hy,e⟩ := IsFractionRing.div_surjective (𝓞 L) (⟨c,hc⟩ : L)
  have sub (a : 𝓞 L) : lamp L a ∈ stock L q :=
    mem_stock.mpr ⟨lamp_mem a, atP_of (lamp_integral a)⟩
  have hn : lamp L y ≠ 0 := (map_ne_zero_iff _ lamp_injective).mpr
    (nonZeroDivisors.ne_zero hy)
  have e' : lamp L x / lamp L y = c := by
    change L.subtype _ / L.subtype _ = c
    rw [← map_div₀,e]
    rfl
  refine ⟨C ⟨_,sub x⟩, C ⟨_,sub y⟩,
    hs _ (fun h => hn (congrArg Subtype.val h)),?_⟩
  rw [qxp_constX, port, RingHom.comp_apply, map_C, RingHom.comp_apply,map_C,
    puff_C,puff_C,← map_mul]
  exact congrArg HahnSeries.C ((div_eq_iff hn).mp e').symm

lemma stock_mono {E : Subfield ℂ} (q) (hle : L ≤ E) : stock L q ≤ stock E q :=
  fun _ h => mem_stock.mpr ⟨hle (mem_stock.mp h).1,(mem_stock.mp h).2⟩

lemma Mark.zero (h : Mark N (0 : V p) G) : ∃ g, qxp g = puff N G := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,rfl⟩ := hf.of_zero
  have hg' : qxp g ^ p.val ≠ 0 := by
    rw [← map_pow]; exact (map_ne_zero _).mpr hf.ne
  rw [map_pow] at e
  have he : (puff N G / qxp g) ^ p.val = 1 := by
    rw [div_pow,← e,div_self hg']
  have : NeZero p.val := ⟨p.prop.ne_zero⟩
  have hp := (Complex.isPrimitiveRoot_exp p.val p.prop.ne_zero).map_of_injective
    (qxp.toRingHom.comp constX).injective
  obtain ⟨i,_,ei⟩ := hp.eq_pow_of_pow_eq_one he
  refine ⟨(constX (Complex.exp (2 * Real.pi * Complex.I / p.val)))^i*g, ?_⟩
  rw [map_mul,map_pow]
  exact ((div_eq_iff (fun e => hg' (by rw [e, zero_pow p.prop.ne_zero]))).mp ei.symm).symm

end OAI.NumberTheory.RankCircuits.XL.GK
