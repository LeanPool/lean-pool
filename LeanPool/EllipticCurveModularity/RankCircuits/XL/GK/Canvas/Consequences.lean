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
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.GK.Canvas
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.GK.Tack

/-! # Consequences of `Canvas` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

variable {N : ℕ} [NeZero N] {p : Primes} {w : V p} {G : ℂ⟦X⟧} {L : Subfield ℂ}

lemma Fine.fleck [NumberField L] (h : Fine L N w G)
    (hN : 3 ≤ N) (hL : HasRoots L N) (q : Primes) :
    ∃ b, Fleck (stock L q) p.val 1 (G^p.val) b := by
  have : G^p.val ∈ ink (stock L q) :=
    mem_ink.mpr fun i => mem_stock.mpr
      ⟨mem_ink.mp (pow_mem h.ink_mem _) i, atP_of (h.integral i)⟩
  obtain ⟨A,ha⟩ := this
  have hn : A ≠ 0 := fun e => pow_ne_zero p.val h.mark.ne (by rw [← ha,e,map_zero])
  rw [← ha]
  refine origin_fleck p.prop.ne_zero hn ?_
  obtain ⟨f,_,e,hf⟩ := h.witness
  let y : fiber N L := ⟨f,hf.mem⟩
  let j := qxp.toRingHom.comp (fiber N L).subtype
  have fr (z) : fraction (port N (stock L q)) (j z) :=
    Canvas.frac hN hL q z.property
  intro P hP hs
  obtain ⟨z,nz,hz,hz'⟩ := Canvas.horizontal hN hL
    (apartVal port_inj hP fr) (fun _ hc => constant_apart hP hs hc) y hf
  have ny : y ≠ 0 := fun e => hf.ne (congrArg Subtype.val e)
  change j (_⁻¹) ∈ apart _ hP at hz'
  rw [map_inv₀] at hz'
  refine cavity_apart port_inj hP (fr z) hz hz'
    ((map_ne_zero j).mpr (div_ne_zero ny (pow_ne_zero _ nz))) ?_
  rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ nz),
    port, RingHom.comp_apply, ha, map_pow, ← e]
  rfl

lemma Mark.clean [NumberField L] (h : Mark N (0 : V p) G)
    (hg : G ∈ ink L.toSubring) (hpow : G ^ p.val ∈ ink (stock L p)) :
    G ∈ ink (stock L p) := by
  obtain ⟨g,e⟩ := h.zero
  obtain ⟨m,hm,hgm⟩ := full_cover g
  let d : ℕ+ := ⟨3*m, by omega⟩
  obtain ⟨E,hE,hle,hr,_⟩ := adjoin_mu L (N*d)
  have hge : g ∈ fiber (N*d) E := ⟨full_mono
    (dvd_mul_of_dvd_right (dvd_mul_left m 3) N) hgm,
    based_mono hle (puff_based hg e)⟩
  have hd : 3 ≤ N*d := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (NeZero.pos N))
    exact Nat.le_mul_of_pos_right _ hm
  have ht : expand d.val d.pos.ne' G ∈ ink (stock E p) := by
    apply ink_of_fraction_root (puff_inj (N:=N*d)) p.prop.ne_zero
    · rw [puff_expand, ← e]
      exact Canvas.frac hd hr p hge
    · rw [← map_pow]
      exact ink_expand (ink_mono (stock_mono p hle) hpow) _ _
  refine mem_ink.mpr fun i => ?_
  have hi := mem_ink.mp ht (d.val*i)
  rw [coeff_expand,ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ d.pos] at hi
  exact mem_stock.mpr ⟨mem_ink.mp hg i,(mem_stock.mp hi).2⟩

end OAI.NumberTheory.RankCircuits.XL.GK
