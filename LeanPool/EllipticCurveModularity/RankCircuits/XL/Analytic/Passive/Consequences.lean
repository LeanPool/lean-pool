/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Shape
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Residue
public import LeanPool.EllipticCurveModularity.Transcendence.MixedTate.Elliptic.MCurveTorsion
public import LeanPool.EllipticCurveModularity.Transcendence.MixedTate.Elliptic.J
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Passive
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Content

/-! # Consequences of `Passive` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open FieldChart
open Nat (Primes)

lemma haupt_edge {b} (hb : Pedestal b) : Edge b (haupt b) := by
  simpa only [map_zero, sub_zero] using Edge.tip (Passive.tips_zero hb)

namespace Edge

variable {b : ℕ} {t : X}

lemma mem_fiber (ht : Edge b t) (hb : Pedestal b) {K} (hK : HasRoots K b) :
    t ∈ fiber b K := by
  have h := Passive.haupt_mem hb hK
  rcases ht with rfl | ⟨c, hc, rfl⟩
  · exact inv_mem h
  · exact sub_mem h (constX_mem_fiber.mpr (Passive.tips_mem hb hK hc))

lemma ne_zero (ht : Edge b t) (hb : Pedestal b) : t ≠ 0 :=
  fun e => Passive.edge_transcendental hb ht (e.symm ▸ isAlgebraic_zero)

lemma unit (ht : Edge b t) (hb : Pedestal b) {w} (hw : XPlace w) (hc : ¬ Cusp w) :
    w t = 1 := by
  have h (x) (hx : Edge b x) : 1 ≤ w x :=
    not_lt.mp fun e => hc ((Passive.cusp_iff hb hw).mpr ⟨x, hx, e⟩)
  have hj : w (haupt b) = 1 := by
    have hi := h _ inv_haupt
    rw [map_inv₀, one_le_inv_iff₀] at hi
    exact hi.2.antisymm (h _ (haupt_edge hb))
  refine le_antisymm ?_ (h _ ht)
  rcases ht with rfl | ⟨c, _, rfl⟩
  · rw [map_inv₀, hj, inv_one]
  rw [sub_eq_add_neg]
  refine (hw.nonarch _ _).trans (max_le hj.le ?_)
  rw [w.map_neg]
  by_cases hn : c = 0
  · simp [hn]
  exact (hw.trivial _ hn).le

end Edge

lemma Horiz.to_fiber {N n : ℕ} {K} {f : X} (h : Horiz (full N) n f)
    (hN : 3 ≤ N) (hK : HasRoots K N) (hf : f ∈ based K) :
    Horiz (fiber N K) n f := by
  have hm := mem_fiber.mpr ⟨h.mem, hf⟩
  refine ⟨hm, h.ne, fun w hw => ?_⟩
  by_cases h₁ : w f = 1
  · exact ⟨1, one_mem _, by simpa only [one_pow, div_one]⟩
  have hn : ∃ x ∈ fiber N K, 1 < w x := by
    rcases lt_or_gt_of_ne h₁ with hh | hh
    · exact ⟨f⁻¹, inv_mem hm, by rw [map_inv₀, one_lt_inv₀ (w.pos h.ne)]; exact hh⟩
    exact ⟨f, hm, hh⟩
  obtain ⟨z, hz, hu⟩ := h.unit w hw
  by_cases hz₀ : z = 0
  · exact ⟨z, hz₀.symm ▸ zero_mem _, hu⟩
  obtain ⟨t, ht, _, _, hgen⟩ := Passive.uniformizer hw hN hK hn
  obtain ⟨i, hi⟩ := hgen z hz hz₀
  refine ⟨t ^ i, zpow_mem ht i, ?_⟩
  rw [map_div₀, map_pow] at hu ⊢
  rw [map_zpow₀, ← hi, hu]

end OAI.NumberTheory.RankCircuits.XL.Analytic
