/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Stability
public import LeanPool.Gichev.Extension.JointGap

/-!
# Common zeros of tilted harmonics of different degrees
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset

open Polynomial
variable {n m : ℕ} {e c d : ℝ}

lemma regular_two {y : ℝ} (hn : Odd n) (hm : Odd m) (he : e ≠ 0) (hy : y ≠ 0)
    (hs : sepSlope n m c d e 0 (0 ^ 2 - y ^ 2) ≠ 0) (hn' : slope (L n) e 0 (0 ^ 2 - y ^ 2) ≠ 0) :
    Regular (F n e c) (F m e d) 0 y 0 := by
  intro i j k ht h1 h2
  have A := (derivF hn y e c i j k).unique h1
  have B := (derivF hm y e d i j k).unique h2
  have H : e ^ 3 * sepSlope n m c d e 0 (0 ^ 2 - y ^ 2) * i = 0 := by
    unfold sepSlope
    linear_combination slope (L m) e 0 (0 ^ 2 - y ^ 2) * A - slope (L n) e 0 (0 ^ 2 - y ^ 2) * B
  have hi := (mul_eq_zero.mp H).resolve_left (mul_ne_zero (pow_ne_zero 3 he) hs)
  rw [hi, mul_zero, mul_zero, zero_mul, add_zero] at A
  simp only [zero_mul, zero_add, add_zero] at ht
  exact ⟨hi, (mul_eq_zero.mp ht).resolve_left hy, (mul_eq_zero.mp A).resolve_right hn'⟩

lemma pair_locus (he : e ≠ 0) (hu : ∀ z ∈ ball, safe n m c d (e, z)) :
    exactPair (F n e c) (F m e d) (Odd n ∧ Odd m) := by
  intro x y t H
  obtain ⟨hx, _, ht⟩ := in_ball H
  have hR : x ^ 2 - y ^ 2 ∈ box := by
    unfold Unit3 at H
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg t]
  have S := hu (t, x ^ 2 - y ^ 2, x) ⟨ht, hR, hx⟩
  simp only [safe] at S
  constructor
  · constructor
    · rintro ⟨hp, hq⟩
      obtain ⟨a, b, c, d, _⟩ := S he hp hq
      exact ⟨⟨a, b⟩, c, d⟩
    rintro ⟨⟨hn, hm⟩, rfl, rfl⟩
    simp [F, factor (vanishes hn), factor (vanishes hm)]
  intro hp hq
  obtain ⟨hn, hm, ht0, hx0, hs, hs'⟩ := S he hp hq
  subst x t
  have hy : y ≠ 0 := by intro h0;rw [h0] at H;norm_num [Unit3] at H
  exact regular_two hn hm he hy hs hs'

theorem different (he : n ≠ m) (cd : c ≠ d) :
    ∀ᶠ e in 𝓝[≠] (0 : ℝ), Exact (minimum n m) (F n e c) (F m e d) := by
  filter_upwards [(separate he cd).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with e h hnz
  have H := pair_locus (show e ≠ 0 from hnz) h
  let S : Finset (ℝ × ℝ × ℝ) :=
    if Odd n ∧ Odd m then {(0, 1, 0), (0, -1, 0)} else ∅
  have E (w) : w ∈ S ↔ PairSet (F n e c) (F m e d) w := by
    rcases w with ⟨x, y, t⟩
    change _ ↔ Unit3 x y t ∧ F n e c x y t = 0 ∧ F m e d x y t = 0
    constructor
    · intro a
      by_cases ho : Odd n ∧ Odd m
      · rw [show S = {(0, 1, 0), (0, -1, 0)} by exact ite_eq_left ho,
          Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at a
        rcases a with ⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩ <;>
          exact ⟨by norm_num [Unit3], (H _ _ _ (by norm_num [Unit3])).1.mpr ⟨ho, rfl, rfl⟩⟩
      simp [S, ho] at a
    rintro ⟨hu, hz⟩
    obtain ⟨ho, rfl, rfl⟩ := (H x y t hu).1.mp hz
    unfold Unit3 at hu
    rcases sq_eq_one_iff.mp (show y ^ 2 = 1 by linarith) with rfl|rfl <;> simp [S, ho]
  refine ⟨S, by by_cases ho : Odd n ∧ Odd m <;> norm_num [minimum, he, S, ho], E, ?_⟩
  rintro ⟨x, y, t⟩ hx
  obtain ⟨hu, a, b⟩ := (E _).mp hx
  exact (H x y t hu).2 a b

end SplitRoots.Joint
end
