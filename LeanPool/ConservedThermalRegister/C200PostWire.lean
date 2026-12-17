/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200RetainedGates

/-! # All post-convolution preprocessing stages form one actual code construction -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Resource Finset

/-- The real postprocessor returns both the semantic table and its unsummarized
symbol bitmap, which the executable forward and inverse maps consume. -/
structure PostOutput (L k w : ℕ) where
  /-- Native physical code data, including the original ordered centers. -/
  table : Tables L k (2 ^ w)
  /-- One wire for each candidate's exact retained-membership test. -/
  flags : Vector Bool (2 * 2 ^ w)
  /-- Total gates charged to every stage from threshold to final bitmap. -/
  cost : ℕ

/-- Sufficient unsigned accumulator width for every complete integer mass
table of width H and at most 2·2^w centers. -/
def greedyWidth (L w H : ℕ) :=
  H + L + w + 5

/-- A direct gate implementation of all original deterministic post-DP
stages. Only the final semantic projection uses `value` and `Finset`; original
word-level arrays and flags are what execute the actual selections. -/
def postWire {L k : ℕ} (w H num den d : ℕ)
    (raw : Vector (List Bool) (nativeAlphabet L k).size) (g h : G L) : PostOutput L k w :=
  let N := (nativeAlphabet L k).size
  let W := greedyWidth L w H
  let tab := raw.map (pad H)
  let th := thresholdW num den L
  let bm := rankBitmap H (value th.1) (fun i => tab[i])
  let hs := wireCarries k (d ^ 2) g h
  let rs := rivalBitmap H (fun i => tab[i]) bm.1 hs.1
  let rt := fun i => rs.1[i]
  let cb := bookGate H W rt (2 * 2 ^ w)
  let kept := retainedWire H W rt (fun i : Fin (2 * 2 ^ w) => cb.1[i])
  let subset := univ.filter fun i : Fin (2 * 2 ^ w) => kept.1[i]
  ⟨⟨hs.1, bm.1, rs.1.map value, cb.1, subset⟩, kept.1,
    2 * H * N + th.2 + bm.2 + hs.2 + rs.2 + cb.2 + kept.2⟩

/-- Uniform upper estimates for the wide accumulators, including both
constants used by the tie-inclusive native expurgation test. -/
theorem wide_room (L w H D : ℕ) (fit : D < 2 ^ H) :
    let W := greedyWidth L w H
    0 < W ∧
      H ≤ W ∧
        2 * (2 * 2 ^ w) * D < 2 ^ W ∧
          (2 ^ L) * D < 2 ^ W ∧
            (2 * 2 ^ w) * D < 2 ^ W ∧ 2 ^ L < 2 ^ W ∧ 2 * (2 * 2 ^ w - 1) < 2 ^ W :=
  by
  intro W
  have wh : 2 * (2 * 2 ^ w) * D < 2 ^ (w + 2 + H) :=
    by
    have s := Nat.mul_lt_mul_of_pos_left fit (by positivity : 0 < 2 * (2 * 2 ^ w))
    exact s.trans_eq (by simp only [pow_add]; ring)
  have wd : 2 ^ L * D < 2 ^ (L + H) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left fit (by positivity)
  have mono {a : ℕ} (h : a ≤ W) : 2 ^ a ≤ (2 : ℕ) ^ W := Nat.pow_le_pow_right (by decide) h
  have big : w + 2 + H ≤ W := by unfold W greedyWidth; omega
  have ld : L + H ≤ W := by unfold W greedyWidth; omega
  have full := wh.trans_le (mono big)
  have lcoef : 2 ^ L < (2 : ℕ) ^ W :=
    Nat.pow_lt_pow_right (by decide) (by unfold W greedyWidth; omega)
  have mult : 2 * (2 * 2 ^ w - 1) < (2 : ℕ) ^ (w + 3) :=
    by
    have s : 0 < (2 : ℕ) ^ w := Nat.two_pow_pos _
    rw [pow_add]; norm_num; omega
  exact
    ⟨by unfold W greedyWidth; omega, by unfold W greedyWidth; omega, full,
      wd.trans_le (mono ld),
      lt_of_le_of_lt (Nat.mul_le_mul_right D (by omega : 2 * 2 ^ w ≤ 2 * (2 * 2 ^ w))) full,
      lcoef, mult.trans_le (mono (by unfold W greedyWidth; omega))⟩

end C200.Coding.InnerBits
