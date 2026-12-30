/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumRecurrence.Periodic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # A quantitative simultaneous return on the native periodic sector -/

@[expose] public section

open Complex C19SpeedLimit C19Core.CoarseGraining

namespace C19Recurrence

noncomputable section

private def cell (q : ℕ) (x : ℝ) (hx : |x| ≤ 1) : Fin (2 * q + 1) :=
  ⟨⌊(q : ℝ) * (x + 1)⌋₊, by
    have h := abs_le.mp hx
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg q) (by linarith [h.1]))).2
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (show 0 ≤ 1 - x by linarith [h.2])]⟩

private theorem cell_distance {q : ℕ} (hq : 0 < q) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (he : cell q x hx = cell q y hy) : |x - y| < 1 / (q : ℝ) := by
  have heq : ⌊(q : ℝ) * (x + 1)⌋₊ = ⌊(q : ℝ) * (y + 1)⌋₊ := congrArg Fin.val he
  have hqx : 0 ≤ (q : ℝ) * (x + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [(abs_le.mp hx).1])
  have hqy : 0 ≤ (q : ℝ) * (y + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [(abs_le.mp hy).1])
  have hxl := Nat.floor_le hqx
  have hyl := Nat.floor_le hqy
  have hxu := Nat.lt_floor_add_one ((q : ℝ) * (x + 1))
  have hyu := Nat.lt_floor_add_one ((q : ℝ) * (y + 1))
  rw [heq] at hxl hxu
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  apply abs_lt.2
  constructor
  · have hh : (q : ℝ) * (-(1 / (q : ℝ))) = -1 := by field_simp
    apply lt_of_mul_lt_mul_left (a := (q : ℝ)) _ hq'.le
    rw [hh]
    linarith
  · apply (lt_div_iff₀ hq').2
    linarith

/-- Number of phase boxes in the two real coordinates of each complex root. -/
def phaseBoxes (q d : ℕ) : ℕ := (2 * q + 1) ^ (d * 2)

/-- A simultaneous return after any tick `N`, with a finite worst-case bound.
The pigeonhole samples are separated by `N + 1` from the outset. -/
theorem unit_roots_quantitative_return {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) {q : ℕ} (hq : 0 < q) (N : ℕ) :
    ∃ n, N < n ∧ n ≤ (N + 1) * phaseBoxes q (Fintype.card ι) ∧
      ∀ i, ‖z i ^ n - 1‖ < 2 / (q : ℝ) := by
  classical
  let B := phaseBoxes q (Fintype.card ι)
  let sample (j : ℕ) (i : ι) := z i ^ ((N + 1) * j)
  have hs (j : ℕ) (i : ι) : ‖sample j i‖ = 1 := by simp [sample, norm_pow, hz i]
  have hr (j : ℕ) (i : ι) : |(sample j i).re| ≤ 1 := (abs_re_le_norm _).trans (hs j i).le
  have hi (j : ℕ) (i : ι) : |(sample j i).im| ≤ 1 := (abs_im_le_norm _).trans (hs j i).le
  let enc (j : Fin (B + 1)) (k : ι × Fin 2) : Fin (2 * q + 1) :=
    Fin.cases (cell q (sample j k.1).re (hr j k.1))
      (fun _ => cell q (sample j k.1).im (hi j k.1)) k.2
  have hcard : Fintype.card ((ι × Fin 2) → Fin (2 * q + 1)) < Fintype.card (Fin (B + 1)) := by
    simp [phaseBoxes, B]
  obtain ⟨a,b,hab,henc⟩ := Fintype.exists_ne_map_eq_of_card_lt enc hcard
  have orient (a b : Fin (B + 1)) (hab : a < b) (he : enc a = enc b) :
      ∃ n, N < n ∧ n ≤ (N + 1) * B ∧ ∀ i, ‖z i ^ n - 1‖ < 2 / (q : ℝ) := by
    let j := (N + 1) * (b : ℕ)
    let k := (N + 1) * (a : ℕ)
    let n := (N + 1) * ((b : ℕ) - (a : ℕ))
    have ha' : (a : ℕ) < b := hab
    have hb' : (b : ℕ) ≤ B := Nat.le_of_lt_succ b.isLt
    have hpos : 0 < (b : ℕ) - (a : ℕ) := Nat.sub_pos_of_lt ha'
    have hadd : n + k = j := by
      dsimp [n, j, k]
      rw [← Nat.mul_add, Nat.sub_add_cancel ha'.le]
    refine ⟨n, ?_, ?_, fun i => ?_⟩
    · exact lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_mul_of_pos_right _ hpos)
    · exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans hb')
    have hre := cell_distance hq (hr b i) (hr a i) ((congrFun he (i, 0)).symm)
    have him := cell_distance hq (hi b i) (hi a i) ((congrFun he (i, 1)).symm)
    have horbit : ‖sample b i - sample a i‖ < 2 / (q : ℝ) := by
      refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [sub_re, sub_im]
      calc
        _ < 1 / (q : ℝ) + 1 / (q : ℝ) := add_lt_add hre him
        _ = _ := by ring
    calc
      _ = ‖(z i ^ n - 1) * z i ^ k‖ := by rw [norm_mul, norm_pow, hz i, one_pow, mul_one]
      _ = ‖sample b i - sample a i‖ := by rw [sub_mul, one_mul, ← pow_add, hadd]
      _ < _ := horbit
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact orient a b hlt henc
  · exact orient b a hgt henc.symm

private theorem packet_root_norm (L : ℕ) {h : ℝ} (hs : StableBand h)
    (j : PacketMode L) : ‖harmonicPhaseStep h (packetRates L j)‖ = 1 := by
  change ‖harmonicPhaseStep h (modalRate L j.1)‖ = 1
  rw [core_root_eq_exp hs.1.le ((by norm_num : (0 : ℝ) ≤ 361).trans (modalRate_lower L j.1))
    (stable_packet_modes L hs j)]
  simp

/-- Distinct reference-relative roots among the populated Fourier modes. -/
def occupiedRelativeRoots (L : ℕ) [NeZero L] (h : ℝ)
    (a : PacketMode L → ℂ) (reference : PacketMode L) : Finset ℂ := by
  classical
  exact (Finset.univ.filter fun j => a j ≠ 0).image (fun j =>
    harmonicPhaseStep h (packetRates L j) / harmonicPhaseStep h (packetRates L reference))

/-- Group equally rotating occupied modes before counting phase boxes. The
bound measures closeness up to the phase of a reference mode. -/
theorem periodic_quantitative_revival (L : ℕ) [NeZero L] {h : ℝ} (hs : StableBand h)
    (a : PacketMode L → ℂ) (hn : ∑ j, normSq (a j) = 1)
    (reference : PacketMode L) {q : ℕ} (hq : 0 < q) (N : ℕ) :
    ∃ n, N < n ∧ n ≤ (N + 1) * phaseBoxes q (occupiedRelativeRoots L h a reference).card ∧
      ‖nativeOverlap L (packet L h a 0) (packet L h a n) -
        harmonicPhaseStep h (packetRates L reference) ^ n‖ ≤ 2 / (q : ℝ) := by
  classical
  let root (j : PacketMode L) := harmonicPhaseStep h (packetRates L j)
  let distinct := occupiedRelativeRoots L h a reference
  have hr (j) : ‖root j‖ = 1 := packet_root_norm L hs j
  have hz (z : distinct) : ‖(z : ℂ)‖ = 1 := by
    have hm := z.property
    unfold distinct occupiedRelativeRoots at hm
    obtain ⟨j, _, he⟩ := Finset.mem_image.1 hm
    rw [← he]
    change ‖root j / root reference‖ = 1
    rw [norm_div, hr, hr, div_one]
  obtain ⟨n,hN,hB,hclose⟩ := unit_roots_quantitative_return (fun z : distinct => (z : ℂ)) hz hq N
  rw [Fintype.card_coe] at hB
  refine ⟨n,hN,hB,?_⟩
  rw [packet_native_overlap]
  have hsum : (∑ j, (normSq (a j) : ℂ)) = 1 := by exact_mod_cast hn
  have hov : tickOverlap h (packetRates L) a n = ∑ j, (normSq (a j) : ℂ) * root j ^ n := by
    unfold tickOverlap modeAt
    apply Finset.sum_congr rfl
    intro j _
    change star (a j) * (root j ^ n * a j) = _
    rw [show star (a j) * (root j ^ n * a j) = (a j * star (a j)) * root j ^ n by ring,
      ← starRingEnd_apply, Complex.mul_conj]
  have hphase : root reference ^ n = ∑ j, (normSq (a j) : ℂ) * root reference ^ n := by
    rw [← Finset.sum_mul, hsum, one_mul]
  rw [hov, hphase, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, ‖(normSq (a j) : ℂ) * root j ^ n - (normSq (a j) : ℂ) * root reference ^ n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j, normSq (a j) * (2 / (q : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : a j = 0
      · simp [hj]
      have hmem : root j / root reference ∈ distinct :=
        Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩
      have hnorm : ‖root j ^ n - root reference ^ n‖ = ‖(root j / root reference) ^ n - 1‖ := by
        have hnz : root reference ^ n ≠ 0 := by
          apply pow_ne_zero
          intro he
          simpa [he] using hr reference
        rw [div_pow, show root j ^ n / root reference ^ n - 1 =
          (root j ^ n - root reference ^ n) / root reference ^ n by field_simp,
          norm_div, norm_pow, hr, one_pow, div_one]
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (normSq_nonneg _), hnorm]
      exact mul_le_mul_of_nonneg_left (hclose ⟨_, hmem⟩).le (normSq_nonneg _)
    _ = 2 / (q : ℝ) := by rw [← Finset.sum_mul, hn, one_mul]

end
end C19Recurrence
