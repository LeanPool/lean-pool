/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryPassageGridReduction

/-! # DV airy floor box window -/

@[expose] public section

namespace PathLaws.DL

/-- In the Lean padding argument for the DOV Step 3 floor partition, an integer interval and its
existing adjacent
ranks fit in a window of the prescribed width. The upper endpoint is padded
inside the full graph, including the rank immediately after the selected rows. -/
theorem airy_floor_box_integer_window {k a b W : ℕ}
    (hab : a < b) (hbk : b ≤ k) (hwidth : b - a + 1 ≤ W)
    (hW : W + 1 ≤ 2 * k) :
    ∃ j i : ℕ, 1 ≤ j ∧ j ≤ i ∧ i ≤ 2 * k ∧ i - j = W ∧
      W + 1 ≤ i ∧
      ∀ q : ℕ, a < q → q ≤ b →
        j ≤ q ∧ q ≤ i ∧ (1 < q → j ≤ q - 1) ∧ q + 1 ≤ i := by
  -- Move the right endpoint far enough right to clip the window at rank one.
  let i := max (W + 1) (b + 1)
  let j := i - W
  have hmax₁ : W + 1 ≤ i := le_max_left _ _
  have hmax₂ : b + 1 ≤ i := le_max_right _ _
  have hi : i ≤ 2 * k := by
    dsimp [i]
    apply max_le hW
    omega
  refine ⟨j, i, ?_, ?_, hi, ?_, hmax₁, ?_⟩
  · dsimp [j]; omega
  · dsimp [j]; omega
  · dsimp [j]; omega
  · intro q haq hqb
    have hia : i ≤ W + max 1 a := by
      dsimp [i]
      apply max_le <;> omega
    dsimp [j]
    omega

 /-- For the floor partition in DOV Theorem T:airy-lp, Step 3, Lean derives
that each block contains at most the ceiling of the mean block size. -/
theorem airy_floor_bin_width (k ℓ p : ℕ) (hℓ : 0 < ℓ) :
    ((p + 1) * k) / ℓ - (p * k) / ℓ ≤ ⌈(k : ℝ) / ℓ⌉₊ := by
  -- Compare the quotient endpoints through their division remainders.
  have hlo := Nat.div_add_mod (p * k) ℓ
  have hhi := Nat.div_add_mod ((p + 1) * k) ℓ
  have hrem := Nat.mod_lt (p * k) hℓ
  have hceil := Nat.le_ceil ((k : ℝ) / ℓ)
  have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hceilmul : (k : ℝ) ≤ (⌈(k : ℝ) / ℓ⌉₊ : ℝ) * ℓ := by
    exact (div_le_iff₀ hℓr).mp hceil
  have hloR : (((p * k) / ℓ : ℕ) : ℝ) * ℓ + (((p * k) % ℓ : ℕ) : ℝ) = (p : ℝ) * k := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hlo
    push_cast at h
    nlinarith [h]
  have hhiR : ((((p + 1) * k) / ℓ : ℕ) : ℝ) * ℓ + ((((p + 1) * k) % ℓ : ℕ) : ℝ) = ((p : ℝ) + 1) * k
    := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hhi
    push_cast at h
    nlinarith [h]
  have hremR : (((p * k) % ℓ : ℕ) : ℝ) < ℓ := by exact_mod_cast hrem
  have hn : (((p * k) / ℓ : ℕ) : ℝ) + (⌈(k : ℝ) / ℓ⌉₊ : ℝ) + 1 >
      ((((p + 1) * k) / ℓ : ℕ) : ℝ) := by
    have hnon : (0 : ℝ) ≤ (((p + 1) * k) % ℓ : ℕ) := by positivity
    nlinarith
  have hnat : ((p + 1) * k) / ℓ ≤ (p * k) / ℓ + ⌈(k : ℝ) / ℓ⌉₊ := by
    have ht : ((p + 1) * k) / ℓ < (p * k) / ℓ + ⌈(k : ℝ) / ℓ⌉₊ + 1 := by
      exact_mod_cast (by linarith : ((((p + 1) * k) / ℓ : ℕ) : ℝ) <
      (((p * k) / ℓ : ℕ) : ℝ) + (⌈(k : ℝ) / ℓ⌉₊ : ℝ) + 1)
    omega
  omega

 /-- In the Lean window construction, each nonempty DOV floor block in reversed
row order and its full-graph neighbours fit inside the integer window. The block conversion uses
`airy_floor_block_mem_iff`. -/
theorem airy_floor_block_window {k ℓ W : ℕ} (hℓ : 0 < ℓ)
    (hW : W + 1 ≤ 2 * (k + 1))
    (hwidth : ⌈((k + 1 : ℕ) : ℝ) / ℓ⌉₊ + 1 ≤ W)
    (v : Fin ℓ) (hne : ∃ q : Fin (k + 1), airyFloorBlock hℓ q = v) :
    ∃ j i : ℕ, 1 ≤ j ∧ j ≤ i ∧ i ≤ 2 * (k + 1) ∧ i - j = W ∧
      W + 1 ≤ i ∧ ∀ q : Fin (k + 1), airyFloorBlock hℓ q = v →
        let r := k + 1 - q.val
        j ≤ r ∧ r ≤ i ∧ (1 < r → j ≤ r - 1) ∧ r + 1 ≤ i := by
  -- Reverse the block label and use the accepted one-based rank interval.
  let p := ℓ - 1 - v.val
  let a := p * (k + 1) / ℓ
  let b := (p + 1) * (k + 1) / ℓ
  have hp : p + 1 = ℓ - v.val := by dsimp [p]; have := v.isLt; omega
  have hbq (q : Fin (k + 1)) (hq : airyFloorBlock hℓ q = v) :
      a < k + 1 - q.val ∧ k + 1 - q.val ≤ b := by
    have h := (airy_floor_block_mem_iff hℓ q v).mp hq
    simpa only [a, b, p, hp] using h
  obtain ⟨q, hq⟩ := hne
  have hab : a < b := lt_of_lt_of_le (hbq q hq).1 (hbq q hq).2
  have hbk : b ≤ k + 1 := by
    dsimp [b]
    apply Nat.div_le_of_le_mul
    have hpℓ : p + 1 ≤ ℓ := by rw [hp]; omega
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right (k + 1) hpℓ
  -- The exact bin cardinality leaves one additional position for padding.
  have hw : b - a + 1 ≤ W := by
    have h := airy_floor_bin_width (k + 1) ℓ p hℓ
    dsimp [a, b]
    omega
  obtain ⟨j, i, hj, hji, hi, hdiff, hlow, hcover⟩ :=
    airy_floor_box_integer_window hab hbk hw hW
  refine ⟨j, i, hj, hji, hi, hdiff, hlow, ?_⟩
  intro q hq
  exact hcover _ (hbq q hq).1 (hbq q hq).2

 /-- For the chosen specialization of the DOV mesh, the Lean mesh lower bound gives the reciprocal
block-width estimate at exponent one seventh. -/
theorem airy_floor_mesh_reciprocal {x : ℝ} {k ℓ : ℕ} (hx : 0 < x)
    (hk : 1 ≤ k) (hmesh : x * (k : ℝ) ^ ((6 : ℝ) / 7) ≤ ℓ) :
    (k : ℝ) / ℓ ≤ x⁻¹ * (k : ℝ) ^ ((1 : ℝ) / 7) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hpow : 0 < (k : ℝ) ^ ((6 : ℝ) / 7) := Real.rpow_pos_of_pos hkR _
  have hℓ : (0 : ℝ) < ℓ := lt_of_lt_of_le (mul_pos hx hpow) hmesh
  -- Adjacent powers recover k and permit division by the mesh lower bound.
  have hid : (k : ℝ) ^ ((6 : ℝ) / 7) * (k : ℝ) ^ ((1 : ℝ) / 7) = k := by
    rw [← Real.rpow_add hkR]
    norm_num
  have hp : 0 ≤ (k : ℝ) ^ ((1 : ℝ) / 7) := (Real.rpow_pos_of_pos hkR _).le
  apply (div_le_iff₀ hℓ).2
  have h := mul_le_mul_of_nonneg_left hmesh (mul_nonneg (inv_nonneg.mpr hx.le) hp)
  have he : x⁻¹ * (k : ℝ) ^ ((1 : ℝ) / 7) * (x * (k : ℝ) ^ ((6 : ℝ) / 7)) = k := by
    rw [show x⁻¹ * (k : ℝ) ^ ((1 : ℝ) / 7) * (x * (k : ℝ) ^ ((6 : ℝ) / 7)) =
      (x⁻¹ * x) * ((k : ℝ) ^ ((6 : ℝ) / 7) * (k : ℝ) ^ ((1 : ℝ) / 7)) by ring,
      inv_mul_cancel₀ (ne_of_gt hx), one_mul, hid]
  rw [he] at h
  exact h

 /-- The rounded width in the Lean window construction covers the floor bin, is
large enough for the lower rank scale, and stays within the full graph once
the sixth-sevenths power reaches the displayed threshold. -/
theorem airy_floor_mesh_rounded_width {x : ℝ} {k ℓ : ℕ} (hx : 0 < x)
    (hk : 1 ≤ k) (hmesh : x * (k : ℝ) ^ ((6 : ℝ) / 7) ≤ ℓ)
    (hlarge : x⁻¹ + 4 ≤ (k : ℝ) ^ ((6 : ℝ) / 7)) :
    let W := ⌈(x⁻¹ + 2) * (k : ℝ) ^ ((1 : ℝ) / 7)⌉₊
    ⌈(k : ℝ) / ℓ⌉₊ + 1 ≤ W ∧ W + 1 ≤ 2 * k ∧
      (k : ℝ) ^ ((1 : ℝ) / 7) ≤ W ∧
      (W : ℝ) ≤ (x⁻¹ + 3) * (k : ℝ) ^ ((1 : ℝ) / 7) := by
  dsimp only
  let t := (k : ℝ) ^ ((1 : ℝ) / 7)
  let C := x⁻¹ + 2
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : 1 ≤ t := by
    dsimp [t]
    exact Real.one_le_rpow hkR (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hwlo := Nat.le_ceil (C * t)
  have hwhi := Nat.ceil_lt_add_one (mul_nonneg hC (by linarith : 0 ≤ t))
  have hratio := airy_floor_mesh_reciprocal hx hk hmesh
  change (k : ℝ) / ℓ ≤ x⁻¹ * t at hratio
  have hratio0 : 0 ≤ (k : ℝ) / ℓ := by positivity
  have hceilhi := Nat.ceil_lt_add_one hratio0
  -- The two units in the rounded width absorb the two ceiling errors.
  have hwidthR : (⌈(k : ℝ) / ℓ⌉₊ : ℝ) + 1 ≤ ⌈C * t⌉₊ := by
    dsimp [C] at *
    nlinarith
  have hwidth : ⌈(k : ℝ) / ℓ⌉₊ + 1 ≤ ⌈C * t⌉₊ := by exact_mod_cast hwidthR
  have hkpos : (0 : ℝ) < k := by linarith
  have hid : (k : ℝ) ^ ((6 : ℝ) / 7) * t = k := by
    dsimp [t]
    rw [← Real.rpow_add hkpos]
    norm_num
  -- The explicit large-k threshold puts the padded right endpoint below 2k.
  have hmul := mul_le_mul_of_nonneg_right hlarge (by linarith : 0 ≤ t)
  rw [hid] at hmul
  have hboundR : (⌈C * t⌉₊ : ℝ) + 1 ≤ 2 * k := by
    dsimp [C] at *
    nlinarith
  have hbound : ⌈C * t⌉₊ + 1 ≤ 2 * k := by exact_mod_cast hboundR
  refine ⟨hwidth, hbound, ?_, ?_⟩
  · dsimp [C] at *
    nlinarith [inv_nonneg.mpr hx.le]
  · dsimp [C] at *
    nlinarith

 /-- Use the fixed-horizon mesh at γ = 4/21 from the source plan's section
“From a window to the floor-box maximum.” At this mesh, Lean constructs
an eventual padded rank window containing each nonempty DOV Step 3 floor
block in reversed row order and its full-graph neighbors. This supplies
the rank window for the subsequent use of DV Proposition 7.4. -/
theorem airy_floor_block_eventual_window {x : ℝ} (hx : 0 < x) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ N : ℕ, ∀ n ≥ N,
      let k := n + 1
      let ℓ := ⌈x * (k : ℝ) ^ ((6 : ℝ) / 7)⌉₊
      ∀ (hℓ : 0 < ℓ) (v : Fin ℓ),
        (∃ q : Fin k, airyFloorBlock (k := n) hℓ q = v) →
        ∃ j i : ℕ, 1 ≤ j ∧ j ≤ i ∧ i ≤ 2 * k ∧
          (k : ℝ) ^ ((1 : ℝ) / 7) ≤ i ∧
          (i - j : ℝ) ≤ H * (k : ℝ) ^ ((1 : ℝ) / 7) ∧
          ∀ q : Fin k, airyFloorBlock (k := n) hℓ q = v →
            let r := k - q.val
            j ≤ r ∧ r ≤ i ∧ (1 < r → j ≤ r - 1) ∧ r + 1 ≤ i := by
  let H := x⁻¹ + 3
  have hH : 1 ≤ H := by dsimp [H]; have := inv_nonneg.mpr hx.le; linarith
  -- The sixth-sevenths power eventually reaches that threshold.
  have htend : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ ((6 : ℝ) / 7))
      Filter.atTop Filter.atTop := by
    exact (tendsto_rpow_atTop (by norm_num)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (x⁻¹ + 4))
  refine ⟨H, hH, N, ?_⟩
  intro n hn
  dsimp only
  let k := n + 1
  let ℓ := ⌈x * (k : ℝ) ^ ((6 : ℝ) / 7)⌉₊
  let W := ⌈(x⁻¹ + 2) * (k : ℝ) ^ ((1 : ℝ) / 7)⌉₊
  have hmesh : x * (k : ℝ) ^ ((6 : ℝ) / 7) ≤ ℓ := Nat.le_ceil _
  have hlarge : x⁻¹ + 4 ≤ (k : ℝ) ^ ((6 : ℝ) / 7) := hN n hn
  have hw := airy_floor_mesh_rounded_width hx (show 1 ≤ k by dsimp [k]; omega) hmesh hlarge
  change ⌈(k : ℝ) / ℓ⌉₊ + 1 ≤ W ∧ W + 1 ≤ 2 * k ∧
      (k : ℝ) ^ ((1 : ℝ) / 7) ≤ W ∧ (W : ℝ) ≤ H * (k : ℝ) ^ ((1 : ℝ) / 7) at hw
  intro hℓ v hne
  -- Apply the integer cover and transfer the rounded width bounds.
  obtain ⟨j, i, hj, hji, hi, hd, hl, hc⟩ :=
    airy_floor_block_window hℓ hw.2.1 hw.1 v hne
  refine ⟨j, i, hj, hji, hi, ?_, ?_, hc⟩
  · have : (W : ℝ) ≤ i := by exact_mod_cast (by omega : W ≤ i)
    exact hw.2.2.1.trans this
  · rw [← Nat.cast_sub hji, hd]
    exact hw.2.2.2

end PathLaws.DL
