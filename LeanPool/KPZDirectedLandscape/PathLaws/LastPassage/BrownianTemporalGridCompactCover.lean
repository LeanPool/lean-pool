/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicContinuumFloor
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridContinuous

/-! # Brownian temporal grid compact cover -/

@[expose] public section

namespace PathLaws.DL

/-- The floor mesh covers a compact interval, including at negative times;
see `brownian_floor_time_error` and DOV `E:last-pass`. -/
theorem brownian_floor_interval_mesh (a b n : ℝ) (hab : a ≤ b) (hn : 0 < n) :
    let base := (⌊n * a⌋ : ℝ) / n
    let label := -⌊n * a⌋
    let N := (⌊n * b⌋ - ⌊n * a⌋).toNat
    Set.Icc a b ⊆ TemporalGridPhysicalInterval N base (1/n) ∧
      (∀ i : Fin (N+2), a - 1/n ≤ base + (i.val : ℝ)/n ∧
        base + (i.val : ℝ)/n ≤ b + 1/n) ∧
      (∀ i : Fin (N+2), ((label - (i.val : ℤ) : ℤ) : ℝ) =
        -n * (base + (i.val : ℝ)/n)) := by
  let base : ℝ := (⌊n * a⌋ : ℝ) / n
  let label : ℤ := -⌊n * a⌋
  let N : ℕ := (⌊n * b⌋ - ⌊n * a⌋).toNat
  change Set.Icc a b ⊆ TemporalGridPhysicalInterval N base (1/n) ∧ _ ∧ _
  -- Monotonicity of floor identifies the final vertex.
  have hfloor : ⌊n * a⌋ ≤ ⌊n * b⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left hab hn.le)
  have hN : (N : ℝ) = (⌊n * b⌋ : ℝ) - (⌊n * a⌋ : ℝ) := by
    dsimp [N]
    have h := Int.toNat_of_nonneg (sub_nonneg.mpr hfloor)
    exact_mod_cast h
  have htop : base + (1/n) * ((N : ℝ)+1) = ((⌊n * b⌋ : ℝ)+1)/n := by
    rw [hN]
    dsimp [base]
    field_simp
    all_goals ring
  have ha := brownian_floor_time_error n a hn
  have hb := brownian_floor_time_error n b hn
  -- The floor errors bound both endpoints and every intermediate vertex.
  have hbase : base ≤ a ∧ a - 1/n ≤ base := by
    dsimp [base]
    constructor <;> linarith [ha.1, ha.2]
  have hlast : ((⌊n * b⌋ : ℝ)+1)/n ≤ b + 1/n := by
    have : (⌊n * b⌋ : ℝ)/n ≤ b := by linarith [hb.1]
    have heq : ((⌊n * b⌋ : ℝ)+1)/n = (⌊n * b⌋ : ℝ)/n + 1/n := by ring
    linarith
  have hbtop : b ≤ ((⌊n * b⌋ : ℝ)+1)/n := by
    have : ((⌊n * b⌋ : ℝ)+1)/n = (⌊n * b⌋ : ℝ)/n + 1/n := by ring
    linarith [hb.2]
  constructor
  · intro t ht
    change base ≤ t ∧ t ≤ base + (1/n) * ((N : ℝ)+1)
    rw [htop]
    exact ⟨le_trans hbase.1 ht.1, le_trans ht.2 hbtop⟩
  constructor
  · intro i
    have hi : i.val ≤ N + 1 := by have := i.isLt; omega
    have hir : (i.val : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hi
    have hnonneg : 0 ≤ (i.val : ℝ)/n := div_nonneg (Nat.cast_nonneg _) hn.le
    have hvertex : base + (i.val : ℝ)/n ≤ ((⌊n * b⌋ : ℝ)+1)/n := by
      calc
        base + (i.val : ℝ)/n = base + (1/n) * (i.val : ℝ) := by ring
        _ ≤ base + (1/n) * ((N : ℝ)+1) := by gcongr
        _ = ((⌊n * b⌋ : ℝ)+1)/n := htop
    exact ⟨le_trans hbase.2 (le_add_of_nonneg_right hnonneg), le_trans hvertex hlast⟩
  · intro i
    -- Casting the integer label gives the affine physical coordinate.
    push_cast
    field_simp
    all_goals ring


/-- Uniform compact mesh guards for the physical estimates in DOV `E:last-pass`
 and §11; the radius is independent of the mesh size. -/
theorem brownian_floor_compact_mesh_guards (a b c d R : ℝ)
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ R ≤ B ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        1 ≤ (n : ℝ) ∧
        (∀ i : Fin ((⌊(n : ℝ) * b⌋ - ⌊(n : ℝ) * a⌋).toNat + 2),
          -B ≤ (⌊(n : ℝ) * a⌋ : ℝ) / n + (i.val : ℝ) / n ∧
          (⌊(n : ℝ) * a⌋ : ℝ) / n + (i.val : ℝ) / n ≤ B) ∧
        (∀ j : Fin ((⌊(n : ℝ) * d⌋ - ⌊(n : ℝ) * c⌋).toNat + 2),
          -B ≤ (⌊(n : ℝ) * c⌋ : ℝ) / n + (j.val : ℝ) / n ∧
          (⌊(n : ℝ) * c⌋ : ℝ) / n + (j.val : ℝ) / n ≤ B) ∧
        (∀ i : Fin ((⌊(n : ℝ) * b⌋ - ⌊(n : ℝ) * a⌋).toNat + 2),
          ∀ j : Fin ((⌊(n : ℝ) * d⌋ - ⌊(n : ℝ) * c⌋).toNat + 2),
            1 / B ≤ ((⌊(n : ℝ) * c⌋ : ℝ) / n + (j.val : ℝ) / n) -
              ((⌊(n : ℝ) * a⌋ : ℝ) / n + (i.val : ℝ) / n) ∧
            ((⌊(n : ℝ) * c⌋ : ℝ) / n + (j.val : ℝ) / n) -
              ((⌊(n : ℝ) * a⌋ : ℝ) / n + (i.val : ℝ) / n) ≤ 2 * B) ∧
        2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (2 * B + 1) ≤ 1 / (2 * B) := by
  -- Fix a radius with room for the rectangle and the inverse gap.
  let g := c - b
  have hg : 0 < g := sub_pos.mpr hbc
  let B := 2 + R + |a| + |b| + |c| + |d| + 2 / g
  have hB : 0 < B := by dsimp [B]; positivity
  have hRB : R ≤ B := by dsimp [B]; have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg
    c; have := abs_nonneg d; have := div_nonneg (by norm_num : (0:ℝ) ≤ 2) hg.le; linarith
  have hroom : 1 / B ≤ g / 2 := by
    have hBG : 2 ≤ B * g := by
      dsimp [B]
      have hdiv : 2 / g * g = 2 := by field_simp
      have : 0 ≤ (2 + R + |a| + |b| + |c| + |d|) * g := by positivity
      nlinarith
    apply (div_le_iff₀ hB).2
    nlinarith
  refine ⟨B, hB, hRB, ?_⟩
  -- Both the mesh and the one-third power converge to zero.
  have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop
    := tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hnat)
  have hpow : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) Filter.atTop (nhds 0) := by
    simpa only [neg_div, Function.comp_def] using (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by
      norm_num)).comp hnat
  have hscale : Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (2 * B + 1))
    Filter.atTop (nhds 0) := by
    simpa only [mul_zero, zero_mul] using (hpow.const_mul 2).mul_const (2 * B + 1)
  filter_upwards [hnat.eventually_ge_atTop 1,
    hinv.eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)),
    hinv.eventually (eventually_lt_nhds (show (0:ℝ) < g / 4 by positivity)),
    hscale.eventually (eventually_lt_nhds (show (0:ℝ) < 1 / (2 * B) by positivity))] with n hn hm1
      hmg hs
  have hnpos : 0 < (n : ℝ) := by linarith
  have hleft := (brownian_floor_interval_mesh a b n hab hnpos).2.1
  have hright := (brownian_floor_interval_mesh c d n hcd hnpos).2.1
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hd := abs_nonneg d
  have hgi : 0 ≤ 2 / g := by positivity
  have habs₁ := neg_abs_le a
  have habs₂ := le_abs_self b
  have habs₃ := neg_abs_le c
  have habs₄ := le_abs_self d
  refine ⟨hn, ?_, ?_, ?_, hs.le⟩
  · intro i
    have h := hleft i
    dsimp [B] at *
    constructor <;> linarith
  · intro j
    have h := hright j
    dsimp [B] at *
    constructor <;> linarith
  · intro i j
    have hi := hleft i
    have hj := hright j
    constructor
    · dsimp [g] at *
      linarith
    · dsimp [B] at *
      linarith

end PathLaws.DL
