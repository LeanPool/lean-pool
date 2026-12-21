/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianHalfFamilies

/-! # Airy brownian cell oscillation -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace PathLaws.DL

/-- DOV Theorem 6.3, E:Dka: the two-time cell oscillation is bounded using
`isBrownianReal_increment_half_families` and `brownian_abs_max_tail_le_provider`. -/
theorem brownian_varianceTwo_regularCell_oscillation_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k n : ℕ} (hn : 0 < n) (B : Fin k → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (a : ℝ) (ha : 0 < a) :
    μ {ω | ∃ (i : Fin k) (j : Fin n)
        (s t : ℝ) (_ : s ∈ Icc ((j.val : ℝ) / n) ((j.val + 1 : ℝ) / n))
        (_ : t ∈ Icc ((j.val : ℝ) / n) ((j.val + 1 : ℝ) / n)),
        a < |Real.sqrt 2 * B i ω t - Real.sqrt 2 * B i ω s|} ≤
      ENNReal.ofReal (4 * (k : ℝ) * n * Real.exp (-(a^2) * n / 16)) := by
  classical
  let N : ℝ := n
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  let δ : ℝ≥0 := 1 / n
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδreal : (δ : ℝ) = 1 / N := by simp [δ, N]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  let b : ℝ := a / (2 * Real.sqrt 2)
  have hb : 0 < b := div_pos ha (mul_pos (by norm_num) hsqrt)
  have hba : Real.sqrt 2 * (b + b) = a := by
    dsimp [b]
    field_simp [hsqrt.ne']
    ring

  let u : Fin n → ℝ := fun j => (j.val : ℝ) / N
  -- Reanchor each row at the left endpoint and use its Brownian half-path law.
  let W : Fin k → Fin n → Ω → C(ℝ≥0, ℝ) := fun i j ω =>
    forwardIncrementHalfPath (u j) (B i ω)
  have hW (i : Fin k) (j : Fin n) :
      IsBrownianReal (fun t ω => W i j ω t) μ :=
    (isBrownianReal_increment_half_families hB (u j)).1 i

  let E : Fin k → Fin n → Set Ω := fun i j =>
    {ω | b < pathAbsMax δ (W i j ω)}

  -- Convert the maximal-tail exponent to the variance-two oscillation scale.
  have hb_sq : b ^ 2 = a ^ 2 / 8 := by
    have hs : (2 * Real.sqrt 2) ^ 2 = 8 := by
      have htwo : (Real.sqrt 2) ^ 2 = 2 := by
        rw [Real.sq_sqrt]
        norm_num
      nlinarith
    dsimp [b]
    rw [div_pow, hs]

  have hexponent :
      -b ^ 2 / (2 * δ) = -(a ^ 2) * (n : ℝ) / 16 := by
    rw [hb_sq]
    rw [hδreal]
    dsimp [N]
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hn)
    field_simp [hn0]; ring

  have htail (i : Fin k) (j : Fin n) :
      μ (E i j) ≤
        ENNReal.ofReal (4 * Real.exp (-(a ^ 2) * (n : ℝ) / 16)) := by
    exact (measure_mono (show E i j ⊆ {ω | b ≤ pathAbsMax δ (W i j ω)} from
      fun _ h => le_of_lt (show b < pathAbsMax δ (W i j _) from h))).trans (by
        simpa only [hexponent] using
          (brownian_abs_max_tail_le_provider μ (W i j) (hW i j) δ hδ b hb))

  -- If both endpoint increments are small, the triangle inequality bounds every pair.
  have hsubset :
      {ω | ∃ (i : Fin k) (j : Fin n)
          (s t : ℝ) (_ : s ∈ Icc ((j.val : ℝ) / n) ((j.val + 1 : ℝ) / n))
          (_ : t ∈ Icc ((j.val : ℝ) / n) ((j.val + 1 : ℝ) / n)),
          a < |Real.sqrt 2 * B i ω t - Real.sqrt 2 * B i ω s|} ⊆
        ⋃ i, ⋃ j, E i j := by
    intro ω hω
    rcases hω with ⟨i, j, s, t, hs, ht, hast⟩
    have hright : ((j.val + 1 : ℝ) / (n : ℝ)) = u j + δ := by
      rw [hδreal]
      dsimp [u, N]
      ring
    have hrs : s - u j ∈ Icc (0 : ℝ) (δ : ℝ) := by
      constructor
      · exact sub_nonneg.mpr hs.1
      · apply (sub_le_iff_le_add).2
        have hs' : s ≤ u j + δ := by
          rw [← hright]
          exact hs.2
        linarith
    have hrt : t - u j ∈ Icc (0 : ℝ) δ := by
      constructor
      · exact sub_nonneg.mpr ht.1
      · apply (sub_le_iff_le_add).2
        have ht' : t ≤ u j + δ := by
          rw [← hright]
          exact ht.2
        linarith
    refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, ?_⟩⟩
    change b < pathAbsMax δ (W i j ω)
    by_contra hnot
    have hmax : pathAbsMax δ (W i j ω) ≤ b := le_of_not_gt hnot
    have hall :=
      (pathAbsMax_le_iff_provider δ (W i j ω) b).mp hmax
    rcases hrs with ⟨hrs0, hrs1⟩
    rcases hrt with ⟨hrt0, hrt1⟩
    let rs : ℝ≥0 := ⟨s - u j, hrs0⟩
    let rt : ℝ≥0 := ⟨t - u j, hrt0⟩
    have hsu0 := hall rs hrs1
    have htu0 := hall rt hrt1
    change |forwardIncrementHalfPath (u j) (B i ω) rs| ≤ b at hsu0
    change |forwardIncrementHalfPath (u j) (B i ω) rt| ≤ b at htu0
    rw [forwardIncrementHalfPath_apply] at hsu0 htu0
    change |B i ω (u j + (s - u j)) - B i ω (u j)| ≤ b at hsu0
    change |B i ω (u j + (t - u j)) - B i ω (u j)| ≤ b at htu0
    rw [show u j + (s - u j) = s by ring] at hsu0
    rw [show u j + (t - u j) = t by ring] at htu0
    have htri : |B i ω t - B i ω s| ≤ b + b := by
      calc
        |B i ω t - B i ω s| =
            |(B i ω t - B i ω (u j)) + (-(B i ω s - B i ω (u j)))| := by
              congr 1
              ring
        _ ≤ |B i ω t - B i ω (u j)| +
            |-(B i ω s - B i ω (u j))| := abs_add_le _ _
        _ = |B i ω t - B i ω (u j)| +
            |B i ω s - B i ω (u j)| := by rw [abs_neg]
        _ ≤ b + b := add_le_add htu0 hsu0
    have hscale :
        |Real.sqrt 2 * B i ω t - Real.sqrt 2 * B i ω s| =
          Real.sqrt 2 * |B i ω t - B i ω s| := by
      rw [show Real.sqrt 2 * B i ω t - Real.sqrt 2 * B i ω s =
          Real.sqrt 2 * (B i ω t - B i ω s) by ring,
        abs_mul, abs_of_pos hsqrt]
    have haa : a < a := calc
      a < |Real.sqrt 2 * B i ω t - Real.sqrt 2 * B i ω s| := hast
      _ = Real.sqrt 2 * |B i ω t - B i ω s| := hscale
      _ ≤ Real.sqrt 2 * (b + b) :=
        mul_le_mul_of_nonneg_left htri hsqrt.le
      _ = a := hba
    exact (lt_irrefl a haa)

  -- Sum the individual cell bounds without requiring independence of the rows.
  let C : ℝ≥0∞ :=
    ENNReal.ofReal (4 * Real.exp (-(a ^ 2) * (n : ℝ) / 16))
  have hsum : μ (⋃ i, ⋃ j, E i j) ≤ ∑ _i : Fin k, ∑ _j : Fin n, C := by
    calc
      μ (⋃ i, ⋃ j, E i j) ≤ ∑' i, μ (⋃ j, E i j) :=
        measure_iUnion_le _
      _ = ∑ i, μ (⋃ j, E i j) := tsum_fintype _
      _ ≤ ∑ i, ∑' j, μ (E i j) := by
        exact Finset.sum_le_sum fun i _ => measure_iUnion_le _
      _ = ∑ i, ∑ j, μ (E i j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact tsum_fintype _
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin n, C := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact htail i j

  calc
    μ {ω | ∃ (i : Fin k) (j : Fin n)
        (s t : ℝ) (_ : s ∈ Icc ((j.val : ℝ) / n) ((j.val + 1 : ℝ) / n))
        (_ : t ∈ Icc ((j.val : ℝ) / n) ((j.val + 1 : ℝ) / n)),
        a < |Real.sqrt 2 * B i ω t - Real.sqrt 2 * B i ω s|}
        ≤ μ (⋃ i, ⋃ j, E i j) := measure_mono hsubset
    _ ≤ ∑ _i : Fin k, ∑ _j : Fin n, C := hsum
    _ = (k : ℝ≥0∞) * (n : ℝ≥0∞) * C := by
      simp [nsmul_eq_mul, mul_assoc]
    _ = ENNReal.ofReal
        (4 * (k : ℝ) * n * Real.exp (-(a ^ 2) * n / 16)) := by
      dsimp [C]
      rw [show 4 * (k : ℝ) * (n : ℝ) *
          Real.exp (-(a ^ 2) * (n : ℝ) / 16) =
          ((k : ℝ) * (n : ℝ)) *
            (4 * Real.exp (-(a ^ 2) * (n : ℝ) / 16)) by ring]
      rw [ENNReal.ofReal_mul
          (by positivity : 0 ≤ (k : ℝ) * (n : ℝ)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (k : ℝ))]
      simp [mul_assoc]

end PathLaws.DL
