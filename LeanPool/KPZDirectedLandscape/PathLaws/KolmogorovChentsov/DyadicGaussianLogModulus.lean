/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.DyadicGaussianInterpolation

/-! Gaussian dyadic weights for the chaining argument. -/

@[expose] public section

namespace PathLaws

open MeasureTheory DL
open scoped ENNReal

/-- The dyadic edge events in the Gaussian specialization of DV Lemma 3.3. -/
def gaussianDyadicEdgeEvent {Ω : Type*} (F : Ω → C(Set.Icc (0 : ℝ) 1, ℝ))
    (A m : ℝ) (j : ℕ) (i : Fin (2 ^ j)) : Set Ω :=
  {ω | A * m * Real.sqrt ((2 : ℝ)⁻¹ ^ j * ((j : ℝ) + 1)) <
    |F ω (squareDyadicVertex j (i.val + 1)) - F ω (squareDyadicVertex j i.val)|}

/-- The countable Gaussian edge event is measurable, as in DV Lemma 3.3. -/
theorem measurableSet_gaussianDyadicEdgeEvent_union {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → C(Set.Icc (0 : ℝ) 1, ℝ)) (hF : Measurable F) (A m : ℝ) :
    MeasurableSet (⋃ (j : ℕ) (i : Fin (2 ^ j)), gaussianDyadicEdgeEvent F A m j i) := by
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iUnion
  intro i
  exact measurableSet_lt measurable_const
    (((ContinuousMap.measurable_eval (squareDyadicVertex j (i.val + 1))).comp hF).sub
      ((ContinuousMap.measurable_eval (squareDyadicVertex j i.val)).comp hF)).abs

/-- The Gaussian level union in DV Lemma 3.3 is dominated by a geometric
series once its exponent dominates the edge count. -/
theorem gaussianDyadic_level_sum (K B m : ℝ) (hK : 0 ≤ K)
    (hB : Real.log 8 ≤ B) (hm : m ^ 2 ≤ B) :
    Summable (fun j : ℕ => (2 : ℝ) ^ j * K * Real.exp (-B * ((j : ℝ) + 1))) ∧
    (∑' j : ℕ, (2 : ℝ) ^ j * K * Real.exp (-B * ((j : ℝ) + 1))) ≤
      8 * K * Real.exp (-m ^ 2) := by
  -- Reuse the square-grid geometric estimate as a larger majorant.
  have hs := square_log_level_sum K B 1 hK (by simpa using hB)
  have hmajor (j : ℕ) :
      (2 : ℝ) ^ j * K * Real.exp (-B * ((j : ℝ) + 1)) ≤
        4 * (4 : ℝ) ^ j * K * Real.exp (-B * ((j : ℝ) + 1)) := by
    have hp : (2 : ℝ) ^ j ≤ (4 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hq : 0 ≤ (4 : ℝ) ^ j := by positivity
    have hmul : 0 ≤ K * Real.exp (-B * ((j : ℝ) + 1)) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) hmul, mul_nonneg hq hmul]
  have hs' : Summable (fun j : ℕ => 4 * (4 : ℝ) ^ j * K *
      Real.exp (-B * ((j : ℝ) + 1))) := by simpa using hs.1
  have hsum : Summable (fun j : ℕ => (2 : ℝ) ^ j * K *
      Real.exp (-B * ((j : ℝ) + 1))) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hmajor hs'
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' j : ℕ, 4 * (4 : ℝ) ^ j * K * Real.exp (-B * ((j : ℝ) + 1)) :=
      Summable.tsum_le_tsum hmajor hsum hs'
    _ ≤ 8 * K * Real.exp (-B) := by simpa using hs.2
    _ ≤ 8 * K * Real.exp (-m ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hm)) (by positivity)

private theorem gaussianDyadic_vertex_val (j i : ℕ) (hi : i ≤ 2 ^ j) :
    (squareDyadicVertex j i : ℝ) = (i : ℝ) / (2 : ℝ) ^ j := by
  have hi' : (i : ℝ) ≤ (squareDyadicSize j : ℝ) := by
    simp only [squareDyadicSize, Nat.cast_pow, Nat.cast_ofNat]
    exact_mod_cast hi
  change min (i : ℝ) (squareDyadicSize j : ℝ) / squareDyadicSize j = _
  rw [min_eq_left hi']
  simp only [squareDyadicSize, Nat.cast_pow, Nat.cast_ofNat]

/-- The measurable Gaussian edge union has a Gaussian tail, by the level
union bound in DV Lemma 3.3. -/
theorem gaussianDyadicEdgeEvent_tail (c : ℝ) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Ω → C(Set.Icc (0 : ℝ) 1, ℝ)), Measurable F →
      ∀ K : ℝ, 0 ≤ K →
      (∀ (u v : Set.Icc (0 : ℝ) 1), (u : ℝ) < v → ∀ a : ℝ, 0 ≤ a →
        μ.real {ω | a * Real.sqrt ((v : ℝ) - u) < |F ω v - F ω u|} ≤
          K * Real.exp (-c * a ^ 2)) →
      ∀ m : ℝ, 1 ≤ m →
        MeasurableSet (⋃ (j : ℕ) (i : Fin (2 ^ j)), gaussianDyadicEdgeEvent F A m j i) ∧
        μ.real (⋃ (j : ℕ) (i : Fin (2 ^ j)), gaussianDyadicEdgeEvent F A m j i) ≤
          8 * K * Real.exp (-m ^ 2) := by
  let A := Real.sqrt ((Real.log 8 + 1) / c)
  have hlog : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hA : 0 < A := Real.sqrt_pos.2 (div_pos (by linarith) hc)
  have hA2 : c * A ^ 2 = Real.log 8 + 1 := by
    dsimp [A]
    rw [Real.sq_sqrt (div_nonneg (by linarith) hc.le)]
    field_simp
  refine ⟨A, hA, ?_⟩
  intro Ω _ μ _ F hF K hK htail m hm
  constructor
  · exact measurableSet_gaussianDyadicEdgeEvent_union F hF A m
  · let B := c * A ^ 2 * m ^ 2
    have hm2 : (1 : ℝ) ≤ m ^ 2 := by nlinarith
    have hB : Real.log 8 ≤ B := by dsimp [B]; rw [hA2]; nlinarith
    have hBm : m ^ 2 ≤ B := by dsimp [B]; rw [hA2]; nlinarith
    have hs := gaussianDyadic_level_sum K B m hK hB hBm
    have hedge (j : ℕ) (i : Fin (2 ^ j)) :
        μ.real (gaussianDyadicEdgeEvent F A m j i) ≤
          K * Real.exp (-B * ((j : ℝ) + 1)) := by
      have hi : i.val + 1 ≤ 2 ^ j := Nat.succ_le_of_lt i.isLt
      have hv := gaussianDyadic_vertex_val j (i.val + 1) hi
      have hu := gaussianDyadic_vertex_val j i.val (Nat.le_of_lt i.isLt)
      have hd : (squareDyadicVertex j (i.val + 1) : ℝ) - squareDyadicVertex j i.val =
          (2 : ℝ)⁻¹ ^ j := by
        rw [hv, hu, inv_pow]
        push_cast
        field_simp
        ring
      have huv : (squareDyadicVertex j i.val : ℝ) < squareDyadicVertex j (i.val + 1) := by
        have hp : 0 < (2 : ℝ)⁻¹ ^ j := by positivity
        linarith
      have hr := htail _ _ huv (A * m * Real.sqrt ((j : ℝ) + 1)) (by positivity)
      have hsqrt : Real.sqrt ((2 : ℝ)⁻¹ ^ j * ((j : ℝ) + 1)) =
          Real.sqrt ((2 : ℝ)⁻¹ ^ j) * Real.sqrt ((j : ℝ) + 1) :=
        Real.sqrt_mul (by positivity) _
      have hsq : (A * m * Real.sqrt ((j : ℝ) + 1)) ^ 2 =
          A ^ 2 * m ^ 2 * ((j : ℝ) + 1) := by
        calc
          _ = A ^ 2 * m ^ 2 * (Real.sqrt ((j : ℝ) + 1)) ^ 2 := by ring
          _ = _ := congrArg (fun x : ℝ => A ^ 2 * m ^ 2 * x)
            (Real.sq_sqrt (by positivity : 0 ≤ (j : ℝ) + 1))
      have heq : -c * (A * m * Real.sqrt ((j : ℝ) + 1)) ^ 2 =
          -B * ((j : ℝ) + 1) := by rw [hsq]; dsimp [B]; ring
      rw [heq] at hr
      have hthreshold : A * m * Real.sqrt ((2 : ℝ)⁻¹ ^ j * ((j : ℝ) + 1)) =
          A * m * Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((2 : ℝ)⁻¹ ^ j) := by
        rw [hsqrt]; ring
      simpa only [gaussianDyadicEdgeEvent, hd, hthreshold] using hr
    have hlevel (j : ℕ) :
        μ.real (⋃ i : Fin (2 ^ j), gaussianDyadicEdgeEvent F A m j i) ≤
          (2 : ℝ) ^ j * K * Real.exp (-B * ((j : ℝ) + 1)) := by
      calc
        _ ≤ ∑ i : Fin (2 ^ j), μ.real (gaussianDyadicEdgeEvent F A m j i) :=
          measureReal_iUnion_fintype_le _
        _ ≤ ∑ _i : Fin (2 ^ j), K * Real.exp (-B * ((j : ℝ) + 1)) :=
          Finset.sum_le_sum fun i _ => hedge j i
        _ = _ := by simp [mul_assoc]
    have hu := measureReal_iUnion_le_tsum_majorant μ
      (fun j => ⋃ i : Fin (2 ^ j), gaussianDyadicEdgeEvent F A m j i)
      (fun j => (2 : ℝ) ^ j * K * Real.exp (-B * ((j : ℝ) + 1)))
      (fun j => by positivity) hs.1 hlevel
    exact hu.trans hs.2

/-- Outside the exceptional union, each adjacent increment satisfies the
threshold of DV Lemma 3.3. -/
theorem gaussianDyadic_increment_le_of_not_mem {Ω : Type*}
    (F : Ω → C(Set.Icc (0 : ℝ) 1, ℝ)) (A m : ℝ) (ω : Ω)
    (hω : ω ∉ ⋃ (j : ℕ) (i : Fin (2 ^ j)), gaussianDyadicEdgeEvent F A m j i)
    (j : ℕ) (i : Fin (2 ^ j)) :
    |F ω (squareDyadicVertex j (i.val + 1)) - F ω (squareDyadicVertex j i.val)| ≤
      A * m * Real.sqrt ((2 : ℝ)⁻¹ ^ j * ((j : ℝ) + 1)) := by
  apply le_of_not_gt
  intro h
  exact hω (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨i, h⟩⟩)

private noncomputable def gaussianDyadicIndex (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : ℕ :=
  ⌊(2 : ℝ) ^ n * (x : ℝ)⌋₊

private theorem gaussianDyadic_index_bounds (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    (gaussianDyadicIndex n x : ℝ) ≤ (2 : ℝ) ^ n * (x : ℝ) ∧
      (2 : ℝ) ^ n * (x : ℝ) < (gaussianDyadicIndex n x : ℝ) + 1 :=
  ⟨Nat.floor_le (mul_nonneg (by positivity) x.property.1), Nat.lt_floor_add_one _⟩

private theorem gaussianDyadic_index_le (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    gaussianDyadicIndex n x ≤ 2 ^ n := by
  exact_mod_cast (gaussianDyadic_index_bounds n x).1.trans
    (mul_le_of_le_one_right (by positivity) x.property.2)

private noncomputable def gaussianDyadicRound (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :=
  squareDyadicVertex n (gaussianDyadicIndex n x)

private theorem gaussianDyadic_round_tendsto (x : Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun n => gaussianDyadicRound n x) Filter.atTop (nhds x) := by
  apply tendsto_subtype_rng.mpr
  have hmesh : Filter.Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl := (tendsto_const_nhds (x := (x : ℝ))).sub hmesh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using hl)
    tendsto_const_nhds
  · intro n
    simp only [gaussianDyadicRound, gaussianDyadic_vertex_val _ _ (gaussianDyadic_index_le n x)]
    rw [le_div_iff₀ (by positivity), sub_mul, inv_pow, inv_mul_cancel₀ (by positivity)]
    linarith [(gaussianDyadic_index_bounds n x).2]
  · intro n
    simp only [gaussianDyadicRound, gaussianDyadic_vertex_val _ _ (gaussianDyadic_index_le n x)]
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (gaussianDyadic_index_bounds n x).1

private noncomputable def gaussianDyadicWeight (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2)

private theorem gaussianDyadic_weight_eq (n : ℕ) :
    Real.sqrt ((2 : ℝ)⁻¹ ^ n * ((n : ℝ) + 1)) = gaussianDyadicWeight n := by
  rw [Real.sqrt_mul (by positivity), gaussianDyadicWeight, mul_comm,
    Real.sqrt_eq_rpow (↑n + 1), Real.sqrt_eq_rpow ((2 : ℝ)⁻¹ ^ n),
    inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf

/-- The good edge event gives the deterministic Gaussian modulus in DV Lemma 3.3,
with the logarithmic scale used in Proposition 3.5. -/
theorem gaussianDyadic_modulus_of_not_mem :
    ∃ D : ℝ, 0 < D ∧ ∀ {Ω : Type*} (F : Ω → C(Set.Icc (0 : ℝ) 1, ℝ))
      (A m : ℝ), 0 ≤ A → 0 ≤ m → ∀ ω : Ω,
      ω ∉ (⋃ (j : ℕ) (i : Fin (2 ^ j)), gaussianDyadicEdgeEvent F A m j i) →
      ∀ (x y : Set.Icc (0 : ℝ) 1), (x : ℝ) < y →
        |F ω y - F ω x| ≤ D * (A * m) *
          Real.sqrt (((y : ℝ) - x) * Real.log (2 / ((y : ℝ) - x))) := by
  obtain ⟨D, hD, hmod⟩ := gaussianDyadic_interpolant_modulus
  let R := Real.sqrt (1 + 1 / Real.log 2)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨D * R, by positivity, ?_⟩
  intro Ω F A m hA hm ω hω x y hxy
  let b := A * m
  have hb : 0 ≤ b := mul_nonneg hA hm
  have hedge (n : ℕ) (i : Fin (2 ^ n)) :
      |F ω (squareDyadicVertex n (i.val + 1)) - F ω (squareDyadicVertex n i.val)| ≤
        b * (((n : ℝ) + 1) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2)) := by
    change _ ≤ b * gaussianDyadicWeight n
    rw [← gaussianDyadic_weight_eq]
    exact gaussianDyadic_increment_le_of_not_mem F A m ω hω n i
  let d : ℝ := (y : ℝ) - x
  have hd : 0 < d := sub_pos.mpr hxy
  have hd₁ : d ≤ 1 := by dsimp [d]; linarith [x.property.1, y.property.2]
  have hbound := hmod (F ω) b hb hedge x y hxy
  -- Convert the affine logarithmic scale to the stated factor.
  have hlog : Real.log d ≤ 0 := Real.log_nonpos hd.le hd₁
  have hlogeq : Real.log (2 / d) = Real.log 2 + |Real.log d| := by
    rw [Real.log_div (by norm_num) hd.ne', abs_of_nonpos hlog, sub_eq_add_neg]
  have hpoly : 1 + |Real.log d| ≤ (1 + 1 / Real.log 2) * Real.log (2 / d) := by
    rw [hlogeq]
    have he : (1 / Real.log 2) * Real.log 2 = 1 := by field_simp
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1 / Real.log 2) (abs_nonneg (Real.log d))]
  have hsqrt := Real.sqrt_le_sqrt hpoly
  rw [Real.sqrt_mul (by positivity : 0 ≤ 1 + 1 / Real.log 2), Real.sqrt_eq_rpow] at hsqrt
  calc
    _ ≤ D * b * (Real.sqrt d * (1 + |Real.log d|) ^ ((1 : ℝ) / 2)) := hbound
    _ ≤ D * b * (Real.sqrt d * (R * Real.sqrt (Real.log (2 / d)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (by positivity)) (by positivity)
    _ = _ := by rw [Real.sqrt_mul hd.le]; ring

private def GaussianDyadicPair :=
  {p : ℕ × ℕ × ℕ // (squareDyadicVertex p.1 p.2.1 : ℝ) < squareDyadicVertex p.1 p.2.2}

private instance : Countable GaussianDyadicPair := inferInstanceAs (Countable (Subtype _))

private theorem gaussianDyadic_log_factor_pos {d : ℝ} (hd : 0 < d) (h₁ : d ≤ 1) :
    0 < Real.sqrt (d * Real.log (2 / d)) :=
  Real.sqrt_pos.2 (mul_pos hd (Real.log_pos ((lt_div_iff₀ hd).2 (by linarith))))

/-- A measurable witness derived from the deterministic Gaussian modulus of DV Lemma 3.3,
with the logarithmic factor of Proposition 3.5 on the unit interval. -/
theorem gaussianDyadic_random_modulus (c : ℝ) (hc : 0 < c) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Ω → C(Set.Icc (0 : ℝ) 1, ℝ)), Measurable F →
      ∀ K : ℝ, 0 < K →
      (∀ (u v : Set.Icc (0 : ℝ) 1), (u : ℝ) < v → ∀ a : ℝ, 0 ≤ a →
        μ {ω | a * Real.sqrt ((v : ℝ) - u) < |F ω v - F ω u|} ≤
          ENNReal.ofReal (K * Real.exp (-c * a ^ 2))) →
      ∃ M : Ω → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧
        (∀ᵐ ω ∂μ, ∀ (u v : Set.Icc (0 : ℝ) 1), (u : ℝ) < v →
          |F ω v - F ω u| ≤ M ω * Real.sqrt (((v : ℝ) - u) * Real.log (2 / ((v : ℝ) - u)))) ∧
        ∀ m : ℝ, 1 ≤ m →
          μ {ω | C * m < M ω} ≤ ENNReal.ofReal (C * K * Real.exp (-d * m ^ 2)) := by
  obtain ⟨A, hA, htail⟩ := gaussianDyadicEdgeEvent_tail c hc
  obtain ⟨D, hD, hmod⟩ := gaussianDyadic_modulus_of_not_mem
  let C := max 8 (D * A)
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 8).trans_le (le_max_left _ _)
  refine ⟨C, 1, hC, zero_lt_one, ?_⟩
  intro Ω _ μ _ F hF K hK hinc
  -- Normalize every strictly ordered dyadic pair before taking the countable supremum.
  let u (p : GaussianDyadicPair) := squareDyadicVertex p.val.1 p.val.2.1
  let v (p : GaussianDyadicPair) := squareDyadicVertex p.val.1 p.val.2.2
  let s (p : GaussianDyadicPair) : ℝ := (v p : ℝ) - u p
  let q (p : GaussianDyadicPair) (ω : Ω) :=
    |F ω (v p) - F ω (u p)| / Real.sqrt (s p * Real.log (2 / s p))
  have hs (p : GaussianDyadicPair) : 0 < Real.sqrt (s p * Real.log (2 / s p)) :=
    gaussianDyadic_log_factor_pos (sub_pos.mpr p.property)
      (by dsimp [s]; linarith [(v p).property.2, (u p).property.1])
  let N (ω : Ω) : ℝ≥0∞ := ⨆ p : GaussianDyadicPair, ENNReal.ofReal (q p ω)
  have hN : Measurable N := by
    apply Measurable.iSup
    intro p
    have hi := ((ContinuousMap.measurable_eval (v p)).comp hF).sub
      ((ContinuousMap.measurable_eval (u p)).comp hF)
    exact (hi.abs.div_const _).ennreal_ofReal
  let E (m : ℝ) := ⋃ (j : ℕ) (i : Fin (2 ^ j)), gaussianDyadicEdgeEvent F A m j i
  have hgood (m : ℝ) (hm : 1 ≤ m) (ω : Ω) (hω : ω ∉ E m) : N ω ≤ ENNReal.ofReal (C * m) := by
    apply iSup_le
    intro p
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (hs p)).2
    exact (hmod F A m hA.le (by linarith) ω hω _ _ p.property).trans
      (mul_le_mul_of_nonneg_right
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
        (hs p).le)
  have hE (m : ℝ) (hm : 1 ≤ m) : μ.real (E m) ≤ 8 * K * Real.exp (-m ^ 2) :=
    (htail μ F hF K hK.le (fun u v huv a ha =>
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hinc u v huv a ha)) m hm).2
  -- The infinite values belong to every exceptional event. Their measure is zero.
  have hnull : μ {ω | N ω = ⊤} = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    apply le_antisymm ?_ (by positivity)
    have hn : Filter.Tendsto (fun n : ℕ => -(n : ℝ)) Filter.atTop Filter.atBot := by
      simpa only [neg_one_mul] using
        Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)
          (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ => (n : ℝ))
            Filter.atTop Filter.atTop)
    have hlim := (Real.tendsto_exp_atBot.comp hn).const_mul (8 * K)
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa only [mul_zero] using hlim)
    intro n
    have hm : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ μ.real (E ((n : ℝ) + 1)) := measureReal_mono fun ω hω =>
        by_contra fun h => (ENNReal.ofReal_lt_top.not_ge) ((hω : N ω = ⊤) ▸ hgood _ hm ω h)
      _ ≤ 8 * K * Real.exp (-((n : ℝ) + 1) ^ 2) := hE _ hm
      _ ≤ 8 * K * Real.exp (-(n : ℝ)) := by
        gcongr
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨fun ω => (N ω).toReal, hN.ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · -- The normalized bounds pass to all ordered pairs by continuity.
    have hfinite : ∀ᵐ ω ∂μ, N ω ≠ ⊤ := ae_iff.mpr (by simpa only [not_not] using hnull)
    filter_upwards [hfinite] with ω hω
    intro x y hxy
    have hx := gaussianDyadic_round_tendsto x
    have hy := gaussianDyadic_round_tendsto y
    have hdist := (tendsto_subtype_rng.mp hy).sub (tendsto_subtype_rng.mp hx)
    have hd : 0 < (y : ℝ) - x := sub_pos.mpr hxy
    have hlog := Real.continuousAt_log (div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hd.ne')
    have hscale := Real.continuous_sqrt.continuousAt.tendsto.comp
      (hdist.mul (hlog.tendsto.comp (tendsto_const_nhds.div hdist hd.ne')))
    apply le_of_tendsto_of_tendsto
      (((F ω).continuous.continuousAt.tendsto.comp hy).sub
        ((F ω).continuous.continuousAt.tendsto.comp hx)).abs (hscale.const_mul _)
    filter_upwards [hdist.eventually_const_lt hd] with n hn
    let p : GaussianDyadicPair := ⟨(n, gaussianDyadicIndex n x, gaussianDyadicIndex n y),
      sub_pos.mp hn⟩
    have hp := le_iSup (fun p : GaussianDyadicPair => ENNReal.ofReal (q p ω)) p
    have hq : 0 ≤ q p ω := div_nonneg (abs_nonneg _) (hs p).le
    have hq' := ENNReal.toReal_mono hω hp
    rw [ENNReal.toReal_ofReal hq] at hq'
    exact (div_le_iff₀ (hs p)).mp hq'
  · intro m hm
    have hsub : {ω | C * m < (N ω).toReal} ⊆ E m := by
      intro ω hω
      by_contra he
      exact (not_lt_of_ge (ENNReal.toReal_le_of_le_ofReal (by positivity)
        (hgood m hm ω he))) hω
    apply (measure_mono hsub).trans
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E m))]
    apply ENNReal.ofReal_le_ofReal
    rw [neg_one_mul]
    exact (hE m hm).trans (by gcongr; exact le_max_left _ _)

end PathLaws
end
