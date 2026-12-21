/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryPreliminaryIncrements
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.DyadicGaussianLogModulus

/-! # DV airy preliminary modulus -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PathLaws.DL
open BrownianBridgeGibbs

/-- The translated detrended path is measurable as a continuous-map-valued
random variable, for the application of DV Lemma 3.3 in Theorem 6.2. -/
private theorem dv_airy_translated_path_measurable (k : ℕ+) (a : ℝ) :
    Measurable (fun L : LineEnsemble =>
      (⟨fun u : Icc (0 : ℝ) 1 => L (k.val - 1) (a + u) + (a + u) ^ 2,
        by fun_prop⟩ : C(Icc (0 : ℝ) 1, ℝ))) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ((ContinuousMap.measurable_eval (a + u)).comp
    (measurable_pi_apply (k.val - 1))).add_const _

/-- Splitting an increment in half extends the short-time estimate of
`dv_airy_short_time_increment_tail` to length one. -/
private theorem dv_airy_half_increment_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ → ℝ) (B d : ℝ)
    (htail : ∀ t s v : ℝ, 0 < s → s < 1 → 0 < v →
      μ.real {ω | v * Real.sqrt s < |X ω t - X ω (t + s)|} ≤
        Real.exp (B - d * v ^ 2))
    (t s v : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hv : 0 < v) :
    μ.real {ω | v * Real.sqrt s < |X ω t - X ω (t + s)|} ≤
      2 * Real.exp (B - d * (v / 2) ^ 2) := by
  let E₁ : Set Ω := {ω | (v / 2) * Real.sqrt (s / 2) <
    |X ω t - X ω (t + s / 2)|}
  let E₂ : Set Ω := {ω | (v / 2) * Real.sqrt (s / 2) <
    |X ω (t + s / 2) - X ω (t + s)|}
  -- A large increment forces a large increment on one of its two halves.
  have hsqrt : Real.sqrt (s / 2) ≤ Real.sqrt s :=
    Real.sqrt_le_sqrt (by linarith)
  have hcover : {ω | v * Real.sqrt s < |X ω t - X ω (t + s)|} ⊆ E₁ ∪ E₂ := by
    intro ω hω
    by_contra hn
    have h₁ : |X ω t - X ω (t + s / 2)| ≤ (v / 2) * Real.sqrt (s / 2) := by
      apply le_of_not_gt
      intro h
      exact hn (Or.inl h)
    have h₂ : |X ω (t + s / 2) - X ω (t + s)| ≤ (v / 2) * Real.sqrt (s / 2) := by
      apply le_of_not_gt
      intro h
      exact hn (Or.inr h)
    have htri := abs_sub_le (X ω t) (X ω (t + s / 2)) (X ω (t + s))
    have hscale := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ v / 2 by positivity)
    change v * Real.sqrt s < |X ω t - X ω (t + s)| at hω
    linarith
  have h₁ := htail t (s / 2) (v / 2) (by linarith) (by linarith) (by linarith)
  have h₂ := htail (t + s / 2) (s / 2) (v / 2) (by linarith) (by linarith) (by linarith)
  have heq : t + s / 2 + s / 2 = t + s := by ring
  rw [heq] at h₂
  calc
    _ ≤ μ.real (E₁ ∪ E₂) := measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ μ.real E₁ + μ.real E₂ := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (B - d * (v / 2) ^ 2) := by
      dsimp only [E₁, E₂]
      linarith

/-- The short-time tail from `dv_airy_short_time_increment_tail` supplies the
closed-unit-interval and zero-threshold hypotheses of `gaussianDyadic_random_modulus`. -/
private theorem dv_airy_closed_increment_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ → ℝ) (B d : ℝ)
    (hB : 0 ≤ B)
    (htail : ∀ t s v : ℝ, 0 < s → s < 1 → 0 < v →
      μ.real {ω | v * Real.sqrt s < |X ω t - X ω (t + s)|} ≤
        Real.exp (B - d * v ^ 2))
    (t s v : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hv : 0 ≤ v) :
    μ {ω | v * Real.sqrt s < |X ω t - X ω (t + s)|} ≤
      ENNReal.ofReal (2 * Real.exp B * Real.exp (-(d / 4) * v ^ 2)) := by
  have heq : 2 * Real.exp (B - d * (v / 2) ^ 2) =
      2 * Real.exp B * Real.exp (-(d / 4) * v ^ 2) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  by_cases hvpos : 0 < v
  · rw [← ofReal_measureReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← heq]
    exact dv_airy_half_increment_tail μ X B d htail t s v hs hs1 hvpos
  · have hvzero : v = 0 := le_antisymm (le_of_not_gt hvpos) hv
    subst v
    -- At threshold zero the probability bound by one suffices.
    have hbound : (1 : ℝ) ≤ 2 * Real.exp B * Real.exp (-(d / 4) * (0 : ℝ) ^ 2) := by
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero, mul_one]
      nlinarith [Real.one_le_exp hB]
    calc
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal hbound

/-- The translated path has the closed-unit-interval increment bound required
by `gaussianDyadic_random_modulus`, using DV Lemma 6.1, equation (53). -/
theorem dv_airy_translated_increment_tail :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (Q : ℕ → ProbabilityMeasure LineEnsemble)
        (_ : ∀ n, (Q n : Measure LineEnsemble) =
          (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
            (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
        (P : ProbabilityMeasure LineEnsemble) (_ : Filter.Tendsto Q Filter.atTop (nhds P))
        (_ : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
          StrictAnti (fun i : ℕ => L i t))
        (_ : ∀ (k q N : ℕ) (y : Fin k → ℝ), StrictMono y →
          ∀ (rank : Fin k → Fin q → ℕ) (hN : ∀ i j, rank i j < N + 1),
            Filter.Tendsto (orderedRectangleLaw y rank hN) Filter.atTop
              (nhds (P.map (fun L (i : Fin (k * q)) =>
                L (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
                  (y (finProdFinEquiv.symm i).1)))))
        (k : ℕ+) (a : ℝ),
        ∀ (u v : Icc (0 : ℝ) 1), (u : ℝ) < v → ∀ b : ℝ, 0 ≤ b →
          (P : Measure LineEnsemble) {L | b * Real.sqrt ((v : ℝ) - u) <
            |(L (k.val - 1) (a + v) + (a + v) ^ 2) -
              (L (k.val - 1) (a + u) + (a + u) ^ 2)|} ≤
            ENNReal.ofReal (2 * Real.exp (C * (k.val : ℝ)) *
              Real.exp (-d * b ^ 2)) := by
  obtain ⟨C, d, hC, hd, htail⟩ := dv_airy_short_time_increment_tail
  refine ⟨C, d / 4, hC, by positivity, ?_⟩
  intro Q hpad P hQ hstrict hrect k a u v huv b hb
  let X (L : LineEnsemble) (t : ℝ) := L (k.val - 1) t + t ^ 2
  have hB : 0 ≤ C * (k.val : ℝ) := by positivity
  have hshort : ∀ t s b : ℝ, 0 < s → s < 1 → 0 < b →
      (P : Measure LineEnsemble).real {L | b * Real.sqrt s < |X L t - X L (t + s)|} ≤
        Real.exp (C * (k.val : ℝ) - d * b ^ 2) :=
    fun t s b hs hs1 hb => htail Q hpad P hQ hstrict hrect k t s b hs hs1 hb
  have hs : 0 < (v : ℝ) - u := sub_pos.mpr huv
  have hs1 : (v : ℝ) - u ≤ 1 := by linarith [u.property.1, v.property.2]
  have h := dv_airy_closed_increment_tail (P : Measure LineEnsemble) X
    (C * (k.val : ℝ)) d hB hshort (a + u) ((v : ℝ) - u) b hs hs1 hb
  have heq : a + (u : ℝ) + ((v : ℝ) - u) = a + v := by ring
  rw [heq] at h
  simpa only [X, abs_sub_comm] using h

/-- The measurable random modulus furnished by `gaussianDyadic_random_modulus`
for the translated Airy path, as in DV Theorem 6.2. The tail is stated at
the scaled thresholds supplied by that theorem. -/
theorem dv_airy_translated_random_modulus :
    ∃ C D d : ℝ, 0 < C ∧ 0 < D ∧ 0 < d ∧
      ∀ (Q : ℕ → ProbabilityMeasure LineEnsemble)
        (_ : ∀ n, (Q n : Measure LineEnsemble) =
          (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
            (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
        (P : ProbabilityMeasure LineEnsemble) (_ : Filter.Tendsto Q Filter.atTop (nhds P))
        (_ : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
          StrictAnti (fun i : ℕ => L i t))
        (_ : ∀ (k q N : ℕ) (y : Fin k → ℝ), StrictMono y →
          ∀ (rank : Fin k → Fin q → ℕ) (hN : ∀ i j, rank i j < N + 1),
            Filter.Tendsto (orderedRectangleLaw y rank hN) Filter.atTop
              (nhds (P.map (fun L (i : Fin (k * q)) =>
                L (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
                  (y (finProdFinEquiv.symm i).1)))))
        (k : ℕ+) (a : ℝ),
        ∃ M : LineEnsemble → ℝ, Measurable M ∧ (∀ L, 0 ≤ M L) ∧
          (∀ᵐ L ∂(P : Measure LineEnsemble), ∀ (u v : Icc (0 : ℝ) 1), (u : ℝ) < v →
            |(L (k.val - 1) (a + v) + (a + v) ^ 2) -
              (L (k.val - 1) (a + u) + (a + u) ^ 2)| ≤
                M L * Real.sqrt (((v : ℝ) - u) * Real.log (2 / ((v : ℝ) - u)))) ∧
          ∀ m : ℝ, 1 ≤ m →
            (P : Measure LineEnsemble) {L | D * m < M L} ≤
              ENNReal.ofReal (D * (2 * Real.exp (C * (k.val : ℝ))) *
                Real.exp (-d * m ^ 2)) := by
  obtain ⟨C, c, hC, hc, hinc⟩ := dv_airy_translated_increment_tail
  obtain ⟨D, d, hD, hd, hmod⟩ := gaussianDyadic_random_modulus c hc
  refine ⟨C, D, d, hC, hD, hd, ?_⟩
  intro Q hpad P hQ hstrict hrect k a
  let F (L : LineEnsemble) : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun u => L (k.val - 1) (a + u) + (a + u) ^ 2, by fun_prop⟩
  have hF : Measurable F := dv_airy_translated_path_measurable k a
  have hK : 0 < 2 * Real.exp (C * (k.val : ℝ)) := by positivity
  have htail := hinc Q hpad P hQ hstrict hrect k a
  -- The dyadic construction produces a measurable real witness on the same law P.
  obtain ⟨M, hM, hM0, hbound, htailM⟩ :=
    hmod (P : Measure LineEnsemble) F hF (2 * Real.exp (C * (k.val : ℝ))) hK htail
  exact ⟨M, hM, hM0, hbound, htailM⟩

/-- Absorb the fixed prefactor and threshold scale in the Gaussian tail from
`gaussianDyadic_random_modulus`, using the positive rank in DV Theorem 6.2. -/
private theorem dv_airy_modulus_tail_unscaled {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Ω → ℝ)
    (C D d r : ℝ) (hC : 0 < C) (hD : 0 < D) (hd : 0 < d) (hr : 1 ≤ r)
    (htail : ∀ m : ℝ, 1 ≤ m → μ {ω | D * m < M ω} ≤
      ENNReal.ofReal (D * (2 * Real.exp (C * r)) * Real.exp (-d * m ^ 2)))
    (m : ℝ) (hm : 0 < m) :
    μ.real {ω | m < M ω} ≤
      Real.exp ((C + 2 * D + d) * r - (d / D ^ 2) * m ^ 2) := by
  by_cases hmD : D ≤ m
  -- Above D, rescale the threshold and absorb the prefactor into the rank term.
  · have hm' : 1 ≤ m / D := (one_le_div hD).2 hmD
    have ht := htail (m / D) hm'
    have hmul : D * (m / D) = m := by field_simp
    rw [hmul] at ht
    have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity :
      0 ≤ D * (2 * Real.exp (C * r)) * Real.exp (-d * (m / D) ^ 2)) ht
    have hpref : 2 * D ≤ Real.exp (2 * D) := by
      linarith [Real.add_one_le_exp (2 * D)]
    have hrank : 2 * D ≤ (2 * D + d) * r := by
      have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * D + d by positivity)
      nlinarith
    calc
      _ ≤ D * (2 * Real.exp (C * r)) * Real.exp (-d * (m / D) ^ 2) := hreal
      _ = (2 * D) * (Real.exp (C * r) * Real.exp (-d * (m / D) ^ 2)) := by ring
      _ ≤ Real.exp (2 * D) * (Real.exp (C * r) * Real.exp (-d * (m / D) ^ 2)) :=
        mul_le_mul_of_nonneg_right hpref (by positivity)
      _ = Real.exp (2 * D + (C * r + -d * (m / D) ^ 2)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hsq : (m / D) ^ 2 = m ^ 2 / D ^ 2 := by ring
        rw [hsq]
        have heq : -d * (m ^ 2 / D ^ 2) = -(d / D ^ 2) * m ^ 2 := by ring
        rw [heq]
        nlinarith [hrank]
  · have hmD' : m ≤ D := le_of_not_ge hmD
    -- Below D, the exponential bound is at least one.
    have hsq : m ^ 2 ≤ D ^ 2 := by nlinarith
    have hrate : (d / D ^ 2) * m ^ 2 ≤ d := by
      have h := mul_le_mul_of_nonneg_left hsq (show 0 ≤ d / D ^ 2 by positivity)
      have heq : (d / D ^ 2) * D ^ 2 = d := by field_simp
      linarith
    have hbudget : d ≤ (C + 2 * D + d) * r := by
      have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ C + 2 * D + d by positivity)
      nlinarith
    exact measureReal_le_one.trans (Real.one_le_exp (by linarith))

/-- DV Theorem 6.2: on each unit interval the detrended Airy line has an
almost-sure logarithmic modulus with a Gaussian random constant whose tail
retains the explicit rank dependence. -/
theorem dv_airy_preliminary_modulus :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (Q : ℕ → ProbabilityMeasure LineEnsemble)
        (_ : ∀ n, (Q n : Measure LineEnsemble) =
          (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
            (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
        (P : ProbabilityMeasure LineEnsemble) (_ : Filter.Tendsto Q Filter.atTop (nhds P))
        (_ : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
          StrictAnti (fun i : ℕ => L i t))
        (_ : ∀ (k q N : ℕ) (y : Fin k → ℝ), StrictMono y →
          ∀ (rank : Fin k → Fin q → ℕ) (hN : ∀ i j, rank i j < N + 1),
            Filter.Tendsto (orderedRectangleLaw y rank hN) Filter.atTop
              (nhds (P.map (fun L (i : Fin (k * q)) =>
                L (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
                  (y (finProdFinEquiv.symm i).1)))))
        (k : ℕ+) (a : ℝ),
        ∃ M : LineEnsemble → ℝ, Measurable M ∧ (∀ L, 0 ≤ M L) ∧
          (∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t s : ℝ, 0 ≤ s →
            t ∈ Icc a (a + 1) → t + s ∈ Icc a (a + 1) →
            |(L (k.val - 1) t + t ^ 2) -
              (L (k.val - 1) (t + s) + (t + s) ^ 2)| ≤
                M L * Real.sqrt s * Real.sqrt (Real.log (2 / s))) ∧
          ∀ m : ℝ, 0 < m →
            (P : Measure LineEnsemble).real {L | m < M L} ≤
              Real.exp (C * (k.val : ℝ) - d * m ^ 2) := by
  obtain ⟨C, D, d, hC, hD, hd, hmod⟩ := dv_airy_translated_random_modulus
  refine ⟨C + 2 * D + d, d / D ^ 2, by positivity, by positivity, ?_⟩
  intro Q hpad P hQ hstrict hrect k a
  obtain ⟨M, hM, hM0, hbound, htail⟩ := hmod Q hpad P hQ hstrict hrect k a
  refine ⟨M, hM, hM0, ?_, ?_⟩
  · filter_upwards [hbound] with L hL
    intro t s hs ht hts
    by_cases hs0 : s = 0
    · subst s
      simp
    · -- Translate the two endpoints to the unit interval and restore the scale.
      have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      let u : Icc (0 : ℝ) 1 := ⟨t - a, by constructor <;> linarith [ht.1, ht.2]⟩
      let v : Icc (0 : ℝ) 1 := ⟨t + s - a, by constructor <;> linarith [hts.1, hts.2]⟩
      have huv : (u : ℝ) < v := by dsimp [u, v]; linarith only [hspos]
      have h := hL u v huv
      have hdist : (v : ℝ) - u = s := by dsimp [u, v]; ring
      have hu : a + (u : ℝ) = t := by dsimp [u]; ring
      have hv : a + (v : ℝ) = t + s := by dsimp [v]; ring
      rw [hdist, hu, hv, Real.sqrt_mul hs] at h
      simpa only [abs_sub_comm, mul_assoc] using h
  · intro m hm
    have hk : (1 : ℝ) ≤ k.val := by exact_mod_cast k.pos
    exact dv_airy_modulus_tail_unscaled (P : Measure LineEnsemble) M C D d
      (k.val : ℝ) hC hD hd hk htail m hm

end PathLaws.DL
