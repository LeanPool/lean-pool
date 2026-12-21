/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianHermiteFredholmFullLine
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteMultitimeGapProbability

/-! # Brownian hermite fredholm identity -/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory

open scoped NNReal

namespace PathLaws

private theorem measurable_chamber_time_kernel {k : ℕ}
    (K : (Fin (k + 1) × ℝ) → (Fin (k + 1) × ℝ) → ℝ)
    (hK : ∀ i j, Measurable (fun z : ℝ × ℝ => K (i, z.1) (j, z.2))) :
    Measurable (fun z : (Fin (k + 1) × ℝ) × (Fin (k + 1) × ℝ) => K z.1 z.2) := by
  -- Rearrange the pair so the discrete time coordinates can be fixed.
  exact (measurable_from_prod_countable_right
    (f := fun (p, z) => K (p.1, z.1) (p.2, z.2)) (fun p : Fin (k + 1) × Fin (k + 1) =>
    hK p.1 p.2)).comp (show Measurable (fun z : (Fin (k + 1) × ℝ) × (Fin (k + 1) × ℝ) =>
      ((z.1.1, z.2.1), (z.1.2, z.2.2))) from by fun_prop)

/-- The literal compact Fredholm expansions at the chamber clocks converge on
the overlap side to the actual chamber expectation, by
`compact_real_hermite_fredholm_expansion` and
`brownianChamberEntranceHistoryLaw_hermite_clock_overlap`. -/
theorem brownianChamberEntranceHistoryLaw_compact_hermite_signed_overlap_limit (N k : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (hs : StrictMono (fun l : Fin (k + 1) => t l))
    (Cq : ℝ) (hCq : 1 ≤ Cq)
    (q : Fin (k + 1) → ℝ → ℝ) (hq : ∀ l, Measurable (q l))
    (hqC : ∀ l x, |q l x| ≤ Cq) :
    let X := Fin (k + 1) × ℝ
    let ν (n : ℕ) : Measure X := Measure.count.prod (volume.restrict (fredholmBox n))
    let H := fun Y : Fin (k + 1) → BrownianChamber N =>
      ∏ l : Fin (k + 1), ∏ i : Fin N, q l ((Y l).1 i / Real.sqrt (t l : ℝ))
    let s (l : Fin (k + 1)) := Real.log (t l : ℝ) / 2
    let K (x y : X) := hermiteExtendedFiniteKernel N (s y.1 - s x.1) x.2 y.2 * (1 - q y.1 y.2)
    ∃ (Kn : ℕ → X → X → ℝ) (M : ℕ → Bool → Matrix (Fin N) (Fin N) ℝ),
      (∀ n m, Integrable (fun x : Fin m → X => (Matrix.of fun i j => Kn n (x i) (x j)).det)
        (Measure.pi fun _ => ν n)) ∧
      (∀ n, (1 - M n false + M n true).det =
        ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
          ∫ x : Fin m → X, (Matrix.of fun i j => Kn n (x i) (x j)).det
            ∂(Measure.pi fun _ => ν n)) ∧
      Integrable H (brownianChamberEntranceHistoryLaw N t (k + 1)) ∧
      (∀ n, Measurable (fun z : X × X => Kn n z.1 z.2)) ∧
      Measurable (fun z : X × X => K z.1 z.2) ∧
      (∀ x y, Tendsto (fun n => Kn n x y) atTop (nhds (K x y))) ∧
      (∃ (W : ℝ → ℝ) (C : ℝ), Measurable W ∧ (∀ x, 0 < W x) ∧
        Integrable (fun x => W x ^ 2) ∧ 0 ≤ C ∧
        ∀ n x y, x.2 ∈ fredholmBox n → y.2 ∈ fredholmBox n → |Kn n x y| ≤ C * W x.2 * W y.2) ∧
      Tendsto (fun n => M n false) atTop (nhds 1) ∧
      Tendsto (fun n => (1 - M n false + M n true).det) atTop
        (nhds (∫ Y, H Y ∂brownianChamberEntranceHistoryLaw N t (k + 1))) := by
  classical
  intro X ν H sFin K
  let s (j : ℕ) := Real.log (t j : ℝ) / 2
  let Q (j : ℕ) (x : ℝ) := if hj : j ≤ k then q ⟨j, by omega⟩ x else 1
  let w (b : Bool) (j : ℕ) (x : ℝ) := if b then Q j x else 1
  have hQ (l : Fin (k + 1)) : Q l = q l := by
    simp only [Q, dite_eq_left (show l.val ≤ k by omega)]
  have hQm (j : ℕ) : Measurable (Q j) := by
    by_cases hj : j ≤ k
    · simpa only [Q, dite_eq_left hj] using hq ⟨j, by omega⟩
    · simpa only [Q, dite_eq_right hj] using (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ)))
  have hQC (j : ℕ) (x : ℝ) : |Q j x| ≤ Cq := by
    unfold Q
    split
    · exact hqC _ _
    · rwa [abs_one]
  let c (b : Bool) := if b then Cq else 1
  have hc (b : Bool) : 0 ≤ c b := by
    cases b
    · exact zero_le_one
    · exact zero_le_one.trans hCq
  have hwC (b : Bool) (j : ℕ) (x : ℝ) : |w b j x| ≤ c b := by
    cases b
    · exact abs_one.le
    · exact hQC j x
  have hsm (i j : ℕ) (hij : i < j) (hj : j ≤ k) : s i < s j := by
    -- Positivity at time zero allows strict monotonicity of the logarithm at every clock.
    let a : Fin (k + 1) := ⟨i, by omega⟩
    let b : Fin (k + 1) := ⟨j, by omega⟩
    have hi := ht.trans_le (hs.monotone (Fin.zero_le a))
    have hab := hs (show a < b from hij)
    exact div_lt_div_of_pos_right
      (Real.log_lt_log (NNReal.coe_pos.mpr hi) (NNReal.coe_lt_coe.mpr hab)) (by norm_num)
  let P (j : ℕ) (x y : ℝ) := if hj : j < k then
    symmetricGaussianTransitionClock (s (j + 1) - s j)
      (sub_pos.mpr (hsm j (j + 1) (by omega) (by omega))) x y else 0
  let D (m : Fin N) := Real.exp ((m.val : ℝ) * (s k - s 0))
  let V (m : Fin N) (x : ℝ) := hermiteMode m x
  let U (m : Fin N) (x : ℝ) := D m * V m x
  have hPc (j : ℕ) : Continuous (fun z : ℝ × ℝ => P j z.1 z.2) := by
    by_cases hj : j < k
    · simpa only [P, dite_eq_left hj] using symmetricGaussianTransitionClock_continuous
        (s (j + 1) - s j) (sub_pos.mpr (hsm j (j + 1) (by omega) (by omega)))
    · simpa only [P, dite_eq_right hj] using (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 :
      ℝ)))
  have hP₀ (j : ℕ) (hj : k ≤ j) : P j = 0 := by
    funext x y
    simp [P, Nat.not_lt.mpr hj]
  have hVc (m : Fin N) : Continuous (V m) := by
    unfold V hermiteMode gaussianPDFReal
    fun_prop
  have hUc (m : Fin N) : Continuous (U m) := continuous_const.mul (hVc m)
  -- Choose the Fredholm expansion witnesses for every box with the same clock data.
  choose R A B hR₀ hA₀ hB₀ hRstep hAstep hBstep hRm hAm hBm _ hKi hdet using fun n =>
    compact_real_hermite_fredholm_expansion N k n P U V Q hPc hP₀ hUc hVc hQm Cq hQC
  let M (n : ℕ) (b : Bool) : Matrix (Fin N) (Fin N) ℝ :=
    fun i j => ∫ x in fredholmBox n, B n b k x i * w b k x * V j x
  let Kn (n : ℕ) (x y : X) :=
    ((∑ m : Fin N, A n (k - x.1.val) x.1.val x.2 m * B n false y.1.val y.2 m) -
      if x.1 < y.1 then R n (y.1.val - x.1.val - 1) x.1.val x.2 y.2 else 0) * (1 - Q y.1 y.2)

  -- Identify the full-line masked recurrence using the actual chamber history.
  obtain ⟨G, hG₀, hGm, hGstep, _, hHI, hH⟩ :=
    brownianChamberEntranceHistoryLaw_hermite_clock_overlap N k t ht hs Cq hCq q hq hqC
  let F (b : Bool) (j : ℕ) (m : Fin N) (x : ℝ) :=
    if b then (if hj : j ≤ k then G ⟨j, by omega⟩ m x else 0)
    else Real.exp ((m.val : ℝ) * (s k - s j)) * V m x
  have hFt (l : Fin (k + 1)) (m : Fin N) (x : ℝ) : F true l m x = G l m x := by
    simp only [F, ite_true, dite_eq_left (show l.val ≤ k by omega)]
  have hFm (b : Bool) (j : ℕ) (m : Fin N) : Measurable (F b j m) := by
    cases b
    · exact (hVc m).measurable.const_mul _
    · by_cases hj : j ≤ k
      · simpa only [F, ite_true, dite_eq_left hj] using hGm ⟨j, by omega⟩ m
      · simpa only [F, ite_true, dite_eq_right hj] using
          (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ)))
  have hfull (j : ℕ) (hj : j < k) (m : Fin N) (x : ℝ) :
      F true (j + 1) m x = ∫ z, P j z x * w true j z * F true j m z := by
    -- The chamber overlap applies the mask at the departure observation.
    let l : Fin k := ⟨j, hj⟩
    obtain ⟨_, _, hEq⟩ := hGstep l m x
    have hf₀ (z : ℝ) : F true j m z = G l.castSucc m z := hFt l.castSucc m z
    have hf₁ : F true (j + 1) m x = G l.succ m x := hFt l.succ m x
    have hqj (z : ℝ) : w true j z = q l.castSucc z := congrFun (hQ l.castSucc) z
    simp only [hf₀, hf₁, hqj, P, dite_eq_left hj]
    exact hEq

  -- Run the checked recurrence bound and limit with the mask at the departure node.
  obtain ⟨W, C, hWm, hWp, hWi, hC, hVb, hGb⟩ :=
    hermite_clock_common_envelope N (fun p : Fin (k + 1) × Fin (k + 1) => s p.2 - s p.1)
  have hPb (j : ℕ) (x y : ℝ) : |P j y x| ≤ C * W x * W y := by
    by_cases hj : j < k
    · have hd := sub_pos.mpr (hsm j (j + 1) (by omega) (by omega))
      simpa only [P, dite_eq_left hj, symmetricGaussianTransitionClock_symm _ hd y x] using
        (hGb (⟨j, by omega⟩, ⟨j + 1, by omega⟩) hd x y).2
    · simp only [P, dite_eq_right hj, abs_zero]
      exact mul_nonneg (mul_nonneg hC (hWp x).le) (hWp y).le
  let Jb (b : Bool) := C * c b * ∫ z, W z ^ 2
  have hJb (b : Bool) : 0 ≤ Jb b :=
    mul_nonneg (mul_nonneg hC (hc b)) (integral_nonneg fun z => sq_nonneg (W z))
  have hbprop (b : Bool) (m : Fin N) (j : ℕ) (hj : j ≤ k) :
      (∀ n x, x ∈ fredholmBox n → |B n b j x m| ≤ (Jb b ^ j * D m) * W x) ∧
      ∀ x, Tendsto (fun n => B n b j x m) atTop (nhds (F b j m x)) := by
    cases b
    · -- The unmasked factor follows the normalized Hermite eigenfunction recurrence.
      have hmono (i : ℕ) (hi : i < k) := hsm i (i + 1) (by omega) (by omega)
      have h := compact_normalized_hermite_mode_limit k s hmono m.val (s k)
        W (fun x => (hWp x).le) hWi C (D m) hC (Real.exp_pos _).le
        (fun i hi x y => by
          simpa only [P, dite_eq_left hi, symmetricGaussianTransitionClock_symm
            _ (sub_pos.mpr (hmono i hi)) y x] using hPb i x y)
        (fun n i x => B n false i x m) (fun n i => hBm n false i m)
        (fun n x hx => hB₀ n false x m hx)
        (fun x => by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hVb m x) (Real.exp_pos _).le)
        (fun i hi n x hx => by
          simpa only [w, Bool.false_eq_true, ite_false, mul_one, P, dite_eq_left hi,
            symmetricGaussianTransitionClock_symm _ (sub_pos.mpr (hmono i hi)) x] using
            hBstep n false i hi x m hx)
        j hj
      simpa only [Jb, c, Bool.false_eq_true, ite_false, mul_one, F, V] using h
    · induction j with
      | zero =>
        -- Both recurrences start at the same scaled mode.
        refine ⟨fun n x hx => ?_, fun x => ?_⟩
        · rw [hB₀ n true x m hx, pow_zero, one_mul, show U m x = D m * V m x from rfl,
            abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hVb m x) (Real.exp_pos _).le
        · exact tendsto_const_nhds.congr' ((eventually_mem_fredholmBox x).mono
            fun n hx => ((hFt 0 m x).trans (hG₀ m x)).trans (hB₀ n true x m hx).symm)
      | succ j ih =>
        -- Apply signed convolution at the departure node with the previous mode bound.
        have hjk : j < k := by omega
        have hprev := ih hjk.le
        obtain ⟨_, _, hb, hl⟩ := compact_signed_mode_convolution_limit
          (fun x z => P j z x) (fun x => (hPc j).measurable.comp
            (measurable_id.prodMk measurable_const)) W (fun x => (hWp x).le) hWi
          C (Jb true ^ j * D m) (c true) hC
          (mul_nonneg (pow_nonneg (hJb true) _) (Real.exp_pos _).le) (hc true) (hPb j)
          (w true j) (hQm j) (hwC true j)
          (fun n x => B n true j x m) (F true j m) (F true (j + 1) m) (fun n x => B n true (j + 1) x
            m)
          (fun n => hBm n true j m) (hFm true j m) hprev.1 hprev.2
          (fun n x hx => (hBstep n true j hjk x m hx).2) (hfull j hjk m)
        refine ⟨fun n x hx => (hb n x hx).trans_eq ?_, hl⟩
        rw [pow_succ]
        dsimp only [Jb]
        ring

  -- Propagate the right endpoint backwards from the terminal clock.
  let S (j : ℕ) := s (k - j)
  have hrev (j : ℕ) (hj : j < k) : S (j + 1) < S j :=
    hsm _ _ (by omega) (by omega)
  have hAr (m : Fin N) := compact_terminal_hermite_mode_limit k S hrev m.val (s k)
    W (fun x => (hWp x).le) hWi C 1 hC zero_le_one
    (fun j hj x y => (hGb (⟨⟨k - (j + 1), by omega⟩, ⟨k - j, by omega⟩⟩)
      (sub_pos.mpr (hrev j hj)) x y).2)
    (fun n h x => A n h (k - h) x m) (fun n h => hAm n h (k - h) m)
    (fun n x hx => by
      simpa only [S, Nat.sub_zero, sub_self, mul_zero, Real.exp_zero, one_mul, V]
        using hA₀ n k x m hx)
    (fun x => by
      simpa only [S, Nat.sub_zero, sub_self, mul_zero, Real.exp_zero, one_mul]
        using hVb m x)
    (by
      intro j hj n x hx
      let i := k - (j + 1)
      have hi : i < k := by dsimp [i]; omega
      have he : i + 1 = k - j := by dsimp [i]; omega
      have hp (a b : ℝ) : P i a b =
          symmetricGaussianTransitionClock (S j - S (j + 1)) (sub_pos.mpr (hrev j hj)) a b := by
        simp only [P, dite_eq_left hi]
        congr 1
        change s (i + 1) - s i = s (k - j) - s i
        rw [he]
      simpa only [hp, he] using hAstep n j i x m hx)
  have hAend (i : Fin (k + 1)) (m : Fin N) (x : ℝ) :
      Tendsto (fun n => A n (k - i.val) i.val x m) atTop
        (nhds (Real.exp (-(m.val : ℝ) * (s k - s i)) * V m x)) := by
    have he : k - (k - i.val) = i.val := by omega
    simpa only [S, he, V] using (hAr m (k - i.val) (by omega)).2 x

  -- The unmasked free factor limits to the Gaussian over the whole clock gap.
  have hR := compact_clock_free_propagation_limit k s hsm P
    (fun i hi x y => by simp only [P, dite_eq_left (show i < k by omega)])
    R hRm hR₀ hRstep
  let free (x y : X) := if hxy : x.1 < y.1 then
    symmetricGaussianTransitionClock (s y.1 - s x.1)
      (sub_pos.mpr (hsm _ _ hxy (by omega))) x.2 y.2 else 0
  let freen (n : ℕ) (x y : X) := if x.1 < y.1 then R n (y.1.val - x.1.val - 1) x.1.val x.2 y.2 else
    0
  have hr (x y : X) (hxy : x.1 < y.1) :
      (∀ n, x.2 ∈ fredholmBox n → y.2 ∈ fredholmBox n →
         0 ≤ freen n x y ∧ freen n x y ≤ free x y) ∧
      Tendsto (fun n => freen n x y) atTop (nhds (free x y)) := by
    have hv : x.1.val < y.1.val := hxy
    have he : x.1.val + (y.1.val - x.1.val - 1) + 1 = y.1.val := by omega
    simpa only [free, freen, dite_eq_left hxy, ite_eq_left hxy, he] using
      hR (y.1.val - x.1.val - 1) x.1.val (by omega) x.2 y.2

  -- Combine the two occupied-mode exponents and keep the defect on the column.
  have hOcc (x y : X) :
      (∑ m : Fin N, (Real.exp (-(m.val : ℝ) * (s k - s x.1)) * V m x.2) *
        F false y.1 m y.2) = hermiteOccupied N (s y.1 - s x.1) x.2 y.2 := by
    rw [← hermiteOccupied_endpoint_factors N (s 0) (s x.1) (s y.1) (s k) x.2 y.2,
      ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro m _
    simp only [F, Bool.false_eq_true, ite_false, V, ← mul_assoc, ← Real.exp_add]
    congr 3
    ring
  have hExt (x y : X) :
      hermiteOccupied N (s y.1 - s x.1) x.2 y.2 - free x y =
      hermiteExtendedFiniteKernel N (s y.1 - s x.1) x.2 y.2 := by
    by_cases hxy : x.1 < y.1
    · rw [hermiteExtendedFiniteKernel_pos _ _ _ _ (sub_pos.mpr (hsm _ _ hxy (by omega)))]
      simp only [free, dite_eq_left hxy, symmetricGaussianTransitionClock]
    · have hle : s y.1 ≤ s x.1 := by
        rcases (not_lt.mp hxy).lt_or_eq with h | h
        · exact (hsm _ _ h (by omega)).le
        · rw [h]
      rw [hermiteExtendedFiniteKernel_nonpos _ _ _ _ (sub_nonpos.mpr hle)]
      simp only [free, dite_eq_right hxy, sub_zero]
  have hKl (x y : X) : Tendsto (fun n => Kn n x y) atTop (nhds (K x y)) := by
    have hO := tendsto_finsetSum Finset.univ fun (m : Fin N) _ =>
      (hAend x.1 m x.2).mul ((hbprop false m y.1.val (by omega)).2 y.2)
    have hFr : Tendsto (fun n => freen n x y) atTop (nhds (free x y)) := by
      by_cases hxy : x.1 < y.1
      · exact (hr x y hxy).2
      · simpa only [freen, free, ite_eq_right hxy, dite_eq_right hxy] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
    have hh := (hO.sub hFr).mul_const (1 - Q y.1 y.2)
    rw [hOcc, hExt, hQ] at hh
    simpa only [Kn, freen, hQ, K, sFin, s] using hh

  -- Pair with the final mask and right mode, using the square of the same envelope.
  let L (b : Bool) : Matrix (Fin N) (Fin N) ℝ :=
    fun i j => ∫ x, F b k i x * w b k x * V j x
  have hML (b : Bool) : Tendsto (fun n => M n b) atTop (nhds (L b)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    let J := Jb b ^ k * D i
    have hwM : Measurable (w b k) := by cases b; exacts [measurable_const, hQm k]
    apply (tendsto_fredholmBox_integral
      (fun n x => B n b k x i * w b k x * V j x)
      (fun x => F b k i x * w b k x * V j x) (fun x => (J * c b) * W x ^ 2)
      (fun n => ((hBm n b k i).mul hwM).mul (hVc j).measurable)
      (((hFm b k i).mul hwM).mul (hVc j).measurable) (hWi.const_mul (J * c b)) ?_ ?_).2.2
    · intro n x hx
      rw [abs_mul, abs_mul]
      calc
        _ ≤ (J * W x * c b) * W x := by
          have hB := (hbprop b i k le_rfl).1 n x hx
          have hJx : 0 ≤ J * W x := (abs_nonneg _).trans hB
          exact mul_le_mul (mul_le_mul hB (hwC b k x) (abs_nonneg _) hJx)
            (hVb j x) (abs_nonneg _) (mul_nonneg hJx (hc b))
        _ = _ := by ring
    · intro x
      exact (((hbprop b i k le_rfl).2 x).mul_const _).mul_const _

  -- Orthonormality gives the identity for the unmasked overlap.
  have hL₀ : L false = 1 := by
    ext i j
    change (∫ x, F false k i x * w false k x * V j x) = (1 : Matrix (Fin N) (Fin N) ℝ) i j
    simp only [F, w, Bool.false_eq_true, ite_false, sub_self, mul_zero, Real.exp_zero,
      one_mul, mul_one, V, (hermiteMode_orthonormal i j).2, Matrix.one_apply, Fin.val_inj]
  have hL₁ : L true = Matrix.of (fun i j : Fin N =>
      ∫ x, G (Fin.last k) i x * q (Fin.last k) x * hermiteMode j x) := by
    ext i j
    change (∫ x, F true (Fin.last k).val i x * w true (Fin.last k).val x * V j x) = _
    simp only [hFt, w, ite_true, hQ, V, Matrix.of_apply]
  have hM₀ := hML false
  rw [hL₀] at hM₀
  -- Bound the occupied sum uniformly over the finite family of clock pairs.
  let J := C * ∫ z, W z ^ 2
  have hJfalse : Jb false = J := by simp [Jb, c, J]
  have hJ : 0 ≤ J := mul_nonneg hC (integral_nonneg fun z => sq_nonneg (W z))
  let T (p : Fin (k + 1) × Fin (k + 1)) :=
    ∑ m : Fin N, J ^ (k - p.1.val) * (J ^ p.2.val * D m)
  let C₀ := ∑ p, T p
  have hT (p) : 0 ≤ T p :=
    Finset.sum_nonneg fun m _ => mul_nonneg (pow_nonneg hJ _) (mul_nonneg (pow_nonneg hJ _)
      (Real.exp_pos _).le)
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun p _ => hT p
  have hOb (n : ℕ) (x y : X) (hx : x.2 ∈ fredholmBox n) (hy : y.2 ∈ fredholmBox n) :
      |∑ m : Fin N, A n (k - x.1.val) x.1.val x.2 m * B n false y.1.val y.2 m| ≤
        C₀ * W x.2 * W y.2 := by
    calc
      _ ≤ ∑ m : Fin N, |A n (k - x.1.val) x.1.val x.2 m * B n false y.1.val y.2 m| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ T (x.1, y.1) * W x.2 * W y.2 := by
        unfold T
        simp only [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro m _
        have he : k - (k - x.1.val) = x.1.val := by omega
        have ha := (hAr m (k - x.1.val) (by omega)).1 n x.2 hx
        rw [he, mul_one] at ha
        rw [abs_mul]
        calc
          _ ≤ (J ^ (k - x.1.val) * W x.2) * ((J ^ y.1.val * D m) * W y.2) :=
            mul_le_mul ha (by
              simpa only [hJfalse] using (hbprop false m y.1.val (by omega)).1 n y.2 hy)
              (abs_nonneg _)
              (mul_nonneg (pow_nonneg hJ _) (hWp _).le)
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun p _ => hT p) (Finset.mem_univ _))
          (hWp _).le) (hWp _).le
  have hKb (n : ℕ) (x y : X) (hx : x.2 ∈ fredholmBox n) (hy : y.2 ∈ fredholmBox n) :
      |Kn n x y| ≤ ((C₀ + C) * (1 + Cq)) * W x.2 * W y.2 := by
    have hFr : |freen n x y| ≤ C * W x.2 * W y.2 := by
      by_cases hxy : x.1 < y.1
      · obtain ⟨h₀, hb⟩ := (hr x y hxy).1 n hx hy
        rw [abs_of_nonneg h₀]
        exact hb.trans ((le_abs_self _).trans (by simpa only [free, dite_eq_left hxy] using
          (hGb (x.1, y.1) (sub_pos.mpr (hsm _ _ hxy (by omega))) x.2 y.2).2))
      · simp only [freen, ite_eq_right hxy, abs_zero]
        exact mul_nonneg (mul_nonneg hC (hWp _).le) (hWp _).le
    change |(_ - freen n x y) * (1 - Q y.1 y.2)| ≤ _
    rw [abs_mul]
    have hdef : |1 - Q y.1 y.2| ≤ 1 + Cq := by
      exact (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (hQC _ _) 1)
    have hdiff :
        |(∑ m : Fin N, A n (k - x.1.val) x.1.val x.2 m * B n false y.1.val y.2 m) -
          freen n x y| ≤ (C₀ + C) * W x.2 * W y.2 :=
      (abs_sub _ _).trans (by
        linarith only [add_le_add (hOb n x y hx hy) hFr, add_mul C₀ C (W x.2),
          add_mul (C₀ * W x.2) (C * W x.2) (W y.2)])
    calc
      _ ≤ ((C₀ + C) * W x.2 * W y.2) * (1 + Cq) :=
        mul_le_mul hdiff hdef (abs_nonneg _) ((abs_nonneg _).trans hdiff)
      _ = _ := by ring

  -- Measurability is checked at each fixed pair of observation nodes.
  have hKnm (n : ℕ) : Measurable (fun z : X × X => Kn n z.1 z.2) := by
    apply measurable_chamber_time_kernel
    intro i j
    apply Measurable.mul
    · apply Measurable.sub
      · apply Finset.measurable_sum
        intro m _
        exact ((hAm n (k - i.val) i.val m).comp measurable_fst).mul
          ((hBm n false j.val m).comp measurable_snd)
      · by_cases h : i < j
        · simpa only [ite_eq_left h] using hRm n (j.val - i.val - 1) i.val
        · simpa only [ite_eq_right h] using (measurable_const : Measurable (fun _ : ℝ × ℝ => (0 :
          ℝ)))
    · exact ((hQm j).comp measurable_snd).const_sub 1
  have hKm : Measurable (fun z : X × X => K z.1 z.2) := by
    apply measurable_chamber_time_kernel
    intro i j
    exact (continuous_hermiteExtendedFiniteKernel N (s j - s i)).measurable.mul
      (((hq j).comp measurable_snd).const_sub 1)
  refine ⟨Kn, M, hKi, hdet, hHI, hKnm, hKm, hKl,
    ⟨W, (C₀ + C) * (1 + Cq), hWm, hWp, hWi,
      mul_nonneg (add_nonneg hC₀ hC) (by linarith), hKb⟩, hM₀, ?_⟩
  have hone : Tendsto (fun _ : ℕ => (1 : Matrix (Fin N) (Fin N) ℝ)) atTop (nhds 1) :=
    tendsto_const_nhds
  have hmat := (hone.sub hM₀).add (hML true)
  have hd : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ => M.det) := continuous_id.matrix_det
  have hlim := (hd.tendsto _).comp hmat
  simpa only [Function.comp_def, sub_self, zero_add, hL₁, ← hH, H] using hlim

/-- The finite Brownian chamber history multiplier is the extended Hermite
Fredholm series (Adler–van Moerbeke §7.1), by the compact overlap limit and
`tendsto_box_fredholm_expansion`. The history uses the normalized Brownian
coordinates and the kernel carries the defect in its column. -/
theorem brownianChamberEntranceHistoryLaw_hermite_signed_fredholm_identity (N k : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (hs : StrictMono (fun l : Fin (k + 1) => t l))
    (Cq : ℝ) (hCq : 1 ≤ Cq)
    (q : Fin (k + 1) → ℝ → ℝ) (hq : ∀ l, Measurable (q l))
    (hqC : ∀ l x, |q l x| ≤ Cq) :
    let X := Fin (k + 1) × ℝ
    let μ : Measure X := Measure.count.prod volume
    let s (l : Fin (k + 1)) := Real.log (t l : ℝ) / 2
    let H := fun Y : Fin (k + 1) → BrownianChamber N =>
      ∏ l : Fin (k + 1), ∏ i : Fin N, q l ((Y l).1 i / Real.sqrt (t l : ℝ))
    let K (x y : X) := hermiteExtendedFiniteKernel N (s y.1 - s x.1) x.2 y.2 * (1 - q y.1 y.2)
    Integrable H (brownianChamberEntranceHistoryLaw N t (k + 1)) ∧
    (∀ m, Integrable (fun x : Fin m → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi fun _ => μ)) ∧
    Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ)|) ∧
    (∫ Y, H Y ∂brownianChamberEntranceHistoryLaw N t (k + 1)) =
      ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ) := by
  intro X μ s H K
  obtain ⟨Kn, M, hKi, hdet, hHI, hKnm, hKm, hKl, ⟨W, C, hWm, hWp, hWi, hC, hKb⟩, _, hLim⟩ :=
    brownianChamberEntranceHistoryLaw_compact_hermite_signed_overlap_limit N k t ht hs Cq hCq q hq
      hqC
  -- Restrict the product measure in the spatial coordinate at every clock.
  let S (n : ℕ) : Set X := Set.univ ×ˢ fredholmBox n
  have hS (n : ℕ) : MeasurableSet (S n) := MeasurableSet.univ.prod measurableSet_Icc
  have hμ (n : ℕ) : μ.restrict (S n) = Measure.count.prod (volume.restrict (fredholmBox n)) := by
    change (Measure.count.prod volume).restrict (Set.univ ×ˢ fredholmBox n) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hWiX : Integrable (fun x : X => W x.2 ^ 2) μ := hWi.comp_snd Measure.count
  -- Apply the accepted box exhaustion to the same compact kernels.
  have h := tendsto_box_fredholm_expansion μ S hS Kn K hKnm hKm (fun x => W x.2)
    (fun x => hWp x.2) (hWm.comp measurable_snd) hWiX C hC
    (fun n x y hx hy => hKb n x y hx.2 hy.2)
    (fun x => (eventually_mem_fredholmBox x.2).mono fun _ hx => ⟨Set.mem_univ _, hx⟩)
    hKl (fun n m => by rw [hμ]; exact hKi n m)
  -- Identify the two limits of the literal compact Fredholm expansions.
  refine ⟨hHI, h.1, h.2.1, tendsto_nhds_unique hLim ?_⟩
  exact h.2.2.congr' (Eventually.of_forall fun n => by simpa only [hμ] using (hdet n).symm)

/-- The interval-mask specialization of
`brownianChamberEntranceHistoryLaw_hermite_signed_fredholm_identity`. -/
theorem brownianChamberEntranceHistoryLaw_hermite_fredholm_identity (N k : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (hs : StrictMono (fun l : Fin (k + 1) => t l))
    (q : Fin (k + 1) → ℝ → ℝ) (hq : ∀ l, Measurable (q l))
    (hq₀ : ∀ l x, 0 ≤ q l x) (hq₁ : ∀ l x, q l x ≤ 1) :
    let X := Fin (k + 1) × ℝ
    let μ : Measure X := Measure.count.prod volume
    let s (l : Fin (k + 1)) := Real.log (t l : ℝ) / 2
    let H := fun Y : Fin (k + 1) → BrownianChamber N =>
      ∏ l : Fin (k + 1), ∏ i : Fin N, q l ((Y l).1 i / Real.sqrt (t l : ℝ))
    let K (x y : X) := hermiteExtendedFiniteKernel N (s y.1 - s x.1) x.2 y.2 * (1 - q y.1 y.2)
    Integrable H (brownianChamberEntranceHistoryLaw N t (k + 1)) ∧
    (∀ m, Integrable (fun x : Fin m → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi fun _ => μ)) ∧
    Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ)|) ∧
    (∫ Y, H Y ∂brownianChamberEntranceHistoryLaw N t (k + 1)) =
      ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ) := by
  -- Specialize the signed bound to the interval mask.
  exact brownianChamberEntranceHistoryLaw_hermite_signed_fredholm_identity N k t ht hs 1 le_rfl q hq
    (fun l x => by rw [abs_of_nonneg (hq₀ l x)]; exact hq₁ l x)

/-- The finite-threshold count generating function has the extended Hermite
Fredholm expansion, by `brownianChamberEntranceHistoryLaw_hermite_fredholm_identity`
with the test of `brownianChamberEntranceHistoryLaw_hermite_multitime_count`. -/
theorem brownianChamberEntranceHistoryLaw_hermite_fredholm_count (N k r : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (hs : StrictMono (fun l : Fin (k + 1) => t l))
    (a : Fin (k + 1) → Fin r → ℝ) (z : Fin (k + 1) → Fin r → ℝ)
    (hz₀ : ∀ l j, 0 ≤ z l j) (hz₁ : ∀ l j, z l j ≤ 1) :
    let X := Fin (k + 1) × ℝ
    let μ : Measure X := Measure.count.prod volume
    let s (l : Fin (k + 1)) := Real.log (t l : ℝ) / 2
    let q (l : Fin (k + 1)) (x : ℝ) := ∏ j : Fin r, if a l j < x then z l j else 1
    let H (Y : Fin (k + 1) → BrownianChamber N) :=
      ∏ l : Fin (k + 1), ∏ j : Fin r, (z l j) ^
        (Finset.univ.filter (fun i : Fin N => a l j < (Y l).1 i / Real.sqrt (t l : ℝ))).card
    let K (x y : X) := hermiteExtendedFiniteKernel N (s y.1 - s x.1) x.2 y.2 * (1 - q y.1 y.2)
    Integrable H (brownianChamberEntranceHistoryLaw N t (k + 1)) ∧
    (∀ m, Integrable (fun x : Fin m → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi fun _ => μ)) ∧
    Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ)|) ∧
    (∫ Y, H Y ∂brownianChamberEntranceHistoryLaw N t (k + 1)) =
      ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ) := by
  classical
  intro X μ s q H K
  -- Apply the shared threshold-mask facts at the normalized chamber coordinates.
  obtain ⟨hq, hq₀, hq₁, hc⟩ := hermiteMultitimeThresholdMask_facts N k r a z hz₀ hz₁
  have hcount (Y : Fin (k + 1) → BrownianChamber N) :
      (∏ l : Fin (k + 1), ∏ i : Fin N, q l ((Y l).1 i / Real.sqrt (t l : ℝ))) = H Y :=
    hc (fun l i => (Y l).1 i / Real.sqrt (t l : ℝ))
  -- Apply the Fredholm identity to this combined mask.
  obtain ⟨hI, hcoeff, hsum, hEq⟩ :=
    brownianChamberEntranceHistoryLaw_hermite_fredholm_identity N k t ht hs q hq hq₀ hq₁
  exact ⟨by simpa only [hcount] using hI, hcoeff, hsum, by simpa only [hcount] using hEq⟩

end PathLaws
