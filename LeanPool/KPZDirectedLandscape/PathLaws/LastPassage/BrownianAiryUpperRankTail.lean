/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryFiniteCDF

/-! # Brownian airy upper rank tail -/

@[expose] public section

namespace PathLaws.DL

open Filter MeasureTheory
open scoped Topology BigOperators

/-- Elementary half-PGF estimate: a positive exceedance count contributes at
least one half to the deficit of its generating function at one half. This is
used in the auxiliary fixed-clock localization derivation for the top-particle
passage of Corwin–Hammond Proposition 3.12 (H2). -/
theorem one_le_two_mul_one_sub_half_pow {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) ≤ 2 * (1 - (1 / 2 : ℝ) ^ n) := by
  -- Bound every positive power by its first power.
  have hp : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [pow_succ]
    have h : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    nlinarith
  linarith

/-- At a fixed coordinate the exceedance mask vanishes as the threshold tends
to infinity. Source: the column mask in `tendsto_brownianMelonLaw_edge_count_pgf`. -/
theorem eventually_nat_threshold_mask_zero (x z : ℝ) :
    ∀ᶠ n : ℕ in atTop, (1 - (if (n : ℝ) < x then z else 1)) = 0 := by
  -- Eventually the threshold exceeds the fixed coordinate.
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop x)] with n hn
  simp only [ite_eq_right (not_lt.mpr hn), sub_self]

/-- The one-clock Airy Fredholm kernel with a moving natural threshold
converges pointwise to zero. Source: the kernel in
`tendsto_brownianMelonLaw_edge_count_pgf`. -/
theorem tendsto_airy_one_clock_threshold_kernel_zero (y z : ℝ)
    (x x' : Fin 1 × ℝ) :
    Filter.Tendsto (fun n : ℕ =>
      physicalAirySpectralKernel (y - y) (x.2 + y ^ 2) (x'.2 + y ^ 2) *
        (1 - (if (n : ℝ) < x'.2 then z else 1))) atTop (𝓝 0) := by
  -- Once the threshold passes the column coordinate, its mask is zero.
  have h := eventually_nat_threshold_mask_zero x'.2 z
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with n hn
  simp only [hn, mul_zero]

/-- Cutting both variables to the positive half-line preserves each Fredholm
determinant. Source: `fredholm_det_cut_of_zero_columns`, applied to the
one-clock kernel of `tendsto_brownianMelonLaw_edge_count_pgf`. -/
theorem airy_one_clock_threshold_det_cut (y z : ℝ) (n m : ℕ)
    (p : Fin m → Fin 1 × ℝ) :
    let K (x x' : Fin 1 × ℝ) :=
      physicalAirySpectralKernel (y - y) (x.2 + y ^ 2) (x'.2 + y ^ 2) *
        (1 - (if (n : ℝ) < x'.2 then z else 1))
    (Matrix.of fun i j => if 0 < (p i).2 ∧ 0 < (p j).2 then K (p i) (p j)
      else 0).det = (Matrix.of fun i j => K (p i) (p j)).det := by
  classical
  intro K
  -- A column outside the positive half-line has a vanishing mask.
  apply fredholm_det_cut_of_zero_columns {x : Fin 1 × ℝ | 0 < x.2}
  intro x x' hx'
  have hx : x'.2 ≤ 0 := le_of_not_gt hx'
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnot : ¬ (n : ℝ) < x'.2 := not_lt.mpr (hx.trans hn)
  simp [K, hnot]

/-- The equal-time physical Airy kernel has a common product envelope on the
positive half-line, and its weight has an integrable square. Source:
`physicalAirySpectralKernel_shared_bound` and
`cutoff_exponential_weight_square_integrable`. -/
theorem airy_one_clock_positive_envelope (y : ℝ) :
    let w (v : ℝ) := if 0 ≤ v then Real.exp (-v) else Real.exp v
    Integrable (fun v : ℝ => w v ^ 2) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x x' : ℝ, 0 < x → 0 < x' →
        |physicalAirySpectralKernel (y - y) (x + y ^ 2) (x' + y ^ 2)| ≤
          B * w x * w x' := by
  intro w
  -- Reduce square integrability to the accepted cutoff exponential bound.
  have hw : Integrable (fun v : ℝ => w v ^ 2) := by
    have hsum := cutoff_exponential_weight_square_integrable 0 1 1 1
      (by norm_num) (by norm_num) (by norm_num)
    have hwline : Measurable w := by
      apply Measurable.ite (measurableSet_le measurable_const measurable_id) <;> fun_prop
    apply hsum.mono' ((hwline.pow_const 2).aestronglyMeasurable)
    filter_upwards with v
    change ‖w v ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp [w]
    split_ifs with hv
    · have he := Real.exp_nonneg (-v)
      simp only [neg_one_mul]
      nlinarith [sq_nonneg (2 * Real.exp (-v))]
    · rfl
  refine ⟨hw, ?_⟩
  -- Apply the equal-time bound and absorb the nonnegative parabolic shifts.
  obtain ⟨B, hB, hentry⟩ := physicalAirySpectralKernel_shared_bound
    (c := 1) (δ := 3) (by norm_num) (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro x x' hx hx'
  have h := hentry (y-y) (x+y^2) (x'+y^2) (by left; linarith)
  have he : Real.exp (-(x+y^2)) ≤ Real.exp (-x) ∧
      Real.exp (-(x'+y^2)) ≤ Real.exp (-x') := by
    constructor <;> apply Real.exp_le_exp.mpr <;> nlinarith [sq_nonneg y]
  simp only [w, ite_eq_left hx.le, ite_eq_left hx'.le]
  calc
    _ ≤ B * Real.exp (-(x+y^2)) * Real.exp (-(x'+y^2)) := by simpa using h
    _ ≤ (B * Real.exp (-x)) * Real.exp (-(x'+y^2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he.1 hB) (Real.exp_pos _).le
    _ ≤ B * Real.exp (-x) * Real.exp (-x') :=
      mul_le_mul_of_nonneg_left he.2 (mul_nonneg hB (Real.exp_pos _).le)

/-- The one-clock Airy count Fredholm series at one half tends to one as
the natural threshold tends to infinity. Source:
`tendsto_fredholm_expansion` and `tendsto_brownianMelonLaw_edge_count_pgf`. -/
theorem tendsto_airy_one_clock_threshold_fredholm (y : ℝ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let K (n : ℕ) (x x' : X) :=
      physicalAirySpectralKernel (y-y) (x.2+y^2) (x'.2+y^2) *
        (1 - (if (n : ℝ) < x'.2 then (1/2 : ℝ) else 1))
    (∀ n m, Integrable (fun p : Fin m → X =>
      (Matrix.of fun i j => K n (p i) (p j)).det) (Measure.pi fun _ => μ)) ∧
    Tendsto (fun n => ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ p : Fin m → X, (Matrix.of fun i j => K n (p i) (p j)).det
        ∂(Measure.pi fun _ => μ)) atTop (𝓝 1) := by
  classical
  intro X μ K
  let S : Set X := {x | 0 < x.2}
  let w (v : ℝ) := if 0 ≤ v then Real.exp (-v) else Real.exp v
  let L (n : ℕ) (x x' : X) := if x ∈ S ∧ x' ∈ S then K n x x' else 0
  obtain ⟨hw, B, hB, hbound⟩ := airy_one_clock_positive_envelope y
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_snd
  have hwpos (x : X) : 0 < w x.2 := by unfold w; split_ifs <;> positivity
  have hwm : Measurable (fun x : X => w x.2) := by
    apply Measurable.ite (measurableSet_le measurable_const measurable_snd) <;> fun_prop
  have hwμ : Integrable (fun x : X => w x.2 ^ 2) μ := by
    simpa only [one_mul] using
      (integrable_const (μ := (Measure.count : Measure (Fin 1))) (1 : ℝ)).mul_prod hw
  have hA : Measurable (fun p : X × X =>
      physicalAirySpectralKernel (y-y) (p.1.2+y^2) (p.2.2+y^2)) :=
    measurable_physicalAiry_entry measurable_const
      (measurable_fst.snd.add_const _) (measurable_snd.snd.add_const _)
  have hL (n : ℕ) : Measurable (fun p : X × X => L n p.1 p.2) := by
    have hm : Measurable (fun p : X × X => if (n : ℝ) < p.2.2 then (1/2 : ℝ) else 1) :=
      measurable_const.ite (measurableSet_lt measurable_const measurable_snd.snd) measurable_const
    exact (hA.mul (measurable_const.sub hm)).ite
      ((hS.preimage measurable_fst).inter (hS.preimage measurable_snd)) measurable_const
  -- The mask lies between zero and one uniformly in the threshold.
  have hLb (n : ℕ) (x x' : X) : |L n x x'| ≤ B*w x.2*w x'.2 := by
    by_cases hx : x ∈ S ∧ x' ∈ S
    · have ha := hbound x.2 x'.2 hx.1 hx.2
      by_cases hn : (n : ℝ) < x'.2
      · simp only [L, ite_eq_left hx, K, ite_eq_left hn, abs_mul,
          show |1 - (1/2 : ℝ)| = 1/2 by norm_num]
        have hnA := abs_nonneg (physicalAirySpectralKernel (y-y) (x.2+y^2) (x'.2+y^2))
        nlinarith
      · simp only [L, ite_eq_left hx, K, ite_eq_right hn, sub_self, mul_zero, abs_zero]
        exact mul_nonneg (mul_nonneg hB (hwpos x).le) (hwpos x').le
    · simp only [L, ite_eq_right hx, abs_zero]
      exact mul_nonneg (mul_nonneg hB (hwpos x).le) (hwpos x').le
  have hlim (x x' : X) : Tendsto (fun n => L n x x') atTop (𝓝 0) := by
    by_cases hx : x ∈ S ∧ x' ∈ S
    · simpa only [L, ite_eq_left hx, K] using
        tendsto_airy_one_clock_threshold_kernel_zero y (1/2) x x'
    · simpa only [L, ite_eq_right hx] using tendsto_const_nhds
  -- Apply dominated Fredholm convergence, then undo the cut in each determinant.
  have hf := tendsto_fredholm_expansion μ L (fun _ _ => 0) hL measurable_const
    (fun x => w x.2) hwpos hwm hwμ B hB (Eventually.of_forall hLb) hlim
  have hdet (n m : ℕ) (p : Fin m → X) :
      (Matrix.of fun i j => L n (p i) (p j)).det =
        (Matrix.of fun i j => K n (p i) (p j)).det :=
    airy_one_clock_threshold_det_cut y (1/2) n m p
  have hzero : (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ _p : Fin m → X, (Matrix.of fun (_ _ : Fin m) => (0 : ℝ)).det
        ∂(Measure.pi fun _ => μ)) = 1 := by
    rw [tsum_eq_single 0]
    · simp [Matrix.det_isEmpty, measureReal_def, Measure.pi_empty_univ]
    · intro m hm
      let : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      rw [show (Matrix.of fun (_ _ : Fin m) => (0 : ℝ)) = 0 from rfl, Matrix.det_zero]
      simp
  refine ⟨?_, ?_⟩
  · intro n m
    have hi := integrable_fredholm_determinant μ (L n) (hL n) (fun x => w x.2)
      hwpos hwμ B hB (hLb n) m
    simpa only [hdet] using hi
  · simpa only [hdet, hzero] using hf.2.2.2.2

/-- Auxiliary DOV `T:airy-line` PGF estimate: the one-clock Brownian
exceedance-count PGF at one half is eventually arbitrarily close to one for a
sufficiently large natural threshold. It uses the accepted
`tendsto_brownianMelonLaw_edge_count_pgf` convergence. -/
theorem brownian_one_clock_pgf_eventually_large (y ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ᶠ n : ℕ in atTop,
      Integrable (fun w : Fin n → NonnegativePath =>
        (1 / 2 : ℝ) ^ (Finset.univ.filter fun l : Fin n => (R : ℝ) <
          (w l (Real.toNNReal (1 + 2*y*(n : ℝ)^(-(1/3 : ℝ)))) -
            (2*Real.sqrt n + 2*y*(n : ℝ)^(1/6 : ℝ))) /
              Real.sqrt ((n : ℝ)^(-(1/3 : ℝ)))).card)
        (brownianMelonLaw n : Measure (Fin n → NonnegativePath)) ∧
      1 - ε < ∫ w : Fin n → NonnegativePath,
        (1 / 2 : ℝ) ^ (Finset.univ.filter fun l : Fin n => (R : ℝ) <
          (w l (Real.toNNReal (1 + 2*y*(n : ℝ)^(-(1/3 : ℝ)))) -
            (2*Real.sqrt n + 2*y*(n : ℝ)^(1/6 : ℝ))) /
              Real.sqrt ((n : ℝ)^(-(1/3 : ℝ)))).card
        ∂(brownianMelonLaw n : Measure (Fin n → NonnegativePath)) := by
  classical
  -- First choose a threshold for which the limiting Fredholm value is large.
  have hfred := (tendsto_airy_one_clock_threshold_fredholm y).2
  have he : 1 - ε / 2 < (1 : ℝ) := by linarith
  obtain ⟨R, hR⟩ := (hfred.eventually (eventually_gt_nhds he)).exists
  -- At that fixed threshold, use the accepted Brownian PGF convergence
  -- `tendsto_brownianMelonLaw_edge_count_pgf`.
  have hpgfall := (tendsto_brownianMelonLaw_edge_count_pgf
    (k := 0) (r := 1) (fun _ => y) (by intro i j hij; fin_cases i; fin_cases j; omega)
    (fun _ _ => (R : ℝ)) (fun _ _ => (1/2 : ℝ))
    (by intros; norm_num) (by intros; norm_num))
  have hpgf := hpgfall.2.2
  have hlim : Tendsto (fun n : ℕ => ∫ w : Fin n → NonnegativePath,
        (1 / 2 : ℝ) ^ (Finset.univ.filter fun l : Fin n => (R : ℝ) <
          (w l (Real.toNNReal (1 + 2*y*(n : ℝ)^(-(1/3 : ℝ)))) -
            (2*Real.sqrt n + 2*y*(n : ℝ)^(1/6 : ℝ))) /
              Real.sqrt ((n : ℝ)^(-(1/3 : ℝ)))).card
        ∂(brownianMelonLaw n : Measure (Fin n → NonnegativePath))) atTop
      (𝓝 (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ p : Fin m → Fin 1 × ℝ, (Matrix.of fun i j =>
          physicalAirySpectralKernel (y-y) ((p i).2+y^2) ((p j).2+y^2) *
            (1 - (if (R : ℝ) < (p j).2 then (1/2 : ℝ) else 1))).det
          ∂(Measure.pi fun _ => (Measure.count.prod volume : Measure (Fin 1 × ℝ))))) := by
    dsimp only at hpgf
    simpa only [Fin.prod_univ_one, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.zero_add, pow_one] using hpgf
  refine ⟨R, ?_⟩
  have hI := hpgfall.2.1
  dsimp only at hI
  simp only [Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.zero_add, pow_one] at hI
  have hlarge := hlim.eventually (eventually_gt_nhds (show 1 - ε < _ by
    dsimp only at hR
    linarith))
  exact hI.and hlarge

private theorem measurable_rescaled_row_upper (n : ℕ+) (i : Fin n) (y R : ℝ) :
    MeasurableSet {f : Fin n → C(ℝ, ℝ) | f i y ≤ R} :=
  measurableSet_le ((ContinuousMap.measurable_eval y).comp (measurable_pi_apply i))
    measurable_const

/-- Auxiliary fixed-clock localization for the rescaled Brownian melon top row
in the DOV `T:airy-line` normalization: its upper-tail probability is
arbitrarily small for all sufficiently large sizes. This corresponds to the
top-particle localization passage in Corwin–Hammond Proposition 3.12 (H2).
The actual melon count uses the accepted `tendsto_brownianMelonLaw_edge_count_pgf`
through `brownian_one_clock_pgf_eventually_large`; transfer to the row event
uses `brownianMelonLaw_rescaled_rows_iff_counts` through
`rescaledBrownianMelonLaw_rows_eq_counts`. -/
theorem rescaledBrownianMelonLaw_top_upper_tail (y ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ᶠ m : ℕ in atTop,
      let n : ℕ+ := ⟨m + 1, Nat.zero_lt_succ m⟩
      0 < rescaledMelonTime n y ∧
        (rescaledBrownianMelonLaw n : Measure (Fin n → C(ℝ, ℝ))).real
          {f | (R : ℝ) < f ⟨0, n.pos⟩ y} < ε := by
  classical
  -- Choose the threshold so that twice the PGF deficit is smaller than ε.
  obtain ⟨R, hpgf⟩ := brownian_one_clock_pgf_eventually_large y (ε / 2) (by positivity)
  have hs : Tendsto (fun m : ℕ => m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_succ m) tendsto_id
  have ht := brownian_edge_finite_clocks_and_ranks (fun _ : Fin 1 => y) (fun _ => 0)
  refine ⟨R, ?_⟩
  filter_upwards [hs.eventually hpgf, ht] with m hpgf ht
  let n : ℕ+ := ⟨m + 1, Nat.zero_lt_succ m⟩
  have htime : 0 < rescaledMelonTime n y := (ht 0).1
  refine ⟨htime, ?_⟩
  let μ : Measure (Fin n → NonnegativePath) := brownianMelonLaw n
  let v (w : Fin n → NonnegativePath) (i : Fin n) :=
    (w i (Real.toNNReal (rescaledMelonTime n y)) -
      (2 * Real.sqrt (n : ℝ) + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ))) /
      Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ)))
  let count (w : Fin n → NonnegativePath) :=
    (Finset.univ.filter fun i : Fin n => (R : ℝ) < v w i).card
  let S := {w | 0 < count w}
  let P (w : Fin n → NonnegativePath) := (1 / 2 : ℝ) ^ count w
  obtain ⟨hI, hlarge⟩ : Integrable P μ ∧ 1 - ε / 2 < ∫ w, P w ∂μ := hpgf
  -- A finite union of measurable row exceedances gives the positive-count event.
  have hS : MeasurableSet S := by
    have heq : S = ⋃ i : Fin n, {w | (R : ℝ) < v w i} := by
      ext w
      simp [S, count, Finset.card_pos, Finset.nonempty_def]
    rw [heq]
    apply MeasurableSet.iUnion
    intro i
    exact measurableSet_lt measurable_const
      ((((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).sub_const _).div_const _)
  -- Integrate the pointwise deficit estimate and use probability mass one.
  have hconst : Integrable (fun _ : Fin n → NonnegativePath => (1 : ℝ)) μ :=
    integrable_const 1
  have hind : Integrable (S.indicator (1 : (Fin n → NonnegativePath) → ℝ)) μ :=
    hconst.indicator hS
  have hle : μ.real S ≤ 2 * (1 - ∫ w, P w ∂μ) := by
    calc
      μ.real S = ∫ w, S.indicator (1 : (Fin n → NonnegativePath) → ℝ) w ∂μ :=
        (integral_indicator_one hS).symm
      _ ≤ ∫ w, 2 * (1 - P w) ∂μ := by
        apply integral_mono hind ((hconst.sub hI).const_mul 2)
        intro w
        by_cases hw : w ∈ S
        · rw [Set.indicator_of_mem hw]
          exact one_le_two_mul_one_sub_half_pow hw
        · rw [Set.indicator_of_notMem hw]
          have hz : count w = 0 := Nat.eq_zero_of_not_pos hw
          simp [P, hz]
      _ = _ := by rw [integral_const_mul, integral_sub hconst hI]; simp
  -- Transfer the lower top-row event to the count law using
  -- `brownianMelonLaw_rescaled_rows_iff_counts`, via its accepted probability
  -- wrapper `rescaledBrownianMelonLaw_rows_eq_counts`.
  let i : Fin n := ⟨0, n.pos⟩
  let ν : Measure (Fin n → C(ℝ, ℝ)) := rescaledBrownianMelonLaw n
  let A := {f : Fin n → C(ℝ, ℝ) | f i y ≤ (R : ℝ)}
  have hzero : ν.real A = μ.real Sᶜ := by
    have hz : Sᶜ = {w | count w ≤ 0} := by
      ext w
      change (¬ 0 < count w) ↔ count w ≤ 0
      exact not_lt
    rw [hz]
    simpa only [Fin.forall_fin_one, ν, A, i, μ, count, v] using
      rescaledBrownianMelonLaw_rows_eq_counts (fun _ : Fin 1 => y)
        (fun _ => i) (fun _ => (R : ℝ)) (fun _ => htime)
  -- Taking complements gives the actual top-row exceedance probability.
  have htail : ν.real Aᶜ = μ.real S := by
    rw [probReal_compl_eq_one_sub (measurable_rescaled_row_upper n i y R), hzero,
      probReal_compl_eq_one_sub hS, sub_sub_cancel]
  have hA : Aᶜ = {f | (R : ℝ) < f i y} := by
    ext f
    change (¬ f _ y ≤ (R : ℝ)) ↔ (R : ℝ) < f _ y
    exact not_le
  rw [hA] at htail
  change ν.real {f | (R : ℝ) < f i y} < ε
  rw [htail]
  linarith

/-- Auxiliary fixed-clock localization for every fixed rank of the rescaled
Brownian melon in the DOV `T:airy-line` normalization. Its eventual upper-tail
bound is the ordered-row consequence of the top-particle localization passage
in Corwin–Hammond Proposition 3.12 (H2). The count comparison uses the accepted
`brownianMelonLaw_rescaled_rows_iff_counts` through
`rescaledBrownianMelonLaw_rows_eq_counts`. -/
theorem rescaledBrownianMelonLaw_rank_upper_tail (y : ℝ) (rank : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ᶠ m : ℕ in atTop,
      let n : ℕ+ := ⟨m + 1, Nat.zero_lt_succ m⟩
      0 < rescaledMelonTime n y ∧ ∃ hr : rank < m + 1,
        (rescaledBrownianMelonLaw n : Measure (Fin n → C(ℝ, ℝ))).real
          {f | (R : ℝ) < f ⟨rank, hr⟩ y} < ε := by
  obtain ⟨R, htop⟩ := rescaledBrownianMelonLaw_top_upper_tail y ε hε
  have hvalid := brownian_edge_finite_clocks_and_ranks (fun _ : Fin 1 => y) (fun _ => rank)
  refine ⟨R, ?_⟩
  filter_upwards [htop, hvalid] with m htop hvalid
  let n : ℕ+ := ⟨m + 1, Nat.zero_lt_succ m⟩
  have ht : 0 < rescaledMelonTime n y := htop.1
  let i : Fin n := ⟨0, n.pos⟩
  let j : Fin n := ⟨rank, (hvalid 0).2⟩
  refine ⟨ht, j.isLt, ?_⟩
  let ν : Measure (Fin n → C(ℝ, ℝ)) := rescaledBrownianMelonLaw n
  let A (l : Fin n) := {f : Fin n → C(ℝ, ℝ) | f l y ≤ (R : ℝ)}
  -- Use `brownianMelonLaw_rescaled_rows_iff_counts` through its probability
  -- wrapper `rescaledBrownianMelonLaw_rows_eq_counts` to compare lower events
  -- with nested count events.
  have hcount (l : Fin n) := rescaledBrownianMelonLaw_rows_eq_counts
    (fun _ : Fin 1 => y) (fun _ => l) (fun _ => (R : ℝ)) (fun _ => ht)
  have hlower : ν.real (A i) ≤ ν.real (A j) := by
    simp only [Fin.forall_fin_one] at hcount
    unfold ν A
    rw [hcount i, hcount j]
    apply measureReal_mono
    · intro w hw
      exact hw.trans (Nat.zero_le rank)
    · change (brownianMelonLaw (n : ℕ) : Measure (Fin n → NonnegativePath)) _ ≠ ⊤
      exact measure_ne_top _ _
  -- Complementing reverses the inclusion and bounds the rank tail by the top tail.
  have hA (l : Fin n) : (A l)ᶜ = {f | (R : ℝ) < f l y} := by
    ext f
    change (¬ f _ y ≤ (R : ℝ)) ↔ (R : ℝ) < f _ y
    exact not_le
  change ν.real {f | (R : ℝ) < f j y} < ε
  rw [← hA j]
  apply lt_of_le_of_lt _ (show ν.real (A i)ᶜ < ε by rw [hA i]; exact htop.2)
  rw [probReal_compl_eq_one_sub (measurable_rescaled_row_upper n j y R),
    probReal_compl_eq_one_sub (measurable_rescaled_row_upper n i y R)]
  exact sub_le_sub_left hlower 1

end PathLaws.DL
