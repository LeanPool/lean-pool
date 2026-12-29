/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySeamCellTails

/-! Localization steps for DOV Lemma `L:airy-max`. -/

@[expose] public section

namespace PathLaws.DL

open MeasureTheory

/-- The nearer integer comparison in DOV `L:airy-max`: a site deficit of
`a * j² / 2` dominates a cell increment of at most `a * j² / 4`. -/
theorem airy_seam_cell_below_origin (a b j z Cj Cz C0 : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hj : j ≠ 0) (hnear : j ^ 2 ≤ z ^ 2)
    (hsite : Cj - a * (1 + (a / b) ^ 3) * j ^ 2 ≤ C0 - a * j ^ 2 / 2)
    (hcell : |Cz - Cj| ≤ a * j ^ 2 / 4) :
    Cz - a * (1 + (a / b) ^ 3) * z ^ 2 < C0 := by
  -- The deterministic parabola decreases away from the nearer integer.
  have hcoef : 0 ≤ a * (1 + (a / b) ^ 3) := by positivity
  have hparabola := mul_le_mul_of_nonneg_left hnear hcoef
  -- The remaining quarter of the quadratic site deficit is strictly positive.
  have hgap : 0 < a * j ^ 2 / 4 := by positivity
  have hinc : Cz - Cj ≤ |Cz - Cj| := le_abs_self _
  linarith only [hsite, hcell, hparabola, hgap, hinc]

/-- A remote cell can reach the origin height only if the site estimate or
the unit-cell estimate fails, as in DOV `L:airy-max`. -/
theorem airy_seam_cell_crossing_subset {Ω : Type*} (C : Ω → ℝ → ℝ)
    (a b j : ℝ) (ha : 0 < a) (hb : 0 < b) (hj : j ≠ 0)
    (I : Set ℝ) (hnear : ∀ z ∈ I, j ^ 2 ≤ z ^ 2) :
    {ω | ∃ z ∈ I, C ω 0 ≤ C ω z - a * (1 + (a / b) ^ 3) * z ^ 2} ⊆
      {ω | C ω j - a * (1 + (a / b) ^ 3) * j ^ 2 > C ω 0 - a * j ^ 2 / 2} ∪
      {ω | ∃ z ∈ I, a * j ^ 2 / 4 < |C ω z - C ω j|} := by
  intro ω ⟨z, hz, hcross⟩
  by_contra hbad
  have hsite : C ω j - a * (1 + (a / b) ^ 3) * j ^ 2 ≤
      C ω 0 - a * j ^ 2 / 2 := by
    exact le_of_not_gt (fun h => hbad (Or.inl h))
  have hcell : |C ω z - C ω j| ≤ a * j ^ 2 / 4 := by
    exact le_of_not_gt (fun h => hbad (Or.inr ⟨z, hz, h⟩))
  exact (not_lt_of_ge hcross)
    (airy_seam_cell_below_origin a b j z (C ω j) (C ω z) (C ω 0)
      ha hb hj (hnear z hz) hsite hcell)

/-- The cubic lattice tail in DOV `L:airy-max` is bounded by a fixed
geometric series times the exponential at its initial integer radius. -/
theorem airy_seam_cubic_tail_sum (d : ℝ) (hd : 0 < d) (N : ℕ) (hN : 1 ≤ N) :
    (∑' k : ℕ, ENNReal.ofReal (Real.exp (-d * ((N + k : ℕ) : ℝ)^3))) ≤
      ENNReal.ofReal (Real.exp (-d * (N : ℝ)^3) * (1 - Real.exp (-d))⁻¹) := by
  -- A cubic increment dominates the displacement from any positive integer.
  have hpow (k : ℕ) : (N : ℝ) ^ 3 + k ≤ ((N + k : ℕ) : ℝ) ^ 3 := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hN2k : 0 ≤ (N : ℝ)^2 * k := mul_nonneg (sq_nonneg _) hk
    have hNk2 : 0 ≤ (N : ℝ) * (k : ℝ)^2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hk3 : 0 ≤ (k : ℝ)^3 := by positivity
    have hNk' : (k : ℝ) ≤ (N : ℝ)^2 * k := by
      nlinarith [sq_nonneg ((N : ℝ) - 1)]
    push_cast
    nlinarith only [hN2k, hNk2, hk3, hNk']
  have hr0 : 0 ≤ Real.exp (-d) := Real.exp_nonneg _
  have hr1 : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs := summable_geometric_of_lt_one hr0 hr1
  -- Compare term by term, then sum the geometric majorant.
  calc
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-d * (N : ℝ)^3) * Real.exp (-d) ^ k) := by
      apply tsum_le_tsum
      intro k
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonpos_left (hpow k) (by linarith : -d ≤ 0)
      nlinarith only [h]
    _ = ENNReal.ofReal (Real.exp (-d * (N : ℝ)^3) * ∑' k : ℕ, Real.exp (-d)^k) := by
      rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs.mul_left _)]
    _ = _ := by rw [tsum_geometric_of_lt_one hr0 hr1]

private theorem ofReal_mul_exp_le {P x y : ℝ} (hP : 0 ≤ P) (hxy : x ≤ y) :
    ENNReal.ofReal (P * Real.exp x) ≤ ENNReal.ofReal (P * Real.exp y) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy) hP)
private abbrev SeamPaths := C(ℝ, ℝ) × C(ℝ, ℝ)
local notation "seamSum" => fun (a b : ℝ) (w : SeamPaths) (z : ℝ) =>
  (a * Prod.fst w z + b * Prod.snd w (a ^ 2 * z / b ^ 2) : ℝ)
local notation "seamProfile" => fun (a b : ℝ) (w : SeamPaths) (z : ℝ) =>
  (seamSum a b w z - a * (1 + (a / b) ^ 3) * z ^ 2 : ℝ)

private theorem seamProfile_zero (a b : ℝ) (w : SeamPaths) :
    seamProfile a b w 0 = seamSum a b w 0 := by
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
private theorem measurable_seamProfile (a b z : ℝ) :
    Measurable (fun w => seamProfile a b w z) :=
  ((((ContinuousMap.measurable_eval z).comp measurable_fst).const_mul a).add
    (((ContinuousMap.measurable_eval (a ^ 2 * z / b ^ 2)).comp measurable_snd).const_mul b)).sub
    measurable_const
private theorem continuous_seamProfile (a b : ℝ) (w : SeamPaths) :
    Continuous (seamProfile a b w) :=
  ((continuous_const.mul w.1.continuous).add
    (continuous_const.mul (w.2.continuous.comp ((continuous_const.mul continuous_id).div_const
      _)))).sub
    (continuous_const.mul (continuous_id.pow 2))

private abbrev nearEndpoint (l : ℤ) : ℤ := if l < 0 then l + 1 else l
private theorem nearEndpoint_cast (l : ℤ) :
    (nearEndpoint l : ℝ) = if l < 0 then (l : ℝ) + 1 else l := by
  by_cases hl : l < 0 <;> simp [nearEndpoint, hl]
private theorem nearEndpoint_sq_le {l : ℤ} {z : ℝ}
    (hz : z ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1)) :
    (nearEndpoint l : ℝ) ^ 2 ≤ z ^ 2 := by
  rw [nearEndpoint_cast]
  split_ifs with hl
  · have he : (l : ℝ) + 1 ≤ 0 := by exact_mod_cast (show l + 1 ≤ 0 by omega)
    simpa only [neg_sq] using (pow_le_pow_left₀ (by linarith : 0 ≤ -((l : ℝ) + 1))
      (neg_le_neg hz.2) 2)
  · exact pow_le_pow_left₀ (by exact_mod_cast (le_of_not_gt hl)) hz.1 2

private abbrev siteFailure (a b : ℝ) (j : ℤ) : Set SeamPaths :=
  {w | seamProfile a b w j > seamProfile a b w 0 - a * (j : ℝ) ^ 2 / 2}
private abbrev cellFailure (a b : ℝ) (l : ℤ) (m : ℝ) : Set SeamPaths :=
  {w | ∃ z ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1),
    m * a < |seamSum a b w z - seamSum a b w (nearEndpoint l)|}
private noncomputable abbrev remoteCellFailure (a b : ℝ) (l : ℤ) : Set SeamPaths :=
  siteFailure a b (nearEndpoint l) ∪ cellFailure a b l ((nearEndpoint l : ℝ) ^ 2 / 4)

private theorem remoteCellFailure_bound (μ : Measure C(ℝ, ℝ)) {a b A d : ℝ}
    (hA : 0 < A) (hd : 0 < d)
    (hsite : ∀ j : ℤ, (μ.prod μ) (siteFailure a b j) ≤
      ENNReal.ofReal (A * Real.exp (-d * |(j : ℝ)| ^ 3)))
    (hcell : ∀ (l : ℤ) (m : ℝ), 0 < m →
      MeasurableSet (cellFailure a b l m) ∧
        (μ.prod μ) (cellFailure a b l m) ≤ ENNReal.ofReal (A * Real.exp (-d * m ^ 2)))
    (l : ℤ) {j : ℕ} (hj : 1 ≤ j) (he : |(nearEndpoint l : ℝ)| = j) :
    MeasurableSet (remoteCellFailure a b l) ∧
      (μ.prod μ) (remoteCellFailure a b l) ≤
        ENNReal.ofReal ((2 * A) * Real.exp (-(d / 16) * (j : ℝ) ^ 3)) := by
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hsq : (nearEndpoint l : ℝ) ^ 2 = (j : ℝ) ^ 2 := by rw [← sq_abs, he]
  have hm : 0 < (nearEndpoint l : ℝ) ^ 2 / 4 := by rw [hsq]; positivity
  obtain ⟨hcellMeas, hcellTail⟩ := hcell l _ hm
  refine ⟨(measurableSet_lt ((measurable_seamProfile a b 0).sub_const _)
    (measurable_seamProfile a b _)).union hcellMeas, ?_⟩
  have hsiteTail := hsite (nearEndpoint l)
  rw [he] at hsiteTail
  have hcellTail' : (μ.prod μ) (cellFailure a b l ((nearEndpoint l : ℝ) ^ 2 / 4)) ≤
      ENNReal.ofReal (A * Real.exp (-d * ((j : ℝ) ^ 2 / 4) ^ 2)) :=
    hcellTail.trans_eq (by rw [hsq])
  -- The normalized cell allowance gives j⁴/16, and j⁴ dominates j³.
  have hpow : (j : ℝ) ^ 3 ≤ (j : ℝ) ^ 4 := by
    simpa only [pow_succ, mul_one] using
      (mul_le_mul_of_nonneg_left hj₁ (by positivity : 0 ≤ (j : ℝ) ^ 3))
  have hs : -d * (j : ℝ) ^ 3 ≤ -(d / 16) * (j : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have ht : -d * ((j : ℝ) ^ 2 / 4) ^ 2 ≤ -(d / 16) * (j : ℝ) ^ 3 := by
    calc
      _ = -(d / 16) * (j : ℝ) ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hpow (by linarith)
  calc
    _ ≤ (μ.prod μ) (siteFailure a b (nearEndpoint l)) +
        (μ.prod μ) (cellFailure a b l ((nearEndpoint l : ℝ) ^ 2 / 4)) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (A * Real.exp (-(d / 16) * (j : ℝ) ^ 3)) +
        ENNReal.ofReal (A * Real.exp (-(d / 16) * (j : ℝ) ^ 3)) :=
      add_le_add (hsiteTail.trans (ofReal_mul_exp_le hA.le hs))
        (hcellTail'.trans (ofReal_mul_exp_le hA.le ht))
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, ← two_mul]

private theorem remoteCell_crossing {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (l : ℤ)
    (he : (nearEndpoint l : ℝ) ≠ 0) {w : SeamPaths} {z : ℝ}
    (hz : z ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1))
    (hcross : seamProfile a b w 0 ≤ seamProfile a b w z) :
    w ∈ remoteCellFailure a b l := by
  rw [seamProfile_zero] at hcross
  have h := airy_seam_cell_crossing_subset (seamSum a b) a b (nearEndpoint l : ℝ)
    ha hb he _ (fun _ => nearEndpoint_sq_le (l := l)) ⟨z, hz, hcross⟩
  rw [show a * (nearEndpoint l : ℝ) ^ 2 / 4 = (nearEndpoint l : ℝ) ^ 2 / 4 * a by ring] at h
  exact h.elim
    (fun hs => Or.inl (show w ∈ siteFailure a b (nearEndpoint l) by
      change seamProfile a b w (nearEndpoint l) > seamProfile a b w 0 - _
      rwa [seamProfile_zero]))
    Or.inr

private theorem nearEndpoint_posCell (j : ℕ) : nearEndpoint (j : ℤ) = j := by
  simp [nearEndpoint]
private theorem nearEndpoint_negCell (j : ℕ) : nearEndpoint (-(j : ℤ) - 1) = -(j : ℤ) := by
  have hl : -(j : ℤ) - 1 < 0 := by omega
  simp [nearEndpoint, hl]

private noncomputable abbrev remoteFailure (a b : ℝ) (N : ℕ) : Set SeamPaths :=
  ⋃ k : ℕ, remoteCellFailure a b ((N + k : ℕ) : ℤ) ∪
    remoteCellFailure a b (-((N + k : ℕ) : ℤ) - 1)
private theorem remote_crossing_subset {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} (hN : 1 ≤ N) :
    {w | ∃ z : ℝ, (N : ℝ) ≤ |z| ∧ seamProfile a b w 0 ≤ seamProfile a b w z} ⊆
      remoteFailure a b N := by
  rintro w ⟨z, hz, hcross⟩
  have hfloor {x : ℝ} (hx : (N : ℝ) ≤ x) :
      ∃ k : ℕ, x ∈ Set.Icc ((N + k : ℕ) : ℝ) (((N + k : ℕ) : ℝ) + 1) := by
    have hNF := Nat.le_floor hx
    refine ⟨⌊x⌋₊ - N, ?_⟩
    rw [Nat.add_sub_of_le hNF]
    exact ⟨Nat.floor_le ((Nat.cast_nonneg N).trans hx), (Nat.lt_floor_add_one x).le⟩
  by_cases hz0 : 0 ≤ z
  · rw [abs_of_nonneg hz0] at hz
    obtain ⟨k, hk⟩ := hfloor hz
    refine Set.mem_iUnion.mpr ⟨k, Or.inl (remoteCell_crossing ha hb _ ?_ ?_ hcross)⟩
    · rw [nearEndpoint_posCell, Int.cast_natCast]
      exact_mod_cast (show N + k ≠ 0 by omega)
    · exact_mod_cast hk
  · rw [abs_of_neg (lt_of_not_ge hz0)] at hz
    obtain ⟨k, hk⟩ := hfloor hz
    refine Set.mem_iUnion.mpr ⟨k, Or.inr (remoteCell_crossing ha hb _ ?_ ?_ hcross)⟩
    · rw [nearEndpoint_negCell, Int.cast_neg, Int.cast_natCast]
      exact neg_ne_zero.mpr (by exact_mod_cast (show N + k ≠ 0 by omega))
    · have hlow := hk.1
      have hhigh := hk.2
      push_cast at hlow hhigh ⊢
      exact ⟨by linarith only [hhigh], by linarith only [hlow]⟩

private theorem remoteFailure_bound (μ : Measure C(ℝ, ℝ)) {a b A d : ℝ}
    (hA : 0 < A) (hd : 0 < d)
    (hsite : ∀ j : ℤ, (μ.prod μ) (siteFailure a b j) ≤
      ENNReal.ofReal (A * Real.exp (-d * |(j : ℝ)| ^ 3)))
    (hcell : ∀ (l : ℤ) (m : ℝ), 0 < m →
      MeasurableSet (cellFailure a b l m) ∧
        (μ.prod μ) (cellFailure a b l m) ≤ ENNReal.ofReal (A * Real.exp (-d * m ^ 2)))
    (N : ℕ) (hN : 1 ≤ N) :
    MeasurableSet (remoteFailure a b N) ∧
      (μ.prod μ) (remoteFailure a b N) ≤
        ENNReal.ofReal ((4 * A * (1 - Real.exp (-(d / 16)))⁻¹) *
          Real.exp (-(d / 16) * (N : ℝ) ^ 3)) := by
  -- At each absolute index, use the two cells with the corresponding near endpoints.
  have hpair (k : ℕ) :=
    let j := N + k
    have hj : 1 ≤ j := hN.trans (Nat.le_add_right N k)
    have hp : |(nearEndpoint (j : ℤ) : ℝ)| = j := by
      rw [nearEndpoint_posCell, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    have hn : |(nearEndpoint (-(j : ℤ) - 1) : ℝ)| = j := by
      rw [nearEndpoint_negCell, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _)]
    And.intro (remoteCellFailure_bound μ hA hd hsite hcell _ hj hp)
      (remoteCellFailure_bound μ hA hd hsite hcell _ hj hn)
  refine ⟨MeasurableSet.iUnion (fun k => (hpair k).1.1.union (hpair k).2.1), ?_⟩
  -- Sum the pairwise bounds by the cubic lattice comparison.
  calc
    _ ≤ ∑' k : ℕ, (μ.prod μ) (remoteCellFailure a b ((N + k : ℕ) : ℤ) ∪
        remoteCellFailure a b (-((N + k : ℕ) : ℤ) - 1)) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (4 * A) *
        ENNReal.ofReal (Real.exp (-(d / 16) * ((N + k : ℕ) : ℝ) ^ 3)) := by
      apply tsum_le_tsum
      intro k
      refine (measure_union_le _ _).trans ((add_le_add (hpair k).1.2 (hpair k).2.2).trans ?_)
      dsimp only
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by
        positivity)]
      apply ENNReal.ofReal_le_ofReal
      ring_nf
      exact le_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      have hsum := airy_seam_cubic_tail_sum (d / 16) (by positivity) N hN
      refine le_trans (b := ENNReal.ofReal (4 * A) *
        ENNReal.ofReal (Real.exp (-(d / 16) * (N : ℝ)^3) * (1 - Real.exp (-(d / 16)))⁻¹))
        (by gcongr) ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      ring_nf
      exact le_rfl

/-- The remote crossing bound in DOV `L:airy-max`, at positive integer
radii in smaller-scale units. The estimates of `airy_seam_site_and_cell_tails`
are applied on the same product law. -/
theorem airy_seam_integer_localization
    (μ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure μ]
    (hStationary : ∀ t : ℝ, MeasurePreserving
      (fun f : C(ℝ, ℝ) => f.comp ⟨fun s => s + t, continuous_id.add continuous_const⟩) μ μ)
    {K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hGaussian : ∀ t s q : ℝ, 0 < s → 0 < q →
      μ {f | q * Real.sqrt s < |f t - f (t + s)|} ≤
        ENNReal.ofReal (K * Real.exp (-c * q ^ 2)))
    {L k : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hOnePoint : ∀ t m : ℝ, 0 < m →
      μ {f | m < |f t|} ≤ ENNReal.ofReal (L * Real.exp (-k * m ^ ((3 : ℝ) / 2)))) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ {a b : ℝ}, 0 < a → a ≤ b → ∀ N : ℕ, 1 ≤ N →
      let F := fun (w : C(ℝ, ℝ) × C(ℝ, ℝ)) z =>
        a * w.1 z + b * w.2 (a ^ 2 * z / b ^ 2) - a * (1 + (a / b) ^ 3) * z ^ 2
      (μ.prod μ) {w | ∃ z : ℝ, (N : ℝ) ≤ |z| ∧ F w 0 ≤ F w z} ≤
        ENNReal.ofReal (A * Real.exp (-d * (N : ℝ) ^ 3)) := by
  obtain ⟨A, d, hA, hd, hbounds⟩ :=
    airy_seam_site_and_cell_tails μ hStationary hK hc hGaussian hL hk hOnePoint
  have hg : 0 < 1 - Real.exp (-(d / 16)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨4 * A * (1 - Real.exp (-(d / 16)))⁻¹, d / 16, by positivity, by positivity, ?_⟩
  intro a b ha hab N hN
  obtain ⟨hsite, hcell⟩ := hbounds ha hab
  have hcell' (l : ℤ) (m : ℝ) (hm : 0 < m) := by
    simpa only [← nearEndpoint_cast] using hcell l m hm
  exact (measure_mono (remote_crossing_subset ha (ha.trans_le hab) hN)).trans
    (remoteFailure_bound μ hA hd hsite hcell' N hN).2

private abbrev remoteCrossing (a b R : ℝ) : Set SeamPaths :=
  {w | ∃ z : ℝ, R ≤ |z| ∧ seamProfile a b w 0 ≤ seamProfile a b w z}
private theorem exp_probability_bound (ν : Measure SeamPaths) [IsProbabilityMeasure ν]
    (E : Set SeamPaths) {d x y : ℝ} (hd : 0 ≤ d) (hxy : x ≤ y) :
    ν E ≤ ENNReal.ofReal (Real.exp (d * y) * Real.exp (-d * x)) := by
  refine (measure_mono (Set.subset_univ E)).trans ?_
  rw [measure_univ, ← ENNReal.ofReal_one, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by
    linarith only [mul_le_mul_of_nonneg_left hxy hd]))

private theorem real_localization (ν : Measure SeamPaths) [IsProbabilityMeasure ν]
    {a b A d : ℝ} (hA : 0 < A) (hd : 0 < d)
    (htail : ∀ N : ℕ, 1 ≤ N →
      ν (remoteCrossing a b N) ≤ ENNReal.ofReal (A * Real.exp (-d * (N : ℝ) ^ 3)))
    (R : ℝ) (hR : 0 < R) :
    ν (remoteCrossing a b R) ≤ ENNReal.ofReal ((A + Real.exp d) * Real.exp (-(d / 8) * R ^ 3)) := by
  by_cases hlarge : 2 ≤ R
  · -- A unit shift covers the boundary cells, and the resulting radius is at least R/2.
    let N := ⌊R⌋₊
    have hN : (R / 2 : ℝ) ≤ N := by
      have := Nat.lt_floor_add_one R
      change R / 2 ≤ (⌊R⌋₊ : ℝ)
      linarith
    have hN₁ : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ R / 2) hN 3
    refine (measure_mono (t := remoteCrossing a b N) ?_).trans ((htail N hN₁).trans ?_)
    · rintro w ⟨z, hz, hp⟩
      exact ⟨z, (Nat.floor_le hR.le).trans hz, hp⟩
    · apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul (by linarith [Real.exp_pos d]) (Real.exp_le_exp.mpr ?_)
        (Real.exp_nonneg _) (by positivity)
      nlinarith only [mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hd.le)]
  · have hpow : R ^ 3 ≤ (8 : ℝ) := by
      simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
        (pow_le_pow_left₀ hR.le (le_of_not_ge hlarge) 3)
    have h := exp_probability_bound ν (remoteCrossing a b R) (show 0 ≤ d / 8 by positivity) hpow
    rw [show d / 8 * 8 = d by ring] at h
    exact h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)))

open Filter Topology in
private theorem attained_seam_height (ν : Measure SeamPaths) {a b A d : ℝ} (hd : 0 < d)
    (htail : ∀ N : ℕ, 1 ≤ N →
      ν (remoteCrossing a b N) ≤ ENNReal.ofReal (A * Real.exp (-d * (N : ℝ) ^ 3))) :
    ∃ M : SeamPaths → ℝ, Measurable M ∧
      ∀ᵐ w ∂ν, (∃ z : ℝ, seamProfile a b w z = M w) ∧ ∀ x : ℝ, seamProfile a b w x ≤ M w := by
  classical
  -- The event of crossing at every positive integer radius has measure zero.
  let bad := {w : SeamPaths | ∀ N : ℕ, 1 ≤ N → w ∈ remoteCrossing a b N}
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hlim := (Real.tendsto_exp_atBot.comp (hpow.const_mul_atTop_of_neg (neg_lt_zero.mpr
    hd))).const_mul A
  have hlim' : Tendsto (fun N : ℕ => ENNReal.ofReal (A * Real.exp (-d * (N : ℝ) ^ 3))) atTop (𝓝 0)
    := by
    change Tendsto (ENNReal.ofReal ∘ fun N : ℕ => A * Real.exp (-d * (N : ℝ) ^ 3)) atTop (𝓝 0)
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_apply] using
      (ENNReal.continuous_ofReal.tendsto _).comp hlim
  have hbad : ν bad = 0 := by
    refine le_antisymm (ge_of_tendsto hlim' (eventually_atTop.mpr ⟨1, ?_⟩)) bot_le
    intro N hN
    exact (measure_mono (s := bad) (fun _ hw => hw N hN)).trans (htail N hN)
  obtain ⟨null, hsubset, hnull, hνnull⟩ := exists_measurable_superset_of_null hbad
  -- Use the rational supremum on the measurable conull set, with zero elsewhere.
  let S (w : SeamPaths) : EReal := ⨆ q : ℚ, (seamProfile a b w q : EReal)
  have hS : Measurable S := Measurable.iSup (fun q => (measurable_seamProfile a b q).coe_real_ereal)
  let M := nullᶜ.piecewise (fun w => (S w).toReal) (fun _ => 0)
  refine ⟨M, (measurable_ereal_toReal.comp hS).piecewise hnull.compl measurable_const, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr hνnull] with w hw
  have hn : w ∉ bad := fun h => hw (hsubset h)
  change ¬ (∀ N : ℕ, 1 ≤ N → w ∈ remoteCrossing a b N) at hn
  push Not at hn
  obtain ⟨N, _, hlocal⟩ := hn
  -- A compact interval contains the origin and dominates every point outside.
  let I := Set.Icc (-(N : ℝ)) (N : ℝ)
  have hzero : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩
  have hcont := continuous_seamProfile a b w
  obtain ⟨z, _, hzmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hzero⟩ hcont.continuousOn
  have hmax (x : ℝ) : seamProfile a b w x ≤ seamProfile a b w z := by
    by_cases hx : x ∈ I
    · exact hzmax hx
    · have hx' : (N : ℝ) ≤ |x| := le_of_lt (lt_of_not_ge (fun h => hx (abs_le.mp h)))
      exact (lt_of_not_ge (fun h => hlocal ⟨x, hx', h⟩)).le.trans (hzmax hzero)
  have hSup : S w = (seamProfile a b w z : EReal) := by
    refine le_antisymm (iSup_le (fun q => EReal.coe_le_coe (hmax q))) ?_
    exact Rat.denseRange_cast.induction_on z
      (isClosed_le (continuous_coe_real_ereal.comp hcont) continuous_const)
      (fun q => le_iSup (fun r : ℚ => (seamProfile a b w r : EReal)) q)
  have hM : M w = seamProfile a b w z := by
    change nullᶜ.piecewise (fun w => (S w).toReal) (fun _ => 0) w = _
    rw [Set.piecewise_eq_of_mem _ _ _ hw, hSup, EReal.toReal_coe]
  exact ⟨⟨z, hM.symm⟩, fun x => (hmax x).trans_eq hM.symm⟩

private theorem seam_window_site_tail
    (μ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure μ] {K c : ℝ} (hK : 0 < K)
    (hGaussian : ∀ t s q : ℝ, 0 < s → 0 < q →
      μ {f | q * Real.sqrt s < |f t - f (t + s)|} ≤ ENNReal.ofReal (K * Real.exp (-c * q ^ 2)))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {R x : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ R) :
    (μ.prod μ) {w | R ^ 2 / 2 * a < |seamSum a b w x - seamSum a b w 0|} ≤
      ENNReal.ofReal (2 * K * Real.exp (-(c / 16) * R ^ 3)) := by
  let q := R ^ 2 / (2 * Real.sqrt R)
  have hR0 : 0 < R := by linarith
  have hq : 0 < q := by dsimp [q]; positivity
  have hthr : q * Real.sqrt |x| ≤ R ^ 2 / 2 := by
    calc
      _ ≤ q * Real.sqrt R := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) hq.le
      _ = _ := by dsimp [q]; field_simp
  have hqpow : q ^ 2 = R ^ 3 / 4 := by
    dsimp [q]
    rw [div_pow, mul_pow, Real.sq_sqrt hR0.le]
    field_simp; norm_num
  have htail :
      (μ.prod μ) {w | q * Real.sqrt |x| < |seamSum a b w x / a - seamSum a b w 0 / a|} ≤
        ENNReal.ofReal (2 * K * Real.exp (-(c / 4) * q ^ 2)) := by
    rcases lt_trichotomy x 0 with hn | rfl | hp
    · simpa only [zero_sub, abs_of_neg hn, abs_sub_comm] using
        (airy_seam_normalized_increment_tail μ hK hGaussian ha hab hn hq)
    · simp only [abs_zero, Real.sqrt_zero, mul_zero, sub_self, lt_irrefl, Set.ofPred_false,
      measure_empty]
      exact zero_le
    · simpa only [sub_zero, abs_of_pos hp] using
        (airy_seam_normalized_increment_tail μ hK hGaussian ha hab hp hq)
  rw [hqpow, show -(c / 4) * (R ^ 3 / 4) = -(c / 16) * R ^ 3 by ring] at htail
  refine (measure_mono ?_).trans htail
  intro w hw
  change q * Real.sqrt |x| < |seamSum a b w x / a - seamSum a b w 0 / a|
  rw [← sub_div, abs_div, abs_of_pos ha, lt_div_iff₀ ha]
  exact (mul_le_mul_of_nonneg_right hthr ha.le).trans_lt hw

private theorem seam_window_tail (μ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure μ]
    {K c B δ : ℝ} (hK : 0 < K) (hc : 0 < c) (hB : 0 < B) (hδ : 0 < δ)
    (hGaussian : ∀ t s q : ℝ, 0 < s → 0 < q →
      μ {f | q * Real.sqrt s < |f t - f (t + s)|} ≤ ENNReal.ofReal (K * Real.exp (-c * q ^ 2)))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hcell : ∀ (l : ℤ) (m : ℝ), 0 < m →
      (μ.prod μ) (cellFailure a b l m) ≤ ENNReal.ofReal (B * Real.exp (-δ * m ^ 2)))
    {R : ℝ} (hR : 1 ≤ R) :
    let d := min (c / 16) (δ / 4) / 2
    (μ.prod μ) {w | ∃ z : ℝ, |z| ≤ R ∧ R ^ 2 * a < seamProfile a b w z - seamProfile a b w 0} ≤
      ENNReal.ofReal (4 * (2 * K + B) / d * Real.exp (-d * R ^ 3)) := by
  intro d
  have hd : 0 < d := half_pos (lt_min (by positivity) (by positivity))
  have hR0 : 0 < R := by linarith
  have hRpow : R ^ 3 ≤ R ^ 4 := by
    simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ R ^ 3)
  let bad (l : ℤ) := {w | R ^ 2 / 2 * a <
      |seamSum a b w (nearEndpoint l) - seamSum a b w 0|} ∪ cellFailure a b l (R ^ 2 / 2)
  have hbad (l : ℤ) (hl : |(nearEndpoint l : ℝ)| ≤ R) :
      (μ.prod μ) (bad l) ≤ ENNReal.ofReal ((2 * K + B) * Real.exp (-(2 * d) * R ^ 3)) := by
    -- Split the window increment at half the height, at the near endpoint of the cell.
    have hs := seam_window_site_tail μ hK hGaussian ha hab hR hl
    have ht := hcell l (R ^ 2 / 2) (by positivity)
    have hdc : 2 * d ≤ c / 16 := by dsimp [d]; linarith [min_le_left (c / 16) (δ / 4)]
    have hdδ : 2 * d ≤ δ / 4 := by dsimp [d]; linarith [min_le_right (c / 16) (δ / 4)]
    have hexp : -δ * (R ^ 2 / 2) ^ 2 ≤ -(2 * d) * R ^ 3 := calc
      _ = -(δ / 4) * R ^ 4 := by ring
      _ ≤ -(δ / 4) * R ^ 3 := mul_le_mul_of_nonpos_left hRpow (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg hdδ) (by positivity)
    refine (measure_union_le _ _).trans ((add_le_add
      (hs.trans (ofReal_mul_exp_le (by positivity) (mul_le_mul_of_nonneg_right (neg_le_neg hdc) (by
        positivity))))
      (ht.trans (ofReal_mul_exp_le hB.le hexp))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  let n := ⌊R⌋₊
  let pair (j : Fin (n + 1)) := bad (j.val : ℤ) ∪ bad (-(j.val : ℤ) - 1)
  have hcover (l : ℤ) {w : SeamPaths} {z : ℝ} (hz : z ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1))
      (h : R ^ 2 * a < seamProfile a b w z - seamProfile a b w 0) : w ∈ bad l := by
    by_contra hn
    have hs : |seamSum a b w (nearEndpoint l) - seamSum a b w 0| ≤ R ^ 2 / 2 * a :=
      le_of_not_gt (fun h => hn (Or.inl h))
    have ht : |seamSum a b w z - seamSum a b w (nearEndpoint l)| ≤ R ^ 2 / 2 * a :=
      le_of_not_gt (fun h => hn (Or.inr ⟨z, hz, h⟩))
    have hpar : 0 ≤ a * (1 + (a / b) ^ 3) * z ^ 2 := by have hb := ha.trans_le hab; positivity
    rw [seamProfile_zero] at h
    change R ^ 2 * a < seamSum a b w z - a * (1 + (a / b) ^ 3) * z ^ 2 - seamSum a b w 0 at h
    linarith only [hs, ht, h, hpar, le_abs_self (seamSum a b w z - seamSum a b w (nearEndpoint l)),
      le_abs_self (seamSum a b w (nearEndpoint l) - seamSum a b w 0)]
  have hsubset : {w | ∃ z : ℝ, |z| ≤ R ∧
      R ^ 2 * a < seamProfile a b w z - seamProfile a b w 0} ⊆ ⋃ j, pair j := by
    rintro w ⟨z, hz, h⟩
    let j : Fin (n + 1) := ⟨⌊|z|⌋₊, Nat.lt_succ_of_le (Nat.floor_mono hz)⟩
    have hlow : (j.val : ℝ) ≤ |z| := Nat.floor_le (abs_nonneg z)
    have hhigh : |z| ≤ (j.val : ℝ) + 1 := (Nat.lt_floor_add_one |z|).le
    apply Set.mem_iUnion.mpr
    refine ⟨j, ?_⟩
    rcases le_or_gt 0 z with hz0 | hz0
    · rw [abs_of_nonneg hz0] at hlow hhigh
      exact Or.inl (hcover (j.val : ℤ) ⟨by simpa only [Int.cast_natCast] using hlow,
        by simpa only [Int.cast_natCast] using hhigh⟩ h)
    · rw [abs_of_neg hz0] at hlow hhigh
      refine Or.inr (hcover (-(j.val : ℤ) - 1) ?_ h)
      push_cast
      constructor <;> linarith only [hlow, hhigh]
  have hcount : (n : ℝ) + 1 ≤ 2 * R ^ 3 := by
    have hpow : R ≤ R ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hR (show 1 ≤ 3 by decide)
    linarith only [Nat.floor_le hR0.le, hpow, hR]
  have hpoly := Real.add_one_le_exp (d * R ^ 3)
  have hfactor := (le_div_iff₀ hd).mpr (show 2 * R ^ 3 * d ≤ 2 * Real.exp (d * R ^ 3) by
    linarith only [hpoly])
  -- The finite count is absorbed by half the cubic exponential rate.
  calc
    _ ≤ ∑ j : Fin (n + 1), (μ.prod μ) (pair j) :=
      (measure_mono hsubset).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _j : Fin (n + 1), ENNReal.ofReal (2 * (2 * K + B) * Real.exp (-(2 * d) * R ^ 3)) := by
      refine Finset.sum_le_sum (fun j _ => (measure_union_le _ _).trans ?_)
      have hj : (j.val : ℝ) ≤ R := (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)).trans (Nat.floor_le
        hR0.le)
      have hp := hbad (j.val : ℤ) (by simpa [nearEndpoint_posCell, abs_of_nonneg] using hj)
      have hn := hbad (-(j.val : ℤ) - 1) (by simpa [nearEndpoint_negCell, abs_of_nonneg] using hj)
      exact (add_le_add hp hn).trans_eq (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, ← two_mul])
    _ = ENNReal.ofReal (((n : ℝ) + 1) * (2 * (2 * K + B) * Real.exp (-(2 * d) * R ^ 3))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), Nat.cast_add, Nat.cast_one]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (2 * Real.exp (d * R ^ 3) / d) * (2 * (2 * K + B) * Real.exp (-(2 * d) * R ^ 3)) :=
          mul_le_mul_of_nonneg_right (hcount.trans hfactor) (by positivity)
        _ = 4 * (2 * K + B) / d * Real.exp (-d * R ^ 3) := by
          rw [show -d * R ^ 3 = d * R ^ 3 + -(2 * d) * R ^ 3 by ring, Real.exp_add]
          ring

/-- The attainment and both tails of DOV `L:airy-max` on the stationary
top-process product law. A maximizer at coordinate `z` has physical
location `a ^ 2 * z`. The strict excess tail is for the measurable
maximum value, and the location event ranges over every maximizer. -/
theorem airy_seam_excess_tail
    (μ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure μ]
    (hStationary : ∀ t : ℝ, MeasurePreserving
      (fun f : C(ℝ, ℝ) => f.comp ⟨fun s => s + t, continuous_id.add continuous_const⟩) μ μ)
    {K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hGaussian : ∀ t s q : ℝ, 0 < s → 0 < q →
      μ {f | q * Real.sqrt s < |f t - f (t + s)|} ≤ ENNReal.ofReal (K * Real.exp (-c * q ^ 2)))
    {L k : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hOnePoint : ∀ t m : ℝ, 0 < m →
      μ {f | m < |f t|} ≤ ENNReal.ofReal (L * Real.exp (-k * m ^ ((3 : ℝ) / 2)))) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let F := fun (w : C(ℝ, ℝ) × C(ℝ, ℝ)) z =>
        a * w.1 z + b * w.2 (a ^ 2 * z / b ^ 2) - a * (1 + (a / b) ^ 3) * z ^ 2
      ∃ M : C(ℝ, ℝ) × C(ℝ, ℝ) → ℝ, Measurable M ∧
        (∀ᵐ w ∂(μ.prod μ), (∃ z : ℝ, F w z = M w) ∧ ∀ x : ℝ, F w x ≤ M w) ∧
        (∀ R : ℝ, 0 < R → (μ.prod μ).real
          {w | ∃ z : ℝ, R * a ^ 2 < |a ^ 2 * z| ∧ ∀ x : ℝ, F w x ≤ F w z} ≤
            A * Real.exp (-d * R ^ 3)) ∧
        ∀ m : ℝ, 0 < m → (μ.prod μ).real {w | m * a < M w - F w 0} ≤
          A * Real.exp (-d * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨A, d, hA, hd, hremote⟩ := airy_seam_integer_localization μ hStationary
    hK hc hGaussian hL hk hOnePoint
  obtain ⟨B, δ, hB, hδ, hcell⟩ := airy_seam_unit_cell_tail μ hK hc hGaussian
  let e := min (c / 16) (δ / 4) / 2
  have he : 0 < e := half_pos (lt_min (by positivity) (by positivity))
  let D := min (d / 8) e
  have hD : 0 < D := lt_min (by positivity) he
  let P := A + Real.exp d
  let Q := 4 * (2 * K + B) / e
  refine ⟨P + Q + Real.exp D, D, by positivity, hD, ?_⟩
  intro a b ha hab F
  have hremote' := hremote ha hab
  obtain ⟨M, hM, hmax⟩ := attained_seam_height (μ.prod μ) hd hremote'
  have hreal := real_localization (μ.prod μ) hA hd hremote'
  have hwiden {G r s : ℝ} (hs : 0 ≤ s) (hr : D ≤ r) (hG : 0 ≤ G) :
      ENNReal.ofReal (G * Real.exp (-r * s)) ≤ ENNReal.ofReal (G * Real.exp (-D * s)) :=
    ofReal_mul_exp_le hG (mul_le_mul_of_nonneg_right (neg_le_neg hr) hs)
  refine ⟨M, hM, hmax, ?_, ?_⟩
  · intro R hR
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    refine (measure_mono (t := remoteCrossing a b R) ?_).trans ((hreal R hR).trans ?_)
    · rintro w ⟨z, hz, hzmax⟩
      rw [abs_mul, abs_of_nonneg (sq_nonneg a), mul_comm R,
        mul_lt_mul_iff_of_pos_left (sq_pos_of_pos ha)] at hz
      exact ⟨z, hz.le, hzmax 0⟩
    · exact (hwiden (by positivity) (min_le_left _ _) (by positivity : 0 ≤ P)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_right (by positivity : 0 ≤ Q)).trans
            (le_add_of_nonneg_right (Real.exp_nonneg D))) (Real.exp_nonneg _)))
  · intro m hm
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    by_cases hlarge : 1 ≤ m
    · -- Split at √m, using the finite unit-cell expansion of the compact estimate in `E:B-cb`.
      let R := Real.sqrt m
      have hR : 1 ≤ R := Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hlarge)
      have hsq : R ^ 2 = m := Real.sq_sqrt hm.le
      have hcub : R ^ 3 = m ^ ((3 : ℝ) / 2) := by
        rw [show R = Real.sqrt m from rfl, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hm.le]
        norm_num
      have hwin := seam_window_tail μ hK hc hB hδ hGaussian ha hab
        (fun l u hu => by simpa only [← nearEndpoint_cast] using (hcell ha hab l u hu).2) hR
      refine (measure_mono_ae (t := remoteCrossing a b R ∪ _) ?_).trans
        ((measure_union_le _ _).trans ((add_le_add (hreal R (by linarith)) hwin).trans ?_))
      · filter_upwards [hmax] with w hw hmex
        obtain ⟨z, hz⟩ := hw.1
        have hheight : m * a < seamProfile a b w z - seamProfile a b w 0 := by rwa [← hz] at hmex
        by_cases hloc : |z| ≤ R
        · exact Or.inr ⟨z, hloc, hsq.symm ▸ hheight⟩
        · exact Or.inl ⟨z, (le_of_not_ge hloc), by linarith [mul_pos hm ha]⟩
      · refine (add_le_add (hwiden (by positivity) (min_le_left _ _) (by positivity : 0 ≤ P))
          (hwiden (by positivity) (min_le_right _ _) (by positivity : 0 ≤ Q))).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, hcub]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (Real.exp_nonneg _)) (Real.exp_nonneg _))
    · have hpow : m ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hm.le (le_of_not_ge hlarge) (by
      norm_num)
      refine (exp_probability_bound _ _ hD.le hpow).trans ?_
      rw [mul_one]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (Real.exp_nonneg _))
end PathLaws.DL
end
