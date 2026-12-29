/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStoppingDomainLimit

/-! Positive-clock order for stopping-domain resampling. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- The reversed actual Brownian melon is strictly ordered at every positive
clock simultaneously. Source: `brownianMelonLaw_reversed_entranceWindow` and
`brownianChamberEntranceContinuousLaw_ordered` (DOV SS:brownian). -/
theorem brownianMelonLaw_reversed_ordered (n : ℕ) :
    ∀ᵐ w ∂(brownianMelonLaw n : Measure (Fin n → NonnegativePath)),
      ∀ t : {t : ℝ≥0 // 0 < t}, StrictMono (fun i : Fin n => w i.rev t.val) := by
  -- Push the actual reversed paths onto the positive-clock entrance law.
  let F := fun w : Fin n → NonnegativePath =>
    brownianChamberEntrancePositiveRestrict (fun i => w i.rev)
  have hF : Measurable F := (measurable_brownianChamberEntrancePositiveRestrict n).comp
    (Measurable.of_eval fun i => measurable_pi_apply i.rev)
  let P := (brownianMelonLaw n).map F
  have hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) =
          brownianChamberEntranceWindow n a q := by
    intro a q ha
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map
      (measurable_brownianChamberEntranceGlobalRestrict a q ha) hF]
    exact brownianMelonLaw_reversed_entranceWindow n a q ha
  -- The entrance-law theorem supplies one common full-measure event for all times.
  have h := brownianChamberEntranceContinuousLaw_ordered P hP
  rw [ProbabilityMeasure.toMeasure_map] at h
  exact ae_of_ae_map hF.aemeasurable h


/-- The normalized actual melon has descending rows simultaneously throughout
any positive-clock window. Source: `brownianMelonLaw_reversed_ordered` and
`rescaledBrownianMelonRow_apply_of_nonneg` (DOV T:airy-line). -/
theorem rescaledMelonNormalizedWindow_ordered (n : ℕ+) {A B : ℝ}
    (hA : 0 < rescaledMelonTime n A) :
    ∀ᵐ X ∂((rescaledBrownianMelonLaw n : Measure (Fin n → C(ℝ, ℝ))).map
      (rescaledMelonNormalizedWindow A B)),
      ∀ y : Set.Icc A B, StrictMono (fun i : Fin n => X i.rev y) := by
  -- Transfer the simultaneous event through the measurable rescaling map.
  let F := fun w : Fin n → NonnegativePath => fun i => rescaledBrownianMelonRow n (w i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    (continuous_rescaledBrownianMelonRow n).measurable.comp (measurable_pi_apply i)
  rw [show (rescaledBrownianMelonLaw n : Measure (Fin n → C(ℝ, ℝ))) =
    (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).map F by
      rfl, Measure.map_map (measurable_rescaledMelonNormalizedWindow A B) hF]
  apply (ae_map_iff ((measurable_rescaledMelonNormalizedWindow A B).comp hF).aemeasurable ?_).2
  swap
  · exact measurableSet_ordered_paths.preimage (Measurable.of_eval fun i => measurable_pi_apply
    i.rev)
  filter_upwards [brownianMelonLaw_reversed_ordered n] with w hw
  intro y i j hij
  -- The clock is positive and both height factors preserve strict order.
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hs : 0 < rescaledMelonScale n := Real.rpow_pos_of_pos hn _
  have ht : 0 < rescaledMelonTime n y := by
    have hinc := rescaledMelonTime_sub n A y
    have hp : 0 ≤ (2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) * ((y : ℝ) - A) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr y.property.1)
    linarith
  have hord := hw ⟨⟨rescaledMelonTime n y, ht.le⟩, by exact_mod_cast ht⟩ hij
  change rescaledBrownianMelonRow n (w i.rev) y / Real.sqrt 2 <
    rescaledBrownianMelonRow n (w j.rev) y / Real.sqrt 2
  rw [rescaledBrownianMelonRow_apply_of_nonneg n _ y ht.le,
    rescaledBrownianMelonRow_apply_of_nonneg n _ y ht.le]
  apply (div_lt_div_iff_of_pos_right (Real.sqrt_pos.2 (by norm_num))).2
  exact mul_lt_mul_of_pos_left (by linarith) hs

/-- Every affine subwindow readout inherits the simultaneous row order.
Source: `rescaledMelonNormalizedWindow_ordered` and
`rescaledMelonAffineReadout` (Corwin–Hammond, Section 6, (58)). -/
theorem rescaledMelonAffineReadout_ordered {n : ℕ} {A B : ℝ}
    (X : Fin n → C(Set.Icc A B, ℝ))
    (hX : ∀ y, StrictMono (fun i : Fin n => X i.rev y))
    (p : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B}) :
    ∀ u : Set.Icc (0 : ℝ) 1,
      StrictMono (fun i : Fin n => rescaledMelonAffineReadout (X i.rev) p u) := by
  -- The affine time lies in the outer window, where the rows are ordered.
  intro u
  exact hX ⟨p.val.1 + (p.val.2 - p.val.1) * u.val, by
    constructor <;> nlinarith [u.property.1, u.property.2, p.property.1, p.property.2.1,
        p.property.2.2]⟩

/-- The first `k` rows in the descending indexing of
`rescaledMelonSpatialOrder` (Corwin–Hammond, Section 6). -/
def rescaledMelonTopBlock (N k : ℕ) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun i => i.val < k

/-- The selected rows, indexed from bottom to top for
`tendsto_physicalBridge_avoiding_expectation`. -/
def rescaledMelonTopRow {N k : ℕ} (hk : k ≤ N + 1) (i : Fin k) :
    {j // j ∈ rescaledMelonTopBlock N k} :=
  ⟨⟨i.rev.val, i.rev.isLt.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.rev.isLt⟩⟩

/-- The immediately lower row is available precisely for a proper block,
in the complementary field of `rescaledMelonSpatialObserve`. -/
def rescaledMelonLowerRow {N k : ℕ} (h : k < N + 1) :
    {j // j ∉ rescaledMelonTopBlock N k} :=
  ⟨⟨k, h⟩, fun hmem => (Nat.lt_irrefl k) (Finset.mem_filter.mp hmem).2⟩

/-- The selected endpoint readouts and the complementary boundary readout
are exactly the corresponding coordinates of `rescaledMelonSpatialObserve`
(Corwin–Hammond, Section 6, equation (58)). -/
theorem rescaledMelonTopBlock_observe {N k : ℕ} (hk : k ≤ N + 1) {L R : ℝ}
    (hLR : L ≤ R) (X : Fin (N + 1) → C(Set.Icc L R, ℝ)) :
    let p := (⟨(L, R), le_rfl, hLR, le_rfl⟩ :
      {p : ℝ × ℝ // L ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ R})
    let o := rescaledMelonSpatialObserve (rescaledMelonTopBlock N k) L R X
    (∀ i : Fin k,
      o.1 (rescaledMelonTopRow hk i) ⟨L, Or.inl le_rfl, le_rfl, hLR⟩ =
        rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val) p ⟨0, by norm_num⟩ ∧
      o.1 (rescaledMelonTopRow hk i) ⟨R, Or.inr le_rfl, hLR, le_rfl⟩ =
        rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val) p ⟨1, by norm_num⟩) ∧
    (∀ h : k < N + 1, o.2 (rescaledMelonLowerRow h) = X (rescaledMelonLowerRow h).val) := by
  intro p o
  -- Evaluate the affine time at zero and one and read the complementary path.
  refine ⟨fun i => ⟨?_, ?_⟩, fun _ => rfl⟩
  · apply congrArg (X (rescaledMelonTopRow hk i).val)
    apply Subtype.ext
    change L = L + (R - L) * 0
    ring
  · apply congrArg (X (rescaledMelonTopRow hk i).val)
    apply Subtype.ext
    change R = L + (R - L) * 1
    ring

/-- Order of the bottom-to-top unit-window readouts and, for a proper block,
avoidance of the immediate lower readout, as in
`rescaledMelonSpatialOrder` (Corwin–Hammond, Section 6, (58)). -/
def rescaledMelonTopBlockOrder {N k : ℕ} (hk : k ≤ N + 1) {L R : ℝ} (hLR : L ≤ R)
    (o : RescaledMelonSpatialObservation (rescaledMelonTopBlock N k) L R)
    (z : {i // i ∈ rescaledMelonTopBlock N k} → C(Set.Icc L R, ℝ)) : Prop :=
  let p := ⟨(L, R), le_rfl, hLR, le_rfl⟩
  (∀ u : Set.Icc (0 : ℝ) 1,
    StrictMono (fun i : Fin k => rescaledMelonAffineReadout (z (rescaledMelonTopRow hk i)) p u)) ∧
  (∀ (h : k < N + 1) (i : Fin k) (u : Set.Icc (0 : ℝ) 1),
    rescaledMelonAffineReadout (o.2 (rescaledMelonLowerRow h)) p u <
      rescaledMelonAffineReadout (z (rescaledMelonTopRow hk i)) p u)

/-- On observations with ordered complementary rows, the spatial order is
exactly order of the selected affine readouts and avoidance of the immediate
lower readout when present. Source: `rescaledMelonSpatialOrder` and
`rescaledMelonAffineReadout` (Corwin–Hammond, Section 6, equation (58)). -/
theorem rescaledMelonSpatialOrder_iff_topBlock {N k : ℕ} (hk : k ≤ N + 1)
    {L R : ℝ} (hLR : L < R)
    (o : RescaledMelonSpatialObservation (rescaledMelonTopBlock N k) L R)
    (z : {j // j ∈ rescaledMelonTopBlock N k} → C(Set.Icc L R, ℝ))
    (ho : ∀ y, StrictAnti (fun i => o.2 i y)) :
    rescaledMelonSpatialOrder o z ↔ rescaledMelonTopBlockOrder hk hLR.le o z := by
  classical
  unfold rescaledMelonTopBlockOrder
  let p := (⟨(L, R), le_rfl, hLR.le, le_rfl⟩ :
    {p : ℝ × ℝ // L ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ R})
  change _ ↔ (∀ u : Set.Icc (0 : ℝ) 1,
      StrictMono (fun i : Fin k => rescaledMelonAffineReadout (z (rescaledMelonTopRow hk i)) p u)) ∧
    (∀ (h : k < N + 1) (i : Fin k) (u : Set.Icc (0 : ℝ) 1),
      rescaledMelonAffineReadout (o.2 (rescaledMelonLowerRow h)) p u <
        rescaledMelonAffineReadout (z (rescaledMelonTopRow hk i)) p u)
  -- The affine clock covers the whole physical window.
  let t : Set.Icc (0 : ℝ) 1 → Set.Icc L R := fun u =>
    ⟨L + (R - L) * u.val, by constructor <;> nlinarith [u.property.1, u.property.2]⟩
  have ht : Function.Surjective t := by
    intro y
    have hd : 0 < R - L := sub_pos.mpr hLR
    refine ⟨⟨(y.val - L) / (R - L), div_nonneg (sub_nonneg.mpr y.property.1) hd.le,
      (div_le_one₀ hd).2 (sub_le_sub_right y.property.2 _)⟩, ?_⟩
    apply Subtype.ext
    change L + (R - L) * ((y.val - L) / (R - L)) = y.val
    field_simp [hd.ne']
    ring
  -- Rewrite comparisons separately for selected and complementary indices.
  have hm (j : Fin (N + 1)) : j ∈ rescaledMelonTopBlock N k ↔ j.val < k := by
    simp [rescaledMelonTopBlock]
  have hrow (j : {j // j ∈ rescaledMelonTopBlock N k}) :
      rescaledMelonTopRow hk (⟨j.val.val, (hm j.val).1 j.property⟩ : Fin k).rev = j := by
    apply Subtype.ext
    apply Fin.ext
    change ((⟨j.val.val, (hm j.val).1 j.property⟩ : Fin k).rev.rev).val = j.val.val
    rw [Fin.rev_rev]
  constructor
  · intro hz
    refine ⟨fun u i j hij => ?_, fun h i u => ?_⟩
    · change z (rescaledMelonTopRow hk i) (t u) < z (rescaledMelonTopRow hk j) (t u)
      have hh := hz (t u) (show (rescaledMelonTopRow hk j).val <
          (rescaledMelonTopRow hk i).val from Fin.rev_lt_rev.mpr hij)
      simpa only [dite_eq_left (rescaledMelonTopRow hk j).property,
        dite_eq_left (rescaledMelonTopRow hk i).property] using hh
    · change o.2 (rescaledMelonLowerRow h) (t u) < z (rescaledMelonTopRow hk i) (t u)
      have hh := hz (t u) (show (rescaledMelonTopRow hk i).val <
          (rescaledMelonLowerRow h).val from i.rev.isLt)
      simpa only [dite_eq_left (rescaledMelonTopRow hk i).property,
        dite_eq_right (rescaledMelonLowerRow h).property] using hh
  · rintro ⟨hs, hb⟩ y a b hab
    obtain ⟨u, rfl⟩ := ht y
    dsimp only
    by_cases ha : a ∈ rescaledMelonTopBlock N k
    · rw [dite_eq_left ha]
      let i : Fin k := ⟨a.val, (hm a).1 ha⟩
      by_cases hB : b ∈ rescaledMelonTopBlock N k
      · -- Reverse the order on the selected block.
        rw [dite_eq_left hB]
        let j : Fin k := ⟨b.val, (hm b).1 hB⟩
        have hh := hs u (Fin.rev_lt_rev.mpr (show i < j from hab))
        change z (rescaledMelonTopRow hk j.rev) (t u) <
          z (rescaledMelonTopRow hk i.rev) (t u) at hh
        rwa [hrow ⟨b, hB⟩, hrow ⟨a, ha⟩] at hh
      · -- Every complementary row is at or below the immediate neighbor.
        rw [dite_eq_right hB]
        have hkb : k ≤ b.val := Nat.le_of_not_gt (fun h => hB ((hm b).2 h))
        have h := hkb.trans_lt b.isLt
        have hbelow : o.2 ⟨b, hB⟩ (t u) ≤ o.2 (rescaledMelonLowerRow h) (t u) :=
          ho (t u) |>.antitone (show rescaledMelonLowerRow h ≤ ⟨b, hB⟩ from hkb)
        have hh := hb h i.rev u
        change o.2 (rescaledMelonLowerRow h) (t u) <
          z (rescaledMelonTopRow hk i.rev) (t u) at hh
        rw [hrow ⟨a, ha⟩] at hh
        exact hbelow.trans_lt hh
    · -- Two unused rows retain the strict order of the observation.
      have hB : b ∉ rescaledMelonTopBlock N k := fun h =>
        ha ((hm a).2 ((show a.val < b.val from hab).trans ((hm b).1 h)))
      rw [dite_eq_right ha, dite_eq_right hB]
      exact ho (t u) (show (⟨a, ha⟩ : {j // j ∉ rescaledMelonTopBlock N k}) < ⟨b, hB⟩ from hab)

/-- The boundary event used by the inward-cell kernel agrees with the top-block
event on the deterministic restriction of an ordered outer window. Source:
`rescaledMelonSubwindowOrder_iff_boundary` and
`rescaledMelonSpatialOrder_iff_topBlock` (Corwin–Hammond, Section 6, (57)–(58)). -/
theorem rescaledMelonSubwindowBoundaryOrder_iff_topBlock {N k : ℕ} (hk : k ≤ N + 1)
    {A B L R : ℝ} (hAL : A ≤ L) (hLR : L < R) (hRB : R ≤ B)
    (X : Fin (N + 1) → C(Set.Icc A B, ℝ))
    (hX : ∀ y, StrictAnti fun i => X i y)
    (z : {i // i ∈ rescaledMelonTopBlock N k} → C(Set.Icc L R, ℝ)) :
    let I := rescaledMelonTopBlock N k
    let Y := fun i => (⟨fun y : Set.Icc L R => X i ⟨y.val, hAL.trans y.property.1,
      y.property.2.trans hRB⟩, by fun_prop⟩ : C(Set.Icc L R, ℝ))
    rescaledMelonSubwindowBoundaryOrder hAL hRB (rescaledMelonSubwindowObserve I A B L R X) z ↔
      rescaledMelonTopBlockOrder hk hLR.le (rescaledMelonSpatialObserve I L R Y) z := by
  classical
  intro I Y
  let o := rescaledMelonSubwindowObserve I A B L R X
  let w := fun i : {i // i ∈ I} => Y i.val
  -- The original selected rows witness full spatial order for this observation.
  have hw : rescaledMelonSubwindowOrder hAL hRB o w := by
    intro y a b hab
    have hrow (i : Fin (N + 1)) :
        (if hi : i ∈ I then w ⟨i, hi⟩ y
          else o.2 ⟨i, hi⟩ ⟨y.val, hAL.trans y.property.1, y.property.2.trans hRB⟩) = Y i y := by
      split <;> rfl
    change (if hi : b ∈ I then w ⟨b, hi⟩ y
      else o.2 ⟨b, hi⟩ ⟨y.val, hAL.trans y.property.1, y.property.2.trans hRB⟩) <
      (if hi : a ∈ I then w ⟨a, hi⟩ y
      else o.2 ⟨a, hi⟩ ⟨y.val, hAL.trans y.property.1, y.property.2.trans hRB⟩)
    rw [hrow b, hrow a]
    exact hX _ hab
  -- Restrict the complementary paths to the physical window and use the affine order test.
  rw [← rescaledMelonSubwindowOrder_iff_boundary hAL hRB o w z hw]
  change rescaledMelonSpatialOrder (rescaledMelonSpatialObserve I L R Y) z ↔ _
  apply rescaledMelonSpatialOrder_iff_topBlock hk hLR
  intro y a b hab
  exact hX ⟨y.val, hAL.trans y.property.1, y.property.2.trans hRB⟩
    (show a.val < b.val from hab)

/-- The signed dyadic identity with the actual normalized top-block fibers
from `rescaledMelon_dyadic_gibbs_integral` and
`rescaledMelonSubwindowBoundaryOrder_iff_topBlock` (Corwin–Hammond, Section 6, (57)). -/
theorem rescaledMelon_topBlock_dyadic_gibbs_integral {N k : ℕ} (hk : k ≤ N + 1) {A B : ℝ} (m : ℕ)
    (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k)
        A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    (H : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hH : ∀ l r, A ≤ l → l < r → r ≤ B →
      Measurable[MeasurableSpace.comap (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) A
        B l r)
        inferInstance] ({X | left X ≤ l ∧ r ≤ right X}.indicator H))
    (F : ({j // j ∈ rescaledMelonTopBlock N k} → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ) (hF : Continuous F)
    {M C : ℝ} (hM : 0 ≤ M)
    (bH : ∀ X, ‖H X‖ ≤ M) (bF : ∀ z, ‖F z‖ ≤ C) :
    let I := rescaledMelonTopBlock N k
    let δ := (2 : ℝ)⁻¹ ^ m
    let J := ↥(rescaledMelonDyadicPairs A B m)
    let L : J → ℝ := fun i => δ * (i.val.1 : ℝ)
    let R : J → ℝ := fun i => δ * (i.val.2 : ℝ)
    let hAL : ∀ i, A ≤ L i := fun i => (mem_rescaledMelonDyadicPairs.mp i.property).1
    let hLR : ∀ i, L i < R i := fun i =>
      mul_lt_mul_of_pos_left (by exact_mod_cast (mem_rescaledMelonDyadicPairs.mp i.property).2.1)
        (by dsimp [δ]; positivity)
    let hRB : ∀ i, R i ≤ B := fun i => (mem_rescaledMelonDyadicPairs.mp i.property).2.2
    let O := fun i => rescaledMelonSubwindowObserve I A B (L i) (R i)
    let U := fun i => rescaledMelonSubwindowSegment I (hAL i) (hRB i)
    let cell : J → Set (Fin (N + 1) → C(Set.Icc A B, ℝ)) := fun i =>
      {X | L i - δ ≤ left X ∧ left X < L i ∧ R i < right X ∧ right X ≤ R i + δ}
    let f : ∀ i, ({j // j ∈ I} → C(Set.Icc (L i) (R i), ℝ)) → ℝ := fun i z =>
      F (fun j => rescaledMelonAffineReadout (z j) ⟨(L i, R i), le_rfl, (hLR i).le, le_rfl⟩)
    let P : Measure (Fin (N + 1) → C(Set.Icc A B, ℝ)) := (rescaledBrownianMelonLaw ⟨N + 1,
      by omega⟩).toMeasure.map
      (rescaledMelonNormalizedWindow A B)
    ∃ K : ∀ i, Kernel (RescaledMelonSubwindowObservation I A B (L i) (R i))
        ({j // j ∈ I} → C(Set.Icc (L i) (R i), ℝ)),
      (∀ i, IsMarkovKernel (K i)) ∧
      (∀ i, ∀ᵐ X ∂P.restrict (cell i),
        let o := O i X
        let G := Measure.pi fun j =>
          (brownianBridgeLaw (hLR i)
            (o.1 j ⟨L i, Or.inl le_rfl, hAL i, (hLR i).le.trans (hRB i)⟩)
            (o.1 j ⟨R i, Or.inr le_rfl, (hAL i).trans (hLR i).le, hRB i⟩)
            standardWienerPathLaw : Measure C(Set.Icc (L i) (R i), ℝ))
        let Y := fun j => (⟨fun y : Set.Icc (L i) (R i) =>
          X j ⟨y.val, (hAL i).trans y.property.1, y.property.2.trans (hRB i)⟩, by fun_prop⟩ :
            C(Set.Icc (L i) (R i), ℝ))
        let E := {z | rescaledMelonTopBlockOrder hk (hLR i).le
          (rescaledMelonSpatialObserve I (L i) (R i) Y) z}
        0 < G E ∧ K i o = (G E)⁻¹ • G.restrict E) ∧
      (∀ i o, Integrable (f i) (K i o) ∧ ‖∫ z, f i z ∂K i o‖ ≤ C) ∧
      Integrable (fun X => ∑ i, (cell i).indicator (fun Y => H Y * f i (U i Y)) X) P ∧
      Integrable (fun X => ∑ i, (cell i).indicator
        (fun Y => H Y * ∫ z, f i z ∂K i (O i Y)) X) P ∧
      (∫ X, ∑ i, (cell i).indicator (fun Y => H Y * f i (U i Y)) X ∂P) =
        ∫ X, ∑ i, (cell i).indicator (fun Y => H Y * ∫ z, f i z ∂K i (O i Y)) X ∂P := by
  intro I δ J L R hAL hLR hRB O U cell f P
  -- Keep the signed test and the same cell kernels from the exact dyadic identity.
  obtain ⟨K, hK, hmass, htest, hleft, hright, heq⟩ :=
    rescaledMelon_dyadic_gibbs_integral I m hA left right hguard hstop H hH F hF hM bH bF
  refine ⟨K, hK, ?_, htest, hleft, hright, heq⟩
  intro i
  -- Restrict the simultaneous order event to this inward cell.
  have hord := rescaledMelonNormalizedWindow_ordered (B := B) ⟨N + 1, by omega⟩ hA
  have hordCell := ae_mono (Measure.restrict_le_self (s := cell i)) hord
  filter_upwards [hmass i, hordCell] with X hmassX hX
  have hDesc (y : Set.Icc A B) : StrictAnti fun j => X j y := by
    intro a b hab
    have hh := hX y (Fin.rev_lt_rev.mpr hab)
    change X b.rev.rev y < X a.rev.rev y at hh
    rwa [Fin.rev_rev, Fin.rev_rev] at hh
  intro o G Y E
  -- Identify the event in both the acceptance and the restricted law.
  have hE : {z | rescaledMelonSubwindowBoundaryOrder (hAL i) (hRB i) o z} = E := by
    ext z
    exact rescaledMelonSubwindowBoundaryOrder_iff_topBlock hk (hAL i) (hLR i) (hRB i) X hDesc z
  change 0 < G {z | rescaledMelonSubwindowBoundaryOrder (hAL i) (hRB i) o z} ∧
    K i o = (G {z | rescaledMelonSubwindowBoundaryOrder (hAL i) (hRB i) o z})⁻¹ •
      G.restrict {z | rescaledMelonSubwindowBoundaryOrder (hAL i) (hRB i) o z} at hmassX
  rwa [← hE]

/-- The affine readouts on any (possibly path-chosen) subwindow have strictly
ordered selected endpoints above the lower boundary when it exists. Source:
`rescaledMelonAffineReadout_ordered` (Corwin–Hammond, Section 6, (58)). -/
theorem rescaledMelonTopBlock_readout_ordered {N k : ℕ} (hk : k ≤ N + 1)
    {A B : ℝ} (X : Fin (N + 1) → C(Set.Icc A B, ℝ))
    (hX : ∀ y, StrictMono fun i : Fin (N + 1) => X i.rev y)
    (p : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B}) :
    (∀ u : Set.Icc (0 : ℝ) 1,
      StrictMono (fun i : Fin k => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val) p
          u))
        ∧
    (∀ (h : k < N + 1) (i : Fin k) (u : Set.Icc (0 : ℝ) 1),
      rescaledMelonAffineReadout (X (rescaledMelonLowerRow h).val) p u <
        rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val) p u) := by
  have hread := rescaledMelonAffineReadout_ordered X hX p
  -- Transport both comparisons from the reversed ambient index order.
  constructor
  · intro u i j hij
    have hh := hread u (Fin.rev_lt_rev.mpr (show (rescaledMelonTopRow hk j).val <
      (rescaledMelonTopRow hk i).val from Fin.rev_lt_rev.mpr hij))
    dsimp only at hh
    rwa [Fin.rev_rev, Fin.rev_rev] at hh
  · intro h i u
    have hh := hread u (Fin.rev_lt_rev.mpr (show (rescaledMelonTopRow hk i).val <
      (rescaledMelonLowerRow h).val from i.rev.isLt))
    dsimp only at hh
    rwa [Fin.rev_rev, Fin.rev_rev] at hh

open BrownianBridgeGibbs Set
open scoped NNReal

/-- Independent Brownian bridges on a literal interval push forward to the
product of unit bridge kernels. This is the coordinatewise application of
`map_bridgeTimeChange_brownianBridgeLaw` using `Measure.pi_map_pi`. -/
theorem physicalBridgeProduct_eq_unit {k : ℕ} {l r : ℝ} (h : l < r)
    (x y : Fin k → ℝ) :
    (Measure.pi fun i => (brownianBridgeLaw h (x i) (y i) standardWienerPathLaw :
      Measure C(Icc l r, ℝ))).map (fun z i => bridgeTimeChange h (z i)) =
      Measure.pi (fun i => unitBridgeKernel standardWienerPathLaw
        (⟨r - l, sub_pos.mpr h⟩, (x i, y i))) := by
  -- Push the product forward coordinatewise and identify each bridge law.
  rw [Measure.pi_map_pi (fun _ => (continuous_bridgeTimeChange h).measurable.aemeasurable)]
  congr 1
  funext i
  exact map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw h (x i) (y i)

/-- The product in `map_physicalBridge_product_eq_normalized` is the product
of unit bridge kernels of the same duration, by `physicalBridgeProduct_eq_unit`
after identifying the affine clock (Corwin–Hammond (58)). -/
theorem rescaledMelon_affineBridgeProduct_eq_unit {k : ℕ}
    (d : {l : ℝ≥0 // 0 < l}) (a : ℝ) (x y : Fin k → ℝ) :
    let h : a + (d.val : ℝ) * 0 < a + (d.val : ℝ) * 1 := by
      have hp : (0 : ℝ) < d.val := by exact_mod_cast d.property
      simpa using add_lt_add_left hp a
    (Measure.pi fun i => (brownianBridgeLaw h (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (a + (d.val : ℝ) * 0) (a + (d.val : ℝ) * 1), ℝ))).map
        (fun z i => (z i).comp (affineIntervalTime d.val a)) =
      Measure.pi (fun i => unitBridgeKernel standardWienerPathLaw
        (⟨(d.val : ℝ), by exact_mod_cast d.property⟩, (x i, y i))) := by
  intro h
  -- Match the affine clocks and then transport each bridge independently.
  have hc (z : C(Icc (a + (d.val : ℝ) * 0) (a + (d.val : ℝ) * 1), ℝ)) :
      z.comp (affineIntervalTime d.val a) = bridgeTimeChange h z := by
    ext u
    apply congrArg z
    apply Subtype.ext
    simp [affineIntervalTime, bridgeUnitTime]
  simp_rw [hc]
  rw [physicalBridgeProduct_eq_unit h x y]
  congr 2
  funext i
  congr 2
  apply Subtype.ext
  simp

/-- A bounded measurable test is integrable under a normalized restriction of a
finite measure. Source: `Measure.restrict_eq_zero` and `Integrable.smul_measure`
(Corwin–Hammond (58)). -/
theorem integrable_rescaledMelon_normalized_restriction {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsFiniteMeasure P] (E : Set α) (f : α → ℝ)
    (hf : Measurable f) (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M) :
    Integrable f ((P E)⁻¹ • P.restrict E) := by
  -- When the event is null the restricted measure vanishes.
  by_cases h : P E = 0
  · rw [Measure.restrict_eq_zero.mpr h, smul_zero]
    exact integrable_zero_measure
  -- Otherwise the finite inverse mass preserves bounded-test integrability.
  exact (Integrable.of_bound hf.aestronglyMeasurable M
    (Filter.Eventually.of_forall hM)).smul_measure (ENNReal.inv_ne_top.mpr h)

/-- The proper-block convergence in `tendsto_physicalBridge_avoiding_expectation`
expressed as expectations under the normalized restricted measures
(Corwin–Hammond (58)). -/
theorem tendsto_rescaledMelon_proper_unit_expectation {k : ℕ}
    (d : {l : ℝ≥0 // 0 < l}) (ds : ℕ → {l : ℝ≥0 // 0 < l})
    (x y : Fin k → ℝ) (xs ys : ℕ → Fin k → ℝ)
    (wall : C(Icc (0 : ℝ) 1, ℝ)) (walls : ℕ → C(Icc (0 : ℝ) 1, ℝ))
    (hd : Filter.Tendsto (fun m => (ds m).val) Filter.atTop (nhds d.val))
    (hx : Filter.Tendsto xs Filter.atTop (nhds x))
    (hy : Filter.Tendsto ys Filter.atTop (nhds y))
    (hw : Filter.Tendsto walls Filter.atTop (nhds wall))
    (hxo : StrictMono x) (hyo : StrictMono y)
    (hxw : ∀ i, wall ⟨0, by norm_num⟩ < x i) (hyw : ∀ i, wall ⟨1, by norm_num⟩ < y i)
    (f : (Fin k → C(Icc (0 : ℝ) 1, ℝ)) → ℝ) (hf : Continuous f)
    (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M) :
    let Q := fun (l : {l : ℝ≥0 // 0 < l}) (a b : Fin k → ℝ) =>
      Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
        (⟨(l.val : ℝ), by exact_mod_cast l.property⟩, (a i, b i))
    let E := fun (w : C(Icc (0 : ℝ) 1, ℝ)) =>
      {z : Fin k → C(Icc (0 : ℝ) 1, ℝ) | (∀ i u, w u < z i u) ∧ ∀ u, StrictMono fun i => z i u}
    let P := fun l a b w => ((Q l a b) (E w))⁻¹ • (Q l a b).restrict (E w)
    0 < (Q d x y) (E wall) →
    (∀ m, Integrable f (P (ds m) (xs m) (ys m) (walls m))) ∧
    Integrable f (P d x y wall) ∧
    Filter.Tendsto (fun m => ∫ z, f z ∂P (ds m) (xs m) (ys m) (walls m)) Filter.atTop
      (nhds (∫ z, f z ∂P d x y wall)) := by
  intro Q E P hpos
  have hi (l a b w) : Integrable f (P l a b w) := by
    let : IsProbabilityMeasure (Q l a b) := by dsimp [Q]; infer_instance
    exact integrable_rescaledMelon_normalized_restriction _ _ f hf.measurable M hM
  refine ⟨fun m => hi _ _ _ _, hi _ _ _ _, ?_⟩
  -- Identify the transported physical laws with the unit kernels.
  have h := tendsto_physicalBridge_avoiding_expectation d ds 0 (fun _ => 0)
    x y xs ys wall walls hd hx hy hw hxo hyo hxw hyw f hf M hM
  dsimp only at h
  simp_rw [rescaledMelon_affineBridgeProduct_eq_unit] at h
  have hp : 0 < (∫ _z in E wall, (1 : ℝ) ∂Q d x y) := by
    let : IsProbabilityMeasure (Q d x y) := by dsimp [Q]; infer_instance
    simpa [Measure.real, ENNReal.toReal_pos_iff] using
      And.intro hpos (measure_lt_top (Q d x y) (E wall))
  -- Absorb the denominator into the measure's inverse acceptance mass.
  have he (l a b w) : (∫ z, f z ∂P l a b w) =
      (∫ z in E w, f z ∂Q l a b) / (∫ _z in E w, (1 : ℝ) ∂Q l a b) := by
    simp [P, integral_smul_measure, Measure.real, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  simp_rw [he]
  exact (h.2 hp).2.2.2

end PathLaws.DL
