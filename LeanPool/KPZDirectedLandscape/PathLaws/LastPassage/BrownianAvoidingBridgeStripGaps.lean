/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeLawContinuity

/-! # No contact on compact subsets of a bridge interval -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- On any compact subset of the bridge interval, a positive multiple of a
centered bridge with continuous drift has no nonnegative contact at an interior
time. This is the restriction of `indepFun_centered_bridge_midpoint_residual`
and `measure_independent_nonnegative_touch_zero` (Corwin–Hammond, Lemma 2.7). -/
theorem centered_bridge_drift_compact_no_touch (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (K : Set (Set.Icc (0 : ℝ) (T : ℝ))) (hK : IsCompact K)
    (f : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) (c : ℝ) (hc : 0 < c) :
    (standardWienerPathLaw : Measure NonnegativePath)
      {w | (∀ u ∈ K, 0 ≤ f u + c * brownianBridgePath hT 0 0 w u) ∧
        ∃ u ∈ K, 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
          f u + c * brownianBridgePath hT 0 0 w u = 0} = 0 := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let m : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(T : ℝ) / 2, by constructor <;> linarith⟩
  let B := brownianBridgePath hT 0 0
  let g : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    ⟨fun u => 2 * min (u : ℝ) ((T : ℝ) - u) / T, by fun_prop⟩
  let Z := fun w => B w m
  let R := fun w => B w - Z w • g
  let W := (standardWienerPathLaw : Measure NonnegativePath)
  have hB : Measurable B := measurable_brownianBridgePath hT 0 0
  have hZ : Measurable Z := (ContinuousMap.measurable_eval m).comp hB
  have hR : Measurable R := hB.sub (hZ.smul measurable_const)
  -- Midpoint regression gives an independent residual, then restrict to K.
  have hI : IndepFun R Z W := by
    have hi := indepFun_centered_bridge_midpoint_residual T hT
    convert hi using 1
    funext w
    ext u
    exact congrArg (fun a => B w u - a) (mul_comm _ _)
  let S := fun w => (f + c • R w).restrict K
  have hm : Measurable (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
      (f + c • p).restrict K) := by
    have hr : Continuous (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
        p.restrict K) := ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtype_val⟩
    exact hr.measurable.comp (by fun_prop)
  have hS : Measurable S := hm.comp hR
  have hSI : IndepFun S Z W := hI.comp hm measurable_id
  have : NullSingletonClass (W.map Z) := centered_bridge_midpoint_atomless T hT
  -- The positive tent excludes contact at every interior point of K.
  have hn := measure_independent_nonnegative_touch_zero W S Z hS hZ hSI ((c • g).restrict K)
  have he (w : NonnegativePath) (u : K) :
      S w u + Z w * ((c • g).restrict K) u = f u.1 + c * B w u.1 := by
    change f u.1 + c * (B w u.1 - Z w * g u.1) + Z w * (c * g u.1) = _
    ring
  have hg (u : K) : 0 < ((c • g).restrict K) u ↔
      0 < (u.1 : ℝ) ∧ (u.1 : ℝ) < T := by
    change 0 < c * (2 * min (u.1 : ℝ) ((T : ℝ) - u.1) / T) ↔ _
    rw [mul_pos_iff_of_pos_left hc, div_pos_iff_of_pos_right hT,
      mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2), lt_min_iff, sub_pos]
  -- Reassemble the bridge and unpack the subtype quantifiers.
  convert hn using 1
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, he, hg, and_assoc, B, Subtype.forall, Subtype.exists, exists_prop]

/-- The compact-set contact exclusion also holds for the difference of two
independent centered bridges, by `centered_bridge_normalized_difference_law`
(Corwin–Hammond, Lemma 2.7). -/
theorem centered_bridge_pair_drift_compact_no_touch (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (K : Set (Set.Icc (0 : ℝ) (T : ℝ))) (hK : IsCompact K)
    (f : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) (c : ℝ) (hc : 0 < c) :
    ∀ᵐ w ∂(standardWienerPathLaw : Measure NonnegativePath).prod standardWienerPathLaw,
      ¬ ((∀ u ∈ K, 0 ≤ f u + c * brownianBridgePath hT 0 0 w.2 u -
          c * brownianBridgePath hT 0 0 w.1 u) ∧
        ∃ u ∈ K, 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
          f u + c * brownianBridgePath hT 0 0 w.2 u -
            c * brownianBridgePath hT 0 0 w.1 u = 0) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let W : Measure NonnegativePath := standardWienerPathLaw
  let B := brownianBridgePath hT 0 0
  let μ : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := brownianBridgeLaw hT 0 0 standardWienerPathLaw
  let g : C(K, ℝ) := ⟨fun u => 2 * min (u.1 : ℝ) ((T : ℝ) - u.1) / T, by fun_prop⟩
  let A := {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
    (∀ u ∈ K, 0 ≤ f u + (c * Real.sqrt 2) * p u) ∧
    ∃ u ∈ K, 0 < (u : ℝ) ∧ (u : ℝ) < T ∧ f u + (c * Real.sqrt 2) * p u = 0}
  have hg (u : K) : 0 < g u ↔ 0 < (u.1 : ℝ) ∧ (u.1 : ℝ) < T := by
    change 0 < 2 * min (u.1 : ℝ) ((T : ℝ) - u.1) / T ↔ _
    rw [div_pos_iff_of_pos_right hT, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2),
      lt_min_iff, sub_pos]
  have hA : MeasurableSet A := by
    have hr : Continuous (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => p.restrict K) :=
      ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtype_val⟩
    have hm := (measurableSet_nonnegative_touch_path g).preimage
      (hr.measurable.comp (show Measurable (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
        f + (c * Real.sqrt 2) • p) by fun_prop))
    simpa only [A, Function.comp_apply, Set.preimage_ofPred_eq, ContinuousMap.restrict_apply,
      ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul, hg, Subtype.forall, Subtype.exists, exists_prop,
      and_assoc] using hm
  -- Apply the scalar result at the variance-two scale.
  have hn : μ A = 0 := by
    change (W.map B) A = 0
    rw [Measure.map_apply (measurable_brownianBridgePath hT 0 0) hA]
    exact centered_bridge_drift_compact_no_touch T hT K hK f (c * Real.sqrt 2)
      (mul_pos hc (Real.sqrt_pos.mpr (by norm_num)))
  let D := fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
    (1 / Real.sqrt 2 : ℝ) • (p.2 - p.1)
  have hD : Measurable D := by fun_prop
  have hlaw : (μ.prod μ).map D = μ := centered_bridge_normalized_difference_law T hT
  rw [← hlaw, Measure.map_apply hD hA] at hn
  have he (p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
      (u : Set.Icc (0 : ℝ) (T : ℝ)) :
      f u + (c * Real.sqrt 2) * D p u = f u + c * p.2 u - c * p.1 u := by
    change f u + (c * Real.sqrt 2) * ((1 / Real.sqrt 2) * (p.2 u - p.1 u)) = _
    field_simp
    ring
  have hp : ∀ᵐ p ∂μ.prod μ, ¬ ((∀ u ∈ K, 0 ≤ f u + c * p.2 u - c * p.1 u) ∧
      ∃ u ∈ K, 0 < (u : ℝ) ∧ (u : ℝ) < T ∧ f u + c * p.2 u - c * p.1 u = 0) := by
    apply ae_iff.mpr
    simpa only [not_not, Set.preimage_ofPred_eq, A, he] using hn
  -- Transfer the paired bridge law back to the Wiener coordinates.
  have hB : Measurable B := measurable_brownianBridgePath hT 0 0
  have hm : MeasurePreserving (fun w : NonnegativePath × NonnegativePath => (B w.1, B w.2))
      (W.prod W) (μ.prod μ) := by
    refine ⟨hB.prodMap hB, ?_⟩
    change (W.prod W).map (Prod.map B B) = (W.map B).prod (W.map B)
    exact (Measure.map_prod_map W W hB hB).symm
  exact hm.quasiMeasurePreserving.ae hp

/-- Independent normalized bridges have, on every compact set of unit times,
positive gaps or negative witnesses simultaneously for each wall and ordered
row pair. This uses `centered_bridge_drift_compact_no_touch` and
`centered_bridge_pair_drift_compact_no_touch` (Corwin–Hammond, Lemma 2.7). -/
theorem ae_normalizedBridge_compact_gaps_dichotomy {n : ℕ} (x y : Fin n → ℝ)
    (barrier : C(Set.Icc (0 : ℝ) 1, ℝ)) (c : ℝ) (hc : 0 < c)
    (hx : StrictMono x) (hy : StrictMono y)
    (hxb : ∀ i, barrier ⟨0, by norm_num⟩ < x i)
    (hyb : ∀ i, barrier ⟨1, by norm_num⟩ < y i)
    (K : Set (Set.Icc (0 : ℝ) 1)) (hK : IsCompact K) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath)),
      (∀ i, (∀ u ∈ K, barrier u < normalizedBridgePath (x i) (y i) c (w i) u) ∨
        ∃ u ∈ K, normalizedBridgePath (x i) (y i) c (w i) u < barrier u) ∧
      (∀ i j, i < j →
        (∀ u ∈ K, normalizedBridgePath (x i) (y i) c (w i) u <
          normalizedBridgePath (x j) (y j) c (w j) u) ∨
        ∃ u ∈ K, normalizedBridgePath (x j) (y j) c (w j) u <
          normalizedBridgePath (x i) (y i) c (w i) u) := by
  let T : ℝ≥0 := 1
  have hT : (0 : ℝ) < T := by change (0 : ℝ) < 1; norm_num
  let a (i : Fin n) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun u => x i + (y i - x i) * (u : ℝ), by fun_prop⟩
  let f : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := fun i => a i - barrier
  let d : Fin n → Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := fun i j => a j - a i
  -- Pull scalar contact exclusions through each product coordinate.
  have hb : ∀ᵐ w ∂(Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath)),
      ∀ i, ¬ ((∀ u ∈ K, 0 ≤ f i u + c * brownianBridgePath hT 0 0 (w i) u) ∧
        ∃ u ∈ K, 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
          f i u + c * brownianBridgePath hT 0 0 (w i) u = 0) := by
    apply ae_all_iff.mpr
    intro i
    have hn : ∀ᵐ w ∂(standardWienerPathLaw : Measure NonnegativePath), ¬
        ((∀ u ∈ K, 0 ≤ f i u + c * brownianBridgePath hT 0 0 w u) ∧
        ∃ u ∈ K, 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
          f i u + c * brownianBridgePath hT 0 0 w u = 0) := by
      apply ae_iff.mpr
      convert centered_bridge_drift_compact_no_touch T hT K hK (f i) c hc using 1
      congr 1
      ext w
      exact not_not
    exact (measurePreserving_eval (fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)) i).quasiMeasurePreserving.ae hn
  -- Distinct product coordinates have the independent two-row law.
  have hp : ∀ᵐ w ∂(Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath)),
      ∀ i j, i ≠ j → ¬ ((∀ u ∈ K, 0 ≤ d i j u + c * brownianBridgePath hT 0 0 (w j) u -
          c * brownianBridgePath hT 0 0 (w i) u) ∧
        ∃ u ∈ K, 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
          d i j u + c * brownianBridgePath hT 0 0 (w j) u -
            c * brownianBridgePath hT 0 0 (w i) u = 0) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i ≠ j
    · have hm : MeasurePreserving (fun w : Fin n → NonnegativePath => (w i, w j))
          (Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath))
          ((standardWienerPathLaw : Measure NonnegativePath).prod standardWienerPathLaw) :=
        ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), wiener_product_pair_law i j hij⟩
      exact (hm.quasiMeasurePreserving.ae
        (centered_bridge_pair_drift_compact_no_touch T hT K hK (d i j) c hc)).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => (hij h).elim
  have hz : ∀ᵐ w ∂(Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath)),
      ∀ i, w i 0 = 0 := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)) i).quasiMeasurePreserving.ae
      standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  -- Endpoint strictness rules out boundary zeros; every other zero is interior.
  have dich (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (h0 : 0 < g ⟨0, by norm_num⟩)
      (h1 : 0 < g ⟨1, by norm_num⟩)
      (hn : ¬ ((∀ u ∈ K, 0 ≤ g u) ∧ ∃ u ∈ K, 0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧ g u = 0)) :
      (∀ u ∈ K, 0 < g u) ∨ ∃ u ∈ K, g u < 0 := by
    classical
    by_cases h : ∀ u ∈ K, 0 ≤ g u
    · left
      intro u hu
      apply lt_of_le_of_ne (h u hu)
      intro he
      have hu0 : 0 < (u : ℝ) := by
        by_contra hh
        have eq0 : u = ⟨0, by norm_num⟩ := Subtype.ext (le_antisymm (le_of_not_gt hh) u.2.1)
        rw [eq0] at he
        exact (ne_of_gt h0) he.symm
      have hu1 : (u : ℝ) < 1 := by
        by_contra hh
        have eq1 : u = ⟨1, by norm_num⟩ := Subtype.ext (le_antisymm u.2.2 (le_of_not_gt hh))
        rw [eq1] at he
        exact (ne_of_gt h1) he.symm
      exact hn ⟨h, u, hu, hu0, hu1, he.symm⟩
    · push Not at h
      exact Or.inr h
  filter_upwards [hb, hp, hz] with w hbar hpair hw
  constructor
  · intro i
    let g := normalizedBridgePath (x i) (y i) c (w i) - barrier
    have h0 : 0 < g ⟨0, by norm_num⟩ := by
      change 0 < normalizedBridgePath (x i) (y i) c (w i) ⟨0, by norm_num⟩ - _
      rw [normalizedBridgePath_start _ _ _ _ (hw i)]
      exact sub_pos.mpr (hxb i)
    have h1 : 0 < g ⟨1, by norm_num⟩ := by
      change 0 < normalizedBridgePath (x i) (y i) c (w i) ⟨1, by norm_num⟩ - _
      rw [normalizedBridgePath_end]
      exact sub_pos.mpr (hyb i)
    have he (u : Set.Icc (0 : ℝ) 1) :
        f i u + c * brownianBridgePath hT 0 0 (w i) u = g u := by
      change (x i + (y i - x i) * (u : ℝ) - barrier u) +
        c * brownianBridgePath hT 0 0 (w i) u =
        (x i + (y i - x i) * (u : ℝ) + c * brownianBridgePath hT 0 0 (w i) u) - barrier u
      ring
    have hn : ¬ ((∀ u ∈ K, 0 ≤ g u) ∧ ∃ u ∈ K, 0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧ g u = 0) := by
      rintro ⟨ha, u, hu, hu0, hu1, hv⟩
      apply hbar i
      exact ⟨fun t ht => (he t).symm ▸ ha t ht, u, hu, hu0, hu1, by rw [he]; exact hv⟩
    simpa only [g, ContinuousMap.sub_apply, sub_pos, sub_neg] using dich g h0 h1 hn
  · intro i j hij
    let g := normalizedBridgePath (x j) (y j) c (w j) - normalizedBridgePath (x i) (y i) c (w i)
    have h0 : 0 < g ⟨0, by norm_num⟩ := by
      change 0 < normalizedBridgePath (x j) (y j) c (w j) ⟨0, by norm_num⟩ - _
      rw [normalizedBridgePath_start _ _ _ _ (hw j), normalizedBridgePath_start _ _ _ _ (hw i)]
      exact sub_pos.mpr (hx hij)
    have h1 : 0 < g ⟨1, by norm_num⟩ := by
      change 0 < normalizedBridgePath (x j) (y j) c (w j) ⟨1, by norm_num⟩ - _
      rw [normalizedBridgePath_end, normalizedBridgePath_end]
      exact sub_pos.mpr (hy hij)
    have he (u : Set.Icc (0 : ℝ) 1) :
        d i j u + c * brownianBridgePath hT 0 0 (w j) u -
          c * brownianBridgePath hT 0 0 (w i) u = g u := by
      change (x j + (y j - x j) * (u : ℝ) - (x i + (y i - x i) * (u : ℝ))) +
        c * brownianBridgePath hT 0 0 (w j) u - c * brownianBridgePath hT 0 0 (w i) u =
        (x j + (y j - x j) * (u : ℝ) + c * brownianBridgePath hT 0 0 (w j) u) -
        (x i + (y i - x i) * (u : ℝ) + c * brownianBridgePath hT 0 0 (w i) u)
      ring
    have hn : ¬ ((∀ u ∈ K, 0 ≤ g u) ∧ ∃ u ∈ K, 0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧ g u = 0) := by
      rintro ⟨ha, u, hu, hu0, hu1, hv⟩
      apply hpair i j (ne_of_lt hij)
      exact ⟨fun t ht => (he t).symm ▸ ha t ht, u, hu, hu0, hu1, by rw [he]; exact hv⟩
    simpa only [g, ContinuousMap.sub_apply, sub_pos, sub_neg] using dich g h0 h1 hn

/-- The endpoint strips have simultaneous positive-or-negative bridge gaps,
by `ae_normalizedBridge_compact_gaps_dichotomy` (Corwin–Hammond, Lemma 2.7).
The inequalities include the interior strip endpoints. -/
theorem ae_normalizedBridge_strip_gaps_dichotomy {n : ℕ} (x y : Fin n → ℝ)
    (barrier : C(Set.Icc (0 : ℝ) 1, ℝ)) (c : ℝ) (hc : 0 < c)
    (hx : StrictMono x) (hy : StrictMono y)
    (hxb : ∀ i, barrier ⟨0, by norm_num⟩ < x i)
    (hyb : ∀ i, barrier ⟨1, by norm_num⟩ < y i) (a b : ℝ) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath)),
      (∀ i, (∀ u : Set.Icc (0 : ℝ) 1, ((u : ℝ) ≤ a ∨ b ≤ (u : ℝ)) →
          barrier u < normalizedBridgePath (x i) (y i) c (w i) u) ∨
        ∃ u : Set.Icc (0 : ℝ) 1, ((u : ℝ) ≤ a ∨ b ≤ (u : ℝ)) ∧
          normalizedBridgePath (x i) (y i) c (w i) u < barrier u) ∧
      (∀ i j, i < j →
        (∀ u : Set.Icc (0 : ℝ) 1, ((u : ℝ) ≤ a ∨ b ≤ (u : ℝ)) →
          normalizedBridgePath (x i) (y i) c (w i) u <
            normalizedBridgePath (x j) (y j) c (w j) u) ∨
        ∃ u : Set.Icc (0 : ℝ) 1, ((u : ℝ) ≤ a ∨ b ≤ (u : ℝ)) ∧
          normalizedBridgePath (x j) (y j) c (w j) u <
            normalizedBridgePath (x i) (y i) c (w i) u) := by
  let K : Set (Set.Icc (0 : ℝ) 1) := {u | (u : ℝ) ≤ a ∨ b ≤ (u : ℝ)}
  -- Each closed half-strip is compact inside the unit interval.
  have hK : IsCompact K := by
    apply IsClosed.isCompact
    exact (isClosed_le continuous_subtype_val continuous_const).union
      (isClosed_le continuous_const continuous_subtype_val)
  exact ae_normalizedBridge_compact_gaps_dichotomy x y barrier c hc hx hy hxb hyb K hK

end PathLaws.DL
