/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.FailProb
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Endpoints

/-!
# The good profile event has high probability

* `cellAgree_fail_le`: the branching estimate (Dauvergne–Zhang arXiv:2412.13032, Proposition 3.11)
  bounds the probability that two profiles disagree on a commonly selected cell. The estimate is
  used through the measurable superset `CellAgree` of the branching event;
* `profileGood_fail_le`: the union bound over the grid, the growth, the columns and the pairs.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZIdentification.DZ.Coupling

open KPZDirectedLandscape KPZDirectedLandscape.Brownian KPZIdentification.Transport
  PathLaws.DL.Draft

/-- The outer data `((R, L_{0,s}), M_{t,1})` of the triple `(R, L, M)`. -/
@[expose] def outerData {k : ℕ} {s t : ℝ} (h0 : 0 < s) (ht : t < 1)
    (ω : (Fin k → C(ℝ, ℝ)) × Field × Field) :
    ((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ) :=
  ((ω.1, fieldSlab 0 s h0 ω.2.1), fieldSlab t 1 ht ω.2.2)

theorem measurable_outerData {k : ℕ} {s t : ℝ} (h0 : 0 < s) (ht : t < 1) :
    Measurable (outerData (k := k) h0 ht) :=
  (measurable_fst.prodMk ((measurable_fieldSlab 0 s h0).comp
    (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_fieldSlab t 1 ht).comp (measurable_snd.comp measurable_snd))

variable {k : ℕ} {a : Fin k → ℝ} {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
  {μ : FieldLaw} {y : Fin k → ℝ} {ℓ c A θ s t q : ℝ}
  {Hc : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ) → Fin k → C(ℝ, ℝ)}

/-- The column profiles `V_i = M_{t,1}(·, y_i)`. -/
@[expose] def colProfiles (y : Fin k → ℝ) (S : C(ℝ × ℝ, ℝ)) (i : Fin k) : C(ℝ, ℝ) :=
  sheetCol (y i) S

theorem measurable_colProfiles (y : Fin k → ℝ) : Measurable (colProfiles y) :=
  Measurable.of_eval fun i => measurable_sheetCol (y i)

/-- **Agreement on common cells, from the branching estimate.** Only the outer-measure lower bound
on the branching event is used. -/
theorem cellAgree_fail_le (hs : ScaleOK ℓ c A θ y) (hlog : Real.log (c ^ 3) = -ℓ) (h0 : 0 < s)
    (ht : t < 1) (hHm : Measurable Hc)
    (hHc : ∀ᵐ ω ∂(tripleLaw a P μ), ∀ i z,
      Hc (ω.1, fieldSlab 0 s h0 ω.2.1) i z = compFromZero (ω.1 i) ω.2.1 h0 z)
    {i j : Fin k} (hbr : i ≠ j → 1 - q < (tripleLaw a P μ).real {ω |
      branchA (compFromZero (ω.1 i) ω.2.1 h0) ω.2.2 ht (y i) (c ^ 3) ∩
        branchA (compFromZero (ω.1 j) ω.2.1 h0) ω.2.2 ht (y j) (c ^ 3) ∩
        branchD (compFromZero (ω.1 i) ω.2.1 h0) (compFromZero (ω.1 j) ω.2.1 h0) (c ^ 3) = ∅}) :
    ((tripleLaw a P μ).map (outerData h0 ht)) {x | ¬CellAgree (gridA ℓ) (gridG ℓ c)
      (8 * slackEta ℓ c) (gridN ℓ c) (Hc x.1) (colProfiles y x.2) i j} ≤ ENNReal.ofReal q := by
  have hHi : ∀ i, Measurable fun x : ((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ) =>
      Hc x.1 i := fun i => (measurable_pi_apply i).comp (hHm.comp measurable_fst)
  have hVi : ∀ i, Measurable fun x : ((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ) =>
      colProfiles y x.2 i := fun i =>
    (measurable_pi_apply i).comp ((measurable_colProfiles y).comp measurable_snd)
  have hE := measurableSet_cellAgree (gridA ℓ) (gridG ℓ c) (8 * slackEta ℓ c) (gridN ℓ c)
    hHi hVi i j
  set E := {x : ((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ) | CellAgree (gridA ℓ)
    (gridG ℓ c) (8 * slackEta ℓ c) (gridN ℓ c) (Hc x.1) (colProfiles y x.2) i j}
  rcases eq_or_ne i j with rfl | hij
  · have : {x : ((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ) | ¬CellAgree (gridA ℓ)
        (gridG ℓ c) (8 * slackEta ℓ c) (gridN ℓ c) (Hc x.1) (colProfiles y x.2) i i} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hx fun _ _ _ _ _ _ _ _ => rfl
    rw [this, measure_empty]
    exact zero_le
  have hbr' := hbr hij
  change ((tripleLaw a P μ).map (outerData h0 ht)) Eᶜ ≤ _
  rw [Measure.map_apply (measurable_outerData h0 ht) hE.compl, preimage_compl,
    ← ofReal_measureReal (measure_ne_top _ _),
    probReal_compl_eq_one_sub (measurable_outerData h0 ht hE)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc := hs.hc
  have hten : (-ℓ) ^ 10 = ℓ ^ 10 := by ring
  have hr1 : (c ^ 3) ^ ((1 : ℝ) / 3) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hr2 : (c ^ 3) ^ ((2 : ℝ) / 3) = c ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_natCast]; norm_num
  have hmono : (tripleLaw a P μ).real {ω |
      branchA (compFromZero (ω.1 i) ω.2.1 h0) ω.2.2 ht (y i) (c ^ 3) ∩
        branchA (compFromZero (ω.1 j) ω.2.1 h0) ω.2.2 ht (y j) (c ^ 3) ∩
        branchD (compFromZero (ω.1 i) ω.2.1 h0) (compFromZero (ω.1 j) ω.2.1 h0) (c ^ 3) = ∅} ≤
      (tripleLaw a P μ).real (outerData h0 ht ⁻¹' E) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hHc] with ω hω hB
    have e : ∀ l, compFromZero (ω.1 l) ω.2.1 h0 = Hc (ω.1, fieldSlab 0 s h0 ω.2.1) l :=
      fun l => funext fun z => (hω l z).symm
    have hB' : _ = (∅ : Set ℝ) := hB
    rw [e, e] at hB'
    exact cellAgree_of_branch hs.hg (H := Hc (ω.1, fieldSlab 0 s h0 ω.2.1))
      (V := colProfiles y (fieldSlab t 1 ht ω.2.2)) ht (fun _ => rfl) (fun _ => rfl)
      (by rw [hlog, hten, hr1]; unfold slackEta; ring)
      (by rw [hlog, hten, hr2]; unfold gridG; ring) hB'
  linarith

/-- **The good profile event fails with small probability.** -/
theorem profileGood_fail_le {ρ : Measure ((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ))}
    {ν : Measure C(ℝ × ℝ, ℝ)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hs : ScaleOK ℓ c A θ y) (hAa : ∀ i, |a i| + 1 ≤ A) (hHm : Measurable Hc)
    (hlaw : ∀ i, ρ.map (fun p => Hc p i - ContinuousMap.const ℝ (Hc p i 0)) =
      (brownianLaw 2 (a i) : Measure C(ℝ, ℝ))) {p₀ Q : ℝ≥0∞}
    (hcol : ∀ i, ν {S | ¬∀ z, |sheetCol (y i) S z + (z - y i) ^ 2 / (1 - t)| ≤
      ℓ * (136 + 16 * (|z| + |y i|))} ≤ p₀)
    (hagree : ∀ i j, (ρ.prod ν) {x | ¬CellAgree (gridA ℓ) (gridG ℓ c) (8 * slackEta ℓ c)
      (gridN ℓ c) (Hc x.1) (colProfiles y x.2) i j} ≤ Q) :
    (ρ.prod ν) {x | ¬ProfileGood ℓ c A (1 - t) y (Hc x.1) (colProfiles y x.2)} ≤
      k * ((gridN ℓ c + 1) * ENNReal.ofReal (4 * Real.exp (-ℓ ^ 2)) + p₀) + k * (k * Q) := by
  have h0 := hs.hℓ0
  have hc := hs.hc
  have hHi : ∀ i, Measurable fun p => Hc p i := fun i => (measurable_pi_apply i).comp hHm
  set e := ENNReal.ofReal (4 * Real.exp (-ℓ ^ 2))
  set n := gridN ℓ c
  have hfst : ∀ T : Set ((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)), (ρ.prod ν) (Prod.fst ⁻¹' T) ≤ ρ T :=
    fun T => by
      refine (Measure.le_map_apply measurable_fst.aemeasurable T).trans ?_
      rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : ∀ T : Set C(ℝ × ℝ, ℝ), (ρ.prod ν) (Prod.snd ⁻¹' T) ≤ ν T := fun T => by
    refine (Measure.le_map_apply measurable_snd.aemeasurable T).trans ?_
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hgrid : ∀ i m, ρ {p | ¬∀ x, |Hc p i x - Hc p i (gridA ℓ + m * gridG ℓ c)| ≤
      ℓ ^ 6 * c + 8 / (ℓ ^ 4 * c) * |x - (gridA ℓ + m * gridG ℓ c)|} ≤ e := by
    intro i m
    have hd : ℓ ≤ 4 / (ℓ ^ 4 * c) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : ℓ ^ 5 ≤ ℓ ^ 10 := pow_le_pow_right₀ (by linarith [hs.hℓ]) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 hc.le
      have h3 := hs.hcℓ
      calc ℓ * (ℓ ^ 4 * c) = ℓ ^ 5 * c := by ring
        _ ≤ 4 := by linarith
    refine (linear_fail_le (hHi i) (hlaw i) (d := 4 / (ℓ ^ 4 * c)) (u := ℓ ^ 6 * c) ?_
      (by positivity) (by positivity) _).trans (ENNReal.ofReal_le_ofReal ?_)
    · have h1 := hAa i
      have h2 := hs.hA
      have h3 : 8 / (ℓ ^ 4 * c) = 4 / (ℓ ^ 4 * c) + 4 / (ℓ ^ 4 * c) := by ring
      linarith
    · have h4 : 4 / (ℓ ^ 4 * c) * (ℓ ^ 6 * c) = 4 * ℓ ^ 2 := by field_simp
      rw [h4]
      have : Real.exp (-(4 * ℓ ^ 2)) ≤ Real.exp (-ℓ ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ℓ])
      linarith
  have hgrow : ∀ i, ρ {p | ¬∀ x, |Hc p i x - Hc p i 0| ≤ ℓ ^ 2 + A * |x|} ≤ e := by
    intro i
    have h := linear_fail_le (hHi i) (hlaw i) (hAa i) one_pos (by positivity : 0 < ℓ ^ 2) 0
    simpa only [sub_zero, one_mul] using h
  have hsub : {x : ((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ) |
      ¬ProfileGood ℓ c A (1 - t) y (Hc x.1) (colProfiles y x.2)} ⊆
      (⋃ i, (((⋃ m ∈ Finset.range n, Prod.fst ⁻¹' {p | ¬∀ x,
          |Hc p i x - Hc p i (gridA ℓ + m * gridG ℓ c)| ≤
            ℓ ^ 6 * c + 8 / (ℓ ^ 4 * c) * |x - (gridA ℓ + m * gridG ℓ c)|}) ∪
        Prod.fst ⁻¹' {p | ¬∀ x, |Hc p i x - Hc p i 0| ≤ ℓ ^ 2 + A * |x|}) ∪
        Prod.snd ⁻¹' {S | ¬∀ z, |sheetCol (y i) S z + (z - y i) ^ 2 / (1 - t)| ≤
          ℓ * (136 + 16 * (|z| + |y i|))})) ∪
      ⋃ i, ⋃ j, {x | ¬CellAgree (gridA ℓ) (gridG ℓ c) (8 * slackEta ℓ c) n (Hc x.1)
        (colProfiles y x.2) i j} := by
    intro x hx
    by_contra hbad
    simp only [mem_union, mem_iUnion, mem_preimage, mem_ofPred_eq, not_or, not_exists, not_not,
      Finset.mem_range] at hbad
    exact hx ⟨fun i m hm => (hbad.1 i).1.1 m hm, fun i => (hbad.1 i).1.2, fun i => (hbad.1 i).2,
      hbad.2⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ (∑ _i : Fin k, ((∑ _m ∈ Finset.range n, e + e) + p₀)) + ∑ _i : Fin k, ∑ _j : Fin k, Q := by
        refine add_le_add ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
          ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ =>
            (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => hagree i j)))
        refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add ?_ ((hfst _).trans (hgrow i)))) ((hsnd _).trans (hcol i)))
        exact (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun m _ => (hfst _).trans (hgrid i m))
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
          nsmul_eq_mul]
        ring

end KPZIdentification.DZ.Coupling

end
