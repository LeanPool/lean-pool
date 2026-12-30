/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicProjectiveFamily
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicDisjointBlocks
public import LeanPool.KPZDirectedLandscape.PathLaws.Extension.Provider.KolmogorovExtension

/-! # Continuum dyadic landscape existence -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- The finite grid laws have a unique projective extension to all dyadic
whole-sheet coordinates, by DOV `L:landscape-S` and
`existsUnique_projective_limit_probability_measure_provider`. -/
theorem existsUnique_dyadicIntervalFamily_projectiveLimit
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hc : IsDyadicSheetCompositionLaw σ) :
    ∃! μ : Measure DyadicLandscape,
      IsProbabilityMeasure μ ∧ IsProjectiveLimit μ (dyadicIntervalFamilyLaw σ) := by
  let (F : Finset DyadicInterval) : IsProbabilityMeasure (dyadicIntervalFamilyLaw σ F) :=
    dyadicIntervalFamilyLaw_probability σ F
  exact existsUnique_projective_limit_probability_measure_provider DyadicInterval
    (fun _ => C(ℝ × ℝ, ℝ)) (dyadicIntervalFamilyLaw σ)
    (dyadicIntervalFamilyLaw_projective σ hc)

/-- A finite indexed tuple under the projective limit has the joint grid
readout law at any common level, by `dyadicIntervalFamilyLaw_readout`. -/
theorem dyadic_projectiveLimit_joint_readout
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hc : IsDyadicSheetCompositionLaw σ)
    (μ : Measure DyadicLandscape)
    (hμ : IsProjectiveLimit μ (dyadicIntervalFamilyLaw σ))
    {ι : Type*} [Fintype ι] (I : ι → DyadicInterval) (k : ℕ)
    (h : IsDyadicIntervalLevel (Finset.univ.image I) k) :
    μ.map (fun f i => f (I i)) =
      (Measure.infinitePi fun _ : ℤ => dyadicScaledSheetLaw σ (dyadicStep k)
        (dyadicStep_pos k)).map
        (fun ω i => continuumGridField airySheetRealSeamComposition ω
          (dyadicIntervalGrid h ⟨I i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)) := by
  classical
  let F := Finset.univ.image I
  let R : (F → C(ℝ × ℝ, ℝ)) → ι → C(ℝ × ℝ, ℝ) :=
    fun f i => f ⟨I i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply _
  have hgrid : Measurable (fun ω (j : F) =>
      continuumGridField airySheetRealSeamComposition ω (dyadicIntervalGrid h j)) :=
    Measurable.of_eval fun j => (measurable_pi_apply _).comp
      (measurable_continuumGridField _ measurable_airySheetRealSeamComposition)
  have he := congrArg (fun ν => ν.map R) (hμ F)
  rw [dyadicIntervalFamilyLaw_readout σ hc F k h] at he
  unfold dyadicIntervalReadoutLaw at he
  rw [Measure.map_map hR (Finset.measurable_restrict F), Measure.map_map hR hgrid] at he
  exact he

local notation "Sheet" => C(ℝ × ℝ, ℝ)

private theorem scaledSheet_probability (σ : ProbabilityMeasure Sheet) (d : ℝ)
    (hd : 0 < d) : IsProbabilityMeasure (dyadicScaledSheetLaw σ d hd) := by
  have hm : Measurable (continuumLandscapeScaleSheet d hd) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    change Measurable (fun f : Sheet =>
      d ^ ((1 : ℝ) / 3) * f (p.1 * d ^ (-(2 : ℝ) / 3), p.2 * d ^ (-(2 : ℝ) / 3)))
    exact measurable_const.mul (ContinuousMap.measurable_eval _)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

private theorem scaledSheet_congr (σ : ProbabilityMeasure Sheet) {d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (h : d = e) :
    dyadicScaledSheetLaw σ d hd = dyadicScaledSheetLaw σ e he := by
  subst e
  rfl

private noncomputable def gridBlockLaw (σ : ProbabilityMeasure Sheet) (k n : ℕ) :
    Measure Sheet :=
  dyadicScaledSheetLaw σ ((n + 1 : ℝ) * dyadicStep k)
    (mul_pos (by positivity) (dyadicStep_pos k))

private theorem gridBlockLaw_zero (σ : ProbabilityMeasure Sheet) (k : ℕ) :
    gridBlockLaw σ k 0 = dyadicScaledSheetLaw σ (dyadicStep k) (dyadicStep_pos k) := by
  simp [gridBlockLaw]

private theorem gridBlockLaw_comp (σ : ProbabilityMeasure Sheet)
    (hc : IsDyadicSheetCompositionLaw σ) (k n : ℕ) :
    ((gridBlockLaw σ k 0).prod (gridBlockLaw σ k n)).map airySheetRealSeamComposition =
      gridBlockLaw σ k (n + 1) := by
  have h := (hc (dyadicStep k) ((n + 1 : ℝ) * dyadicStep k)
    (dyadicStep_pos k) (mul_pos (by positivity) (dyadicStep_pos k))).1
  have he : dyadicStep k + (n + 1 : ℝ) * dyadicStep k =
      (n + 1 + 1 : ℝ) * dyadicStep k := by ring
  simpa only [gridBlockLaw, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, one_mul, he]
    using h

private theorem gridBlockLaw_attained (σ : ProbabilityMeasure Sheet)
    (hc : IsDyadicSheetCompositionLaw σ) (k n : ℕ) :
    ∀ᵐ p ∂(gridBlockLaw σ k 0).prod (gridBlockLaw σ k n), ∀ x y : ℝ,
      (∀ z, p.1 (x, z) + p.2 (z, y) ≤ airySheetRealSeamComposition p (x, y)) ∧
        ∃ z, p.1 (x, z) + p.2 (z, y) = airySheetRealSeamComposition p (x, y) := by
  rw [gridBlockLaw_zero]
  exact (hc _ _ (dyadicStep_pos k) (mul_pos (by positivity) (dyadicStep_pos k))).2

private theorem grid_duration {F : Finset DyadicInterval} {k : ℕ}
    (h : IsDyadicIntervalLevel F k) (I : F) :
    ((continuumGridSeams (dyadicIntervalGrid h I) : ℝ) + 1) * dyadicStep k =
      I.val.val.2.val - I.val.val.1.val := by
  let p := dyadicIntervalGrid h I
  obtain ⟨ha, hb⟩ := dyadicIntervalGrid_endpoints h I
  have hlen : ((continuumGridSeams p + 1 : ℕ) : ℤ) = p.val.2 - p.val.1 := by
    rw [continuumGridSeams_add_one, Int.toNat_of_nonneg (sub_nonneg.mpr p.property.le)]
  have hlen' : (continuumGridSeams p : ℝ) + 1 = (p.val.2 : ℝ) - p.val.1 := by
    exact_mod_cast hlen
  change ((continuumGridSeams p : ℝ) + 1) * dyadicStep k = _
  rw [hlen', ← hb, ← ha, ← mul_sub, dyadicStep, inv_pow]
  field_simp

private theorem map_eval_of_joint {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {X : α → ι → Sheet} {Y : β → ι → Sheet}
    (hX : Measurable X) (hY : Measurable Y) (hXY : μ.map X = ν.map Y) (i : ι) :
    μ.map (fun x => X x i) = ν.map (fun y => Y y i) := by
  have h := congrArg (Measure.map (fun f : ι → Sheet => f i)) hXY
  rwa [Measure.map_map (measurable_pi_apply i) hX, Measure.map_map (measurable_pi_apply i) hY] at h

private theorem gridBlockLaw_field (σ : ProbabilityMeasure Sheet)
    (hc : IsDyadicSheetCompositionLaw σ) (k : ℕ) (p : ContinuumGridInterval) :
    (Measure.infinitePi fun _ : ℤ => dyadicScaledSheetLaw σ (dyadicStep k) (dyadicStep_pos k)).map
      (fun ω => continuumGridField airySheetRealSeamComposition ω p) =
        gridBlockLaw σ k (continuumGridSeams p) := by
  let : IsProbabilityMeasure (gridBlockLaw σ k 0) :=
    (gridBlockLaw_zero σ k).symm ▸ scaledSheet_probability σ _ _
  have h := (continuumGridField_hasLaw (gridBlockLaw σ k) airySheetRealSeamComposition
    measurable_airySheetRealSeamComposition (gridBlockLaw_comp σ hc k) p).map_eq
  rwa [gridBlockLaw_zero] at h

private theorem projectiveLimit_marginal (σ : ProbabilityMeasure Sheet)
    (hc : IsDyadicSheetCompositionLaw σ) (P : ProbabilityMeasure DyadicLandscape)
    (hP : IsProjectiveLimit P.toMeasure (dyadicIntervalFamilyLaw σ)) (I : DyadicInterval) :
    P.toMeasure.map (fun f => f I) =
      dyadicScaledSheetLaw σ (I.val.2.val - I.val.1.val) (sub_pos.mpr I.property) := by
  classical
  let J : Fin 1 → DyadicInterval := fun _ => I
  obtain ⟨k, hk⟩ := exists_dyadicIntervalLevel (Finset.univ.image J)
  let G (i : Fin 1) : (Finset.univ.image J : Finset DyadicInterval) :=
    ⟨J i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  -- Evaluate the singleton joint law, then apply the fixed-grid block law.
  have he := map_eval_of_joint (Measurable.of_eval fun i => measurable_pi_apply (J i))
    (Measurable.of_eval fun i => (measurable_pi_apply (dyadicIntervalGrid hk (G i))).comp
      (measurable_continuumGridField _ measurable_airySheetRealSeamComposition))
    (dyadic_projectiveLimit_joint_readout σ hc P.toMeasure hP J k hk) 0
  refine he.trans ((gridBlockLaw_field σ hc k (dyadicIntervalGrid hk (G 0))).trans ?_)
  exact scaledSheet_congr σ _ _ (grid_duration hk (G 0))

private theorem projectiveLimit_indep (σ : ProbabilityMeasure Sheet)
    (hc : IsDyadicSheetCompositionLaw σ) (P : ProbabilityMeasure DyadicLandscape)
    (hP : IsProjectiveLimit P.toMeasure (dyadicIntervalFamilyLaw σ))
    (n : ℕ) (I : Fin n → DyadicInterval)
    (hsep : ∀ i j, i ≠ j → (I i).val.2.val ≤ (I j).val.1.val ∨
      (I j).val.2.val ≤ (I i).val.1.val) :
    iIndepFun (fun i f => f (I i)) P.toMeasure := by
  classical
  obtain ⟨k, hk⟩ := exists_dyadicIntervalLevel (Finset.univ.image I)
  let J (i : Fin n) : (Finset.univ.image I : Finset DyadicInterval) :=
    ⟨I i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let G (i : Fin n) := dyadicIntervalGrid hk (J i)
  -- Positive rescaling preserves separation, including equality at a shared endpoint.
  have hsep' i j (hij : i ≠ j) : (G i).val.2 ≤ (G j).val.1 ∨
      (G j).val.2 ≤ (G i).val.1 := by
    obtain ⟨hai, hbi⟩ := dyadicIntervalGrid_endpoints hk (J i)
    obtain ⟨haj, hbj⟩ := dyadicIntervalGrid_endpoints hk (J j)
    rcases hsep i j hij with h | h
    · left
      apply (Int.cast_le (R := ℝ)).mp
      rw [← hbi, ← haj]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    · right
      apply (Int.cast_le (R := ℝ)).mp
      rw [← hbj, ← hai]
      exact mul_le_mul_of_nonneg_left h (by positivity)
  let X (i : Fin n) (f : DyadicLandscape) := f (I i)
  let Y (i : Fin n) (ω : ℤ → Sheet) := continuumGridField airySheetRealSeamComposition ω (G i)
  have hX (i : Fin n) : Measurable (X i) := measurable_pi_apply _
  have hY (i : Fin n) : Measurable (Y i) := (measurable_pi_apply _).comp
    (measurable_continuumGridField _ measurable_airySheetRealSeamComposition)
  -- Transfer the fixed-grid product equality on the entire tuple.
  have hjoint := dyadic_projectiveLimit_joint_readout σ hc P.toMeasure hP I k hk
  let : IsProbabilityMeasure (dyadicScaledSheetLaw σ (dyadicStep k) (dyadicStep_pos k)) :=
    scaledSheet_probability σ _ _
  have hind := continuumGridField_iIndepFun
    (dyadicScaledSheetLaw σ (dyadicStep k) (dyadicStep_pos k))
    airySheetRealSeamComposition measurable_airySheetRealSeamComposition n G hsep'
  have hprod := (iIndepFun_iff_map_fun_eq_infinitePi_map hY).1 hind
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map hX).2
  refine hjoint.trans (hprod.trans (congrArg Measure.infinitePi ?_))
  funext i
  exact (map_eval_of_joint (Measurable.of_eval hX) (Measurable.of_eval hY) hjoint i).symm

private abbrev AttainedSheet (p : Sheet × Sheet) (f : Sheet) : Prop :=
  ∀ x y : ℝ, (∀ z, p.1 (x, z) + p.2 (z, y) ≤ f (x, y)) ∧
    ∃ z, p.1 (x, z) + p.2 (z, y) = f (x, y)

private theorem actualGridField_metric (σ : ProbabilityMeasure Sheet)
    (hc : IsDyadicSheetCompositionLaw σ) (k : ℕ) (a b c : ℤ) (hab : a < b) (hbc : b < c) :
    ∃ S : Set (Fin 3 → Sheet), MeasurableSet S ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℤ =>
        dyadicScaledSheetLaw σ (dyadicStep k) (dyadicStep_pos k)),
        (fun i => continuumGridField airySheetRealSeamComposition ω
          (![⟨(a, b), hab⟩, ⟨(b, c), hbc⟩, ⟨(a, c), hab.trans hbc⟩] i)) ∈ S) ∧
      ∀ u ∈ S, AttainedSheet (u 0, u 1) (u 2) := by
  let ν := dyadicScaledSheetLaw σ (dyadicStep k) (dyadicStep_pos k)
  let : IsProbabilityMeasure ν := scaledSheet_probability σ _ _
  let μ := Measure.infinitePi (fun _ : ℤ => ν)
  let p : ContinuumGridInterval := ⟨(a, b), hab⟩
  let q : ContinuumGridInterval := ⟨(b, c), hbc⟩
  let r : ContinuumGridInterval := ⟨(a, c), hab.trans hbc⟩
  let U (ω : ℤ → Sheet) (i : Fin 3) :=
    continuumGridField airySheetRealSeamComposition ω (![p, q, r] i)
  let read (u : Fin 3 → Sheet) : Sheet × Sheet := (u 0, u 1)
  have hread : Measurable read := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hU (i : Fin 3) : Measurable (fun ω => U ω i) := (measurable_pi_apply _).comp
    (measurable_continuumGridField _ measurable_airySheetRealSeamComposition)
  -- At the prescribed cut the two disjoint grid blocks have the product law.
  have hsep (i j : Fin 2) (hij : i ≠ j) :
      (![p, q] i).val.2 ≤ (![p, q] j).val.1 ∨ (![p, q] j).val.2 ≤ (![p, q] i).val.1 := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Or.inl le_rfl
    · exact Or.inr le_rfl
    · exact (hij rfl).elim
  have hind := (continuumGridField_iIndepFun ν airySheetRealSeamComposition
    measurable_airySheetRealSeamComposition 2 ![p, q] hsep).indepFun
    (i := 0) (j := 1) (by decide)
  have hpair : μ.map (read ∘ U) =
      (gridBlockLaw σ k (continuumGridSeams p)).prod (gridBlockLaw σ k (continuumGridSeams q)) :=
    (hind.map_prod_eq_prod_map_map (hU 0).aemeasurable (hU 1).aemeasurable).trans
      (congrArg₂ Measure.prod (gridBlockLaw_field σ hc k p) (gridBlockLaw_field σ hc k q))
  -- Proposition 9.2 supplies a measurable conull good set for the two input sheets.
  have hgood := (hc ((continuumGridSeams p + 1 : ℝ) * dyadicStep k)
    ((continuumGridSeams q + 1 : ℝ) * dyadicStep k)
    (mul_pos (by positivity) (dyadicStep_pos k))
    (mul_pos (by positivity) (dyadicStep_pos k))).2
  obtain ⟨G, hG, hmG, hmax⟩ := hgood.exists_measurable_mem
  have hinputs : ∀ᵐ ω ∂μ, read (U ω) ∈ G := by
    apply ae_of_ae_map (hread.comp (Measurable.of_eval hU)).aemeasurable
    rw [hpair]
    exact hG
  -- The actual grid metric identifies the parent with the canonical composer.
  let : IsProbabilityMeasure (gridBlockLaw σ k 0) :=
    (gridBlockLaw_zero σ k).symm ▸ scaledSheet_probability σ _ _
  have hmetric := continuumGridField_metric (gridBlockLaw σ k) airySheetRealSeamComposition
    measurable_airySheetRealSeamComposition (gridBlockLaw_comp σ hc k)
    (gridBlockLaw_attained σ hc k)
  rw [gridBlockLaw_zero] at hmetric
  have hout : ∀ᵐ ω ∂μ, airySheetRealSeamComposition (read (U ω)) = U ω 2 := by
    filter_upwards [hmetric] with ω hω
    exact airySheetRealSeamComposition_eq_of_attained _ _ (hω a b c hab hbc)
  -- The graph equality and the pullback of the good set are both measurable.
  refine ⟨read ⁻¹' G ∩ {u | airySheetRealSeamComposition (read u) = u 2},
    (hmG.preimage hread).inter (measurableSet_eq_fun
      (measurable_airySheetRealSeamComposition.comp hread) (measurable_pi_apply _)), ?_, ?_⟩
  · filter_upwards [hinputs, hout] with ω hω he
    exact ⟨hω, he⟩
  · rintro u ⟨hu, he⟩
    change airySheetRealSeamComposition (read u) = u 2 at he
    rw [← he]
    exact hmax (read u) hu

private theorem projectiveLimit_metric_triple (σ : ProbabilityMeasure Sheet)
    (hc : IsDyadicSheetCompositionLaw σ) (P : ProbabilityMeasure DyadicLandscape)
    (hP : IsProjectiveLimit P.toMeasure (dyadicIntervalFamilyLaw σ))
    (t r s : DyadicClock) (htr : t.val < r.val) (hrs : r.val < s.val) :
    ∀ᵐ f ∂P.toMeasure,
      AttainedSheet (f ⟨(t, r), htr⟩, f ⟨(r, s), hrs⟩) (f ⟨(t, s), htr.trans hrs⟩) := by
  classical
  let I : Fin 3 → DyadicInterval :=
    ![⟨(t, r), htr⟩, ⟨(r, s), hrs⟩, ⟨(t, s), htr.trans hrs⟩]
  obtain ⟨k, hk⟩ := exists_dyadicIntervalLevel (Finset.univ.image I)
  let J (i : Fin 3) : (Finset.univ.image I : Finset DyadicInterval) :=
    ⟨I i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let g (i : Fin 3) := dyadicIntervalGrid hk (J i)
  let a := (g 0).val.1
  let b := (g 0).val.2
  let c := (g 1).val.2
  -- At a common mesh the same dyadic endpoint has the same integer numerator.
  obtain ⟨ha, hb⟩ := dyadicIntervalGrid_endpoints hk (J 0)
  obtain ⟨hb', hc'⟩ := dyadicIntervalGrid_endpoints hk (J 1)
  obtain ⟨ha', hc''⟩ := dyadicIntervalGrid_endpoints hk (J 2)
  have hleft : (g 1).val.1 = b := by exact_mod_cast hb'.symm.trans hb
  have hparentLeft : (g 2).val.1 = a := by exact_mod_cast ha'.symm.trans ha
  have hparentRight : (g 2).val.2 = c := by exact_mod_cast hc''.symm.trans hc'
  have hbc : b < c := hleft ▸ (g 1).property
  let G : Fin 3 → ContinuumGridInterval :=
    ![⟨(a, b), (g 0).property⟩, ⟨(b, c), hbc⟩, ⟨(a, c), (g 0).property.trans hbc⟩]
  have hg : g = G := by
    funext i
    fin_cases i
    · rfl
    · exact Subtype.ext (Prod.ext hleft rfl)
    · exact Subtype.ext (Prod.ext hparentLeft hparentRight)
  -- Pull the measurable conull event back along the joint readout.
  obtain ⟨S, hS, hgrid, hmax⟩ := actualGridField_metric σ hc k a b c (g 0).property hbc
  have hX : Measurable (fun (f : DyadicLandscape) i => f (I i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hY : Measurable (fun ω i => continuumGridField airySheetRealSeamComposition ω (G i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (G i)).comp
      (measurable_continuumGridField _ measurable_airySheetRealSeamComposition)
  have hjoint := dyadic_projectiveLimit_joint_readout σ hc P.toMeasure hP I k hk
  change _ = (Measure.infinitePi _).map
    (fun ω i => continuumGridField airySheetRealSeamComposition ω (g i)) at hjoint
  rw [hg] at hjoint
  have hgood : ∀ᵐ f ∂P.toMeasure, (fun i => f (I i)) ∈ S := by
    apply (ae_map_iff (μ := P.toMeasure) (p := fun u => u ∈ S) hX.aemeasurable hS).1
    rw [hjoint]
    exact (ae_map_iff (p := fun u => u ∈ S) hY.aemeasurable hS).2 hgrid
  filter_upwards [hgood] with f hf
  exact hmax _ hf

/-- The extension of the finite dyadic laws satisfies the three landscape clauses
in DOV Lemma 10.2 (`L:landscape-S`). -/
theorem isDyadicLandscapeLaw_of_projectiveLimit (σ : ProbabilityMeasure Sheet)
    (hc : IsDyadicSheetCompositionLaw σ) (P : ProbabilityMeasure DyadicLandscape)
    (hP : IsProjectiveLimit P.toMeasure (dyadicIntervalFamilyLaw σ)) :
    IsDyadicLandscapeLaw σ P := by
  refine ⟨projectiveLimit_marginal σ hc P hP, projectiveLimit_indep σ hc P hP, ?_⟩
  -- Intersect only over the dyadic times. Each triple already controls all real endpoints.
  let : Countable DyadicClock := countable_dyadicClock
  have hmetric : ∀ᵐ f ∂P.toMeasure, ∀ (t r s : DyadicClock) (htr : t.val < r.val) (hrs : r.val <
      s.val),
      AttainedSheet (f ⟨(t, r), htr⟩, f ⟨(r, s), hrs⟩) (f ⟨(t, s), htr.trans hrs⟩) := by
    exact ae_all_iff.2 fun t => ae_all_iff.2 fun r => ae_all_iff.2 fun s =>
      ae_all_iff.2 fun htr => ae_all_iff.2 fun hrs =>
        projectiveLimit_metric_triple σ hc P hP t r s htr hrs
  filter_upwards [hmetric] with f hf
  intro t r s x y htr hrs
  exact hf t r s htr hrs x y

private noncomputable def gridClock (k : ℕ) (a : ℤ) : DyadicClock :=
  ⟨(a : ℝ) / (2 : ℝ)^k, ⟨k, a, by field_simp⟩⟩

private theorem gridClock_strictMono (k : ℕ) :
    StrictMono (fun a : ℤ => (gridClock k a).val) := by
  intro a b hab
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr hab) (by positivity)

private noncomputable def gridDyadic (k : ℕ) (p : ContinuumGridInterval) : DyadicInterval :=
  ⟨(gridClock k p.val.1, gridClock k p.val.2), gridClock_strictMono k p.property⟩

private noncomputable def gridAdjacent (k : ℕ) (a : ℤ) : DyadicInterval :=
  gridDyadic k ⟨(a, a + 1), by omega⟩

private theorem gridDyadic_readout {F : Finset DyadicInterval} {k : ℕ}
    (h : IsDyadicIntervalLevel F k) (I : F) : gridDyadic k (dyadicIntervalGrid h I) = I.val := by
  obtain ⟨ha, hb⟩ := dyadicIntervalGrid_endpoints h I
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext <;> apply (div_eq_iff (by positivity : (2 : ℝ)^k ≠ 0)).2
  · rw [mul_comm]
    exact ha.symm
  · rw [mul_comm]
    exact hb.symm

private theorem adjacent_duration (k : ℕ) (a : ℤ) :
    (gridAdjacent k a).val.2.val - (gridAdjacent k a).val.1.val = dyadicStep k := by
  change ((a + 1 : ℤ) : ℝ) / (2 : ℝ)^k - (a : ℝ) / (2 : ℝ)^k = _
  rw [dyadicStep, inv_pow, ← sub_div, Int.cast_add, Int.cast_one]
  ring

private theorem dyadicLaw_comp (σ : ProbabilityMeasure Sheet)
    (hc : IsDyadicSheetCompositionLaw σ) (P : ProbabilityMeasure DyadicLandscape)
    (hP : IsDyadicLandscapeLaw σ P)
    (t r s : DyadicClock) (htr : t.val < r.val) (hrs : r.val < s.val) :
    ∀ᵐ f ∂P.toMeasure, f ⟨(t, s), htr.trans hrs⟩ =
      airySheetRealSeamComposition (f ⟨(t, r), htr⟩, f ⟨(r, s), hrs⟩) := by
  let L : DyadicInterval := ⟨(t, r), htr⟩
  let R : DyadicInterval := ⟨(r, s), hrs⟩
  -- The first sheet and remaining block are independent and have their scaled laws.
  have hsep (i j : Fin 2) (hij : i ≠ j) :
      (![L, R] i).val.2.val ≤ (![L, R] j).val.1.val ∨
        (![L, R] j).val.2.val ≤ (![L, R] i).val.1.val := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Or.inl le_rfl
    · exact Or.inr le_rfl
    · exact (hij rfl).elim
  have hind := (hP.2.1 2 ![L, R] hsep).indepFun (i := 0) (j := 1) (by decide)
  have hL : Measurable (fun f : DyadicLandscape => f L) := measurable_pi_apply _
  have hR : Measurable (fun f : DyadicLandscape => f R) := measurable_pi_apply _
  have hpair : P.toMeasure.map (fun f => (f L, f R)) =
      (dyadicScaledSheetLaw σ (r.val - t.val) (sub_pos.mpr htr)).prod
        (dyadicScaledSheetLaw σ (s.val - r.val) (sub_pos.mpr hrs)) :=
    (hind.map_prod_eq_prod_map_map hL.aemeasurable hR.aemeasurable).trans
      (congrArg₂ Measure.prod (hP.1 L) (hP.1 R))
  have hmax : ∀ᵐ f ∂P.toMeasure, AttainedSheet (f L, f R)
      (airySheetRealSeamComposition (f L, f R)) := by
    apply ae_of_ae_map (p := fun q => AttainedSheet q (airySheetRealSeamComposition q))
      (hL.prodMk hR).aemeasurable
    rw [hpair]
    exact (hc _ _ (sub_pos.mpr htr) (sub_pos.mpr hrs)).2
  -- Each maximizer gives one comparison with the other attained output.
  filter_upwards [hP.2.2, hmax] with f hf hmaxf
  apply ContinuousMap.ext
  intro uv
  obtain ⟨hb, z, hz⟩ := hf t r s uv.1 uv.2 htr hrs
  obtain ⟨hb', w, hw⟩ := hmaxf uv.1 uv.2
  exact le_antisymm (hz.symm.trans_le (hb' z)) (hw.symm.trans_le (hb w))

private theorem dyadicLaw_fold (σ : ProbabilityMeasure Sheet) (hc : IsDyadicSheetCompositionLaw σ)
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (k n : ℕ) (a : ℤ) :
    ∀ᵐ f ∂P.toMeasure, f (gridDyadic k ⟨(a, a + (n : ℤ) + 1), by omega⟩) =
      continuumFiniteBlockFold airySheetRealSeamComposition n
        (fun i => f (gridAdjacent k (a + (i.val : ℤ)))) := by
  induction n generalizing a with
  | zero =>
    -- For one edge the fold simply returns the adjacent sheet.
    filter_upwards with f
    simp only [Nat.cast_zero, add_zero, continuumFiniteBlockFold, Fin.val_zero, gridAdjacent]
  | succ n ih =>
    -- Split off the first edge and apply the induction hypothesis to the tail.
    have htr : (gridClock k a).val < (gridClock k (a + 1)).val :=
      gridClock_strictMono k (by omega)
    have hrs : (gridClock k (a + 1)).val < (gridClock k (a + (↑(n + 1) : ℤ) + 1)).val :=
      gridClock_strictMono k (by omega)
    filter_upwards [dyadicLaw_comp σ hc P hP _ _ _ htr hrs, ih (a + 1)] with f hf ht
    have he : a + (↑(n + 1) : ℤ) + 1 = a + 1 + (n : ℤ) + 1 := by omega
    have htail :
        (⟨(gridClock k (a + 1), gridClock k (a + (↑(n + 1) : ℤ) + 1)), hrs⟩ : DyadicInterval) =
          gridDyadic k ⟨(a + 1, a + 1 + (n : ℤ) + 1), by omega⟩ :=
      Subtype.ext (Prod.ext rfl (congrArg (gridClock k) he))
    rw [htail, ht] at hf
    simp only [continuumFiniteBlockFold, Fin.val_zero, Nat.cast_zero, add_zero]
    refine hf.trans (congrArg (fun g => airySheetRealSeamComposition (f (gridAdjacent k a), g)) ?_)
    apply congrArg (continuumFiniteBlockFold airySheetRealSeamComposition n)
    funext i
    exact congrArg (fun j => f (gridAdjacent k j)) (by simp only [Fin.val_succ]; omega)

private theorem grid_seams_end (p : ContinuumGridInterval) :
    p.val.1 + (continuumGridSeams p : ℤ) + 1 = p.val.2 := by
  have hlen := continuumGridSeams_add_one p
  have hp := p.property
  omega

private theorem dyadicLaw_gridField (σ : ProbabilityMeasure Sheet)
    (hc : IsDyadicSheetCompositionLaw σ) (P : ProbabilityMeasure DyadicLandscape)
    (hP : IsDyadicLandscapeLaw σ P) (k : ℕ) (p : ContinuumGridInterval) :
    ∀ᵐ f ∂P.toMeasure, f (gridDyadic k p) =
      continuumGridField airySheetRealSeamComposition (fun a => f (gridAdjacent k a)) p := by
  have he : (⟨(p.val.1, p.val.1 + (continuumGridSeams p : ℤ) + 1), by omega⟩ :
      ContinuumGridInterval) = p := Subtype.ext (Prod.ext rfl (grid_seams_end p))
  filter_upwards [dyadicLaw_fold σ hc P hP k (continuumGridSeams p) p.val.1] with f hf
  rw [he] at hf
  exact hf

private theorem dyadicLaw_adjacent_joint (σ : ProbabilityMeasure Sheet)
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (k N : ℕ) (lo : ℤ) :
    P.toMeasure.map (fun f (i : Fin N) => f (gridAdjacent k (lo + (i.val : ℤ)))) =
      Measure.infinitePi (fun _ : Fin N => dyadicScaledSheetLaw σ (dyadicStep k) (dyadicStep_pos k))
        := by
  let I (i : Fin N) := gridAdjacent k (lo + (i.val : ℤ))
  -- Distinct unit grid intervals have disjoint interiors, even when they touch.
  have hsep (i j : Fin N) (hij : i ≠ j) :
      (I i).val.2.val ≤ (I j).val.1.val ∨ (I j).val.2.val ≤ (I i).val.1.val := by
    rcases lt_or_gt_of_ne hij with h | h
    · left
      apply (gridClock_strictMono k).monotone
      have hh : i.val < j.val := h
      change lo + (i.val : ℤ) + 1 ≤ lo + (j.val : ℤ)
      omega
    · right
      apply (gridClock_strictMono k).monotone
      have hh : j.val < i.val := h
      change lo + (j.val : ℤ) + 1 ≤ lo + (i.val : ℤ)
      omega
  -- Clauses I and II give the joint product at the common mesh duration.
  refine ((hP.2.1 N I hsep).map_fun_eq_infinitePi_map (fun i => measurable_pi_apply (I i))).trans ?_
  apply congrArg Measure.infinitePi
  funext i
  refine (hP.1 (I i)).trans ?_
  exact scaledSheet_congr σ _ _ (adjacent_duration k (lo + (i.val : ℤ)))

/-- In DOV Lemma 10.2 (`L:landscape-S`), every law satisfying the three clauses
has the prescribed finite marginals. They are joint readouts of adjacent sheets. -/
theorem isProjectiveLimit_of_isDyadicLandscapeLaw (σ : ProbabilityMeasure Sheet)
    (hc : IsDyadicSheetCompositionLaw σ) (P : ProbabilityMeasure DyadicLandscape)
    (hP : IsDyadicLandscapeLaw σ P) :
    IsProjectiveLimit P.toMeasure (dyadicIntervalFamilyLaw σ) := by
  classical
  intro F
  obtain rfl | hF := F.eq_empty_or_nonempty
  · -- The empty coordinate space is a singleton and both laws have mass one.
    let : IsProbabilityMeasure (dyadicIntervalFamilyLaw σ ∅) :=
      dyadicIntervalFamilyLaw_probability σ ∅
    ext S hS
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    · rw [Subsingleton.eq_univ_of_nonempty h,
        Measure.map_apply (Finset.measurable_restrict _) MeasurableSet.univ, Set.preimage_univ,
        measure_univ, measure_univ]
  obtain ⟨k, hk⟩ := exists_dyadicIntervalLevel F
  let g := dyadicIntervalGrid hk
  have hU : (Finset.univ : Finset F).Nonempty := by
    obtain ⟨I, hI⟩ := hF
    exact ⟨⟨I, hI⟩, Finset.mem_univ _⟩
  -- The first and last grid endpoints determine the common integer window.
  let lo := Finset.univ.inf' hU (fun I => (g I).val.1)
  let hi := Finset.univ.sup' hU (fun I => (g I).val.2)
  have hlo (I : F) : lo ≤ (g I).val.1 :=
    Finset.inf'_le (fun j : F => (g j).val.1) (Finset.mem_univ I)
  have hhi (I : F) : (g I).val.2 ≤ hi :=
    Finset.le_sup' (fun j : F => (g j).val.2) (Finset.mem_univ I)
  let N := (hi - lo).toNat
  let slot (I : F) (i : Fin (continuumGridSeams (g I) + 1)) : Fin N :=
    ⟨((g I).val.1 + (i.val : ℤ) - lo).toNat, by
      have he := grid_seams_end (g I)
      have h := i.isLt
      have hl := hlo I
      have hr := hhi I
      dsimp [N]
      omega⟩
  have hslot (I : F) (i : Fin (continuumGridSeams (g I) + 1)) :
      lo + ((slot I i).val : ℤ) = (g I).val.1 + (i.val : ℤ) := by
    have hl := hlo I
    dsimp [slot]
    omega
  let read (u : Fin N → Sheet) (I : F) :=
    continuumFiniteBlockFold airySheetRealSeamComposition (continuumGridSeams (g I))
      (fun i => u (slot I i))
  have hread : Measurable read := Measurable.of_eval fun I =>
    (measurable_continuumFiniteBlockFold _ measurable_airySheetRealSeamComposition _).comp
      (Measurable.of_eval fun _ => measurable_pi_apply _)
  let A (f : DyadicLandscape) (i : Fin N) := f (gridAdjacent k (lo + (i.val : ℤ)))
  let B (ω : ℤ → Sheet) (i : Fin N) := ω (lo + (i.val : ℤ))
  have hA : Measurable A := Measurable.of_eval fun _ => measurable_pi_apply _
  have hB : Measurable B := Measurable.of_eval fun _ => measurable_pi_apply _
  -- Every selected interval is attained by the fold of its sublist of adjacent sheets.
  have hrec : F.restrict =ᵐ[P.toMeasure] read ∘ A := by
    have hfold := ae_all_iff.2 fun I : F => dyadicLaw_gridField σ hc P hP k (g I)
    filter_upwards [hfold] with f hf
    funext I
    have he := hf I
    rw [gridDyadic_readout hk I] at he
    refine he.trans (congrArg (continuumFiniteBlockFold airySheetRealSeamComposition
      (continuumGridSeams (g I))) ?_)
    funext i
    exact congrArg (fun a => f (gridAdjacent k a)) (hslot I i).symm
  have hgrid : read ∘ B = fun ω I => continuumGridField airySheetRealSeamComposition ω (g I) := by
    funext ω I
    apply congrArg (continuumFiniteBlockFold airySheetRealSeamComposition (continuumGridSeams (g
      I)))
    funext i
    exact congrArg ω (hslot I i)
  -- The candidate and the fixed grid have the same product law on the one window.
  let ν := dyadicScaledSheetLaw σ (dyadicStep k) (dyadicStep_pos k)
  let : IsProbabilityMeasure ν := scaledSheet_probability σ _ _
  have hlabel : Function.Injective (fun i : Fin N => lo + (i.val : ℤ)) := by
    intro i j hij
    apply Fin.ext
    have he : (i.val : ℤ) = (j.val : ℤ) := add_left_cancel hij
    exact_mod_cast he
  have hprod : (Measure.infinitePi fun _ : ℤ => ν).map B = Measure.infinitePi (fun _ : Fin N => ν)
    :=
    Measure.map_infinitePi_infinitePi_of_inj hlabel
  have hpush := congrArg (Measure.map read) ((dyadicLaw_adjacent_joint σ P hP k N lo).trans
    hprod.symm)
  rw [Measure.map_map hread hA, Measure.map_map hread hB, hgrid] at hpush
  rw [dyadicIntervalFamilyLaw_readout σ hc F k hk]
  exact (Measure.map_congr hrec).trans hpush

/-- DOV Lemma 10.2 (`L:landscape-S`), with the whole-sheet law of Proposition 9.2
as input. There is a unique probability law satisfying the dyadic landscape clauses. -/
theorem existsUnique_dyadicLandscapeLaw (σ : ProbabilityMeasure Sheet)
    (hc : IsDyadicSheetCompositionLaw σ) : ∃! P : ProbabilityMeasure DyadicLandscape,
    IsDyadicLandscapeLaw σ P := by
  obtain ⟨μ, ⟨hprob, hμ⟩, huniq⟩ := existsUnique_dyadicIntervalFamily_projectiveLimit σ hc
  let P : ProbabilityMeasure DyadicLandscape := ⟨μ, hprob⟩
  refine ⟨P, isDyadicLandscapeLaw_of_projectiveLimit σ hc P hμ, ?_⟩
  intro Q hQ
  -- Equality of every finite marginal identifies the measures by projective uniqueness.
  apply ProbabilityMeasure.toMeasure_injective
  exact huniq Q.toMeasure ⟨inferInstance, isProjectiveLimit_of_isDyadicLandscapeLaw σ hc Q hQ⟩

end PathLaws.DL
