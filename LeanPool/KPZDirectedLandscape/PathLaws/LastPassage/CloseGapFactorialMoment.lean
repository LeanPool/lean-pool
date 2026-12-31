/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryCloseGapMatching
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryCloseGapMeanValue
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryCloseGapRegionVolume
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Close gap factorial moment -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PathLaws.DL

/-- Sorted coordinates of a finite simple configuration in a compact interval,
for Dauvergne–Virág Proposition 5.4. -/
def IntervalConfiguration (a b : ℝ) :=
  Σ m : ℕ, {x : Fin m → ℝ // StrictMono x ∧ ∀ i, x i ∈ Icc a b}

instance {a b : ℝ} : MeasurableSpace (IntervalConfiguration a b) :=
  inferInstanceAs (MeasurableSpace (Σ m : ℕ,
    {x : Fin m → ℝ // StrictMono x ∧ ∀ i, x i ∈ Icc a b}))

/-- The ordered close-pair count in sorted coordinates, as in
Dauvergne–Virág Lemma 5.5. -/
noncomputable def coordinateClosePairs {m : ℕ} (x : Fin m → ℝ) (δ : ℝ) (n : ℕ) : ℕ :=
  ∑ e : (Fin 2 × Fin n) ↪ Fin m,
    if ∀ j, |x (e (0, j)) - x (e (1, j))| ≤ δ then 1 else 0

/-- The jammed-point count in sorted coordinates, as in Dauvergne–Virág
Lemma 5.5. -/
noncomputable def coordinateJammed {m : ℕ} (x : Fin m → ℝ) (δ : ℝ) : ℕ :=
  ∑ i : Fin m, if ∃ j, j ≠ i ∧ |x i - x j| ≤ δ then 1 else 0

/-- The coordinate representation of the jammed-point count is measurable on every fixed-size
stratum
(Dauvergne–Virág Lemma 5.5). -/
theorem measurable_coordinateJammed {m : ℕ} (δ : ℝ) :
    Measurable (fun x : Fin m → ℝ => coordinateJammed x δ) := by
  classical
  -- A point is jammed precisely on a finite union of close-neighbour events.
  unfold coordinateJammed
  apply Finset.measurable_sum
  intro i _
  apply Measurable.ite
  · simpa only [Set.ofPred_exists, Set.ofPred_and, Function.comp_apply, Pi.sub_apply] using
    MeasurableSet.iUnion fun j => (by by_cases h : j ≠ i <;> simp [h] : MeasurableSet {x : Fin m
    → ℝ | j ≠ i}).inter
      (measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply (X := fun _ : Fin m
        => ℝ) i).sub (measurable_pi_apply (X := fun _ : Fin m => ℝ) j)))
        measurable_const)
  · exact measurable_const
  · exact measurable_const

/-- On the sigma carrier, the coordinate representation of the jammed-point count is measurable in
the sorted
coordinates of each stratum (Dauvergne–Virág Lemma 5.5). -/
theorem measurable_configurationJammed {a b : ℝ} (δ : ℝ) :
    Measurable (fun c : IntervalConfiguration a b => coordinateJammed c.2.val δ) := by
  -- Test measurability separately on every size stratum.
  unfold IntervalConfiguration
  intro s hs
  change MeasurableSet[⨅ m, MeasurableSpace.map (Sigma.mk m) _] _
  rw [MeasurableSpace.measurableSet_iInf]
  intro m
  exact ((measurable_coordinateJammed δ).comp measurable_subtypeVal) hs

/-- The indicator sum counts the corresponding subtype of embeddings
(Dauvergne–Virág Lemma 5.5). -/
theorem coordinateClosePairs_eq_card {m : ℕ} (x : Fin m → ℝ) (δ : ℝ) (n : ℕ) :
    coordinateClosePairs x δ n =
      Fintype.card {e : (Fin 2 × Fin n) ↪ Fin m //
        ∀ j, |x (e (0, j)) - x (e (1, j))| ≤ δ} := by
  classical
  -- The sum of the indicators is the cardinality of the filtered universe.
  simp [coordinateClosePairs, Fintype.card_subtype]

-- An injective coordinate map identifies ranks with its finite set of values.
private noncomputable def coordinateEquiv {m : ℕ} (x : Fin m → ℝ)
    (hx : Function.Injective x) : Fin m ≃ ↥(Finset.univ.image x) :=
  (Equiv.ofInjective x hx).trans (Equiv.subtypeEquivRight (fun y => by
    simp only [Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]))

/-- Sorted injective coordinates represent exactly the close-pair embeddings
into their finite set of values (Dauvergne–Virág Lemma 5.5). -/
theorem coordinateClosePairs_eq_finset_card {m : ℕ} (x : Fin m → ℝ)
    (hx : Function.Injective x) (δ : ℝ) (n : ℕ) :
    coordinateClosePairs x δ n =
      Fintype.card {e : (Fin 2 × Fin n) ↪ ↥(Finset.univ.image x) //
        ∀ j, |(e (0, j) : ℝ) - (e (1, j) : ℝ)| ≤ δ} := by
  classical
  -- The coordinates are a bijection from ranks to the finite set of points.
  let E := coordinateEquiv x hx
  -- Transport each tuple through that bijection, preserving all gap tests.
  rw [coordinateClosePairs_eq_card]
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv (Equiv.embeddingCongr (Equiv.refl _) E)
  intro e
  rfl

/-- The coordinate jammed count equals the jammed finite-set cardinality
(Dauvergne–Virág Lemma 5.5). -/
theorem coordinateJammed_eq_finset_card {m : ℕ} (x : Fin m → ℝ)
    (hx : Function.Injective x) (δ : ℝ) :
    coordinateJammed x δ = (jammedPoints (Finset.univ.image x) δ).card := by
  classical
  -- Filter the rank set by the finite close-neighbour condition.
  let p : Fin m → Prop := fun i => ∃ j, j ≠ i ∧ |x i - x j| ≤ δ
  have hc : coordinateJammed x δ = Fintype.card {i // p i} := by
    simp [coordinateJammed, Fintype.card_subtype, p]
  rw [hc, ← Fintype.card_coe]
  -- The rank-to-point bijection preserves the close-neighbour condition.
  let E := coordinateEquiv x hx
  let F : {y : ↥(Finset.univ.image x) // (y : ℝ) ∈ jammedPoints (Finset.univ.image x) δ} ≃
      ↥(jammedPoints (Finset.univ.image x) δ) :=
    ⟨fun y => ⟨y.val, y.property⟩,
      fun y => ⟨⟨y.val, (Finset.mem_filter.mp y.property).1⟩, y.property⟩,
      by intro y; rfl, by intro y; rfl⟩
  apply Fintype.card_congr ((Equiv.subtypeEquiv E ?_).trans F)
  intro i
  change (∃ j, j ≠ i ∧ |x i - x j| ≤ δ) ↔
    x i ∈ jammedPoints (Finset.univ.image x) δ
  simp only [jammedPoints, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hji, hj⟩
    exact ⟨⟨i, rfl⟩, x j, ⟨j, rfl⟩, fun h => hji (hx h), hj⟩
  · rintro ⟨_, y, ⟨j, rfl⟩, hji, hj⟩
    exact ⟨j, fun h => hji (congrArg x h), hj⟩

/-- The coordinate counts satisfy the finite matching bound of
Dauvergne–Virág Lemma 5.5. -/
theorem coordinateClosePairs_card_ge {m : ℕ} (x : Fin m → ℝ)
    (hx : Function.Injective x) (δ : ℝ) (n : ℕ) :
    (coordinateJammed x δ / 3).choose n * n.factorial * 2 ^ n ≤
      coordinateClosePairs x δ n := by
  -- Identify both coordinate counts with the accepted finite-set counts.
  rw [coordinateJammed_eq_finset_card x hx, coordinateClosePairs_eq_finset_card x hx]
  exact closePairTuples_card_ge (Finset.univ.image x) δ n

/-- The factorial sum of a nonnegative test over distinct coordinate tuples,
as in the correlation formula of Dauvergne–Virág Proposition 5.4. -/
noncomputable def coordinateFactorialSum {m n : ℕ} (x : Fin m → ℝ)
    (f : (Fin 2 × Fin n → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ e : (Fin 2 × Fin n) ↪ Fin m, f (fun i => x (e i))

/-- The literal close-pair region is measurable, as required for the
factorial correlation formula in Dauvergne–Virág Proposition 5.4. -/
theorem measurableSet_coordinateClosePairRegion (n : ℕ) (a b δ : ℝ) :
    MeasurableSet {z : Fin 2 × Fin n → ℝ | ∀ j, z (0, j) ∈ Icc a b ∧
      z (1, j) ∈ Icc a b ∧ |z (0, j) - z (1, j)| ≤ δ} := by
  -- Intersect the coordinate interval conditions and the closed gap tests.
  simp only [Set.ofPred_forall, Set.ofPred_and]
  apply MeasurableSet.iInter
  intro j
  have h₀ : MeasurableSet {z : Fin 2 × Fin n → ℝ | z (0, j) ∈ Icc a b} :=
    measurableSet_Icc.preimage (measurable_pi_apply (0, j))
  have h₁ : MeasurableSet {z : Fin 2 × Fin n → ℝ | z (1, j) ∈ Icc a b} :=
    measurableSet_Icc.preimage (measurable_pi_apply (1, j))
  exact h₀.inter (h₁.inter (by
    simpa only [Function.comp_apply, Pi.sub_apply] using
      measurableSet_le (continuous_abs.measurable.comp
        ((measurable_pi_apply (0, j)).sub (measurable_pi_apply (1, j))))
        measurable_const))

/-- For coordinates in the interval, the literal close-pair test gives the
ordered count from Dauvergne–Virág Proposition 5.4. -/
theorem coordinateFactorialSum_closePairs {m n : ℕ} {a b δ : ℝ}
    (x : Fin m → ℝ) (hx : ∀ i, x i ∈ Icc a b) :
    coordinateFactorialSum (n := n) x (fun z => if ∀ j, z (0, j) ∈ Icc a b ∧
      z (1, j) ∈ Icc a b ∧ |z (0, j) - z (1, j)| ≤ δ then 1 else 0) =
      (coordinateClosePairs x δ n : ℝ≥0∞) := by
  classical
  -- Every selected coordinate is in the interval, leaving exactly the gap tests.
  simp only [coordinateFactorialSum, coordinateClosePairs, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  simp only [hx, true_and]

/-- The empty ordered tuple contributes one to the factorial count, as in the
empty-product convention of Dauvergne–Virág Proposition 5.4. -/
theorem coordinateClosePairs_zero {m : ℕ} (x : Fin m → ℝ) (δ : ℝ) :
    coordinateClosePairs x δ 0 = 1 := by
  classical
  -- There is exactly one embedding from the empty index type.
  rw [coordinateClosePairs_eq_card]
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨Function.Embedding.ofIsEmpty, fun j => Fin.elim0 j⟩, ?_⟩
  intro e
  apply Subtype.ext
  exact DFunLike.ext _ _ isEmptyElim

/-- The ordered distinct-tuple sum in the correlation formula of
Dauvergne–Virág Proposition 5.4 has a measurable coordinate representation for every measurable
test. -/
theorem measurable_coordinateFactorialSum {a c : ℝ} {n : ℕ}
    {f : (Fin 2 × Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun s : IntervalConfiguration a c => coordinateFactorialSum s.2.val f) := by
  classical
  -- On each size stratum, sum the test over the finitely many coordinate selections.
  unfold IntervalConfiguration
  intro t ht
  change MeasurableSet[⨅ m, MeasurableSpace.map (Sigma.mk m) _] _
  rw [MeasurableSpace.measurableSet_iInf]
  intro m
  have hm : Measurable (fun x : Fin m → ℝ => coordinateFactorialSum x f) := by
    unfold coordinateFactorialSum
    apply Finset.measurable_sum
    intro e _
    exact hf.comp (Measurable.of_eval fun i => measurable_pi_apply (e i))
  exact (hm.comp measurable_subtypeVal) ht

/-- Lebesgue measure on ordered pairs in the interval, in the paired coordinates
of Dauvergne–Virág Proposition 5.4. -/
noncomputable def intervalPairVolume (n : ℕ) (a c : ℝ) :
    Measure (Fin n → ℝ × ℝ) :=
  (Measure.pi fun _ : Fin n => (volume : Measure ℝ).prod volume).restrict
    {p | ∀ j, (p j).1 ∈ Icc a c ∧ (p j).2 ∈ Icc a c}

/-- The determinantal factorial correlation law at order (2n) in
Dauvergne–Virág Proposition 5.4, citing Remark 1.2.3 and Definition 4.2.1
of reference [25]. The determinant is almost everywhere measurable and
nonnegative as a density for the ordered distinct-tuple sum. -/
def HasDeterminantalFactorialCorrelation {a c : ℝ}
    (μ : Measure (IntervalConfiguration a c)) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ,
    let ν := intervalPairVolume n a c
    let D := fun p : Fin n → ℝ × ℝ =>
      (pairedKernelMatrix (fun j => (p j).1) (fun j => (p j).2) K).det
    AEMeasurable D ν ∧ (0 ≤ᵐ[ν] D) ∧
      ∀ f : (Fin 2 × Fin n → ℝ) → ℝ≥0∞, Measurable f →
        (∫⁻ s, coordinateFactorialSum s.2.val f ∂μ) =
          ∫⁻ p, f (fun i => if i.1 = 0 then (p i.2).1 else (p i.2).2) *
            ENNReal.ofReal (D p) ∂ν

/-- The factorial-moment bound for finite determinantal configurations in
Dauvergne–Virág Proposition 5.4, using the paired determinant estimate and
the finite matching bound of Lemma 5.5. -/
theorem close_gap_factorial_moment {a c b δ : ℝ} {K K₁ K₂ K₁₂ : ℝ → ℝ → ℝ}
    (μ : Measure (IntervalConfiguration a c))
    (n : ℕ) (hac : a ≤ c) (hb : 0 < b) (hδ : 0 < δ)
    (hcorr : HasDeterminantalFactorialCorrelation μ K)
    (hK : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c, |K u v| ≤ b)
    (h₁ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c,
      HasDerivWithinAt (fun t => K t v) (K₁ u v) (Icc a c) u)
    (h₂ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c,
      HasDerivWithinAt (fun t => K u t) (K₂ u v) (Icc a c) v)
    (h₁₂ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c,
      HasDerivWithinAt (fun t => K₁ u t) (K₁₂ u v) (Icc a c) v)
    (hb₁ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c, |K₁ u v| ≤ b ^ 2)
    (hb₂ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c, |K₂ u v| ≤ b ^ 2)
    (hb₁₂ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c, |K₁₂ u v| ≤ b ^ 3) :
    Integrable (fun s => (((coordinateJammed s.2.val δ / 3).choose n * n.factorial : ℕ) : ℝ)) μ ∧
      (∫ s, (((coordinateJammed s.2.val δ / 3).choose n * n.factorial : ℕ) : ℝ) ∂μ) ≤
        (2 * n * b^4 * δ^3 * (c - a)) ^ n := by
  classical
  let ρ : Measure (Fin n → ℝ × ℝ) :=
    Measure.pi fun _ : Fin n => (volume : Measure ℝ).prod volume
  let I : Set (Fin n → ℝ × ℝ) := {p | ∀ j, (p j).1 ∈ Icc a c ∧ (p j).2 ∈ Icc a c}
  let S : Set (Fin n → ℝ × ℝ) :=
    {p | ∀ j, (p j).1 ∈ Icc a c ∧ (p j).2 ∈ Icc a c ∧ |(p j).1 - (p j).2| ≤ δ}
  let flatRegion : Set (Fin 2 × Fin n → ℝ) :=
    {z | ∀ j, z (0, j) ∈ Icc a c ∧ z (1, j) ∈ Icc a c ∧ |z (0, j) - z (1, j)| ≤ δ}
  let q : (Fin n → ℝ × ℝ) → (Fin 2 × Fin n → ℝ) :=
    fun p i => if i.1 = 0 then (p i.2).1 else (p i.2).2
  let D : (Fin n → ℝ × ℝ) → ℝ := fun p =>
    (pairedKernelMatrix (fun j => (p j).1) (fun j => (p j).2) K).det
  let orderedCount : IntervalConfiguration a c → ℕ := fun s => coordinateClosePairs s.2.val δ n
  let F : IntervalConfiguration a c → ℕ :=
    fun s => (coordinateJammed s.2.val δ / 3).choose n * n.factorial
  -- Use the literal region indicator in the factorial correlation identity.
  have hflatRegion : MeasurableSet flatRegion := measurableSet_coordinateClosePairRegion n a c δ
  have hq : Measurable q := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i.1 = 0
    · simpa [q, hi, Function.comp_def] using measurable_fst.comp (measurable_pi_apply i.2 :
        Measurable (fun p : Fin n → ℝ × ℝ => p i.2))
    · simpa [q, hi, Function.comp_def] using measurable_snd.comp (measurable_pi_apply i.2 :
        Measurable (fun p : Fin n → ℝ × ℝ => p i.2))
  have hpre : q ⁻¹' flatRegion = S := by
    ext p
    simp [q, flatRegion, S]
  have hS : MeasurableSet S := hpre ▸ hq hflatRegion
  have hSI : S ⊆ I := fun _ hp j => ⟨(hp j).1, (hp j).2.1⟩
  have htest : (fun s : IntervalConfiguration a c =>
      coordinateFactorialSum s.2.val (flatRegion.indicator fun _ => (1 : ℝ≥0∞))) =
      fun s => (orderedCount s : ℝ≥0∞) := by
    funext s
    rw [show flatRegion.indicator (fun _ => (1 : ℝ≥0∞)) = (fun z => if z ∈ flatRegion then 1 else 0)
      by
      funext z
      by_cases hz : z ∈ flatRegion <;> simp [hz]]
    simpa only [flatRegion, Set.mem_ofPred_eq, orderedCount] using
      (coordinateFactorialSum_closePairs (n := n) (δ := δ) s.2.val s.2.property.2)
  have hright : (fun p => flatRegion.indicator (fun _ => (1 : ℝ≥0∞)) (q p) *
      ENNReal.ofReal (D p)) = S.indicator (fun p => ENNReal.ofReal (D p)) := by
    funext p
    have hp : q p ∈ flatRegion ↔ p ∈ S := Set.ext_iff.mp hpre p
    by_cases hs : p ∈ S <;> simp [hp, hs]
  -- This is the nonnegative-integral form of the paper's expectation identity.
  have hlaw : (∫⁻ s, (orderedCount s : ℝ≥0∞) ∂μ) =
      ∫⁻ p in S, ENNReal.ofReal (D p) ∂ρ := by
    have h := (hcorr n).2.2 (flatRegion.indicator fun _ => (1 : ℝ≥0∞))
      (measurable_const.indicator hflatRegion)
    change (∫⁻ s, coordinateFactorialSum s.2.val
      (flatRegion.indicator fun _ => (1 : ℝ≥0∞)) ∂μ) =
      ∫⁻ p, flatRegion.indicator (fun _ => (1 : ℝ≥0∞)) (q p) *
        ENNReal.ofReal (D p) ∂ρ.restrict I at h
    rwa [htest, hright, lintegral_indicator hS, Measure.restrict_restrict hS,
      Set.inter_eq_left.mpr hSI] at h
  -- Bound the absolute determinant pointwise on the close-pair region.
  let A : ℝ := (2 * n * b^4 * δ^2) ^ n
  let B : ℝ := (2 * n * b^4 * δ^3 * (c - a)) ^ n
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hdet (p : Fin n → ℝ × ℝ) (hp : p ∈ S) : |D p| ≤ A := by
    have h := paired_close_gap_kernel_det_bound hb hδ
      (fun j => (hp j).1) (fun j => (hp j).2.1) (fun j => (hp j).2.2)
      hK h₁ h₂ h₁₂ hb₁ hb₂ hb₁₂
    convert h using 1
    dsimp [A]
    rw [pow_mul, pow_mul, ← mul_pow, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
    congr 1
    ring
  -- Integrate the constant absolute majorant using the accepted volume estimate.
  have habs : (∫⁻ p in S, ENNReal.ofReal |D p| ∂ρ) ≤ ENNReal.ofReal (2 ^ n * B) := by
    calc
      _ ≤ ∫⁻ _ in S, ENNReal.ofReal A ∂ρ :=
        lintegral_mono_ae ((ae_restrict_mem hS).mono fun p hp => ENNReal.ofReal_le_ofReal (hdet p
          hp))
      _ = ENNReal.ofReal A * ρ S := by simp [lintegral_const]
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal ((2 * δ * (c - a)) ^ n) :=
        mul_le_mul_of_nonneg_left (close_pair_region_volume_le n hac hδ.le) bot_le
      _ = ENNReal.ofReal (2 ^ n * B) := by
        rw [← ENNReal.ofReal_mul hA]
        congr 1
        dsimp [A, B]
        rw [← mul_pow, ← mul_pow]
        ring
  -- Transfer the finite determinant integral to the ordered tuple count.
  have hN : (∫⁻ s, (orderedCount s : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (2 ^ n * B) := by
    rw [hlaw]
    exact (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (le_abs_self _)).trans habs
  -- Integrate the finite matching lower bound.
  have hFN (s : IntervalConfiguration a c) : F s * 2 ^ n ≤ orderedCount s :=
    coordinateClosePairs_card_ge _ s.2.property.1.injective δ n
  have hscale : (2 : ℝ≥0∞) ^ n * (∫⁻ s, (F s : ℝ≥0∞) ∂μ) ≤
      (2 : ℝ≥0∞) ^ n * ENNReal.ofReal B := by
    have hpow : ENNReal.ofReal ((2 : ℝ) ^ n) = (2 : ℝ≥0∞) ^ n := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [← lintegral_const_mul' _ _ (by simp), ← hpow, ← ENNReal.ofReal_mul (by positivity), hpow]
    exact (lintegral_mono fun s => by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
        (Nat.cast_le.mpr (hFN s) : ((F s * 2 ^ n : ℕ) : ℝ≥0∞) ≤ orderedCount s)).trans hN
  -- Cancel the positive finite matching factor, including its value one at n = 0.
  have hF : (∫⁻ s, (F s : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal B := by
    exact (ENNReal.mul_le_mul_iff_right (by positivity) (by simp)).mp hscale
  -- Finiteness of the measurable count gives a Bochner expectation.
  have hm : Measurable (fun s => (F s : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (((k / 3).choose n * n.factorial : ℕ) : ℝ))).comp
      (measurable_configurationJammed δ)
  have hint : Integrable (fun s => (F s : ℝ)) μ := by
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simpa only [Real.norm_eq_abs, Nat.abs_cast, ENNReal.ofReal_natCast] using
      hF.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  change (∫ s, (F s : ℝ) ∂μ) ≤ B
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)
    hm.aestronglyMeasurable]
  simpa only [ENNReal.ofReal_natCast, ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hF

end PathLaws.DL
