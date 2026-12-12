/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call40ConditionalTupleCandidate
public import LeanPool.C173.C173NativeHarmonicClockEnvelope
public import LeanPool.C173.C173NativeHarmonicSpatialMoments
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform actual conditional path-label moments, without a random supremum -/
@[expose] public section
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

noncomputable section
namespace C173.Call44

open C173.Call40 C173.Pathwise
variable {ι : Type} [Fintype ι]

/-- The spatial average of the physical row, not of the observed path. -/
def rowAverage (r : ι → ℝ) : ℝ := (∑ i, r i) / (Fintype.card ι : ℝ)

/-- Translate the original full harmonic path into the actual fixed-y kernel. -/
def shiftedPhysicalPath {H : ℝ} (y : Call34.BrightPath H) (x : StatePath ι H) :
    StatePath ι H :=
  Call34.darkProject x + Call34.brightLift y

private theorem continuous_row (r : ι → ℝ) : Continuous (Call27.linearMode r) := by
  unfold Call27.linearMode
  exact continuous_finsetSum _ (fun i _ ↦ continuous_const.mul (continuous_apply i))

private theorem continuous_darkProjection {H : ℝ} :
    Continuous (Call34.darkProject (ι := ι) (H := H)) := by
  have hLift : Continuous (Call34.brightLift (ι := ι) (H := H)) :=
    ContinuousMap.continuous_postcomp _
  have hObs : Continuous (Call34.observe (ι := ι) (H := H)) :=
    ContinuousMap.continuous_postcomp _
  exact continuous_id.sub (hLift.comp hObs)

/-- Adding the fixed lifted observation to the dark projection is continuous. -/
theorem continuous_shiftedPhysicalPath {H : ℝ} (y : Call34.BrightPath H) :
    Continuous (shiftedPhysicalPath (ι := ι) y) :=
  continuous_darkProjection.add continuous_const

/-- Exact row action on the fixed-y kernel realization, with its original
dark centering and literal bright return. -/
theorem shifted_row_value {H : ℝ} (r : ι → ℝ) (y : Call34.BrightPath H)
    (x : StatePath ι H) (t : Horizon H) :
    Call27.linearMode r (shiftedPhysicalPath y x t) =
      Call27.linearMode (fun i ↦ r i - rowAverage r) (x t) + rowAverage r * y t := by
  change (∑ i, r i * (x t i - (∑ j, x t j)/(Fintype.card ι : ℝ) +
      y t/(Fintype.card ι : ℝ))) =
    (∑ i, (r i - rowAverage r) * x t i) + rowAverage r * y t
  simp only [rowAverage, mul_add, mul_sub, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- A dominating single-state function for any fixed continuous y. No
stochastic supremum over path times is introduced. -/
def shiftedRowGauge {H : ℝ} [CompactSpace (Horizon H)] (r : ι → ℝ)
    (y : Call34.BrightPath H) (z : ι → ℝ) : ℝ :=
  ‖Call27.linearMode (fun i ↦ r i - rowAverage r) z‖ + ‖rowAverage r‖ * ‖y‖

private theorem shifted_row_norm_le {H : ℝ} [CompactSpace (Horizon H)]
    (r : ι → ℝ) (y : Call34.BrightPath H) (x : StatePath ι H) (t : Horizon H) :
    ‖Call27.linearMode r (shiftedPhysicalPath y x t)‖ ≤ shiftedRowGauge r y (x t) := by
  rw [shifted_row_value]
  have hMul : ‖rowAverage r * y t‖ ≤ ‖rowAverage r‖ * ‖y‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (y.norm_coe_le_norm t) (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add le_rfl hMul)

/-- Stationary-marginal bound for the n-th absolute moment under the translated
kernel. The same integral of the one-state gauge bounds every evaluation date. -/
theorem uniform_shifted_row_moment {H : ℝ} [CompactSpace (Horizon H)]
    {Q : Measure (StatePath ι H)} {ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure ν]
    (hEval : ∀ t : Horizon H, HasLaw (fun x ↦ x t) ν Q)
    (r : ι → ℝ) (y : Call34.BrightPath H) (n : ℕ) (hn : n ≠ 0)
    (hMom : ∀ i : ι, MemLp (fun z ↦ z i) n ν) :
    let μ := Q.map (shiftedPhysicalPath y)
    ∀ t : Horizon H,
      Integrable (fun x ↦ ‖Call27.linearMode r (x t)‖^n) μ ∧
      (∫ x, ‖Call27.linearMode r (x t)‖^n ∂μ) ≤
        ∫ z, shiftedRowGauge r y z ^ n ∂ν := by
  dsimp only
  intro t
  let F := fun z : ι → ℝ ↦ shiftedRowGauge r y z ^ n
  let f := fun x : StatePath ι H ↦ ‖Call27.linearMode r (x t)‖^n
  have hGauge : MemLp (shiftedRowGauge r y) n ν := by
    have hrow : MemLp (Call27.linearMode (fun i ↦ r i - rowAverage r)) n ν := by
      exact memLp_finsetSum _ (fun i _ ↦ (hMom i).const_mul _)
    exact hrow.norm.add (memLp_const _)
  have hGnonneg (z : ι → ℝ) : 0 ≤ shiftedRowGauge r y z :=
    add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hF : Integrable F ν := by
    have hEq : (fun z : ι → ℝ ↦ ‖shiftedRowGauge r y z‖^n) = F := by
      funext z
      unfold F
      rw [Real.norm_of_nonneg (hGnonneg z)]
    rw [← hEq]
    exact hGauge.integrable_norm_pow hn
  have hf : Measurable f := ((continuous_row r).measurable.comp
    (ContinuousMap.measurable_eval t)).norm.pow_const n
  have hShift := (continuous_shiftedPhysicalPath (ι := ι) y).measurable
  have hbound (x : StatePath ι H) : f (shiftedPhysicalPath y x) ≤ F (x t) :=
    pow_le_pow_left₀ (norm_nonneg _) (shifted_row_norm_le r y x t) _
  have hfQ : Integrable (f ∘ shiftedPhysicalPath y) Q := by
    apply ((hEval t).integrable_comp hF).mono'
      (hf.comp hShift).aestronglyMeasurable
    filter_upwards with x
    exact (Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)).le.trans (hbound x)
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hShift.aemeasurable).2 hfQ, ?_⟩
  rw [integral_map hShift.aemeasurable hf.aestronglyMeasurable]
  calc
    _ ≤ ∫ x, F (x t) ∂Q :=
      integral_mono hfQ ((hEval t).integrable_comp hF) hbound
    _ = _ := (hEval t).integral_comp hF.aestronglyMeasurable

private theorem continuous_occurrence_product {A L : Type} [TopologicalSpace A]
    (f : L → A → ℝ) (h : ∀ p, Continuous (f p)) (xs : List L) :
    Continuous (fun z ↦ Call29.occurrenceProduct (fun p ↦ f p z) xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons p xs ih => exact (h p).mul ih

/-- Joint path/tuple continuity for the actual physical occurrence product. -/
theorem continuous_action_tuple [DecidableEq ι] {H : ℝ} {c : ℕ} (K : Matrix ι ι ℝ)
    (k : Fin c → VertexKind) (site : Fin c → ι) :
    Continuous (Function.uncurry (actionTupleProduct (H := H) K k site)) := by
  let L := StatePath ι H × (Fin c → Horizon H)
  let leg (p : Fin c × Bool) (z : L) :=
    Call27.linearMode (legRow K (site p.1) p.2) (z.1 (z.2 p.1))
  apply continuous_occurrence_product leg _ (tupleLegs k)
  intro p
  apply (continuous_row _).comp
  exact (continuous_eval : Continuous (fun w : StatePath ι H × Horizon H ↦ w.1 w.2)).comp
    (continuous_fst.prodMk ((continuous_apply p.1).comp continuous_snd))

private theorem occurrence_product_as_finprod {L : Type} (f : L → ℝ) (xs : List L) :
    Call29.occurrenceProduct f xs = ∏ j : Fin xs.length, f (xs.get j) := by
  induction xs with
  | nil => simp [Call29.occurrenceProduct]
  | cons a xs ih =>
    change Call29.occurrenceProduct f (a :: xs) =
      ∏ j : Fin (xs.length + 1), f ((a :: xs).get j)
    rw [Fin.prod_univ_succ]
    simpa only [Call29.occurrenceProduct, List.get_cons_zero, List.get_cons_succ'] using
      congrArg (fun v ↦ f a * v) ih

/-- Deterministic maximal-factor bound on an occurrence product. The index
is position in the list, so repeated labels are not deduplicated. -/
theorem occurrence_abs_pow_le {L : Type} (f : L → ℝ) (xs : List L) (p : ℕ) :
    ‖Call29.occurrenceProduct f xs‖ ^ p ≤
      1 + ∑ j : Fin xs.length, ‖f (xs.get j)‖ ^ (xs.length * p) := by
  by_cases h : xs.length = 0
  · obtain rfl : xs = [] := List.length_eq_zero_iff.mp h
    simp [Call29.occurrenceProduct]
  · let F := fun j : Fin xs.length ↦ ‖f (xs.get j)‖
    let hn : Nonempty (Fin xs.length) := ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
    rw [occurrence_product_as_finprod, norm_prod]
    change (∏ j, F j) ^ p ≤ _
    calc
      _ ≤ (F k ^ xs.length) ^ p := by
        apply pow_le_pow_left₀ (Finset.prod_nonneg (fun j _ ↦ norm_nonneg _))
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (Finset.prod_le_prod₀ (f := F) (g := fun _ ↦ F k) (s := Finset.univ)
            (fun j _ ↦ norm_nonneg (f (xs.get j))) hmax)
      _ = F k ^ (xs.length * p) := (pow_mul _ _ _).symm
      _ ≤ _ := by
        have hkSum : F k ^ (xs.length * p) ≤ ∑ j : Fin xs.length, F j ^ (xs.length * p) :=
          Finset.single_le_sum (fun j _ ↦ pow_nonneg (norm_nonneg (f (xs.get j))) _) hk
        exact hkSum.trans (le_add_of_nonneg_left zero_le_one)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The original native shifted-dark kernel and the pushforward used for
the conditional moment bound are identical for each fixed observation. -/
theorem native_shifted_kernel_eq_map
    (K : Matrix ι ι ℝ) {T : ℝ} (path : GibbsQuarticPath P K 0 0 T)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H) :
    Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y =
      (P.map (path.stateSegment H)).map (shiftedPhysicalPath y) := by
  have hX := path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH)
  have hD := (continuous_darkProjection (ι := ι) (H := (H : ℝ))).measurable
  let Q := P.map (path.stateSegment H)
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  let : IsProbabilityMeasure (Q.map Call34.darkProject) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  have hAdd : Measurable (fun z : StatePath ι H ↦ z + Call34.brightLift y) :=
    measurable_id.add_const _
  rw [← AEMeasurable.map_map_of_aemeasurable hD.aemeasurable hX]
  change Call34.shiftedDarkKernel (Q.map Call34.darkProject) y = _
  rw [Call34.shiftedDarkKernel_apply, Measure.map_map hAdd hD]
  rfl

/-- Uniform absolute p-moment of an actual physical action tuple under the
actual fixed-y shifted-dark kernel, with the same bound over all dates. -/
theorem native_tuple_abs_moments_uniform [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H)
    {c : ℕ} (k : Fin c → VertexKind) (site : Fin c → ι)
    (p : ℕ) (hp : p ≠ 0) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    ∃ M : ℝ, ∀ t : Fin c → Horizon (H : ℝ),
      Integrable (fun x ↦ ‖actionTupleProduct K k site x t‖^p) μ ∧
      (∫ x, ‖actionTupleProduct K k site x t‖^p ∂μ) ≤ M := by
  dsimp only
  rw [native_shifted_kernel_eq_map K path hH y]
  let Q := P.map (path.stateSegment H)
  let μ := Q.map (shiftedPhysicalPath (ι := ι) y)
  let ν := gibbsMeasure 0 0 K T
  let : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (gibbsMeasure 0 0 K T)
    rw [← path.state_initial.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff path.state_initial.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff
      (path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH))).2 inferInstance
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (continuous_shiftedPhysicalPath
      y).measurable.aemeasurable).2
      inferInstance
  let xs := tupleLegs k
  let d := xs.length
  let row (j : Fin d) := legRow K (site (xs.get j).1) (xs.get j).2
  by_cases hd : d = 0
  · have hx : xs = [] := List.length_eq_zero_iff.mp hd
    refine ⟨1, fun t ↦ ?_⟩
    simp [actionTupleProduct, show tupleLegs k = [] from hx, Call29.occurrenceProduct]
  let n := d * p
  have hn : n ≠ 0 := Nat.mul_ne_zero hd hp
  let C (j : Fin d) := ∫ z, shiftedRowGauge (row j) y z ^ n ∂ν
  have hMom (i : ι) : MemLp (fun z ↦ z i) n ν := by
    simpa [ν] using harmonic_gibbs_coordinate_pow_memLp K hK hT i 1 n hn
  have hE (t : Horizon (H : ℝ)) : HasLaw (fun x : StatePath ι H ↦ x t) ν Q :=
    C173.Call47.native_harmonic_eval_stationary K hK hT path hind hH t
  refine ⟨1 + ∑ j, C j, fun t ↦ ?_⟩
  let F (j : Fin d) (x : StatePath ι H) :=
    ‖Call27.linearMode (row j) (x (t (xs.get j).1))‖ ^ n
  have hF (j : Fin d) := uniform_shifted_row_moment hE (row j) y n hn hMom (t (xs.get j).1)
  have hb (x : StatePath ι H) :
      ‖actionTupleProduct K k site x t‖^p ≤ 1 + ∑ j, F j x := by
    let g : Fin c × Bool → ℝ := nativePathLegs
      (fun q : Fin c × Bool ↦ legRow K (site q.1) q.2) (fun q ↦ t q.1) x
    change ‖Call29.occurrenceProduct g xs‖^p ≤
      1 + ∑ j : Fin xs.length, ‖g (xs.get j)‖ ^ (xs.length * p)
    exact occurrence_abs_pow_le g xs p
  have hi : Integrable (fun x ↦ 1 + ∑ j, F j x) μ :=
    (integrable_const 1).add (integrable_finsetSum Finset.univ (fun j _ ↦ (hF j).1))
  have hCT : Continuous (fun x : StatePath ι H ↦ actionTupleProduct K k site x t) :=
    (continuous_action_tuple K k site).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : StatePath ι H ↦ t)))
  have hMeas : AEStronglyMeasurable (fun x ↦ ‖actionTupleProduct K k site x t‖^p) μ :=
    (hCT.norm.pow p).aestronglyMeasurable
  have hI : Integrable (fun x ↦ ‖actionTupleProduct K k site x t‖^p) μ := by
    apply hi.mono' hMeas
    filter_upwards with x
    simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg (actionTupleProduct K k site x t)) p)]
      using hb x
  refine ⟨hI, (integral_mono hI hi hb).trans ?_⟩
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun j _ ↦ (hF j).1)),
    integral_finsetSum _ (fun j _ ↦ (hF j).1)]
  have hc : (∫ _ : StatePath ι H, (1 : ℝ) ∂μ) = 1 := by simp
  rw [hc]
  change (1 : ℝ) + (∑ j : Fin d, ∫ x, F j x ∂μ) ≤ 1 + ∑ j, C j
  exact add_le_add le_rfl (Finset.sum_le_sum (fun j _ ↦ (hF j).2))

end C173.Call44
