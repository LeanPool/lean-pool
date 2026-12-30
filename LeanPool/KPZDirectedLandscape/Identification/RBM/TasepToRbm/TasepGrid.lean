/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.BlockLaw
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.GridIncrements
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.PoissonClt
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.PoissonMaximal
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# TASEP gap probabilities against the grid recursion (packet PK4d, steps T1–T3)

For `h = t / M` the `κ`-TASEP at time `κ t` is the configuration after `M κ` blocks of duration
`h`. Off an event of probability `≤ 2 N M exp (−w² / (4 h))`, its rescaled positions agree with
the min-plus recursion driven by `N M` independent centred Poisson(`κ h`) increments, up to a
fixed multiple of `w` and an `O(κ^{-1/2})` term.
-/

public section

open MeasureTheory ProbabilityTheory Filter KPZDirectedLandscape
open scoped NNReal ENNReal BigOperators Topology

namespace KPZIdentification.RBM.TasepToRbm

open KPZIdentification.RBM.TasepLimit

variable {N : ℕ}

private theorem blockWalk_add (ω : ℕ → List (Fin N)) (n b j : ℕ) :
    blockWalk ω n (b + j) =
      blockWalk ω n b + ∑ i ∈ Finset.range j, attemptCount n (ω (b + i)) :=
  Finset.sum_range_add _ _ _

private theorem scaledWalk_sub (κ : ℕ) (h : ℝ) (ω : ℕ → List (Fin N)) (n b j : ℕ) :
    scaledWalk κ h ω n (b + j) - scaledWalk κ h ω n b =
      ((∑ i ∈ Finset.range j, (attemptCount n (ω (b + i)) : ℝ)) - h * j) / Real.sqrt κ := by
  rw [scaledWalk, scaledWalk, ← sub_div, blockWalk_add]
  push_cast
  ring

variable [Nonempty (Fin N)]

omit [Nonempty (Fin N)] in
private theorem measurable_blockCount (b n : ℕ) :
    Measurable fun ω : ℕ → List (Fin N) => attemptCount n (ω b) :=
  (Measurable.of_discrete (f := fun L : List (Fin N) => attemptCount n L)).comp
    (measurable_pi_apply b)

private theorem iIndepFun_rowCount (h : ℝ≥0) (n : Fin N) (b : ℕ) :
    iIndepFun (fun (i : ℕ) (ω : ℕ → List (Fin N)) => attemptCount n (ω (b + i)))
      (attemptBlockLaw N h) :=
  (iIndepFun_blockCount (N := N) h).precomp (g := fun i : ℕ => (b + i, n))
    fun i j hij => by simpa using hij

/-- The coarse increments of the rescaled attempt walks are independent, each with the centred
and rescaled Poisson(`κ h`) law. -/
theorem hasLaw_walkIncrement (h : ℝ≥0) (κ M : ℕ) :
    HasLaw (fun ω => rowIncrement N M fun n m => scaledWalk κ h ω n (m * κ))
      (Measure.pi fun _ => scaledPoissonLaw h κ) (attemptBlockLaw N h) := by
  let φ : ℕ → ℝ := fun k => ((k : ℝ) - h * κ) / Real.sqrt κ
  have hX (p : Fin N × Fin M) (ω : ℕ → List (Fin N)) :
      rowIncrement N M (fun n m => scaledWalk κ h ω n (m * κ)) p =
        φ (∑ i ∈ Finset.range κ, attemptCount p.1 (ω (p.2 * κ + i))) := by
    rw [rowIncrement, add_mul, one_mul, scaledWalk_sub]
    simp only [φ]
    push_cast
    rfl
  have hφ : HasLaw φ (scaledPoissonLaw h κ) (poissonMeasure (κ * h)) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  refine iIndepFun.hasLaw_pi (X := fun p ω =>
    rowIncrement N M (fun n m => scaledWalk κ h ω n (m * κ)) p) (fun p => ?_) ?_
  · simp_rw [hX]
    exact hφ.comp (hasLaw_sum_poisson (fun i => measurable_blockCount _ _)
      (fun i => hasLaw_blockCount h _ p.1) (iIndepFun_rowCount h p.1 _) κ)
  · have hinj : Function.Injective fun q : (Fin N × Fin M) × Fin κ =>
        ((q.1.2 : ℕ) * κ + q.2, q.1.1) := by
      rintro ⟨⟨n, m⟩, i⟩ ⟨⟨n', m'⟩, i'⟩ hq
      simp only [Prod.mk.injEq] at hq
      obtain ⟨hq, rfl⟩ := hq
      have hκ : 0 < κ := i.pos
      have hdiv (a b : ℕ) (hb : b < κ) : (a * κ + b) / κ = a := by
        rw [mul_comm, Nat.mul_add_div hκ, Nat.div_eq_of_lt hb, add_zero]
      have h1 : (m : ℕ) = m' := by
        rw [← hdiv m i i.isLt, hq, hdiv m' i' i'.isLt]
      rw [h1] at hq
      have h2 : (i : ℕ) = i' := by omega
      rw [Fin.ext h1, Fin.ext h2]
    have hgroup := iIndepFun_group
      (X := fun (q : (Fin N × Fin M) × Fin κ) (ω : ℕ → List (Fin N)) =>
        attemptCount q.1.1 (ω (q.1.2 * κ + q.2)))
      (fun q => measurable_blockCount _ _) ((iIndepFun_blockCount (N := N) h).precomp hinj)
    have hcomp := hgroup.comp (fun _ v => φ (∑ i, v i)) fun _ => Measurable.of_discrete
    convert! hcomp using 2 with p
    funext ω
    rw [hX, Finset.sum_range]
    rfl

/-- The event that some rescaled walk moves by at least `w` inside a coarse cell. -/
private def badEvent (N M κ : ℕ) (h w : ℝ) : Set (ℕ → List (Fin N)) :=
  ⋃ p : Fin N × Fin M, {ω | ∃ j ≤ κ, w * Real.sqrt κ ≤
    |(∑ i ∈ Finset.range j, (attemptCount p.1 (ω (p.2 * κ + i)) : ℝ)) - h * j|}

private theorem measureReal_badEvent_le {h : ℝ≥0} (hh : 0 < h) {w : ℝ} (hw : 0 < w) {κ : ℕ}
    (hκ : 0 < κ) (hκw : w / (2 * h) ≤ Real.sqrt κ) (M : ℕ) :
    (attemptBlockLaw N h).real (badEvent N M κ h w) ≤
      N * M * (2 * Real.exp (-(w ^ 2 / (4 * h)))) := by
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have h1 (p : Fin N × Fin M) : (attemptBlockLaw N h).real {ω | ∃ j ≤ κ, w * Real.sqrt κ ≤
      |(∑ i ∈ Finset.range j, (attemptCount p.1 (ω (p.2 * κ + i)) : ℝ)) - h * j|} ≤
      2 * Real.exp (-(w ^ 2 / (4 * h))) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      (measure_exists_le_abs_poisson_walk hh (fun i => measurable_blockCount _ _)
        (fun i => hasLaw_blockCount h _ p.1) (iIndepFun_rowCount h p.1 _) hw hκ hκw)
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  simp

omit [Nonempty (Fin N)] in
private theorem abs_tasepConfig_sub_le (X0 : ℕ → ℝ) (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i)
    {κ : ℕ} (hκ : 0 < κ) (n : Fin N) :
    |((tasepLowDensityConfig X0 hX0 N κ).val n : ℝ) / Real.sqrt κ - X0 (n + 1)| ≤
      (N + 1 : ℝ) / Real.sqrt κ := by
  have hq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by exact_mod_cast hκ)
  have h1 := Int.floor_le (Real.sqrt κ * X0 (n + 1))
  have h2 := Int.lt_floor_add_one (Real.sqrt κ * X0 (n + 1))
  have h3 : ((n : ℕ) : ℝ) ≤ N := by exact_mod_cast n.isLt.le
  have h4 : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg _
  have h5 : ((tasepLowDensityConfig X0 hX0 N κ).val n : ℝ) / Real.sqrt κ - X0 (n + 1) =
      ((⌊Real.sqrt κ * X0 (n + 1)⌋ : ℝ) - (n : ℕ) - Real.sqrt κ * X0 (n + 1)) / Real.sqrt κ := by
    simp only [tasepLowDensityConfig]
    push_cast
    field_simp
  rw [h5, abs_div, abs_of_pos hq, div_le_div_iff_of_pos_right hq, abs_le]
  constructor <;> linarith

/-- The grid time step `t / M`. -/
@[expose] noncomputable def gridStep (t : ℝ≥0) (M : ℕ) : ℝ≥0 := t / M

/-- **TASEP gap probabilities and the grid recursion.** For `M` large, uniformly for `κ` large,
the gap probability is squeezed between gap probabilities of the grid recursion with independent
rescaled Poisson increments. -/
theorem eventually_tasep_gap_squeeze (X0 : ℕ → ℝ) (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i)
    {t : ℝ≥0} (ht : 0 < t) {m : ℕ} (n : Fin m → Fin N) (a : Fin m → ℝ) {δ η : ℝ} (hδ : 0 < δ)
    (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ κ : ℕ in atTop,
      (TASEP.law (κ * t) (tasepLowDensityConfig X0 hX0 N κ)).real
          {x | ∀ i, (κ : ℝ) * t + Real.sqrt κ * a i < (x.val (n i) : ℝ)} ≤
        (Measure.pi fun _ : Fin N × Fin M => scaledPoissonLaw (gridStep t M) κ).real
          {D | ∀ i, a i - δ ≤ incrementPosition (fun k => X0 (k + 1)) D (n i)} + η ∧
      (Measure.pi fun _ : Fin N × Fin M => scaledPoissonLaw (gridStep t M) κ).real
          {D | ∀ i, a i + δ < incrementPosition (fun k => X0 (k + 1)) D (n i)} ≤
        (TASEP.law (κ * t) (tasepLowDensityConfig X0 hX0 N κ)).real
          {x | ∀ i, (κ : ℝ) * t + Real.sqrt κ * a i < (x.val (n i) : ℝ)} + η := by
  have ht' : (0 : ℝ) < t := ht
  have hN2 : (0 : ℝ) < N + 2 := by positivity
  set w : ℝ := δ / (12 * (N + 2)) with hwdef
  have hw : 0 < w := by positivity
  -- The bad probability is small for a fine coarse grid.
  have hbad : ∀ᶠ M : ℕ in atTop,
      (N : ℝ) * M * (2 * Real.exp (-(w ^ 2 / (4 * (t / M))))) ≤ η := by
    set r := Real.exp (-(w ^ 2 / (4 * t))) with hr
    have hr1 : r < 1 := by
      have h0 : 0 < w ^ 2 / (4 * (t : ℝ)) := by positivity
      rw [hr, ← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    have h1 := (tendsto_self_mul_const_pow_of_lt_one (Real.exp_pos _).le hr1).const_mul (2 * N : ℝ)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually_le_const hη, eventually_gt_atTop 0] with M hM hM0
    have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
    have h2 : Real.exp (-(w ^ 2 / (4 * (t / M)))) = r ^ M := by
      rw [hr, ← Real.exp_natCast_mul]
      congr 1
      field_simp
    rw [h2]
    linarith
  filter_upwards [hbad, eventually_gt_atTop 0] with M hM hM0
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  set h : ℝ≥0 := gridStep t M with hhdef
  have hh : 0 < h := div_pos ht (by exact_mod_cast hM0)
  have hhcoe : (h : ℝ) = t / M := by simp [hhdef, gridStep]
  have hsqrt : Tendsto (fun κ : ℕ => Real.sqrt κ) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hsqrt.eventually_ge_atTop (w / (2 * h)),
    hsqrt.eventually_ge_atTop (2 * (N + 2) * (h + (N + 1)) / δ)] with κ hκ hκw hκδ
  have hq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by exact_mod_cast hκ)
  set y := tasepLowDensityConfig X0 hX0 N κ
  set P := attemptBlockLaw N h
  -- The TASEP side on the space of blocks.
  have hlaw : TASEP.law (κ * t) y = P.map fun ω => blockConfig y ω (M * κ) := by
    rw [← law_eq_map_blockConfig]
    congr 1
    rw [hhdef, gridStep]
    have : (M : ℝ≥0) ≠ 0 := by exact_mod_cast hM0.ne'
    push_cast
    field_simp
  have hP1 : (TASEP.law (κ * t) y).real
        {x | ∀ i, (κ : ℝ) * t + Real.sqrt κ * a i < (x.val (n i) : ℝ)} =
      P.real {ω | ∀ i, a i <
        (((blockConfig y ω (M * κ)).val (n i) : ℝ) - h * (M * κ : ℕ)) / Real.sqrt κ} := by
    rw [hlaw, map_measureReal_apply (measurable_blockConfig y _) MeasurableSet.of_discrete]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    refine forall_congr' fun i => ?_
    rw [lt_div_iff₀ hq, lt_sub_iff_add_lt, hhcoe]
    push_cast
    rw [show (t : ℝ) / M * (M * κ) = κ * t by field_simp, add_comm, mul_comm (a i)]
  have hinc := hasLaw_walkIncrement (N := N) h κ M
  have hP2 (B : Set (Fin N × Fin M → ℝ)) (hB : MeasurableSet B) :
      (Measure.pi fun _ : Fin N × Fin M => scaledPoissonLaw h κ).real B =
        P.real {ω | rowIncrement N M (fun n m => scaledWalk κ h ω n (m * κ)) ∈ B} := by
    rw [← hinc.map_eq, map_measureReal_apply_of_aemeasurable hinc.aemeasurable hB]
    rfl
  have hcont (i : Fin m) := continuous_incrementPosition (N := N) (M := M)
    (fun k => X0 (k + 1)) (n i)
  have hB1 : MeasurableSet {D : Fin N × Fin M → ℝ |
      ∀ i, a i - δ ≤ incrementPosition (fun k => X0 (k + 1)) D (n i)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hcont i).measurable
  have hB2 : MeasurableSet {D : Fin N × Fin M → ℝ |
      ∀ i, a i + δ < incrementPosition (fun k => X0 (k + 1)) D (n i)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hcont i).measurable
  -- Comparison off the bad event.
  have hbadP : P.real (badEvent N M κ h w) ≤ η := by
    refine (measureReal_badEvent_le hh hw hκ hκw M).trans ?_
    rw [hhcoe]
    exact hM
  have hcmp (ω : ℕ → List (Fin N)) (hω : ω ∉ badEvent N M κ h w) (i : Fin m) :
      |(((blockConfig y ω (M * κ)).val (n i) : ℝ) - h * (M * κ : ℕ)) / Real.sqrt κ -
        incrementPosition (fun k => X0 (k + 1))
          (rowIncrement N M fun n m => scaledWalk κ h ω n (m * κ)) (n i)| ≤ δ := by
    rw [incrementPosition_rowIncrement _ _ (n i).isLt]
    refine (abs_blockPosition_sub_rbmGridPosition_le y ω hκ (w := w) (d := N + 1) h.coe_nonneg
      hw.le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
      (fun n => abs_tasepConfig_sub_le X0 hX0 hκ n) (fun k hk l hl j hj => ?_) (n i)).trans ?_
    · simp only [badEvent, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
      have h1 := hω (⟨k, hk⟩, ⟨l, hl⟩) j hj
      rw [scaledWalk_sub, abs_div, abs_of_pos hq, div_le_iff₀ hq]
      exact h1.le
    · have h1 : (N + 2 : ℝ) * ((h + (N + 1)) / Real.sqrt κ) ≤ δ / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hq]
        rw [div_le_iff₀ hδ] at hκδ
        linarith
      have h2 : (N + 2 : ℝ) * (6 * w) = δ / 2 := by
        rw [hwdef]
        field_simp
        norm_num
      linarith
  rw [hP1, hP2 _ hB1, hP2 _ hB2]
  constructor
  · refine le_trans (measureReal_mono (s₂ := {ω | rowIncrement N M
      (fun n m => scaledWalk κ h ω n (m * κ)) ∈ {D : Fin N × Fin M → ℝ |
        ∀ i, a i - δ ≤ incrementPosition (fun k => X0 (k + 1)) D (n i)}} ∪ badEvent N M κ h w)
      fun ω hω => ?_) ((measureReal_union_le _ _).trans (by gcongr))
    by_cases hb : ω ∈ badEvent N M κ h w
    · exact Or.inr hb
    · refine Or.inl fun i => ?_
      have h1 := (abs_le.mp (hcmp ω hb i)).2
      have h2 := hω i
      linarith
  · refine le_trans (measureReal_mono (s₂ := {ω | ∀ i, a i <
      (((blockConfig y ω (M * κ)).val (n i) : ℝ) - h * (M * κ : ℕ)) / Real.sqrt κ} ∪
        badEvent N M κ h w) fun ω hω => ?_) ((measureReal_union_le _ _).trans (by gcongr))
    by_cases hb : ω ∈ badEvent N M κ h w
    · exact Or.inr hb
    · refine Or.inl fun i => ?_
      have h1 := (abs_le.mp (hcmp ω hb i)).1
      have h2 := hω i
      linarith

end KPZIdentification.RBM.TasepToRbm

end
