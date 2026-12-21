/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianQueueLPPCut
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.QueueGaussianCancellation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanFuturePathMap
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLaws
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTail
import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.Burke
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianHalfFamilies
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianReversedIncrements
import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.TwoSidedDeparture
import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt

/-! # Brownian queue future output law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace PathLaws.DL

/-- Finite evaluations of the one-level forward cut are independent of the
rate-one workload, by `one_jump_queue_cut` (Biane–Bougerol–O'Connell §5.4). -/
theorem one_jump_queue_cut_finite (P : Measure (StationaryOCY.LastPassageModel 1))
    [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel 1 => M.val i) P)
    (c : ℝ) {ι : Type*} (s : ι → ℝ≥0) :
    IndepFun (fun M => fun i => StationaryOCY.L M (c + (s i : ℝ)) 0 -
      StationaryOCY.L M c 0)
      (fun M => (-M.val 0 c - M.val 1 c + c) -
        sInf ((fun u => -M.val 0 u - M.val 1 u + u) '' Ici c)) P ∧
    HasLaw (fun M => (-M.val 0 c - M.val 1 c + c) -
      sInf ((fun u => -M.val 0 u - M.val 1 u + u) '' Ici c)) (expMeasure 1) P := by
  -- Evaluate the independent horizontal path at the selected forward times.
  let x : StationaryOCY.DownRightPath (1 : ℕ+) := ⟨fun _ => c, fun _ _ _ => le_rfl⟩
  have hs (i : ι) : s i ∈ StationaryOCY.horizontalInterval x 0 := by
    simp [StationaryOCY.horizontalInterval]
  have h := one_jump_queue_cut P hB hind c
  refine ⟨?_, h.2.2⟩
  have hm : Measurable (fun f : StationaryOCY.horizontalInterval x 0 → ℝ =>
      fun i => f ⟨s i, hs i⟩) := Measurable.of_eval (fun i => measurable_pi_apply _)
  exact h.2.1.comp hm measurable_id

/-- The finite forward cut written as the second input increment plus the
workload increment, by `one_jump_lpp_eq_queue` and `one_jump_queue_cut_finite`
(Biane–Bougerol–O'Connell §5.4). -/
theorem one_jump_queue_increment_cut_finite
    (P : Measure (StationaryOCY.LastPassageModel 1)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel 1 => M.val i) P)
    (c : ℝ) {ι : Type*} (s : ι → ℝ≥0) :
    IndepFun (fun M => fun i =>
      (M.val 1 (c + (s i : ℝ)) +
        ((-M.val 0 (c + (s i : ℝ)) - M.val 1 (c + (s i : ℝ)) + (c + (s i : ℝ))) -
          sInf ((fun u => -M.val 0 u - M.val 1 u + u) '' Ici (c + (s i : ℝ))))) -
      (M.val 1 c + ((-M.val 0 c - M.val 1 c + c) -
        sInf ((fun u => -M.val 0 u - M.val 1 u + u) '' Ici c))))
      (fun M => (-M.val 0 c - M.val 1 c + c) -
        sInf ((fun u => -M.val 0 u - M.val 1 u + u) '' Ici c)) P ∧
    HasLaw (fun M => (-M.val 0 c - M.val 1 c + c) -
      sInf ((fun u => -M.val 0 u - M.val 1 u + u) '' Ici c)) (expMeasure 1) P := by
  -- Substitute the queue representation at each endpoint of the cut.
  have h := one_jump_queue_cut_finite P hB hind c s
  simp_rw [one_jump_lpp_eq_queue] at h
  exact h

/-- The centered queue input and the sum path are independent variance-two
Brownian paths, by `brownian_sum_sub_independent_provider` and the two
independent rows (Biane–Bougerol–O'Connell §5.4). -/
theorem one_jump_brownian_sum_difference
    (P : Measure (StationaryOCY.LastPassageModel 1)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel 1 => M.val i) P) :
    is_two_sided_brownian_with_drift (fun M => M.val 1 + -M.val 0) P 2 0 ∧
    is_two_sided_brownian_with_drift (fun M => -M.val 0 - M.val 1) P 2 0 ∧
    IndepFun (fun M => M.val 1 + -M.val 0) (fun M => -M.val 0 - M.val 1) P := by
  -- Negation preserves the first row law and its independence from the second.
  have h0 := (hB 0).neg_paths
  have h1 := hB 1
  have hi := (hind.indepFun (show (1 : Fin 2) ≠ 0 by decide)).comp
    measurable_id measurable_neg
  -- Orthogonal sum and difference have diffusivity two and independent paths.
  have h := brownian_sum_sub_independent_provider P (fun M => M.val 1)
    (fun M => -M.val 0) 1 0 0
    ((isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).1 h1)
    ((isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).1 h0) hi
  simpa using h

/-- The drifted difference of the two Brownian rows tends to positive infinity,
by `brownian_two_sided_ae_linear_growth_provider` (Biane–Bougerol–O'Connell
§5.4). -/
theorem one_jump_input_future_admissible
    (P : Measure (StationaryOCY.LastPassageModel 1)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) :
    ∀ᵐ M ∂P, FutureAdmissible (-M.val 0 - M.val 1 + linearDriftPath 1) := by
  -- Both rows share an eventual bound of one quarter of the time.
  have hg := brownian_two_sided_ae_linear_growth_provider P
    (fun i M => M.val i) (fun i => (hB i).1) (fun i => (hB i).2.1)
  filter_upwards [hg] with M hM
  obtain ⟨R, hR⟩ := (hM (1 / 4) (by norm_num)).1
  -- The remaining half of the drift forces the difference to infinity.
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max (R : ℝ) (max 0 (2 * b)))] with t ht
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
  have htR : (R : ℝ) ≤ |t| := by rw [abs_of_nonneg ht0]; exact le_trans (le_max_left _ _) ht
  have h0 := hR 0 t htR
  have h1 := hR 1 t htR
  rw [abs_of_nonneg ht0] at h0 h1
  have hb : 2 * b ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)
  change b ≤ -M.val 0 t - M.val 1 t + 1 * t
  have ha0 := le_abs_self (M.val 0 t)
  have ha1 := le_abs_self (M.val 1 t)
  linarith

/-- The one-level cut identity for the future-minimum transform, from
`one_jump_lpp_eq_queue` (Biane–Bougerol–O'Connell §5.4). -/
theorem one_jump_future_output_identity (M : StationaryOCY.LastPassageModel 1)
    (c t : ℝ) :
    let q : ℝ → ℝ := fun u => (-M.val 0 u - M.val 1 u + u) -
      sInf ((fun v => -M.val 0 v - M.val 1 v + v) '' Ici u)
    let v : ℝ → ℝ := fun u => (-M.val 0 u - M.val 1 u + u) - 2 * (q u - q 0)
    let s : ℝ → ℝ := fun u => -M.val 0 u + M.val 1 u
    2 * (StationaryOCY.L M t 0 - StationaryOCY.L M c 0) =
      (s t - s c) - ((v t - v c) - (t - c)) := by
  -- Replace each last-passage value with its input plus workload.
  dsimp only
  rw [one_jump_lpp_eq_queue, one_jump_lpp_eq_queue]
  -- The queue and centering terms cancel algebraically.
  ring

local notation "Model" => StationaryOCY.LastPassageModel 1
local notation "rows" => (fun (M : Model) i => Subtype.val M i)
local notation "input" => (fun M : Model => -Subtype.val M 0 - Subtype.val M 1 + linearDriftPath 1)
local notation "workload" => (fun M : Model => fun c : ℝ =>
  (-Subtype.val M 0 c - Subtype.val M 1 c + c) -
    sInf ((fun u => -Subtype.val M 0 u - Subtype.val M 1 u + u) '' Ici c))
local notation "sumPath" => (fun M : Model => Subtype.val M 1 + -Subtype.val M 0)
local notation "differencePath" => (fun M : Model => -Subtype.val M 0 - Subtype.val M 1)

private noncomputable def extendFuture {E : Type*} (z : E)
    (F : {f : C(ℝ, ℝ) // FutureAdmissible f} → E) (f : C(ℝ, ℝ)) : E :=
  open Classical in if h : FutureAdmissible f then F ⟨f, h⟩ else z

private theorem measurable_extendFuture {E : Type*} [MeasurableSpace E] (z : E)
    {F : {f : C(ℝ, ℝ) // FutureAdmissible f} → E} (hF : Measurable F) :
    Measurable (extendFuture z F) := by
  -- Extend the map across the measurable complement of the admissible locus.
  classical
  exact hF.dite measurable_const measurableSet_futureAdmissible

local notation "output" => (fun M : Model => extendFuture 0 futurePitmanPath (input M))

private theorem measurable_rows (i : Fin 2) : Measurable (fun M : Model => M.val i) :=
  (measurable_pi_apply i).comp measurable_subtype_coe

private theorem measurable_input : Measurable input :=
  ((measurable_rows 0).neg.sub (measurable_rows 1)).add_const _

private theorem measurable_output : Measurable output :=
  (measurable_extendFuture 0 measurable_futurePitmanPath).comp measurable_input

private theorem output_eq (M : Model) (h : FutureAdmissible (input M))
    (hzero : input M 0 = 0) (t : ℝ) :
    output M t = input M t - 2 * (workload M t - workload M 0) := by
  -- On the admissible locus the continuous transform is the literal queue formula.
  change extendFuture 0 futurePitmanPath (input M) t = _
  unfold extendFuture
  rw [dite_eq_left h]
  have he (u : ℝ) : input M u = -M.val 0 u - M.val 1 u + u := by
    change -M.val 0 u - M.val 1 u + 1 * u = _
    rw [one_mul]
  change 2 * sInf (input M '' Ici t) - input M t - 2 * sInf (input M '' Ici 0) +
    input M 0 = _
  have hz := (he 0).symm.trans hzero
  simp_rw [he]
  rw [hz]
  ring

private theorem input_zero_ae (P : Measure Model)
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => rows M i) P) :
    ∀ᵐ M ∂P, input M 0 = 0 := by
  -- Each Brownian row is pinned and the deterministic drift vanishes at zero.
  filter_upwards [(hB 0).aemeasurable_and_zero_provider.2,
    (hB 1).aemeasurable_and_zero_provider.2] with M h0 h1
  change -M.val 0 0 - M.val 1 0 + 1 * 0 = 0
  rw [h0, h1]
  norm_num

private theorem brownian_finite_identDistrib {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {A B : ℝ≥0 → Ω → ℝ} (hA : IsBrownianReal A P)
    (hB : IsBrownianReal B P) (s : ι → ℝ≥0) :
    IdentDistrib (fun ω i => A (s i) ω) (fun ω i => B (s i) ω) P P := by
  classical
  let := Fintype.ofFinite ι
  -- Restrict both Brownian laws to the same finite time set, then read back the coordinates.
  let K := Finset.univ.image s
  let e (f : K → ℝ) (i : ι) := f ⟨s i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hm : Measurable e := Measurable.of_eval fun _ => measurable_pi_apply _
  exact ((hA.toIsPreBrownianReal.hasLaw K).identDistrib (hB.toIsPreBrownianReal.hasLaw K)).comp hm

private theorem one_jump_output_centered_finite (P : Measure Model) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => rows M i) P)
    (hind : iIndepFun (fun i M => rows M i) P)
    (c : ℝ) {ι : Type*} [Finite ι] (s : ι → ℝ≥0) :
    IdentDistrib
      (fun M => ((fun i => (output M (c + (s i : ℝ)) - output M c) - (s i : ℝ)),
        fun _ : Unit => workload M c))
      (fun p : Model × ℝ => ((fun i => differencePath p.1 (c + (s i : ℝ)) -
        differencePath p.1 c), fun _ : Unit => p.2))
      P (P.prod (expMeasure 1)) := by
  let := Fintype.ofFinite ι
  let Δ (w : C(ℝ, ℝ)) (i : ι) := w (c + (s i : ℝ)) - w c
  let S (M : Model) := Δ (sumPath M)
  let D (M : Model) := -Δ (differencePath M)
  let U (M : Model) := fun i => -(Δ (output M) i - (s i : ℝ))
  let Q (M : Model) := fun _ : Unit => workload M c
  let L (M : Model) := fun i => StationaryOCY.L M (c + (s i : ℝ)) 0 - StationaryOCY.L M c 0
  let R (M : Model) := fun i => rows M 1 (c + (s i : ℝ)) - rows M 1 c
  let e (x : ℝ) := fun _ : Unit => x
  have hmΔ : Measurable Δ := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval (c + (s i : ℝ))).sub (ContinuousMap.measurable_eval c)
  have hme : Measurable e := Measurable.of_eval fun _ => measurable_id
  have hmS : Measurable S := hmΔ.comp ((measurable_rows 1).add (measurable_rows 0).neg)
  have hmD : Measurable D := (hmΔ.comp ((measurable_rows 0).neg.sub (measurable_rows 1))).neg
  have hmU : Measurable U := Measurable.of_eval fun i =>
    (((measurable_pi_apply i).comp (hmΔ.comp measurable_output)).sub_const (s i : ℝ)).neg
  -- The Gaussian sum is independent of the entire centered difference path.
  obtain ⟨hBrownS, _, hInd⟩ := one_jump_brownian_sum_difference P hB hind
  have hGaussian : HasGaussianLaw S P := by
    let a := Real.sqrt 2
    have ha : a ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have h := (hBrownS.2.finite_increment_laws_provider (fun _ : ι => c)
      (fun i => c + (s i : ℝ))).1
    have hg := h.map_fun (a • ContinuousLinearMap.id ℝ (ι → ℝ))
    convert hg using 1
    funext M i
    have hz : linearDriftPath 0 = 0 := by ext t; simp [linearDriftPath]
    change S M i = a * ((a⁻¹ • (sumPath M - linearDriftPath 0)) (c + (s i : ℝ)) -
      (a⁻¹ • (sumPath M - linearDriftPath 0)) c)
    simp only [hz, sub_zero, ContinuousMap.smul_apply, smul_eq_mul, mul_sub, ← mul_assoc,
      mul_inv_cancel₀ ha, one_mul]
    rfl
  -- Compose the difference path with the measurable transform and workload evaluation.
  let F (f : C(ℝ, ℝ)) := f + linearDriftPath 1
  let q (f : {f : C(ℝ, ℝ) // FutureAdmissible f}) := e (f.val c - futureMin f c)
  have hmq : Measurable q := hme.comp
    (((ContinuousMap.measurable_eval c).comp measurable_subtype_coe).sub (measurable_futureMin c))
  let G (f : C(ℝ, ℝ)) :=
    ((fun i => -(Δ (extendFuture 0 futurePitmanPath (F f)) i - (s i : ℝ))),
      extendFuture 0 q (F f))
  have hmF : Measurable F := measurable_id.add_const _
  have hmG : Measurable G := (Measurable.of_eval fun i =>
    (((measurable_pi_apply i).comp (hmΔ.comp
      ((measurable_extendFuture 0 measurable_futurePitmanPath).comp hmF))).sub_const
        (s i : ℝ)).neg).prodMk ((measurable_extendFuture 0 hmq).comp hmF)
  have hpair : G ∘ differencePath =ᵐ[P] (fun M => (U M, Q M)) := by
    filter_upwards [one_jump_input_future_admissible P hB] with M hM
    refine Prod.ext ?_ ?_
    · rfl
    change extendFuture 0 q (input M) = Q M
    unfold extendFuture
    rw [dite_eq_left hM]
    funext j
    change input M c - sInf (input M '' Ici c) = _
    have he (u : ℝ) : input M u = -M.val 0 u - M.val 1 u + u := by
      change -M.val 0 u - M.val 1 u + 1 * u = _
      rw [one_mul]
    simp_rw [he]
    rfl
  have hActualInd : IndepFun S (fun M => (U M, Q M)) P :=
    (hInd.comp hmΔ hmG).congr (EventuallyEq.rfl) hpair
  -- The cut and row 1 have the same standard Brownian finite evaluation laws.
  have hCut := one_jump_queue_cut P hB hind c
  have hCutB : IsBrownianReal (fun t M =>
      StationaryOCY.L M (c + (t : ℝ)) 0 - StationaryOCY.L M c 0) P :=
    (StationaryOCY.is_standard_brownian_on_univ_iff_provider _ P).mp hCut.1
  have hRowB : IsBrownianReal (fun t M => rows M 1 (c + (t : ℝ)) - rows M 1 c) P := by
    simpa only [reanchorPath, ContinuousMap.coe_mk, add_comm] using
      ((hB 1).reanchor_provider c).1.1
  have hLR : IdentDistrib L R P P := brownian_finite_identDistrib hCutB hRowB s
  obtain ⟨hLQ, hQ⟩ := one_jump_queue_cut_finite P hB hind c s
  have hE : HasLaw e ((expMeasure 1).map e) (expMeasure 1) := hasLaw_map hme.aemeasurable
  have hQLaw : HasLaw Q ((expMeasure 1).map e) P := hE.comp hQ
  -- Add an independent exponential coordinate to the reference Brownian pair.
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let P' := P.prod (expMeasure 1)
  have hf : MeasurePreserving (Prod.fst : Model × ℝ → Model) P' P :=
    measurePreserving_fst
  have hs : MeasurePreserving (Prod.snd : Model × ℝ → ℝ) P' (expMeasure 1) :=
    measurePreserving_snd
  have hRlaw : HasLaw R (P.map R) P := hasLaw_map hLR.aemeasurable_snd
  have hSlaw : HasLaw S (P.map S) P := hasLaw_map hmS.aemeasurable
  have hR' : IdentDistrib R (fun p : Model × ℝ => R p.1) P P' :=
    hRlaw.identDistrib (hRlaw.fun_comp hf.hasLaw)
  have hS' : IdentDistrib S (fun p : Model × ℝ => S p.1) P P' :=
    hSlaw.identDistrib (hSlaw.fun_comp hf.hasLaw)
  have hQ' : HasLaw (fun p : Model × ℝ => e p.2) ((expMeasure 1).map e) P' :=
    hE.fun_comp hs.hasLaw
  have hRefInd : IndepFun (fun p : Model × ℝ => S p.1)
      (fun p => (D p.1, e p.2)) P' := by
    -- Transport the independent Brownian pair and then adjoin the third coordinate.
    have hSD := hasLaw_map (P := P) (hmS.prodMk hmD).aemeasurable
    have hi := indepFun_of_identDistrib_pair (hInd.comp hmΔ hmΔ.neg)
      (hSD.identDistrib (hSD.fun_comp hf.hasLaw))
    have hp := indepFun_prod (μ := P) (ν := expMeasure 1) (X := fun M => (S M, D M))
      (Y := e) (hmS.prodMk hmD) hme
    have hjoin := hp.symm
    rw [IndepFun_iff_Indep, Prod.instMeasurableSpace, MeasurableSpace.comap_prodMk,
      sup_comm] at hjoin
    have hj := PathLaws.indep_sup_of_indep_sup_of_indep P'
      (hme.comp measurable_snd).comap_le (hmD.comp measurable_fst).comap_le
      (hmS.comp measurable_fst).comap_le hjoin hi.symm
    rw [IndepFun_iff_Indep, Prod.instMeasurableSpace, MeasurableSpace.comap_prodMk, sup_comm]
    exact hj.symm
  -- The cut identity gives the actual sum, and the reference sum is twice row 1.
  have h2L : (fun M => (S M + U M, Q M)) =ᵐ[P]
      (fun M => ((2 : ℝ) • L M, Q M)) := by
    filter_upwards [one_jump_input_future_admissible P hB, input_zero_ae P hB] with M hM hzero
    refine Prod.ext ?_ ?_
    swap
    · rfl
    funext i
    have hh := one_jump_future_output_identity M c (c + (s i : ℝ))
    dsimp only at hh
    simp only [S, U, L, Δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ContinuousMap.add_apply, ContinuousMap.neg_apply, output_eq M hM hzero]
    simp only [ContinuousMap.sub_apply, ContinuousMap.neg_apply,
      linearDriftPath, ContinuousMap.coe_mk, one_mul]
    linarith only [hh]
  have h2R (M : Model) : S M + D M = (2 : ℝ) • R M := by
    funext i
    change (M.val 1 (c + (s i : ℝ)) + -M.val 0 (c + (s i : ℝ)) -
      (M.val 1 c + -M.val 0 c)) +
      -((-M.val 0 (c + (s i : ℝ)) - M.val 1 (c + (s i : ℝ))) -
        (-M.val 0 c - M.val 1 c)) = 2 * _
    ring
  have hSame := (hLR.trans hR').comp (u := fun x : ι → ℝ => (2 : ℝ) • x)
    (measurable_const_smul _)
  have hLeft := hLQ.comp (φ := fun x : ι → ℝ => (2 : ℝ) • x) (ψ := e)
    (measurable_const_smul _) hme
  have hRight := indepFun_prod₀ (μ := P) (ν := expMeasure 1)
    (X := fun M => (2 : ℝ) • R M) (Y := e)
    ((measurable_const_smul (2 : ℝ)).aemeasurable.comp_aemeasurable hLR.aemeasurable_snd)
    hme.aemeasurable
  have h2Rae : (fun p : Model × ℝ => (S p.1 + D p.1, e p.2)) =ᵐ[P']
      (fun p => ((2 : ℝ) • R p.1, e p.2)) :=
    Eventually.of_forall fun p => Prod.ext (h2R p.1) rfl
  have hPair := hSame.prodMk (hQLaw.identDistrib hQ') hLeft hRight
  have hSum := (IdentDistrib.of_ae_eq hPair.aemeasurable_fst h2L.symm).symm.trans
    (hPair.trans (IdentDistrib.of_ae_eq hPair.aemeasurable_snd h2Rae.symm))
  -- Cancel the independent Gaussian sum and restore the sign of the centered difference.
  have hCancel := identDistrib_pair_of_gaussian_add P P' S U Q
    (fun p => S p.1) (fun p => D p.1) (fun p => e p.2)
    hGaussian hS' hmU.aemeasurable hQLaw.aemeasurable
    (hmD.comp measurable_fst).aemeasurable hQ'.aemeasurable hActualInd hRefInd hSum
  simpa only [Function.comp_def, U, D, Δ, Pi.neg_apply, neg_neg] using
    hCancel.comp (u := fun p => ((fun i => -p.1 i), p.2)) (by fun_prop)

private theorem one_jump_output_finite_path (P : Measure Model) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => rows M i) P)
    (hind : iIndepFun (fun i M => rows M i) P)
    (c : ℝ) {ι : Type*} [Finite ι] (s : ι → ℝ≥0) :
    IdentDistrib (fun M => ((fun i => forwardIncrementHalfPath c (output M) (s i)), workload M c))
      (fun p : Model × ℝ => ((fun i => forwardIncrementHalfPath c (input p.1) (s i)), p.2))
      P (P.prod (expMeasure 1)) := by
  -- Restore the drift to each forward coordinate and read the scalar workload.
  let g (p : (ι → ℝ) × (Unit → ℝ)) := ((fun i => p.1 i + (s i : ℝ)), p.2 ())
  have hg : Measurable g := (Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).add_const (s i : ℝ)).prodMk
      ((measurable_pi_apply ()).comp measurable_snd)
  have h := (one_jump_output_centered_finite P hB hind c s).comp hg
  convert h using 1
  · funext M
    simp only [Function.comp_def, g, forwardIncrementHalfPath_apply, sub_add_cancel]
  · funext p
    apply Prod.ext
    · funext i
      simp only [Function.comp_def, g, forwardIncrementHalfPath_apply,
        ContinuousMap.add_apply, linearDriftPath, ContinuousMap.coe_mk, one_mul]
      ring
    · rfl

/-- At a deterministic corner the finite forward queue output increments have the
joint law of the input increments and an independent rate-one exponential,
by one_jump_queue_cut and identDistrib_pair_of_gaussian_add
(Biane–Bougerol–O'Connell §5.4). -/
theorem one_jump_future_output_finite_law (P : Measure Model) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => rows M i) P)
    (hind : iIndepFun (fun i M => rows M i) P)
    (c : ℝ) {ι : Type*} [Finite ι] (s : ι → ℝ≥0) :
    let v (M : Model) (t : ℝ) := input M t - 2 * (workload M t - workload M 0)
    IdentDistrib (fun M => ((fun i => v M (c + (s i : ℝ)) - v M c), workload M c))
      (fun p : Model × ℝ => ((fun i => input p.1 (c + (s i : ℝ)) - input p.1 c), p.2))
      P (P.prod (expMeasure 1)) := by
  dsimp only
  -- Replace the measurable representative by the literal queue formula jointly at all times.
  have h := one_jump_output_finite_path P hB hind c s
  have hAE : (fun M => ((fun i => forwardIncrementHalfPath c (output M) (s i)), workload M c))
      =ᵐ[P] (fun M => ((fun i =>
        (input M (c + (s i : ℝ)) - 2 * (workload M (c + (s i : ℝ)) - workload M 0)) -
        (input M c - 2 * (workload M c - workload M 0))), workload M c)) := by
    filter_upwards [one_jump_input_future_admissible P hB, input_zero_ae P hB] with M hM h0
    simp only [forwardIncrementHalfPath_apply, output_eq M hM h0]
  simpa only [forwardIncrementHalfPath_apply] using
    (IdentDistrib.of_ae_eq h.aemeasurable_fst hAE).symm.trans h

private theorem joint_half_path_of_finite
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P']
    {U : Ω → C(ℝ≥0, ℝ)} {W : Ω' → C(ℝ≥0, ℝ)} {Q : Ω → ℝ} {Q' : Ω' → ℝ}
    (hU : AEMeasurable U P) (hW : AEMeasurable W P')
    (hQ : AEMeasurable Q P) (hQ' : AEMeasurable Q' P')
    (hfin : ∀ (n : ℕ) (s : Fin n → ℝ≥0),
      IdentDistrib (fun ω => ((fun i => U ω (s i)), Q ω))
        (fun ω => ((fun i => W ω (s i)), Q' ω)) P P') :
    IdentDistrib (fun ω => (U ω, Q ω)) (fun ω => (W ω, Q' ω)) P P' := by
  -- Carry the workload as a constant path through continuous-path uniqueness.
  let pack (w : C(ℝ≥0, ℝ)) (q : ℝ) := w.prodMk (ContinuousMap.const ℝ≥0 q)
  have hm : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ => pack p.1 p.2) :=
    ContinuousMap.measurable_iff_eval.mpr fun t =>
      ((ContinuousMap.measurable_eval t).comp measurable_fst).prodMk measurable_snd
  have hp : IdentDistrib (fun ω => pack (U ω) (Q ω)) (fun ω => pack (W ω) (Q' ω)) P P' := by
    apply identDistrib_continuous_of_fin_eval
      (hm.aemeasurable.comp_aemeasurable (hU.prodMk hQ))
      (hm.aemeasurable.comp_aemeasurable (hW.prodMk hQ'))
    intro n s
    exact (hfin n s).comp (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
  -- Read the continuous first coordinate and the second coordinate at zero.
  let unpack (f : C(ℝ≥0, ℝ × ℝ)) := (ContinuousMap.fst.comp f, (f 0).2)
  have hu : Measurable unpack :=
    (ContinuousMap.measurable_iff_eval.mpr fun t =>
      measurable_fst.comp (ContinuousMap.measurable_eval t)).prodMk
        (measurable_snd.comp (ContinuousMap.measurable_eval 0))
  have he (w : C(ℝ≥0, ℝ)) (q : ℝ) : unpack (pack w q) = (w, q) := by
    refine Prod.ext ?_ rfl
    ext t
    rfl
  simpa only [Function.comp_def, he] using hp.comp hu

private theorem output_pinned (M : Model) : output M 0 = 0 := by
  -- The admissible transform and the zero extension both start at zero.
  change extendFuture 0 futurePitmanPath (input M) 0 = 0
  unfold extendFuture
  split
  · exact futurePitmanPath_zero _
  · rfl

private theorem one_jump_output_half_joint (P : Measure Model) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => rows M i) P)
    (hind : iIndepFun (fun i M => rows M i) P) (c : ℝ) :
    IdentDistrib (fun M => (forwardIncrementHalfPath c (output M), workload M c))
      (fun p : Model × ℝ => (forwardIncrementHalfPath c (input p.1), p.2))
      P (P.prod (expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  -- The finite evaluation theorem supplies the joint law on the whole half-path.
  exact joint_half_path_of_finite
    ((continuous_forwardIncrementHalfPath c).measurable.comp measurable_output).aemeasurable
    ((continuous_forwardIncrementHalfPath c).measurable.comp
      (measurable_input.comp measurable_fst)).aemeasurable
    (one_jump_queue_cut P hB hind c).2.2.aemeasurable measurable_snd.aemeasurable
    (fun _ s => one_jump_output_finite_path P hB hind c s)

/-- The scalar future queue output has the input's two-sided Brownian law.
At every deterministic corner its entire continuous forward increment path is
independent of the rate-one exponential workload. The transform is (5.5) of
Biane–Bougerol–O'Connell §5.4 and the workload law is one_jump_queue_cut. -/
theorem one_jump_future_output_law (P : Measure Model) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => rows M i) P)
    (hind : iIndepFun (fun i M => rows M i) P) :
    ∃ V : Model → C(ℝ, ℝ), Measurable V ∧ (∀ M, V M 0 = 0) ∧
      (∀ᵐ M ∂P, ∀ t, V M t = input M t - 2 * (workload M t - workload M 0)) ∧
      IdentDistrib V input P P ∧
      ∀ c : ℝ, HasLaw (fun M => workload M c) (expMeasure 1) P ∧
        IndepFun (fun M => forwardIncrementHalfPath c (V M)) (fun M => workload M c) P := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let P' := P.prod (expMeasure 1)
  have hf : MeasurePreserving (Prod.fst : Model × ℝ → Model) P' P := measurePreserving_fst
  refine ⟨output, measurable_output, output_pinned, ?_, ?_, ?_⟩
  · -- The measurable representative agrees simultaneously at all real times.
    filter_upwards [one_jump_input_future_admissible P hB, input_zero_ae P hB] with M hM h0
    exact output_eq M hM h0
  · -- Standardize both paths by subtracting drift and dividing by the Brownian amplitude.
    let a := Real.sqrt 2
    let Z (w : C(ℝ, ℝ)) := a⁻¹ • (w - linearDriftPath 1)
    let H (w : C(ℝ≥0, ℝ)) :=
      a⁻¹ • (w - ⟨fun t : ℝ≥0 => (t : ℝ), NNReal.continuous_coe⟩)
    have hmZ : Measurable Z := by dsimp only [Z]; fun_prop
    have hmH : Measurable H := by dsimp only [H]; fun_prop
    have hD := (one_jump_brownian_sum_difference P hB hind).2.1
    have hInput : is_two_sided_brownian_with_drift input P 2 1 := by
      refine ⟨hD.1, ?_⟩
      have hz : linearDriftPath 0 = 0 := by ext t; simp [linearDriftPath]
      simpa only [add_sub_cancel_right, hz, sub_zero] using hD.2
    have he (c : ℝ) (w : C(ℝ, ℝ)) (t : ℝ≥0) :
        H (forwardIncrementHalfPath c w) t = Z w (c + t) - Z w c := by
      simp only [H, Z, forwardIncrementHalfPath_apply, ContinuousMap.smul_apply,
        ContinuousMap.sub_apply, smul_eq_mul, linearDriftPath, ContinuousMap.coe_mk, one_mul]
      ring
    -- Half-path equality transfers all normalized Brownian finite laws at each corner.
    have hforward (c : ℝ) : IsBrownianReal
        (fun t M => Z (output M) (c + (t : ℝ)) - Z (output M) c) P := by
      have hhalves := (one_jump_output_half_joint P hB hind c).comp
        (hmH.comp measurable_fst)
      have hRef := (hInput.2.reanchor_provider c).1.1
      refine ⟨⟨fun F => ?_⟩, Eventually.of_forall fun M => ?_⟩
      · have hev : Measurable (fun w : C(ℝ≥0, ℝ) => fun i : F => w i.val) :=
          Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
        have h := hhalves.comp hev
        have hr := (hRef.toIsPreBrownianReal.hasLaw F).fun_comp hf.hasLaw
        have hr' : HasLaw (fun p : Model × ℝ => fun i : F =>
            H (forwardIncrementHalfPath c (input p.1)) i.val) (BrownianReal.projectiveFamily F) P'
              := by
          refine hr.congr (Eventually.of_forall fun p => ?_)
          funext i
          change H (forwardIncrementHalfPath c (input p.1)) i.val =
            Z (input p.1) ((i.val : ℝ) + c) - Z (input p.1) c
          rw [he, add_comm c]
        have hl : HasLaw (fun M => fun i : F =>
            H (forwardIncrementHalfPath c (output M)) i.val) (BrownianReal.projectiveFamily F) P :=
          h.symm.hasLaw hr'
        refine hl.congr (Eventually.of_forall fun M => ?_)
        funext i
        exact (he c (output M) i.val).symm
      · exact (((Z (output M)).continuous.comp
          (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    have hZ0 : ∀ᵐ M ∂P, Z (output M) 0 = 0 := Eventually.of_forall fun M => by
      change a⁻¹ * (output M 0 - 1 * 0) = 0
      rw [output_pinned, mul_zero, sub_self, mul_zero]
    -- The two-sided characterization uses a corner below every evaluation and the pin.
    have hBOut := StationaryOCY.TwoOutput.two_sided_brownian_of_forward_increments P
      (Z ∘ output) (Z ∘ input) (hmZ.comp measurable_output).aemeasurable hZ0 hInput.2 hforward
    exact identDistrib_two_sided_brownian_with_drift_provider P P output input 2 1
      ⟨hInput.1, hBOut⟩ hInput
  · intro c
    -- The reference half-path and workload live on separate product coordinates.
    have h := one_jump_output_half_joint P hB hind c
    have href : Measurable (fun M : Model => forwardIncrementHalfPath c (input M)) :=
      (continuous_forwardIncrementHalfPath c).measurable.comp measurable_input
    have hInd := indepFun_prod (μ := P) (ν := expMeasure 1) href
      (measurable_id : Measurable (id : ℝ → ℝ))
    have hQ := (one_jump_queue_cut P hB hind c).2.2
    exact ⟨hQ, indepFun_of_identDistrib_pair hInd h.symm⟩

end PathLaws.DL
