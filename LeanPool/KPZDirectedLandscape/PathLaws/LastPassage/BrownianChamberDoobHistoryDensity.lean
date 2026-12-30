/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobFiniteLaws
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeFiniteLaws

/-! # Ambient Brownian chamber entrance histories -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace PathLaws

/-- The empty ambient entrance history is a point mass, by
`brownianChamberEntranceHistoryLaw`. -/
theorem brownianChamberEntranceHistoryLaw_ambient_empty (n : ℕ) (t : ℕ → ℝ≥0) :
    (brownianChamberEntranceHistoryLaw n t 0).map (fun Y j => (Y j).val) =
      Measure.dirac (Fin.elim0 : Fin 0 → Fin n → ℝ) := by
  -- The unique empty history remains the unique empty ambient history.
  rw [brownianChamberEntranceHistoryLaw, Measure.map_dirac]
  congr 1
  funext j
  exact Fin.elim0 j

/-- The one-time ambient history is the mapped Gaussian entrance density, by
`brownianChamberEntranceHistoryLaw_one` and `brownianChamberEntranceMeasure_map`. -/
theorem brownianChamberEntranceHistoryLaw_ambient_one (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) :
    (brownianChamberEntranceHistoryLaw n t 1).map (fun Y j => (Y j).val) =
      (((volume : Measure (Fin n → ℝ)).withDensity (fun y =>
        ENNReal.ofReal ((∏ j : Fin n, gaussianPDFReal 0 (t 0) (y j)) *
          (Matrix.vandermonde y).det * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (y j - y i) / ((t 0 : ℝ) * ((j : ℝ) - (i : ℝ))))))).restrict
              {y | StrictMono y}).map (fun y (_ : Fin 1) => y) := by
  -- Transfer the literal one-time law to ambient coordinates.
  rw [brownianChamberEntranceHistoryLaw_one n t ht]
  have hc : Measurable (fun y : BrownianChamber n => fun _ : Fin 1 => y) :=
    Measurable.of_eval (fun _ => measurable_id)
  have ha : Measurable (fun Y : Fin 1 → BrownianChamber n => fun j => (Y j).val) :=
    Measurable.of_eval (fun j => measurable_subtypeVal.comp (measurable_pi_apply j))
  have hb : Measurable (fun y : Fin n → ℝ => fun _ : Fin 1 => y) :=
    Measurable.of_eval (fun _ => measurable_id)
  rw [Measure.map_map ha hc]
  change Measure.map ((fun y : Fin n → ℝ => fun _ : Fin 1 => y) ∘ Subtype.val) _ = _
  rw [← Measure.map_map hb measurable_subtypeVal, brownianChamberEntranceMeasure_map]

private theorem lintegral_ascending_observation_volume_rev {n k : ℕ}
    (F : (Fin k → Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ z in {z : Fin k → Fin n → ℝ | ∀ j, StrictMono (z j)}, F (z ∘ Fin.rev) ∂volume) =
      ∫⁻ z in {z : Fin k → Fin n → ℝ | ∀ j, StrictMono (z j)}, F z ∂volume := by
  -- Reversing observation indices preserves product volume and the chamber.
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin k => Fin n → ℝ) Fin.revPerm
  have he (z : Fin k → Fin n → ℝ) : e z = z ∘ Fin.rev := by
    funext i
    simpa only [e, Fin.revPerm_apply, Fin.rev_rev, Function.comp_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin k => Fin n → ℝ) Fin.revPerm z
        i.rev)
  have hp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin k => Fin n → ℝ) Fin.revPerm
  have hset : e ⁻¹' {z : Fin k → Fin n → ℝ | ∀ j, StrictMono (z j)} =
      {z | ∀ j, StrictMono (z j)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, he, Function.comp_apply]
    constructor
    · intro h j
      simpa only [Fin.rev_rev] using h j.rev
    · intro h j
      exact h j.rev
  have h := hp.setLIntegral_comp_preimage_emb e.measurableEmbedding F
    {z : Fin k → Fin n → ℝ | ∀ j, StrictMono (z j)}
  rw [hset] at h
  simpa only [he] using h

/-- The chamber-restricted product volume separates at the final observation,
by reversing indices in `DL.lintegral_ascending_observation_volume_cons`. -/
theorem lintegral_ascending_observation_volume_snoc {n k : ℕ}
    (F : (Fin (k + 1) → Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in {z : Fin (k + 1) → Fin n → ℝ | ∀ j, StrictMono (z j)}, F z ∂volume) =
    ∫⁻ a in {a : Fin k → Fin n → ℝ | ∀ j, StrictMono (a j)},
      ∫⁻ b in {b : Fin n → ℝ | StrictMono b}, F (Fin.snoc a b) ∂volume ∂volume := by
  -- Reverse the history and apply the accepted chamber-restricted cons formula.
  have hrev : Measurable (fun z : Fin (k + 1) → Fin n → ℝ => F (z ∘ Fin.rev)) :=
    hF.comp (Measurable.of_eval (fun j => measurable_pi_apply j.rev))
  rw [← lintegral_ascending_observation_volume_rev F,
    DL.lintegral_ascending_observation_volume_cons _ hrev]
  simp_rw [Fin.cons_comp_rev]
  -- Tonelli puts the prefix first; reversing the prefix restores its original order.
  have hm : Measurable (fun p : (Fin n → ℝ) × (Fin k → Fin n → ℝ) =>
      F (Fin.snoc (p.2 ∘ Fin.rev) p.1)) := by
    apply hF.comp
    apply Measurable.of_eval
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.snoc_last] using (measurable_fst : Measurable
        (Prod.fst : (Fin n → ℝ) × (Fin k → Fin n → ℝ) → Fin n → ℝ))
    · simp only [Fin.snoc_castSucc, Function.comp_apply]
      exact (measurable_pi_apply i.rev).comp measurable_snd
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact lintegral_ascending_observation_volume_rev
    (fun z => ∫⁻ b in {b : Fin n → ℝ | StrictMono b}, F (Fin.snoc z b) ∂volume)

/-- Appending a positive-time Doob transition integrates the literal determinant
density, by `brownianChamberDoobKernel_map` and `Measure.lintegral_compProd`. -/
theorem brownianChamberEntranceHistoryLaw_snoc_lintegral (n k : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) (hgap : 0 < t (k + 1) - t k)
    (F : (Fin (k + 2) → Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ Y, F (fun j => (Y j).val) ∂brownianChamberEntranceHistoryLaw n t (k + 2)) =
      ∫⁻ X, ∫⁻ y in {y : Fin n → ℝ | StrictMono y},
        ENNReal.ofReal (((Matrix.of fun i j : Fin n =>
          gaussianPDFReal ((X (Fin.last k)).val i) (t (k + 1) - t k) (y j)).det *
          (Matrix.vandermonde y).det) / (Matrix.vandermonde (X (Fin.last k)).val).det) *
          F (Fin.snoc (fun j => (X j).val) y) ∂volume
        ∂brownianChamberEntranceHistoryLaw n t (k + 1) := by
  let : IsProbabilityMeasure (brownianChamberEntranceHistoryLaw n t (k + 1)) :=
    brownianChamberEntranceHistoryLaw_isProbabilityMeasure n t ht _
  let : IsMarkovKernel (brownianChamberEntranceHistoryKernel n t (k + 1)) :=
    brownianChamberEntranceHistoryKernel_isMarkov n t ht _
  let G : (Fin (k + 2) → BrownianChamber n) → ℝ≥0∞ := fun Y => F (fun j => (Y j).val)
  have hG : Measurable G := hF.comp (Measurable.of_eval (fun j =>
    measurable_subtypeVal.comp (measurable_pi_apply j)))
  -- Unpack the actual snoc history and its kernel product.
  change (∫⁻ Y, G Y ∂brownianChamberEntranceHistoryLaw n t (k + 2)) = _
  rw [brownianChamberEntranceHistoryLaw, lintegral_map hG (measurable_snoc_history n (k + 1))]
  have hs := Measure.lintegral_compProd (hG.comp (measurable_snoc_history n (k + 1)))
    (μ := brownianChamberEntranceHistoryLaw n t (k + 1))
    (κ := brownianChamberEntranceHistoryKernel n t (k + 1))
  simp only [Function.comp_def] at hs
  rw [hs]
  apply lintegral_congr
  intro X
  -- Map the endpoint to ambient coordinates and insert the Doob density.
  have htest : Measurable (fun y : Fin n → ℝ => F (Fin.snoc (fun j => (X j).val) y)) := by
    apply hF.comp
    apply Measurable.of_eval
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      exact measurable_id
    · simpa only [Fin.snoc_castSucc] using (measurable_const : Measurable (fun _ : Fin n → ℝ => (X
      i).val))
  have hco : (fun y : BrownianChamber n => G (Fin.snoc X y)) =
      (fun y : Fin n → ℝ => F (Fin.snoc (fun j => (X j).val) y)) ∘ Subtype.val := by
    funext y
    dsimp only [G, Function.comp_def]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
  change (∫⁻ y, G (Fin.snoc X y) ∂brownianChamberDoobKernel (t (k + 1) - t k) (X (Fin.last k))) = _
  rw [hco]
  change (∫⁻ y, F (Fin.snoc (fun j => (X j).val) y.val) ∂brownianChamberDoobKernel (t (k + 1) - t k)
      (X
    (Fin.last k))) = _
  rw [← lintegral_map htest measurable_subtypeVal, brownianChamberDoobKernel_map _ hgap]
  rw [setLIntegral_withDensity_eq_lintegral_mul₀' ?_ htest.aemeasurable
    (measurableSet_brownian_chamber n)]
  · rfl
  · exact ((measurable_brownian_chamber_density (t (k + 1) - t k)).comp
    (measurable_const.prodMk measurable_id)).aemeasurable

/-- The one-time entrance history has its Gaussian density against the
restricted ambient history volume, by `brownianChamberEntranceHistoryLaw_ambient_one`
and `volume_preserving_funUnique`. -/
theorem brownianChamberEntranceHistoryLaw_ambient_one_density (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) :
    (brownianChamberEntranceHistoryLaw n t 1).map (fun Y j => (Y j).val) =
      (volume.restrict {z : Fin 1 → Fin n → ℝ | ∀ j, StrictMono (z j)}).withDensity
        (fun z => ENNReal.ofReal ((∏ j : Fin n, gaussianPDFReal 0 (t 0) (z 0 j)) *
          (Matrix.vandermonde (z 0)).det * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (z 0 j - z 0 i) / ((t 0 : ℝ) * ((j : ℝ) - (i : ℝ)))))) := by
  -- Move the one-time density along the measure-preserving singleton equivalence.
  rw [brownianChamberEntranceHistoryLaw_ambient_one n t ht]
  let e := (MeasurableEquiv.funUnique (Fin 1) (Fin n → ℝ)).symm
  have he : ∀ y : Fin n → ℝ, e y = fun _ : Fin 1 => y := fun _ => rfl
  have hp : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) (Fin n
    → ℝ)).symm
  have hC : MeasurableSet {y : Fin n → ℝ | StrictMono y} := measurableSet_brownian_chamber n
  ext A hA
  change (Measure.map e _) A = _
  rw [Measure.map_apply e.measurable hA,
    Measure.restrict_apply (hA.preimage e.measurable),
    withDensity_apply _ ((hA.preimage e.measurable).inter hC),
    withDensity_apply _ hA, Measure.restrict_restrict hA]
  -- The singleton equivalence pulls both the event and the chamber back exactly.
  have hs : e ⁻¹' (A ∩ {z : Fin 1 → Fin n → ℝ | ∀ j, StrictMono (z j)}) =
      (fun y : Fin n → ℝ => fun _ : Fin 1 => y) ⁻¹' A ∩ {y | StrictMono y} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, he]
    constructor
    · intro h; exact ⟨h.1, h.2 0⟩
    · intro h; exact ⟨h.1, fun _ => h.2⟩
  have hi := hp.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun z : Fin 1 → Fin n → ℝ => ENNReal.ofReal
      ((∏ j : Fin n, gaussianPDFReal 0 (t 0) (z 0 j)) *
        (Matrix.vandermonde (z 0)).det * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (z 0 j - z 0 i) / ((t 0 : ℝ) * ((j : ℝ) - (i : ℝ))))))
    (A ∩ {z : Fin 1 → Fin n → ℝ | ∀ j, StrictMono (z j)})
  rw [hs] at hi
  have heq : (e : (Fin n → ℝ) → (Fin 1 → Fin n → ℝ)) = fun y _ => y := funext he
  rw [heq]
  simpa only [he] using hi

/-- Every factor in the finite Doob transition product is nonnegative on
strictly ordered histories, by `brownian_chamber_det_nonneg_unconditional`
and `vandermonde_det_pos_of_strictMono`. -/
theorem brownianChamber_transition_product_nonneg {n k : ℕ} (t : ℕ → ℝ≥0)
    (ht : StrictMono (fun i : Fin (k + 1) => t i))
    (z : Fin (k + 1) → Fin n → ℝ) (hz : ∀ j, StrictMono (z j)) :
    0 ≤ ∏ l : Fin k,
      ((Matrix.of fun i j : Fin n => gaussianPDFReal (z l.castSucc i)
        (t l.succ - t l.castSucc) (z l.succ j)).det *
        (Matrix.vandermonde (z l.succ)).det / (Matrix.vandermonde (z l.castSucc)).det) := by
  -- Strict time order gives positive gaps, and each determinant is nonnegative.
  apply Finset.prod_nonneg
  intro l _
  have hgap : 0 < t l.succ - t l.castSucc := tsub_pos_iff_lt.mpr (ht l.castSucc_lt_succ)
  exact div_nonneg
    (mul_nonneg (brownian_chamber_det_nonneg_unconditional _ hgap
      ⟨z l.castSucc, hz l.castSucc⟩ ⟨z l.succ, hz l.succ⟩)
      (vandermonde_det_pos_of_strictMono _ (hz l.succ)).le)
    (vandermonde_det_pos_of_strictMono _ (hz l.castSucc)).le

private theorem measurable_weighted_snoc {n k : ℕ}
    (d : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞) (hd : Measurable d)
    (F : (Fin (k + 2) → Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun p : (Fin (k + 1) → Fin n → ℝ) × (Fin n → ℝ) =>
      d (p.1 (Fin.last k), p.2) * F (Fin.snoc p.1 p.2)) := by
  -- Both the last-coordinate pair and the appended history are measurable.
  apply Measurable.mul
  · exact hd.comp (((measurable_pi_apply (Fin.last k)).comp measurable_fst).prodMk measurable_snd)
  · apply hF.comp
    apply Measurable.of_eval
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.snoc_last] using (measurable_snd :
        Measurable (Prod.snd : (Fin (k + 1) → Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ))
    · simpa only [Fin.snoc_castSucc, Function.comp_def] using
        (measurable_pi_apply i).comp measurable_fst

/-- The ambient image of the actual entrance history has its joint Gaussian
entrance and Doob transition density on the strictly ordered observations
(DOV SS:brownian, `brownianChamberEntranceHistoryLaw`). -/
theorem brownianChamberEntranceHistoryLaw_ambient_density (n k : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) (hs : StrictMono (fun i : Fin (k + 1) => t i)) :
    (brownianChamberEntranceHistoryLaw n t (k + 1)).map (fun Y j => (Y j).val) =
      (volume.restrict {z : Fin (k + 1) → Fin n → ℝ | ∀ j, StrictMono (z j)}).withDensity
        (fun z => ENNReal.ofReal
          (((∏ i : Fin n, gaussianPDFReal 0 (t 0) (z 0 i)) *
            (Matrix.vandermonde (z 0)).det *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              (z 0 j - z 0 i) / ((t 0 : ℝ) * ((j : ℝ) - (i : ℝ))))) *
            ∏ l : Fin k,
              ((Matrix.of fun i j : Fin n => gaussianPDFReal (z l.castSucc i)
                (t l.succ - t l.castSucc) (z l.succ j)).det *
                (Matrix.vandermonde (z l.succ)).det /
                (Matrix.vandermonde (z l.castSucc)).det))) := by
  let E (x : Fin n → ℝ) :=
    (∏ i : Fin n, gaussianPDFReal 0 (t 0) (x i)) * (Matrix.vandermonde x).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) / ((t 0 : ℝ) * ((j : ℝ) - (i : ℝ))))
  let D (s : ℝ≥0) (x y : Fin n → ℝ) :=
    (Matrix.of fun i j : Fin n => gaussianPDFReal (x i) s (y j)).det *
      (Matrix.vandermonde y).det / (Matrix.vandermonde x).det
  let P (m : ℕ) (z : Fin (m + 1) → Fin n → ℝ) :=
    ∏ l : Fin m, D (t l.succ - t l.castSucc) (z l.castSucc) (z l.succ)
  let W (m : ℕ) (z : Fin (m + 1) → Fin n → ℝ) := ENNReal.ofReal (E (z 0) * P m z)
  let A (m : ℕ) : Set (Fin (m + 1) → Fin n → ℝ) := {z | ∀ j, StrictMono (z j)}
  let C : Set (Fin n → ℝ) := {y | StrictMono y}
  -- The literal finite-dimensional factors are measurable in all observations.
  have hv : Continuous (fun x : Fin n → ℝ => (Matrix.vandermonde x).det) := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun x : Fin n → ℝ => x i ^ (j : ℕ))
    fun_prop
  have hE : Measurable E := by
    have hg : Measurable (fun x : Fin n → ℝ => ∏ i, gaussianPDFReal 0 (t 0) (x i)) :=
      Finset.measurable_prod _ fun i _ =>
        (measurable_gaussianPDFReal 0 (t 0)).comp (measurable_pi_apply i)
    apply (hg.mul hv.measurable).mul
    apply Finset.measurable_prod
    intro i _
    apply Finset.measurable_prod
    intro j _
    exact ((measurable_pi_apply j).sub (measurable_pi_apply i)).div measurable_const
  have hD (s : ℝ≥0) : Measurable (Function.uncurry (D s)) := by
    dsimp only [D, Function.uncurry]
    apply Measurable.div _ (hv.comp continuous_fst).measurable
    apply Measurable.mul _ (hv.comp continuous_snd).measurable
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      gaussianPDFReal (p.1 i) s (p.2 j))
    unfold gaussianPDFReal
    fun_prop
  have hW (m : ℕ) : Measurable (W m) := by
    apply Measurable.ennreal_ofReal
    apply (hE.comp (measurable_pi_apply 0)).mul
    apply Finset.measurable_prod
    intro l _
    change Measurable (fun z : Fin (m + 1) → Fin n → ℝ =>
      D (t l.succ - t l.castSucc) (z l.castSucc) (z l.succ))
    simpa only [Function.comp_def, Function.uncurry] using (hD (t l.succ - t l.castSucc)).comp
      ((measurable_pi_apply (X := fun _ : Fin (m + 1) => Fin n → ℝ) l.castSucc).prodMk
        (measurable_pi_apply l.succ))
  change _ = (volume.restrict (A k)).withDensity (W k)
  induction k with
  | zero =>
    -- The singleton has the entrance law and an empty transition product.
    simpa only [W, E, P, Finset.univ_eq_empty, Finset.prod_empty, mul_one, A] using
      brownianChamberEntranceHistoryLaw_ambient_one_density n t ht
  | succ k ih =>
    -- Restrict the time guard to the prefix and isolate the last positive gap.
    have hp : StrictMono (fun i : Fin (k + 1) => t i) :=
      fun i j hij => hs (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hgap : 0 < t (k + 1) - t k := tsub_pos_iff_lt.mpr
      (hs (a := (Fin.last k).castSucc) (b := (Fin.last k).succ) (Fin.last k).castSucc_lt_succ)
    let d := D (t (k + 1) - t k)
    -- Test the two measures against an arbitrary measurable nonnegative function.
    apply Measure.ext_of_lintegral
    intro F hF
    let G (a : Fin (k + 1) → Fin n → ℝ) (b : Fin n → ℝ) :=
      ENNReal.ofReal (d (a (Fin.last k)) b) * F (Fin.snoc a b)
    have hG : Measurable (Function.uncurry G) :=
      measurable_weighted_snoc _ (hD (t (k + 1) - t k)).ennreal_ofReal F hF
    have htest : Measurable (fun a => ∫⁻ b in C, G a b ∂volume) :=
      hG.lintegral_prod_right
    have hcoe (m : ℕ) : Measurable (fun Y : Fin m → BrownianChamber n => fun j => (Y j).val) :=
      Measurable.of_eval (fun j => measurable_subtypeVal.comp (measurable_pi_apply j))
    -- Expand the actual history kernel, then transfer its prefix by the induction hypothesis.
    rw [lintegral_map hF (hcoe _),
      brownianChamberEntranceHistoryLaw_snoc_lintegral n k t ht hgap F hF]
    change (∫⁻ X, (∫⁻ b in C, G (fun j => (X j).val) b ∂volume)
      ∂brownianChamberEntranceHistoryLaw n t (k + 1)) = _
    rw [← lintegral_map htest (hcoe _), ih hp,
      lintegral_withDensity_eq_lintegral_mul _ (hW k) htest,
      lintegral_withDensity_eq_lintegral_mul _ (hW (k + 1)) hF]
    -- Split the reference volume into the same prefix and endpoint chamber volumes.
    change _ = ∫⁻ z in A (k + 1), (W (k + 1) * F) z ∂volume
    rw [lintegral_ascending_observation_volume_snoc _ ((hW (k + 1)).mul hF)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (DL.measurableSet_finite_ascending_observations :
      MeasurableSet (A k))] with a ha
    change W k a * (∫⁻ b in C, G a b ∂volume) = _
    have hGa : Measurable (G a) := by
      simpa only [Function.comp_def, Function.uncurry, id_eq] using
        hG.comp (measurable_const.prodMk (measurable_id (α := Fin n → ℝ)))
    rw [← lintegral_const_mul _ hGa]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_brownian_chamber n :
      MeasurableSet C)] with b hb
    -- Reindex the finite product and append exactly the final Doob determinant ratio.
    have hprod : P (k + 1) (Fin.snoc a b) = P k a * d (a (Fin.last k)) b := by
      simp only [P, Fin.prod_univ_castSucc (n := k), Fin.snoc_castSucc,
        Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
        Nat.succ_eq_add_one, d]
    have hpre : 0 ≤ P k a := brownianChamber_transition_product_nonneg t hp a ha
    have hend : 0 ≤ d (a (Fin.last k)) b :=
      div_nonneg (mul_nonneg (brownian_chamber_det_nonneg_unconditional _ hgap
        ⟨a (Fin.last k), ha (Fin.last k)⟩ ⟨b, hb⟩)
        (vandermonde_det_pos_of_strictMono _ hb).le)
        (vandermonde_det_pos_of_strictMono _ (ha (Fin.last k))).le
    -- Split the nonnegative factors inside ofReal and reassociate the test weight.
    change W k a * (ENNReal.ofReal (d (a (Fin.last k)) b) * F (Fin.snoc a b)) =
      W (k + 1) (Fin.snoc a b) * F (Fin.snoc a b)
    have hzero : Fin.snoc (α := fun _ => Fin n → ℝ) a b 0 = a 0 := by
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    simp only [W, hzero, hprod, ENNReal.ofReal_mul' hpre, ENNReal.ofReal_mul' (mul_nonneg hpre
      hend),
      ENNReal.ofReal_mul' hend, mul_assoc]

end PathLaws
