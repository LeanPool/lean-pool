/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeBrownianJointLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryOrderedPathLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryPassageSummableError
import LeanPool.KPZDirectedLandscape.PathLaws.Measure.OrderedPathCouplingAux
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryGridIncidence
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryPassageBrownianError
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBrownianCellOscillation
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAffineRowLaw
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.IndependentCoordinates
/-! The summable actual Airy passage error in DOV Theorem T:airy-lp. -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal
open PathLaws PathLaws.BrownianBridgeGibbs
open PathLaws.LastPassage.AiryBridgeGraph PathLaws.LastPassage.AiryBridgeCellGluing
open PathLaws.LastPassage.AiryBridgeGridMixture PathLaws.LastPassage.AiryBridgeBrownianDecomposition
open PathLaws.LastPassage.AiryBridgeRepresentationLaw PathLaws.LastPassage.AiryBridgeConcatenatedLaw

noncomputable section

namespace PathLaws.DL

private abbrev Slab (x : ℝ) := Icc (0 : ℝ) x
private abbrev GridSample (x : ℝ) (k ℓ : ℕ) :=
  legalGrids k ℓ × ((Fin (2 * k) → C(ℝ≥0, ℝ)) × (Fin (2 * k) → C(Slab x, ℝ)))
private abbrev Sample (x : ℝ) (k ℓ : ℕ) := LineEnsemble × GridSample x k ℓ
private def topSlab (x : ℝ) (k : ℕ) (L : LineEnsemble) (i : Fin k) := (L i.val).restrict (Slab x)
private def bridgeTop {x : ℝ} {k ℓ : ℕ} (p : GridSample x k ℓ) (i : Fin k) := p.2.2 ⟨i.val,
  by omega⟩
private def bridgeLinear {x : ℝ} (hx : 0 < x) {k ℓ : ℕ} (hℓ : 0 < ℓ)
    (p : GridSample x k ℓ) (i : Fin (2 * k)) : C(Slab x, ℝ) :=
  meshInterpolation x hx hℓ (fun j =>
    (p.2.2 i - varianceTwoRowPath x (p.2.1 i)) (meshNode x hx ℓ hℓ j))
private abbrev bridgeResidual {x : ℝ} (hx : 0 < x) {k ℓ : ℕ} (hℓ : 0 < ℓ)
    (p : GridSample x k ℓ) (i : Fin (2 * k)) : C(Slab x, ℝ) :=
  p.2.2 i - varianceTwoRowPath x (p.2.1 i) - bridgeLinear hx hℓ p i
private abbrev MeshSupport {x : ℝ} (hx : 0 < x) {k ℓ : ℕ} (hℓ : 0 < ℓ) (δ : ℝ)
    (p : GridSample x k ℓ) :=
  (∀ i j, bridgeResidual hx hℓ p i (meshNode x hx ℓ hℓ j) = 0) ∧
  ∀ i r, (componentRows (adjacency δ p.1.1) (i, r)).card = 1 →
    (bridgeResidual hx hℓ p i).restrict (cell x ℓ r) = 0

private theorem lift_grid_sample (k ℓ : ℕ) (x : ℝ) (hx : 0 < x) (hℓ : 0 < ℓ) (δ : ℝ)
    (P : Measure LineEnsemble) [IsProbabilityMeasure P]
    (hlegal : ∀ᵐ L ∂P, observations (2 * k) ℓ x L ∈ legalGrids k ℓ)
    (π : Measure ((Fin k → C(Slab x, ℝ)) × (Fin k → C(Slab x, ℝ)))) [IsProbabilityMeasure π]
    (ha : π.fst = P.map (topSlab x k))
    (hb : π.snd = (gridMixture k ℓ x hx hℓ δ P hlegal).map
      (fun (f : Fin (2 * k) → C(Slab x, ℝ)) (i : Fin k) => f ⟨i.val, by omega⟩)) :
    ∃ Γ : Measure (Sample x k ℓ), IsProbabilityMeasure Γ ∧ Γ.fst = P ∧
      Γ.map (fun p => p.2.1) = legalObservationLaw k ℓ x P ∧
      Γ.map (fun p => p.2.2.1) = (Measure.pi fun _ : Fin (2 * k) => standardWienerPathLaw.toMeasure)
        ∧
      Γ.real {p | topSlab x k p.1 ≠ bridgeTop p.2} = π.real {p | p.1 ≠ p.2} ∧
      ∀ᵐ p ∂Γ, MeshSupport hx hℓ δ p.2 := by
  let ν := legalObservationLaw k ℓ x P
  have : IsProbabilityMeasure (ν.map Subtype.val) := by
    rw [map_legalObservationLaw k ℓ x P hlegal]
    infer_instance
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_of_map
    measurable_subtype_coe.aemeasurable
  -- Lift the particular sample supplied by the decomposition theorem.
  obtain ⟨J, hp, hB, hW, hsupport⟩ := exists_gridMixture_brownian_decomposition x hx hℓ δ ν
  let : IsProbabilityMeasure J := hp
  have hf : Measurable (topSlab x k) := Measurable.of_eval fun i =>
    (ContinuousMap.continuous_restrict (Icc 0 x)).measurable.comp (measurable_pi_apply i.val)
  have hg : Measurable (bridgeTop (x := x) (k := k) (ℓ := ℓ)) := Measurable.of_eval fun _ =>
    (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  let proj (f : Fin (2 * k) → C(Slab x, ℝ)) (i : Fin k) := f ⟨i.val, by omega⟩
  have hproj : Measurable proj := Measurable.of_eval fun _ => measurable_pi_apply _
  have hmap : J.map (Prod.snd ∘ Prod.snd) = gridMixture k ℓ x hx hℓ δ P hlegal := by
    have he := congrArg Measure.snd (hB.trans (jointGridLaw_marginals x hx hℓ δ ν).1.symm)
    simp only [Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd)]
      at he
    exact he.trans (jointGridLaw_gridMixture k ℓ x hx hℓ δ P hlegal)
  have hgLaw : π.snd = J.map (bridgeTop (x := x) (k := k) (ℓ := ℓ)) := by
    rw [hb, ← hmap, Measure.map_map hproj (measurable_snd.comp measurable_snd)]; rfl
  let : StandardBorelSpace (legalGrids k ℓ) := (measurableSet_legalGrids k ℓ).standardBorel
  let : StandardBorelSpace (Fin (2 * k) → C(ℝ≥0, ℝ)) := inferInstance
  let : StandardBorelSpace (Fin (2 * k) → C(Slab x, ℝ)) := inferInstance
  obtain ⟨Γ, hΓ, hfst, hsnd, hpair⟩ := exists_joint_observation_coupling_lift P J hf hg π ha hgLaw
  let F (p : Sample x k ℓ) := (p.2.1, p.2.2.1)
  have hj : Γ.map F = ν.prod (Measure.pi fun _ : Fin (2 * k) => standardWienerPathLaw.toMeasure)
    := by
    change Γ.map ((Prod.map id Prod.fst : GridSample x k ℓ → _) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_id.prodMap measurable_fst) measurable_snd, ← Measure.snd,
      hsnd]; exact hW
  have hF : Measurable F := by fun_prop
  refine ⟨Γ, hΓ, hfst, ?_, ?_, ?_, ?_⟩
  · change Γ.map (Prod.fst ∘ F) = _
    rw [← Measure.map_map measurable_fst hF, hj, Measure.map_fst_prod, measure_univ, one_smul]
  · change Γ.map (Prod.snd ∘ F) = _
    rw [← Measure.map_map measurable_snd hF, hj, Measure.map_snd_prod, measure_univ, one_smul]
  · have hm : MeasurableSet {p : (Fin k → C(Slab x, ℝ)) ×
        (Fin k → C(Slab x, ℝ)) | p.1 ≠ p.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [← hpair, map_measureReal_apply (hf.prodMap hg) hm]; rfl
  · rw [← hsnd] at hsupport
    exact (ae_of_ae_map measurable_snd.aemeasurable hsupport).mono fun _ hp =>
      ⟨fun i j => (hp.2.1 i j).2, hp.2.2⟩
private abbrev rows (n : ℕ) := n + 2
private abbrev mesh (x : ℝ) (n : ℕ) := ⌈x * (rows n : ℝ) ^ ((6 : ℝ) / 7)⌉₊
private abbrev meshGap (n : ℕ) := (rows n : ℝ) ^ (-(8 : ℝ) / 21)
private abbrev oscScale (n d : ℕ) := (rows n : ℝ) ^ (-(3 : ℝ) / 7) * Real.log (rows n) ^ d
private abbrev rankScale (k d : ℕ) := (k : ℝ) ^ ((3 : ℝ) / 7) * Real.log k ^ d
private abbrev budget (n d : ℕ) := rankScale (n + 1) d
private abbrev center (x : ℝ) (n : ℕ) := 2 * Real.sqrt (2 * rows n * x)
private abbrev interval (x : ℝ) (hx : 0 < x) : TimeInterval := ⟨(0, x), hx.le⟩
private theorem mesh_pos (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 < mesh x n :=
  Nat.ceil_pos.mpr (mul_pos hx (Real.rpow_pos_of_pos (by positivity) _))
private theorem one_lt_rows (n : ℕ) : (1 : ℝ) < (rows n : ℝ) := by
  dsimp [rows]
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) n]

private theorem mesh_le (x : ℝ) (hx : 0 < x) (n : ℕ) :
    (mesh x n : ℝ) ≤ (x + 1) * (rows n : ℝ) ^ ((6 : ℝ) / 7) := by
  have h := Real.one_le_rpow (one_lt_rows n).le (by norm_num : 0 ≤ (6 : ℝ) / 7)
  exact (Nat.ceil_lt_add_one (show 0 ≤ x * (rows n : ℝ) ^ ((6 : ℝ) / 7) by positivity)).le.trans (by
    linarith)
private def extendSlab {x : ℝ} (hx : 0 < x) (w : C(Slab x, ℝ)) : C(ℝ, ℝ) :=
  w.comp ⟨projIcc 0 x hx.le, continuous_projIcc⟩
private theorem extendSlab_apply {x : ℝ} (hx : 0 < x) (w : C(Slab x, ℝ)) (u : Slab x) :
    extendSlab hx w u = w u := by
  change w (projIcc 0 x hx.le u) = w u; rw [projIcc_of_mem hx.le u.2]
private theorem passage_congr_slab {m : ℕ} {x : ℝ} (hx : 0 < x) (f g : RowProfiles m)
    (h : ∀ i (u : Slab x), f i u = g i u) :
    lastPassage f (interval x hx) = lastPassage g (interval x hx) := by
  unfold lastPassage
  congr 2
  funext t
  unfold pathLength
  congr 1
  funext j
  have hmem (q : Fin (m + 2)) :
      Simplex.withEndpoints m 0 x t.val q ∈ Slab x := by
    refine Fin.cases ?_ (fun q => Fin.lastCases ?_ (fun i => ?_) q) q
    · simp [Simplex.withEndpoints, hx.le]
    · simp [Simplex.withEndpoints, hx.le]
    · simpa [Simplex.withEndpoints] using (show t.val i ∈ Slab x from ⟨t.2.1.1 i, t.2.1.2 i⟩)
  exact congrArg₂ Sub.sub (h j ⟨_, hmem j.succ⟩) (h j ⟨_, hmem j.castSucc⟩)
private def cellPoint {x : ℝ} (hx : 0 < x) {ℓ : ℕ} (hℓ : 0 < ℓ) (r : Fin ℓ)
    (u : Icc (meshTime x ℓ r.castSucc) (meshTime x ℓ r.succ)) : Slab x :=
  (cellHomeomorph x hx ℓ hℓ r).symm u |>.val
private def cellBad {x : ℝ} (hx : 0 < x) {k ℓ : ℕ} (hℓ : 0 < ℓ) (a : ℝ) :
    Set (Fin k → C(Slab x, ℝ)) :=
  {f | ∃ (i : Fin k) (r : Fin ℓ)
      (u v : Icc (meshTime x ℓ r.castSucc) (meshTime x ℓ r.succ)),
      a < |f i (cellPoint hx hℓ r u) - f i (cellPoint hx hℓ r v)|}
private theorem measurableSet_cellBad {x : ℝ} (hx : 0 < x) {k ℓ : ℕ}
    (hℓ : 0 < ℓ) (a : ℝ) : MeasurableSet (cellBad (k := k) hx hℓ a) := by
  -- A strict oscillation event is a union of open events at fixed pairs of times.
  unfold cellBad
  simp only [ofPred_exists]
  refine (isOpen_iUnion fun i => isOpen_iUnion fun r => isOpen_iUnion fun u =>
    isOpen_iUnion fun v => isOpen_lt continuous_const ?_).measurableSet
  exact (((continuous_eval_const _).comp (continuous_apply i)).sub
    ((continuous_eval_const _).comp (continuous_apply i))).abs
private def wienerSlab (x : ℝ) {k : ℕ} (w : Fin k → C(ℝ≥0, ℝ)) (j : Fin k) := varianceTwoRowPath x
  (w j)
private theorem measurable_wienerSlab (x : ℝ) (k : ℕ) :
    Measurable (wienerSlab x (k := k)) :=
  Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
    ((ContinuousMap.measurable_eval (⟨u.1, u.2.1⟩ : ℝ≥0)).comp
      (measurable_pi_apply i)).const_mul _
private theorem sigma_embedding {S : ℕ → Type*} [∀ i, MeasurableSpace (S i)] (n : ℕ) :
    MeasurableEmbedding (Sigma.mk n : S n → Sigma S) := by
  refine ⟨fun a b h => eq_of_heq (Sigma.mk.inj h).2, ?_, ?_⟩
  · exact measurable_iff_comap_le.mpr (MeasurableSpace.comap_le_iff_le_map.mpr (iInf_le _ n))
  · intro s hs
    change MeasurableSet[⨅ i, (inferInstance : MeasurableSpace (S i)).map (Sigma.mk i)] _
    rw [MeasurableSpace.measurableSet_iInf]
    intro i
    change MeasurableSet (Sigma.mk i ⁻¹' (Sigma.mk n '' s))
    by_cases h : i = n
    · subst i
      simpa only [Set.preimage_image_eq _ (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)] using hs
    · have he : Sigma.mk i ⁻¹' (Sigma.mk n '' s) = ∅ := by
        ext p
        exact ⟨fun ⟨_, _, he⟩ => h (Sigma.mk.inj he).1.symm |>.elim, False.elim⟩
      rw [he]; exact MeasurableSet.empty
private abbrev Wiener (k : ℕ) : Measure (Fin k → C(ℝ≥0, ℝ)) := Measure.pi fun _
  => standardWienerPathLaw.toMeasure
private def reversedTop {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨i.rev.val, by omega⟩
private def wienerProfiles (x : ℝ) (hx : 0 < x) (n : ℕ)
    (w : Fin (2 * rows n) → C(ℝ≥0, ℝ)) : RowProfiles (n + 1) :=
  fun i => extendSlab hx (varianceTwoRowPath x (w (reversedTop i)))
private theorem measurable_wienerProfiles (x : ℝ) (hx : 0 < x) (n : ℕ) :
    Measurable (wienerProfiles x hx n) := Measurable.of_eval fun i =>
  (ContinuousMap.continuous_precomp _).measurable.comp
    ((measurable_pi_apply (reversedTop i)).comp (measurable_wienerSlab x _))
private theorem wiener_estimates (x : ℝ) (hx : 0 < x) :
    Summable (fun n => (Wiener (2 * rows n)).real
      {w | 1 < |lastPassage (wienerProfiles x hx n w) (interval x hx) - center x n|}) ∧
    Summable (fun n => (Wiener (2 * rows n)).real
      (wienerSlab x ⁻¹' cellBad hx (mesh_pos x hx n) (oscScale n 1))) := by
  obtain ⟨Q, hp, hInd, hB⟩ := exists_independent_two_sided_brownian_coordinates_aux
  let : IsProbabilityMeasure Q := hp
  let W (n : ℕ) (b : ℕ → C(ℝ, ℝ)) (i : Fin (2 * rows n)) :=
    forwardIncrementHalfPath 0 (b i.val)
  have hW n : Q.map (W n) = Wiener (2 * rows n) := forward_wiener_rows_map_eq_brownianRowLaw Q (fun
    i b => b i.val) (fun i => hB i.val)
      (hInd.precomp Fin.val_injective)
  have hm n : Measurable (W n) := Measurable.of_eval fun i =>
    (continuous_forwardIncrementHalfPath 0).measurable.comp (measurable_pi_apply i.val)
  constructor
  · -- E:Wk-2 on the reversed top rows. The series starts at two rows.
    have ht := brownian_varianceTwo_passage_error_sum (fun _ => Q) (fun _ => hp)
      (fun _ i b => b i.rev.val) (fun _ i => hB i.rev.val)
      (fun _ => hInd.precomp (Fin.val_injective.comp Fin.rev_injective)) ⟨x, hx.le⟩ hx
    convert (summable_nat_add_iff 1).mpr (ENNReal.summable_toReal ht.ne) using 1; funext n
    have hE : MeasurableSet {w | 1 < |lastPassage (wienerProfiles x hx n w) (interval x hx) - center
      x n|} :=
      measurableSet_lt measurable_const (((measurable_lastPassage_profiles _).comp
        (measurable_wienerProfiles x hx n)).sub_const _).abs
    rw [← hW n, map_measureReal_apply (hm n) hE]
    apply congrArg ENNReal.toReal; apply measure_congr
    filter_upwards [ae_all_iff.mpr (fun i : Fin (rows n) =>
      (hB i.rev.val).aemeasurable_and_zero_provider.2)] with b hb
    have he := passage_congr_slab hx (wienerProfiles x hx n (W n b))
      (fun i => Real.sqrt 2 • b i.rev.val) (fun i u => by
        rw [wienerProfiles, extendSlab_apply]
        have he := forwardIncrementHalfPath_apply 0 (b i.rev.val) (⟨u.1, u.2.1⟩ : ℝ≥0)
        rw [zero_add, hb, sub_zero] at he; exact congrArg (Real.sqrt 2 * ·) he)
    change (1 < |lastPassage (wienerProfiles x hx n (W n b)) (interval x hx) - center x n|) ↔ _
    rw [he]; simp only [center, rows, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      horizontalInterval, interval]
    ring_nf
    rfl
  · -- E:Dka on the physical mesh follows by time dilation to the unit mesh.
    have htail (n : ℕ) : (Wiener (2 * rows n)).real
        (wienerSlab x ⁻¹' cellBad hx (mesh_pos x hx n) (oscScale n 1)) ≤
        8 * (rows n : ℝ) * mesh x n * Real.exp (-(Real.log (rows n)) ^ 2 / 16) := by
      let ℓ := mesh x n
      let a := oscScale n 1 / Real.sqrt x
      have hl := mesh_pos x hx n
      have hlog := Real.log_pos (one_lt_rows n)
      let U (i : Fin (2 * rows n)) (b : ℕ → C(ℝ, ℝ)) := brownianAffinePath 0 x hx (b i.val)
      have hb := brownian_varianceTwo_regularCell_oscillation_tail Q hl U
        (fun i => brownianAffinePath_isTwoSidedBrownianReal Q _ (hB i.val) 0 x hx) a (by positivity)
      rw [← hW n, map_measureReal_apply (hm n) ((measurableSet_cellBad hx hl _).preimage
        (measurable_wienerSlab x _))]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono ?_).trans hb)).trans ?_
      · rintro b ⟨i, r, u, v, huv⟩
        have hcell (t : Icc (meshTime x ℓ r.castSucc) (meshTime x ℓ r.succ)) :
            t.val / x ∈ Icc ((r.val : ℝ) / ℓ) ((r.val + 1 : ℝ) / ℓ) := by
          change _ ≤ _ ∧ _ ≤ _
          rw [le_div_iff₀ hx, div_le_iff₀ hx]
          simpa [meshTime, div_mul_eq_mul_div] using t.2
        refine ⟨i, r, v.val / x, u.val / x, hcell v, hcell u, ?_⟩
        have he (t : Icc (meshTime x ℓ r.castSucc) (meshTime x ℓ r.succ)) :
            Real.sqrt 2 * U i b (t.val / x) =
              (wienerSlab x (W n b) i (cellPoint hx hl r t)) / Real.sqrt x := by
          simp only [U, brownianAffinePath, reanchorPath, ContinuousMap.smul_apply, smul_eq_mul,
            ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_div_cancel₀ _ hx.ne', add_zero]
          let v : ℝ≥0 := ⟨t.val, (cellPoint hx hl r t).2.1⟩
          change _ = Real.sqrt 2 * (forwardIncrementHalfPath 0 (b i.val)) v / Real.sqrt x
          rw [forwardIncrementHalfPath_apply, zero_add]
          change _ = Real.sqrt 2 * (b i.val t - b i.val 0) / Real.sqrt x; ring
        rw [he u, he v, ← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.2 hx)]
        exact (div_lt_div_iff_of_pos_right (Real.sqrt_pos.2 hx)).2 huv
      · have hpow : ((rows n : ℝ) ^ (-(3 : ℝ) / 7)) ^ 2 * (rows n : ℝ) ^ ((6 : ℝ) / 7) = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by
            positivity)]; norm_num
        have he : a ^ 2 * (x * (rows n : ℝ) ^ ((6 : ℝ) / 7)) = (Real.log (rows n)) ^ 2 := by
          simp only [a, oscScale, pow_one, div_pow, Real.sq_sqrt hx.le, mul_pow]
          calc
            _ = (((rows n : ℝ) ^ (-(3 : ℝ) / 7)) ^ 2 * (rows n : ℝ) ^ ((6 : ℝ) / 7)) *
                Real.log (rows n) ^ 2 := by field_simp
            _ = _ := by rw [hpow, one_mul]
        have hsq := mul_le_mul_of_nonneg_left (Nat.le_ceil (x * (rows n : ℝ) ^ ((6 : ℝ) / 7)))
          (sq_nonneg a)
        rw [he] at hsq
        rw [ENNReal.toReal_ofReal (by positivity), show (4 : ℝ) * ((2 * rows n : ℕ) : ℝ) =
          8 * (rows n : ℝ) by push_cast; ring]
        gcongr
        linarith only [hsq]
    have hmajor : Summable (fun n : ℕ => ((rows n : ℝ) ^ (-2 : ℝ))) :=
      (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by norm_num))
    apply (hmajor.mul_left (8 * (x + 1))).of_norm_bounded_eventually_nat
    have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 2))
    filter_upwards [hlog.eventually_ge_atTop 64] with n hn
    change (64 : ℝ) ≤ Real.log (rows n) at hn
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    let k : ℝ := rows n
    have hk : 0 < k := by positivity
    have hexp : Real.exp (-(Real.log k) ^ 2 / 16) ≤ k ^ (-4 : ℝ) := by
      rw [Real.rpow_def_of_pos hk, Real.exp_le_exp]
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ Real.log k by linarith)]
    have hkone : 1 ≤ k := by
      dsimp [k, rows]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmesh := (mesh_le x hx n).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le hkone (by norm_num : (6 : ℝ) / 7 ≤ 1)) (by positivity))
    calc
      _ ≤ 8 * k * mesh x n * Real.exp (-(Real.log k) ^ 2 / 16) := htail n
      _ ≤ 8 * k * ((x + 1) * k) * k ^ (-4 : ℝ) := by gcongr
      _ = _ := by rw [show (-2 : ℝ) = 2 + -4 by norm_num, Real.rpow_add hk, Real.rpow_two]; ring
private def boxCount {k ℓ : ℕ} (a : Vertex (2 * k) ℓ → Bool) (p : Fin ℓ × Fin ℓ) : ℕ :=
  (Finset.univ.filter fun q : Fin (2 * k) => p.1.val * k / ℓ < q.val + 1 ∧
    q.val + 1 ≤ (p.1.val + 1) * k / ℓ ∧ a (q, p.2) = true).card
private abbrev incidentCount {k ℓ : ℕ} (δ : ℝ) (z : Fin (2 * k) → Fin (ℓ + 1) → ℝ) := boxCount
  (incident δ z)
private def incidenceBad (x : ℝ) (n : ℕ) : Set (legalGrids (rows n) (mesh x n)) :=
  {z | Real.log (rows n) ^ 2 < ((Finset.univ.sup (incidentCount (meshGap n) z.val) : ℕ) : ℝ)}
private theorem measurable_incidenceBad (x : ℝ) (n : ℕ) : MeasurableSet (incidenceBad x n) :=
  measurableSet_lt measurable_const ((measurable_of_countable (fun a : Vertex (2 * rows n) (mesh x
    n) → Bool =>
    ((Finset.univ.sup (boxCount a) : ℕ) : ℝ))).comp ((measurable_incident _).comp
      measurable_subtype_coe))
private theorem isolated_card {k ℓ : ℕ} (δ : ℝ) (z : Fin k → Fin (ℓ + 1) → ℝ)
    (i : Fin k) (r : Fin ℓ) (h : incident δ z (i, r) = false) : (componentRows (adjacency δ z) (i,
      r)).card = 1 := by
  classical
  have hn (v : Vertex k ℓ) : adjacency δ z (i, r) v ≠ true := fun hv => (of_decide_eq_false h) ⟨v,
    hv⟩
  suffices componentRows (adjacency δ z) (i, r) = {i} by rw [this, Finset.card_singleton]
  ext j; simp only [componentRows, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton,
    Relation.reflTransGen_iff_eq (r := fun p q => adjacency δ z p q = true) (a := (i, r)) hn,
    Prod.mk.injEq, and_true]
private abbrev linProfiles {x : ℝ} (hx : 0 < x) {n : ℕ} (p : GridSample x (rows n) (mesh x n)) :
  RowProfiles (n + 1) :=
  fun i => extendSlab hx (bridgeLinear hx (mesh_pos x hx n) p (reversedTop i))
private abbrev resProfiles {x : ℝ} (hx : 0 < x) {n : ℕ} (p : GridSample x (rows n) (mesh x n)) :
  RowProfiles (n + 1) :=
  fun i => extendSlab hx (bridgeResidual hx (mesh_pos x hx n) p (reversedTop i))
private theorem deterministic_mesh {x : ℝ} (hx : 0 < x) (n : ℕ)
    (p : GridSample x (rows n) (mesh x n)) (a : ℝ) (ha : 0 ≤ a)
    (hB : bridgeTop p ∉ cellBad hx (mesh_pos x hx n) a)
    (hW : wienerSlab x p.2.1 ∉ cellBad hx (mesh_pos x hx n) a)
    (hN : p.1 ∉ incidenceBad x n) (hs : MeshSupport hx (mesh_pos x hx n) (meshGap n) p)
    (hlog : 1 ≤ Real.log (rows n)) :
    let R := linProfiles hx (n := n) p
    let X := resProfiles hx (n := n) p
    let L (f : RowProfiles (n + 1)) := lastPassage f (interval x hx)
    let C := 8 * (mesh x n : ℝ) * Real.log (rows n) ^ 2 * a
    (|L R| ≤ C ∧ |L (-R)| ≤ C) ∧ (|L X| ≤ C ∧ |L (-X)| ≤ C) := by
  classical
  intro R X L C
  let H := wienerProfiles x hx n p.2.1
  let ℓ := mesh x n; let hl := mesh_pos x hx n
  let B : RowProfiles (n + 1) := fun i => extendSlab hx (bridgeTop p i.rev)
  let s (j : Fin (ℓ + 1)) := meshNode x hx ℓ hl j
  have he (f : C(Slab x, ℝ)) (j : Fin (ℓ + 1)) : extendSlab hx f (x * j.val / ℓ) = f (s j) := by
    simpa only [s, meshNode, meshTime, mul_comm x] using extendSlab_apply hx f (s j)
  have hnode (i : Fin (n + 2)) (j : Fin (ℓ + 1)) : R i (x * j.val / ℓ) = B i (x * j.val / ℓ) - H i
    (x * j.val / ℓ) := by
    have h := hs.1 (reversedTop i) j
    simp only [R, H, B, linProfiles, wienerProfiles, he, bridgeTop, reversedTop,
      ContinuousMap.sub_apply] at h ⊢
    linarith
  have htime (r : Fin ℓ) (t : ℝ) :
      t ∈ Icc (x * (r.castSucc.val : ℝ) / ℓ) (x * (r.succ.val : ℝ) / ℓ) ↔
      t ∈ Icc (meshTime x ℓ r.castSucc) (meshTime x ℓ r.succ) := by
    simp only [meshTime, mul_comm x]
  have heval (f : C(Slab x, ℝ)) (r : Fin ℓ)
      (u : Icc (meshTime x ℓ r.castSucc) (meshTime x ℓ r.succ)) :
      extendSlab hx f u = f (cellPoint hx hl r u)  := extendSlab_apply hx f (cellPoint hx hl r u)
  let I (r : Fin ℓ) := Icc (x * (r.castSucc.val : ℝ) / ℓ) (x * (r.succ.val : ℝ) / ℓ)
  have hosc (f : Fin (n + 2) → C(Slab x, ℝ)) (hf : f ∉ cellBad hx hl a) :
      ∀ (r : Fin ℓ) i u, u ∈ I r → ∀ v ∈ I r, |extendSlab hx (f i) v - extendSlab hx (f i) u| ≤ a
        := by
    intro r i u hu v hv
    rw [heval _ r ⟨v, (htime r v).1 hv⟩, heval _ r ⟨u, (htime r u).1 hu⟩]
    exact le_of_not_gt fun h => hf ⟨i, r, ⟨v, (htime r v).1 hv⟩, ⟨u, (htime r u).1 hu⟩, h⟩
  have hBo := hosc (fun i => bridgeTop p i.rev) (fun ⟨i, r, u, v, h⟩ => hB ⟨i.rev, r, u, v, h⟩)
  have hWo := hosc (fun i => wienerSlab x p.2.1 (reversedTop i))
    (fun ⟨i, r, u, v, h⟩ => hW ⟨reversedTop i, r, u, v, h⟩)
  let N := ⌊Real.log (rows n) ^ 2⌋₊
  have hnodes_le (r : Fin ℓ) : x * (r.castSucc.val : ℝ) / ℓ ≤ x * (r.succ.val : ℝ) / ℓ := by
    have ht : meshTime x ℓ r.castSucc ≤ meshTime x ℓ r.succ := (meshTime_lt x hx ℓ hl r).le
    simpa only [meshTime, mul_comm x] using ht
  -- E:Mk and E:Xk use the slope bound and the incident rows in each floor box.
  have hbound := passage_mesh_error_bounds x hx hl B H R X a a a a (meshGap n) p.1.1 N
    (fun i t => rfl) hnode ?_ (fun i r => hBo r i _ ⟨le_rfl, hnodes_le r⟩ _ ⟨hnodes_le r, le_rfl⟩)
    (fun i r => hWo r i _ ⟨le_rfl, hnodes_le r⟩ _ ⟨hnodes_le r, le_rfl⟩) hBo hWo ?_ ?_
  · have hr : (ℓ : ℝ) * (a + a) ≤ C := by
      dsimp [C]; nlinarith [mul_nonneg (show 0 ≤ (ℓ : ℝ) * a by positivity)
        (show 0 ≤ Real.log (rows n) ^ 2 - 1 by nlinarith)]
    have hres : ((ℓ + ℓ - 1 : ℕ) : ℝ) * N * (a + a + a + a) ≤ C := calc
      _ ≤ (2 * (ℓ : ℝ)) * Real.log (rows n) ^ 2 * (a + a + a + a) := by
        gcongr
        · exact_mod_cast (show ℓ + ℓ - 1 ≤ 2 * ℓ by omega)
        · exact Nat.floor_le (sq_nonneg _)
      _ = C := by dsimp [C, ℓ]; ring
    exact ⟨hbound.1.imp (·.trans hr) (·.trans hr), hbound.2.imp (·.trans hres) (·.trans hres)⟩
  · intro i r u v hu hv
    let z j := (p.2.2 (reversedTop i) - varianceTwoRowPath x (p.2.1 (reversedTop i))) (s j)
    have hval (t : ℝ) (ht : t ∈ Icc (x * (r.castSucc.val : ℝ) / ℓ) (x * (r.succ.val : ℝ) / ℓ)) :
        R i t = z r.castSucc + (t - meshTime x ℓ r.castSucc) / (x / ℓ) *
          (z r.succ - z r.castSucc) := by
      exact (heval _ r ⟨t, (htime _ _).1 ht⟩).trans
        (meshInterpolation_apply x hx hl z r ((cellHomeomorph x hx ℓ hl r).symm ⟨t, (htime _ _).1
          ht⟩))
    rw [hval u hu, hval v hv, hnode, hnode]
    simp only [B, H, he, z, bridgeTop, reversedTop, wienerProfiles, ContinuousMap.sub_apply]
    rw [show x * (r.succ.val : ℝ) / ℓ - x * (r.castSucc.val : ℝ) / ℓ = x / ℓ from
      by simpa only [meshTime, mul_comm x] using meshTime_succ_sub_castSucc x ℓ r]
    ring
  · intro i r hi t ht
    have eq : reversedTop i = ⟨n + 1 - i.val, by omega⟩ :=
      Fin.ext (by simp only [reversedTop, Fin.val_rev]; omega)
    have hz := hs.2 (reversedTop i) r (isolated_card _ _ _ _ (eq.symm ▸ hi))
    exact (heval _ r ⟨t, (htime _ _).1 ht⟩).trans
      (congrArg (fun f : C(cell x ℓ r, ℝ) => f ((cellHomeomorph x hx ℓ hl r).symm
        ⟨t, (htime _ _).1 ht⟩)) hz)
  · intro q
    let b : Fin ℓ := ⟨ℓ - 1 - q.1.val, by have := q.1.isLt; omega⟩
    have hb : b.val + 1 = ℓ - q.1.val := by have := q.1.isLt; dsimp [b]; omega
    rw [← hb]
    change incidentCount (meshGap n) p.1.1 (b, q.2) ≤ N
    refine (Nat.le_floor_iff (sq_nonneg _)).mpr ?_
    exact (Nat.cast_le.mpr (Finset.le_sup (f := incidentCount (meshGap n) p.1.1)
        (Finset.mem_univ (b, q.2)))).trans (le_of_not_gt hN)
private theorem mesh_scale (x : ℝ) (hx : 0 < x) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n + 1 : ℕ) ∧
      8 * (mesh x n : ℝ) * Real.log (rows n) ^ 2 * oscScale n d ≤ budget n (d + 3) := by
  let C := 16 * (x + 1) * (2 : ℝ) ^ (d + 2)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat
    1))
  filter_upwards [ht.eventually_ge_atTop (max 1 C), eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  change max 1 C ≤ Real.log ((n + 1 : ℕ) : ℝ) at hn
  refine ⟨(le_max_left ..).trans hn, ?_⟩
  let k : ℝ := rows n; let m : ℝ := (n + 1 : ℕ)
  have hm : 2 ≤ m := by dsimp [m]; push_cast; exact_mod_cast (show 2 ≤ n + 1 by omega)
  have hk : 0 < k := by positivity
  have hkm : k ≤ 2 * m := by dsimp [k, m, rows]; push_cast; linarith
  have hlog₀ : 0 ≤ Real.log k := Real.log_nonneg (one_lt_rows n).le
  have hlog : Real.log k ≤ 2 * Real.log m := by
    have he : Real.log (m ^ 2) = 2 * Real.log m := by exact Real.log_pow m 2
    rw [← he]
    apply Real.log_le_log hk
    have hmprod := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m by linarith)
    nlinarith only [hkm, hmprod]
  have hmesh := mesh_le x hx n
  have hp : k ^ ((3 : ℝ) / 7) ≤ 2 * m ^ ((3 : ℝ) / 7) := by
    refine (Real.rpow_le_rpow hk.le hkm (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ m)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by
      positivity)
  -- Ceiling costs a constant. The spatial scale is k^(6/7 - 3/7).
  change 8 * _ * Real.log k ^ 2 * (k ^ (-(3 : ℝ) / 7) * Real.log k ^ d) ≤ _
  calc
    _ ≤ 8 * ((x + 1) * k ^ ((6 : ℝ) / 7)) * Real.log k ^ 2 *
        (k ^ (-(3 : ℝ) / 7) * Real.log k ^ d) := by gcongr
    _ = 8 * (x + 1) * k ^ ((3 : ℝ) / 7) * Real.log k ^ (d + 2) := by
      have he : k ^ ((6 : ℝ) / 7) * k ^ (-(3 : ℝ) / 7) = k ^ ((3 : ℝ) / 7) := by
        rw [← Real.rpow_add hk]
        norm_num
      rw [pow_add, ← he]; ring
    _ ≤ 8 * (x + 1) * (2 * m ^ ((3 : ℝ) / 7)) * (2 * Real.log m) ^ (d + 2) := by gcongr
    _ = m ^ ((3 : ℝ) / 7) * Real.log m ^ (d + 2) * C := by rw [mul_pow]; dsimp [C]; ring
    _ ≤ _ := by
      change _ ≤ m ^ ((3 : ℝ) / 7) * Real.log m ^ (d + 3)
      conv_rhs => rw [show d + 3 = (d + 2) + 1 by omega, pow_succ, ← mul_assoc]
      have hm₀ : 0 ≤ m := by linarith
      have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
      exact mul_le_mul_of_nonneg_left ((le_max_right ..).trans hn)
        (mul_nonneg (Real.rpow_nonneg hm₀ _) (pow_nonneg hlogm _))
private abbrev linePassage (x : ℝ) (hx : 0 < x) (n : ℕ) (L : LineEnsemble) :=
  lastPassage (fun i : Fin (n + 1) => L i.rev.val) (interval x hx)
local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
/-- The absolute error in DOV `T:airy-lp`, Step 4. The slab coupling is
`parabolicAiry_top_gridMixture_summable_coupling`
(DL-PROVE-DV-AIRY-ACTUAL-BRIDGE-COMPARISON), and the top cell bound is
`airy_top_cell_oscillation_summable` (DL-PROVE-DV-AIRY-TOP-CELL-MODULUS). -/
theorem airy_actual_passage_error_summable_of_deps
    (h_parabolicAiry_top_gridMixture_summable_coupling : ∀ (P : ProbabilityMeasure LineEnsemble) (_
      : Tendsto paddedLaw atTop (𝓝 P))
    (x : ℝ) (hx : 0 < x),
    let k (n : ℕ) := n + 2
    let ℓ (n : ℕ) := ⌈x * (k n : ℝ) ^ ((6 : ℝ) / 7)⌉₊
    let δ (n : ℕ) := (k n : ℝ) ^ (-(8 : ℝ) / 21)
    let E (n : ℕ) := Fin (k n) → C(Icc (0 : ℝ) x, ℝ)
    ∃ (hlegal : ∀ n, ∀ᵐ L ∂P.toMeasure,
        observations (2 * k n) (ℓ n) x L ∈ legalGrids (k n) (ℓ n))
      (π : ∀ n, ProbabilityMeasure (E n × E n)),
      (∀ n, (π n).toMeasure.map Prod.fst =
        P.toMeasure.map (fun (L : LineEnsemble) (i : Fin (k n)) => (L i.val).restrict (Icc 0 x))) ∧
      (∀ (n) (hℓ : 0 < ℓ n), (π n).toMeasure.map Prod.snd =
        (gridMixture (k n) (ℓ n) x hx hℓ (δ n) P.toMeasure (hlegal n)).map
          (fun (f : Fin (2 * k n) → C(Icc (0 : ℝ) x, ℝ)) (i : Fin (k n)) =>
            f ⟨i.val, i.isLt.trans_le (Nat.le_mul_of_pos_left _ (by decide))⟩)) ∧
      Summable (fun n => (π n).toMeasure.real {q | q.1 ≠ q.2}))
    (h_airy_top_cell_oscillation_summable : ∀ (P : ProbabilityMeasure LineEnsemble) (_ : Tendsto
      paddedLaw atTop (𝓝 P))
    (x : ℝ) (_ : 0 < x),
    let k (n : ℕ) := n + 2
    let ℓ (n : ℕ) := ⌈x * (k n : ℝ) ^ ((6 : ℝ) / 7)⌉₊
    ∃ d : ℕ, Summable (fun n => P.toMeasure.real {L |
      ∃ (i : Fin (k n)) (r : Fin (ℓ n))
        (u v : Icc (meshTime x (ℓ n) r.castSucc) (meshTime x (ℓ n) r.succ)),
        (k n : ℝ) ^ (-(3 : ℝ) / 7) * (Real.log (k n : ℝ)) ^ d <
          |L i.val u - L i.val v|}))
    (P : ProbabilityMeasure LineEnsemble) (hP : Tendsto paddedLaw atTop (𝓝 P))
    (x : ℝ) (hx : 0 < x) :
    ∃ d : ℕ, ∀ ε : ℝ, 0 < ε →
      Summable (fun k : ℕ+ => P.toMeasure.real {L |
        ε * (k.val : ℝ) ^ ((3 : ℝ) / 7) * (Real.log k.val) ^ d <
          |lastPassage (k := k.val - 1) (fun i => L i.rev.val)
            ⟨(0, x), hx.le⟩ - 2 * Real.sqrt (2 * k.val * x)|}) := by
  classical
  obtain ⟨legal, π, hπA, hπB, hπ⟩ := h_parabolicAiry_top_gridMixture_summable_coupling P hP x hx
  obtain ⟨dA, hA⟩ := h_airy_top_cell_oscillation_summable P hP x hx
  choose Γ hp hAmap hz hw hmismatch hsupport using fun n =>
    lift_grid_sample (rows n) (mesh x n) x hx (mesh_pos x hx n) (meshGap n) P.toMeasure
      (legal n) (π n).toMeasure (hπA n) (hπB n (mesh_pos x hx n))
  let S n := Sample x (rows n) (mesh x n)
  let z (n : ℕ) (p : S n) := p.2.1
  let w (n : ℕ) (p : S n) := p.2.2.1
  let (n : ℕ) : IsProbabilityMeasure (Γ n) := hp n
  have hI := (airy_floor_box_incident_sum x hx P (fun _ _ _ y _ rank hN =>
    orderedRectangleLaw_tendsto_of_padded_limit paddedLaw (fun _ => rfl) P hP y rank hN)).1
  obtain ⟨hWB, hWC⟩ := wiener_estimates x hx
  -- Transfer all exceptional events by their exact marginals, including E:scrBkcouple.
  let EA n := {L | topSlab x (rows n) L ∈ cellBad hx (mesh_pos x hx n) (oscScale n dA)}
  let EW n : Set (Fin (2 * rows n) → C(ℝ≥0, ℝ)) := wienerSlab x ⁻¹' cellBad hx (mesh_pos x hx n)
    (oscScale n 1)
  let EH n : Set (Fin (2 * rows n) → C(ℝ≥0, ℝ)) := {w | 1 < |lastPassage (wienerProfiles x hx n w)
    (interval x hx) - center x n|}
  let EM n : Set (S n) := {p | topSlab x (rows n) p.1 ≠ bridgeTop p.2}
  let E n := (Prod.fst ⁻¹' EA n ∪ w n ⁻¹' EW n) ∪
    (z n ⁻¹' incidenceBad x n ∪ w n ⁻¹' EH n) ∪ EM n
  have he : Summable fun n => (Γ n).real (E n) := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun n => (measureReal_union_le _ _).trans (add_le_add ?_ (hmismatch n).le))
      (((hA.add hWC).add (hI.add hWB)).add hπ)
    have hW : MeasurePreserving (w n) (Γ n) (Wiener _) := ⟨by fun_prop, hw n⟩
    have hZ : MeasurePreserving (z n) (Γ n) _ := ⟨by fun_prop, hz n⟩
    have hL : MeasurePreserving Prod.fst (Γ n) P.toMeasure := ⟨measurable_fst, hAmap n⟩
    refine (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans ?_) ((measureReal_union_le _ _).trans ?_))
    · rw [hW.measureReal_preimage ((measurableSet_cellBad hx _ _).preimage (measurable_wienerSlab x
      _) |>.nullMeasurableSet),
        hL.measureReal_preimage]
      exacts [le_rfl, (measurableSet_cellBad hx _ _).preimage (Measurable.of_eval fun i =>
        (ContinuousMap.continuous_restrict _).measurable.comp (measurable_pi_apply i.val))
          |>.nullMeasurableSet]
    · rw [hZ.measureReal_preimage (measurable_incidenceBad x n).nullMeasurableSet,
      hW.measureReal_preimage]
      exacts [le_rfl, (measurableSet_lt measurable_const (((measurable_lastPassage_profiles _).comp
        (measurable_wienerProfiles x hx n)).sub_const _).abs).nullMeasurableSet]
  let d := max dA 1; let D := d + 3
  have hgood : ∀ᶠ n in atTop, ∀ᵐ p ∂Γ n, p ∉ E n →
      let L (f : RowProfiles (n + 1)) := lastPassage f (interval x hx)
      let H := wienerProfiles x hx n (w n p)
      let R := linProfiles hx p.2
      let X := resProfiles hx p.2
      let q := budget n D
      |L H - center x n| ≤ q ∧ (|L R| ≤ q ∧ |L (-R)| ≤ q) ∧
        (|L X| ≤ q ∧ |L (-X)| ≤ q) ∧ linePassage x hx (n + 1) p.1 = L (H + R + X) := by
    filter_upwards [mesh_scale x hx d] with n hn
    filter_upwards [hsupport n] with p hp hgood
    simp only [E, mem_union, not_or, mem_preimage] at hgood
    obtain ⟨⟨⟨hA', hW'⟩, hI', hH'⟩, hM'⟩ := hgood
    have hlog : 1 ≤ Real.log (rows n) := hn.1.trans
      (Real.log_le_log (by positivity) (by dsimp [rows]; push_cast; linarith))
    have ha' (j : ℕ) (hj : j ≤ d) : oscScale n j ≤ oscScale n d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hj) (by positivity)
    have hsame : topSlab x (rows n) p.1 = bridgeTop p.2 := Classical.not_not.mp hM'
    change topSlab x (rows n) p.1 ∉ cellBad hx _ _ at hA'
    rw [hsame] at hA'
    have hmesh := deterministic_mesh hx n p.2 (oscScale n d) (by positivity)
      (fun ⟨i, r, u, v, h⟩ => hA' ⟨i, r, u, v, (ha' _ (le_max_left ..)).trans_lt h⟩)
      (fun ⟨i, r, u, v, h⟩ => hW' ⟨i, r, u, v, (ha' _ (le_max_right ..)).trans_lt h⟩) hI' hp hlog
    have hb : 1 ≤ budget n D :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast (Nat.succ_pos n))
        (by norm_num)) (one_le_pow₀ hn.1)
    refine ⟨(le_of_not_gt hH').trans hb, hmesh.1.imp (·.trans hn.2) (·.trans hn.2),
      hmesh.2.imp (·.trans hn.2) (·.trans hn.2), ?_⟩
    -- Equality of the slab paths suffices for equality of passage.
    apply passage_congr_slab hx; intro i u
    have h := congrArg (fun f : Fin (rows n) → C(Slab x, ℝ) => f i.rev u) hsame
    simp only [topSlab, bridgeTop, ContinuousMap.restrict_apply] at h; rw [h]
    simp only [wienerProfiles, linProfiles, resProfiles, w, Pi.add_apply, ContinuousMap.add_apply,
      extendSlab_apply, ContinuousMap.sub_apply, reversedTop]; ring
  -- The tagged sample space accommodates the varying number of rows.
  let get (n : ℕ) (p : Sigma S) : S n := if h : p.1 = n then h ▸ p.2
    else Classical.choice (nonempty_of_isProbabilityMeasure (Γ n))
  have get_mk n (p : S n) : get n (Sigma.mk n p) = p := by simp [get]
  let μ (n : ℕ) : Measure (Sigma S) := (Γ (n - 1)).map (Sigma.mk (n - 1))
  have hμ n : IsProbabilityMeasure (μ n) :=
    (Measure.isProbabilityMeasure_map_iff (sigma_embedding _).measurable.aemeasurable).2 (hp _)
  let tag (F : (n : ℕ) → S n → RowProfiles (n + 1)) : (n : ℕ) → Sigma S → RowProfiles n
    | 0, _ => 0 | n + 1, p => F n (get n p)
  let H := tag (fun n p => wienerProfiles x hx n (w n p))
  let R := tag (fun _ p => linProfiles hx p.2); let X := tag (fun _ p => resProfiles hx p.2)
  let A (n : ℕ) (p : Sigma S) := linePassage x hx n p.2.1
  let b (n : ℕ) := 2 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) * x)
  have hfinite (F : ℕ → Set (Sigma S))
      (hF : ∀ᶠ n in atTop, ∀ᵐ p ∂Γ n, Sigma.mk n p ∈ F (n + 1) → p ∈ E n) :
      (∑' n, μ n (F n)) < ⊤ := by
    have hs : Summable (fun n => (μ n).real (F n)) := (summable_nat_add_iff 1).mp
      (he.of_norm_bounded_eventually_nat (by
        filter_upwards [hF] with n hn
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        change ((Γ n).map (Sigma.mk n)).real (F (n + 1)) ≤ _
        rw [measureReal_def, (sigma_embedding n).map_apply]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hn)))
    have hmass n : ENNReal.ofReal ((μ n).real (F n)) = μ n (F n) := by
      let := hμ n; exact ofReal_measureReal (measure_ne_top _ _)
    simpa only [hmass] using hs.tsum_ofReal_lt_top
  -- Step 4 combines the centered Wiener term, four signed bounds, and coupling failure.
  have hsum : (∑' n, μ n {p | rankScale n (D + 1) < |A n p - b n|}) < ⊤ := by
    apply airy_passage_optimized_summable_error μ hμ (fun _ => interval x hx) H R X A b D
    all_goals
      refine hfinite _ (hgood.mono fun n hn => hn.mono fun p hp hv => ?_)
      by_contra he; have h := hp he
      simp only [A, H, R, X, tag, get_mk, mem_ofPred_eq] at hv
    · exact (not_lt_of_ge h.1) hv
    · exact (not_lt_of_ge h.2.1.1) hv
    · exact (not_lt_of_ge h.2.1.2) hv
    · exact (not_lt_of_ge h.2.2.1.1) hv
    · exact (not_lt_of_ge h.2.2.1.2) hv
    · exact hv h.2.2.2
  let F (n : ℕ) : Set LineEnsemble := {L | rankScale n (D + 1) < |linePassage x hx n L - b n|}
  have hPsum : Summable (fun n => P.toMeasure.real (F n)) := by
    convert ENNReal.summable_toReal hsum.ne using 1; funext n
    have hF : MeasurableSet (F n) := measurableSet_lt measurable_const
      (((measurable_lastPassage_profiles _).comp (Measurable.of_eval fun i =>
        measurable_pi_apply i.rev.val)).sub_const _).abs
    change _ = ((Γ (n - 1)).map (Sigma.mk (n - 1) : S (n - 1) → Sigma S)).real _
    unfold Measure.real; rw [(sigma_embedding (n - 1)).map_apply]
    change _ = (Γ (n - 1)).real (Prod.fst ⁻¹' F n)
    rw [← map_measureReal_apply measurable_fst hF, ← Measure.fst, hAmap]; rfl
  -- Reindex by positive row count and absorb ε at every positive tolerance.
  refine ⟨D + 2, fun ε hε => Equiv.pnatEquivNat.symm.summable_iff.mp ?_⟩
  apply hPsum.of_norm_bounded_eventually_nat
  obtain ⟨N, hN⟩ := airy_passage_log_absorption ε⁻¹ (D + 1)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with n hn h1
  simp only [Function.comp_apply, Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe,
    Nat.succ_eq_add_one]
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  apply measureReal_mono _ (measure_ne_top _ _); intro L hL
  have hscale := mul_le_mul_of_nonneg_left (hN n hn) hε.le
  rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at hscale
  have hnext : rankScale n (D + 2) ≤ budget n (D + 2) := by
    dsimp only [budget, rankScale]
    gcongr <;> omega
  refine (hscale.trans (mul_le_mul_of_nonneg_left hnext hε.le)).trans_lt ?_
  change ε * ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 7) * Real.log ((n + 1 : ℕ) : ℝ) ^ (D + 2) <
    |linePassage x hx n L - b n| at hL
  rwa [mul_assoc] at hL

end PathLaws.DL
