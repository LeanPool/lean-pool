/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonEntranceLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanNearChamberLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFutureWordConditioning
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTailAux
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianDriftToDoobPrefix
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSpacedDoobCompactLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.IndependentCoordinates

/-! # Brownian melon entrance law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BoundedContinuousFunction

namespace PathLaws.DL

/-- The positive halves of independent two-sided Wiener rows have the actual
product input law of `brownianMelonLaw`, by `isBrownianReal_increment_half_families`
and `Provider.brownian_coordinate_law_eq` (DOV SS:brownian). -/
theorem forward_wiener_rows_map_eq_brownianRowLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (B : Fin n → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) P) (hi : iIndepFun B P) :
    P.map (fun ω i => forwardIncrementHalfPath 0 (B i ω)) = brownianRowLaw n := by
  -- Each actual positive half has the standard Brownian path law.
  have hbm (i : Fin n) := (isBrownianReal_increment_half_families hB 0).1 i
  have hm (i : Fin n) : AEMeasurable (fun ω => forwardIncrementHalfPath 0 (B i ω)) P :=
    brownian_continuousPath_aemeasurable P _ (hbm i)
  have hlaw (i : Fin n) : P.map (fun ω => forwardIncrementHalfPath 0 (B i ω)) =
      (standardWienerPathLaw : Measure NonnegativePath) := by
    let W : ProbabilityMeasure NonnegativePath := ⟨P.map (fun ω => forwardIncrementHalfPath 0 (B i
      ω)),
      (Measure.isProbabilityMeasure_map_iff (hm i)).2 inferInstance⟩
    have he : W = standardWienerPathLaw := Provider.brownian_coordinate_law_eq W _
      (brownian_continuousPath_map P _ (hbm i)) standardWienerPathLaw_isBrownian
    exact congrArg (fun ν : ProbabilityMeasure NonnegativePath => (ν : Measure NonnegativePath)) he
  -- Independence makes the joint map the product of these path laws.
  rw [(iIndepFun_forwardIncrementHalfPath hi 0).map_fun_eq_pi_map hm]
  change Measure.pi _ = Measure.pi _
  congr 1
  funext i
  exact hlaw i

/-- Positive spacing makes the reversed equally spaced vector strictly descending,
by `Fin.rev_lt_rev` (BBO Theorem 5.6). -/
theorem strictAnti_reversedSpacedStart {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    StrictAnti (reversedSpacedStart (n := n) ε) := by
  intro i j hij
  apply mul_lt_mul_of_pos_left _ hε
  exact_mod_cast (Fin.rev_lt_rev.mpr hij)

/-- The conditioned infinite word output has the actual drifted Wiener-row law
for a positive reversed-spaced start, by `brownian_shifted_start_conditioned_word_law`
and `forward_wiener_rows_map_eq_brownianRowLaw` (BBO Theorem 5.6). -/
theorem conditioned_word_output_drifted_rows
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (B : Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) P) (hi : iIndepFun B P)
    (ξ : Fin (n + 1) → ℝ) (r ε : ℝ) (hε : 0 < ε)
    (hμ : StrictAnti (fun i => r * ξ i)) :
    let X := fun i ω => B i ω + linearDriftPath (r * ξ i)
    let Z := fun ω i => X i ω + ContinuousMap.const ℝ (reversedSpacedStart ε i)
    let E := {ω | ∀ t : ℝ≥0, StrictAnti (fun i => Z ω i (t : ℝ))}
    P E ≠ 0 →
    (ProbabilityTheory.cond P E).map (fun ω j => forwardIncrementHalfPath 0
      (brownianFutureWordOutput (pitmanCanonicalWord (n + 1)).reverse
        (fun i => reanchorPath 0 (Z ω i)) j)) =
      (brownianRowLaw (n + 1) : Measure (Fin (n + 1) → NonnegativePath)).map
        (driftRows ξ r) := by
  intro X Z E hE
  -- Deterministic drift preserves independence and gives the required row drifts.
  have hX (i : Fin (n + 1)) : is_two_sided_brownian_with_drift (X i) P 1 (r * ξ i) := by
    simpa only [X, affineBrownianPath, one_smul, one_pow] using
      (is_two_sided_brownian_with_drift_affine_provider P (B i) (hB i) 1 (r * ξ i) one_ne_zero)
  have hXi : iIndepFun X P :=
    hi.comp (fun i w => w + linearDriftPath (r * ξ i))
      (fun _ => measurable_id.add measurable_const)
  -- Conditioning leaves the complete forward word output with the input law.
  have hc := brownian_shifted_start_conditioned_word_law P X (fun i => r * ξ i)
    (reversedSpacedStart ε) hX hXi hμ (strictAnti_reversedSpacedStart hε) hE
  rw [hc]
  -- Restricting the affine rows gives the deterministic drift of the Wiener halves.
  have hread : (fun ω j => forwardIncrementHalfPath 0 (X j ω)) =
      (driftRows ξ r ∘ fun ω j => forwardIncrementHalfPath 0 (B j ω)) := by
    funext ω j
    ext t
    simp [X, driftRows, linearRowDrift, forwardIncrementHalfPath_apply, linearDriftPath]
    ring
  rw [hread]
  have hm : AEMeasurable (fun ω j => forwardIncrementHalfPath 0 (B j ω)) P :=
    AEMeasurable.of_eval fun j => brownian_continuousPath_aemeasurable P _
      ((isBrownianReal_increment_half_families hB 0).1 j)
  have hd : Measurable (driftRows ξ r) :=
    ((continuous_driftRows_joint ξ).comp (continuous_const.prodMk continuous_id)).measurable
  rw [← AEMeasurable.map_map_of_aemeasurable hd.aemeasurable hm,
    forward_wiener_rows_map_eq_brownianRowLaw P B hB hi]

/-- Reversing the shifted rows identifies the actual survival mass with the
ascending gap product in `equispaced_drift_survival_mass_ne_zero` (BBO Theorem 5.6). -/
theorem reversed_spaced_survival_mass_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (B : Fin n → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) P) (hi : iIndepFun B P)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    P {ω | ∀ t : ℝ≥0, StrictAnti (fun i => (B i ω +
      linearDriftPath (r * (Fin.rev i : ℝ)) +
      ContinuousMap.const ℝ (reversedSpacedStart ε i)) (t : ℝ))} ≠ 0 := by
  let x : Fin n → ℝ := fun i => ε * (i : ℝ)
  let ξ : Fin n → ℝ := fun i => r * (i : ℝ)
  let S : Set (Fin n → NonnegativePath) :=
    {w | ∀ t : ℝ≥0, StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))}
  let W := fun ω i => forwardIncrementHalfPath 0 (B (Fin.rev i) ω)
  -- The reversed Wiener increments still have the product law.
  have hrev : Function.Injective (Fin.rev : Fin n → Fin n) := Fin.rev_injective
  have hW : P.map W = brownianRowLaw n :=
    forward_wiener_rows_map_eq_brownianRowLaw P _ (fun i => hB (Fin.rev i)) (hi.precomp hrev)
  have hm : AEMeasurable W P := AEMeasurable.of_eval fun i =>
    brownian_continuousPath_aemeasurable P _
      ((isBrownianReal_increment_half_families hB 0).1 (Fin.rev i))
  have hz : ∀ᵐ ω ∂P, ∀ i, B i ω 0 = 0 :=
    ae_all_iff.mpr fun i => (hB i).aemeasurable_and_zero_provider.2
  -- On the zero-start event, reversing converts descending survival into ascending survival.
  have he : {ω | ∀ t : ℝ≥0, StrictAnti (fun i => (B i ω +
      linearDriftPath (r * (Fin.rev i : ℝ)) +
      ContinuousMap.const ℝ (reversedSpacedStart ε i)) (t : ℝ))} =ᵐ[P] W ⁻¹' S := by
    filter_upwards [hz] with ω hω
    apply propext
    change (∀ t : ℝ≥0, StrictAnti _) ↔ ∀ t : ℝ≥0, StrictMono _
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, linearDriftPath,
      ContinuousMap.coe_mk, reversedSpacedStart, W, forwardIncrementHalfPath_apply,
      zero_add, hω, sub_zero, x, ξ]
    constructor
    · intro h t i j hij
      simpa only [Fin.rev_rev, add_comm, add_assoc, add_left_comm] using h t (Fin.rev_lt_rev.mpr
        hij)
    · intro h t i j hij
      simpa only [Fin.rev_rev, add_comm, add_assoc, add_left_comm] using h t (Fin.rev_lt_rev.mpr
        hij)
  rw [measure_congr he, ← Measure.map_apply_of_aemeasurable hm
    (measurableSet_drifted_chamber_survival x ξ), hW]
  exact equispaced_drift_survival_mass_ne_zero x (strictMono_spaced_start hε) r hr

/-- The longest coordinate reversal sends the forward Q input to the
canonical P input in BBO §5.4, by `futureWordQAction_eq`. -/
theorem canonicalFutureWordQ_eq_pitman_reverse {n : ℕ}
    (w : Fin n → NonnegativePath) (hw : ∀ i, w i 0 = 0) :
    futureWordQAction (Equiv.refl _) (pitmanCanonicalWord n).reverse w =
      pitmanCanonicalAction (fun i => w (Fin.rev i)) := by
  -- The accumulated permutation is the longest permutation and reversing the word restores P.
  have h := (futureWordQAction_eq (pitmanCanonicalWord n).reverse (Equiv.refl _) w hw).1
  simp only [futureWordFinSwaps_canonical_reverse, Equiv.trans_refl,
    Equiv.refl_symm, List.reverse_reverse] at h
  exact h

private theorem reversed_drifted_rows_map {n : ℕ} (r : ℝ) :
    ((brownianRowLaw n : Measure (Fin n → NonnegativePath)).map
      (driftRows (fun i => (Fin.rev i : ℝ)) r)).map
      (fun w => pitmanCanonicalAction (fun i => w (Fin.rev i))) =
      (driftedMelonLaw (fun i : Fin n => (i : ℝ)) r : Measure (Fin n → NonnegativePath)) := by
  -- Coordinate reversal preserves the product Wiener measure.
  let R : (Fin n → NonnegativePath) → Fin n → NonnegativePath := fun w i => w (Fin.rev i)
  have hR : Continuous R := continuous_pi fun i => continuous_apply (Fin.rev i)
  have hW : (brownianRowLaw n : Measure (Fin n → NonnegativePath)).map R = brownianRowLaw n := by
    have he : R = (MeasurableEquiv.piCongrLeft (fun _ : Fin n => NonnegativePath)
        Fin.revPerm : _ → _) := by
      funext w i
      simpa only [R, Fin.revPerm_apply, Fin.rev_rev] using (MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin n => NonnegativePath) Fin.revPerm w (Fin.rev i)).symm
    rw [he]
    exact (measurePreserving_piCongrLeft
      (fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath)) Fin.revPerm).map_eq
  -- Reversal changes the descending drift sequence to r times the ascending index.
  have hd (ξ : Fin n → ℝ) : Continuous (driftRows ξ r) :=
    (continuous_driftRows_joint ξ).comp (continuous_const.prodMk continuous_id)
  have he : (pitmanCanonicalAction ∘ R) ∘ driftRows (fun i => (Fin.rev i : ℝ)) r =
      (pitmanCanonicalAction ∘ driftRows (fun i : Fin n => (i : ℝ)) r) ∘ R := by
    funext w
    apply congrArg pitmanCanonicalAction
    funext i
    simp only [R, driftRows, Fin.rev_rev]
  rw [show (fun w => pitmanCanonicalAction (fun i => w (Fin.rev i))) = pitmanCanonicalAction ∘ R
    from rfl, Measure.map_map (continuous_pitmanCanonicalAction.comp hR).measurable
      (hd _).measurable, he,
    ← Measure.map_map (continuous_pitmanCanonicalAction.comp (hd _)).measurable hR.measurable, hW]
  rfl

/-- The compact reversal of a melon converts the descending row order of
DOV SS:brownian to the increasing chamber convention. -/
def reversedMelonPrefix {n : ℕ} (T : ℝ≥0) (w : Fin n → NonnegativePath) :=
  brownianChamberGlobalRestrict T (fun i => w (Fin.rev i))

private theorem continuous_reversedMelonPrefix {n : ℕ} (T : ℝ≥0) :
    Continuous (reversedMelonPrefix (n := n) T) := by
  -- Each row is reordered and precomposed with the compact inclusion.
  apply continuous_pi
  intro i
  exact (ContinuousMap.continuous_precomp _).comp (continuous_apply (Fin.rev i))

private theorem driftedMelon_prefix_test_bound
    {n : ℕ} (T : ℝ≥0) (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r)
    (f : (Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ)) →ᵇ ℝ)
    (L : ℝ≥0) (hf : LipschitzWith L f) :
    let x : Fin (n + 1) → ℝ := fun i => ε * (i : ℝ)
    let ξ : Fin (n + 1) → ℝ := fun i => r * (i : ℝ)
    let S := {w : Fin (n + 1) → NonnegativePath |
      ∀ t : ℝ≥0, StrictMono (fun i => x i + w i t + ξ i * (t : ℝ))}
    let A := ((ProbabilityTheory.cond (brownianRowLaw (n + 1)) S).map
      (fun w i => brownianChamberPath T (x i) (w i) +
        ⟨fun u => ξ i * u.1, continuous_const.mul continuous_subtype_val⟩))
    let M := (driftedMelonLaw (fun i : Fin (n + 1) => (i : ℝ)) r).map
      (reversedMelonPrefix T)
    Integrable f (M : Measure _) ∧ Integrable f A ∧
      dist (∫ w, f w ∂(M : Measure _)) (∫ w, f w ∂A) ≤ (L : ℝ) *
        (((3 : ℝ) ^ (pitmanCanonicalWord (n + 1)).length *
          (∑ k : Fin (n + 1), rootCoordinateWeight k) *
          ((4 : ℝ) ^ (pitmanCanonicalWord (n + 1)).length + 1)) + 1) * (ε * (n + 1)) := by
  intro x ξ S A M
  -- Realize the independent two-sided Wiener rows on the countable product.
  obtain ⟨P, hP, hi, hB⟩ := exists_independent_two_sided_brownian_coordinates_aux
  let : IsProbabilityMeasure P := hP
  let B : Fin (n + 1) → (ℕ → C(ℝ, ℝ)) → C(ℝ, ℝ) := fun i ω => ω (Fin.rev i).val
  have hBi : iIndepFun B P := hi.precomp (Fin.val_injective.comp Fin.rev_injective)
  let μ : Fin (n + 1) → ℝ := fun i => r * (Fin.rev i : ℝ)
  let X := fun i ω => B i ω + linearDriftPath (μ i)
  let Z := fun ω i => X i ω + ContinuousMap.const ℝ (reversedSpacedStart ε i)
  let E := {ω | ∀ t : ℝ≥0, StrictAnti (fun i => Z ω i (t : ℝ))}
  have hE := reversed_spaced_survival_mass_ne_zero P B (fun i => hB _) hBi hε hr
  let Q := ProbabilityTheory.cond P E
  let : IsProbabilityMeasure Q := cond_isProbabilityMeasure hE
  have hμ : StrictAnti μ := strictAnti_reversedSpacedStart hr
  let D := fun ω j => forwardIncrementHalfPath 0
    (brownianFutureWordOutput (pitmanCanonicalWord (n + 1)).reverse
      (fun i => reanchorPath 0 (Z ω i)) j)
  -- Use the conditioned word law to identify the Q input and its measurability.
  have hD := conditioned_word_output_drifted_rows P B (fun i => hB _) hBi
    (fun i => (Fin.rev i : ℝ)) r ε hε hμ hE
  change Q.map D = _ at hD
  have hz : ∀ᵐ ω ∂P, ∀ i, B i ω 0 = 0 :=
    ae_all_iff.mpr fun i => (hB (Fin.rev i).val).aemeasurable_and_zero_provider.2
  have hX (i : Fin (n + 1)) : is_two_sided_brownian_with_drift (X i) P 1 (μ i) := by
    simpa only [X, affineBrownianPath, one_smul, one_pow] using
      (is_two_sided_brownian_with_drift_affine_provider P (B i) (hB _) 1 (μ i) one_ne_zero)
  have hXi : iIndepFun X P :=
    hBi.comp (fun i w => w + linearDriftPath (μ i))
      (fun _ => measurable_id.add measurable_const)
  have hC : ∀ᵐ ω ∂P, (fun i => reanchorPath 0 (Z ω i)) = fun i => X i ω := by
    filter_upwards [hz] with ω hω
    funext i
    ext t
    simp [Z, X, linearDriftPath, reanchorPath, hω i]
  have hDm : AEMeasurable D Q := by
    apply ((brownian_canonical_forward_identDistrib P X μ hX hXi hμ 0).aemeasurable_fst.mono_ac
      cond_absolutelyContinuous).congr
    filter_upwards [cond_absolutelyContinuous.ae_le hC] with ω hω
    simp only [D, hω]
  let R := fun (w : Fin (n + 1) → NonnegativePath) =>
    pitmanCanonicalAction (fun i => w (Fin.rev i))
  have hR : Continuous R := continuous_pitmanCanonicalAction.comp
    (continuous_pi fun i => continuous_apply (Fin.rev i))
  let F := reversedMelonPrefix T ∘ R
  have hFm : Continuous F := (continuous_reversedMelonPrefix T).comp hR
  have hFL : Q.map (F ∘ D) = (M : Measure _) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hFm.measurable.aemeasurable hDm, hD]
    change Measure.map (reversedMelonPrefix T ∘ R) _ = _
    rw [← Measure.map_map (continuous_reversedMelonPrefix T).measurable hR.measurable,
      reversed_drifted_rows_map]
    rfl
  -- Reverse the actual input and identify its ascending conditioned prefix.
  let W := fun (ω : ℕ → C(ℝ, ℝ)) (i : Fin (n + 1)) => forwardIncrementHalfPath 0 (ω i.val)
  have hW := forward_wiener_rows_map_eq_brownianRowLaw P
    (fun (i : Fin (n + 1)) ω => ω i.val) (fun i => hB _) (hi.precomp Fin.val_injective)
  have hWm : Measurable W := Measurable.of_eval fun i =>
    (continuous_forwardIncrementHalfPath 0).measurable.comp (measurable_pi_apply i.val)
  have hZread : ∀ᵐ ω ∂P, ∀ (i : Fin (n + 1)) (t : ℝ≥0),
      Z ω (Fin.rev i) (t : ℝ) = x i + W ω i t + ξ i * (t : ℝ) := by
    filter_upwards [hz] with ω hω
    intro i t
    have hzero : ω i.val 0 = 0 := by simpa only [B, Fin.rev_rev] using hω (Fin.rev i)
    simp only [Z, X, μ, B, Fin.rev_rev, ContinuousMap.add_apply, linearDriftPath,
      ContinuousMap.coe_mk, ContinuousMap.const_apply, reversedSpacedStart, W,
      forwardIncrementHalfPath_apply, zero_add, hzero, sub_zero, x, ξ]
    ring
  have hES : E =ᵐ[P] W ⁻¹' S := by
    filter_upwards [hZread] with ω hw
    apply propext
    change (∀ t : ℝ≥0, StrictAnti _) ↔ ∀ t : ℝ≥0, StrictMono _
    constructor
    · intro h t i j hij
      dsimp only
      rw [← hw i t, ← hw j t]
      exact h t (Fin.rev_lt_rev.mpr hij)
    · intro h t i j hij
      have ht := h t (Fin.rev_lt_rev.mpr hij)
      simpa only [← hw (Fin.rev j) t, ← hw (Fin.rev i) t, Fin.rev_rev] using ht
  have hS : MeasurableSet S := measurableSet_drifted_chamber_survival x ξ
  have hQ : Q = ProbabilityTheory.cond P (W ⁻¹' S) := by
    unfold Q ProbabilityTheory.cond
    rw [measure_congr hES, Measure.restrict_congr_set hES]
  have hQL : Q.map W = ProbabilityTheory.cond (brownianRowLaw (n + 1)) S := by
    rw [hQ, ← hW]
    ext s hs
    rw [Measure.map_apply hWm hs, cond_apply (hS.preimage hWm), cond_apply hS,
      Measure.map_apply hWm hS, Measure.map_apply hWm (hS.inter hs), Set.preimage_inter]
  let G := (fun w i => brownianChamberPath T (x i) (w i) +
    ⟨fun u => ξ i * u.1, continuous_const.mul continuous_subtype_val⟩) ∘ W
  have hGm : Measurable G := (measurable_drift_prefix T x ξ).comp hWm
  have hGL : Q.map G = A := by
    rw [show G = _ ∘ W from rfl, ← Measure.map_map (measurable_drift_prefix T x ξ) hWm, hQL]
  -- The all-time survival event persists under conditioning.
  have hsurv : ∀ᵐ ω ∂Q, ω ∈ E := by
    rw [hQ]
    filter_upwards [ae_cond_mem (hS.preimage hWm),
      cond_absolutelyContinuous.ae_le hES] with ω hw he
    exact he.symm ▸ hw
  have hslope := brownian_forward_word_slopes P X μ hX 0
  have hword := brownian_forward_word_eq_canonical P X μ hX hμ 0
    (pitmanCanonicalWord (n + 1)).reverse (futureWordFinSwaps_canonical_positive _)
    (futureWordFinSwaps_canonical_reverse _)
  let K : ℝ := (3 : ℝ) ^ (pitmanCanonicalWord (n + 1)).length *
    (∑ k : Fin (n + 1), rootCoordinateWeight k) *
    ((4 : ℝ) ^ (pitmanCanonicalWord (n + 1)).length + 1)
  have hK : 0 ≤ K := by
    have hw (i : Fin (n + 1)) : 0 ≤ rootCoordinateWeight i := by
      unfold rootCoordinateWeight
      have hi := i.isLt
      exact sub_nonneg.mpr (by exact_mod_cast hi.le)
    have hsum := Finset.sum_nonneg (fun i _ => hw i) (s := Finset.univ)
    dsimp only [K]
    positivity
  -- Read out the actual infinite D path, then compare each compact coordinate.
  have hdist : ∀ᵐ ω ∂Q, dist ((F ∘ D) ω) (G ω) ≤ (K + 1) * (ε * (n + 1)) := by
    filter_upwards [hsurv, cond_absolutelyContinuous.ae_le hz,
      cond_absolutelyContinuous.ae_le hslope, cond_absolutelyContinuous.ae_le hword,
      cond_absolutelyContinuous.ae_le hZread] with ω hEω hzω hsω hwω hZω
    let v := fun i => forwardIncrementHalfPath 0 (X i ω)
    have hv (i : Fin (n + 1)) (t : ℝ≥0) : v i t = X i ω (t : ℝ) := by
      simp [v, X, linearDriftPath, forwardIncrementHalfPath_apply, hzω i]
    have hC : (fun i => reanchorPath 0 (Z ω i)) = fun i => X i ω := by
      funext i
      ext t
      simp [Z, X, linearDriftPath, reanchorPath, hzω i]
    have hDω : D ω = (futureWordDInfiniteStage v μ hμ
        (fun i => by simp [v, forwardIncrementHalfPath_apply]) hsω []
        (pitmanCanonicalWord (n + 1)).reverse rfl).val := by
      simpa only [D, hC] using hwω hsω
    have hnear := reversed_spaced_survival_inversion_bound n v μ hμ
      (fun i => by simp [v, forwardIncrementHalfPath_apply]) hsω hε.le
      (fun t => by simpa only [hv, Z, ContinuousMap.add_apply, ContinuousMap.const_apply,
        add_comm] using hEω t) T
    rw [← hDω, canonicalFutureWordQ_eq_pitman_reverse _
      (fun i => by simp [D, forwardIncrementHalfPath_apply])] at hnear
    refine compactRow_dist_le_of_pointwise ((F ∘ D) ω) (G ω)
      (mul_nonneg (add_nonneg hK zero_le_one) (mul_nonneg hε.le (by positivity))) ?_
    intro i t
    let u : ℝ≥0 := ⟨t.1, t.2.1⟩
    have hu : u ≤ T := t.2.2
    change |pitmanCanonicalAction (fun j => D ω (Fin.rev j)) (Fin.rev i) u -
      (x i + W ω i u + ξ i * (u : ℝ))| ≤ _
    rw [← hZω i u]
    simp only [hv] at hnear
    have hstart : |reversedSpacedStart ε (Fin.rev i)| ≤ ε * (n + 1) := by
      unfold reversedSpacedStart
      rw [abs_of_nonneg (mul_nonneg hε.le (Nat.cast_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ hε.le
      exact_mod_cast (Fin.rev (Fin.rev i)).isLt.le
    rw [show Z ω (Fin.rev i) (u : ℝ) =
      X (Fin.rev i) ω (u : ℝ) + reversedSpacedStart ε (Fin.rev i) from rfl]
    rw [← sub_sub]
    calc
      _ ≤ _ + |reversedSpacedStart ε (Fin.rev i)| := abs_sub _ _
      _ ≤ K * (ε * (n + 1)) + ε * (n + 1) :=
        add_le_add (hnear (Fin.rev i) u hu) hstart
      _ = _ := by ring
  -- Integrate the uniform error on the coupled probability space.
  have hFD := hFm.measurable.comp_aemeasurable hDm
  have htest := dist_integral_comp_le_of_ae_dist Q f hf hFD.measurable_mk hGm
    (by filter_upwards [hFD.ae_eq_mk, hdist] with ω hω hdω; rwa [← hω])
  refine ⟨f.integrable (μ := (M : Measure _)), ?_, ?_⟩
  · rw [← hGL]
    let : IsProbabilityMeasure (Q.map G) := (Measure.isProbabilityMeasure_map_iff
      hGm.aemeasurable).2 (inferInstanceAs (IsProbabilityMeasure Q))
    exact f.integrable (μ := Q.map G)
  · rw [← hFL, ← hGL, integral_map hFD f.continuous.aestronglyMeasurable,
      integral_map hGm.aemeasurable f.continuous.aestronglyMeasurable]
    have he : (fun ω => f ((F ∘ D) ω)) =ᵐ[Q] fun ω => f (hFD.mk (F ∘ D) ω) :=
      hFD.ae_eq_mk.fun_comp f
    rw [integral_congr_ae he]
    simpa only [K, mul_assoc] using htest.2.2

private theorem reversedMelonPrefix_eq_entrance {n : ℕ} (T : ℝ≥0) (hT : 0 < T)
    (P : ProbabilityMeasure (Fin n → NonnegativePath))
    (hP : ∀ᵐ X ∂(P : Measure (Fin n → NonnegativePath)), ∀ i, X i 0 = 0)
    (hwindow : ∀ a q ha, (P : Measure (Fin n → NonnegativePath)).map
      (brownianChamberEntranceGlobalRestrict a q ha ∘ brownianChamberEntrancePositiveRestrict) =
        brownianChamberEntranceWindow n a q) :
    (brownianMelonLaw n).map (reversedMelonPrefix T) =
      P.map (brownianChamberGlobalRestrict T) := by
  cases n with
  | zero =>
    -- The rank-zero compact path space has one element.
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    rcases s.eq_empty_or_nonempty with h | ⟨w, hw⟩
    · simp only [h, measure_empty]
    · have huniv : s = Set.univ := Set.eq_univ_of_forall fun z =>
        (Subsingleton.elim w z) ▸ hw
      simp only [huniv, measure_univ]
  | succ n =>
    let M := (brownianMelonLaw (n + 1)).map (reversedMelonPrefix T)
    let J : ProbabilityMeasure (Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ)) := P.map
      (brownianChamberGlobalRestrict T)
    change M = J
    -- Bounded Lipschitz tests determine probability measures on compact paths.
    apply tendsto_nhds_unique (f := fun _ : ℕ => M) (l := atTop) tendsto_const_nhds
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    rintro g ⟨b, hb⟩ ⟨L, hg⟩
    let f := BoundedContinuousFunction.mkOfBound ⟨g, hg.continuous⟩ b hb
    change Tendsto (fun _ : ℕ => ∫ w, f w ∂(M : Measure _)) atTop
      (𝓝 (∫ w, f w ∂(J : Measure _)))
    let I := fun (ν : ProbabilityMeasure (Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ))) =>
      ∫ w, f w ∂(ν : Measure _)
    let K : ℝ := (3 : ℝ) ^ (pitmanCanonicalWord (n + 1)).length *
      (∑ k : Fin (n + 1), rootCoordinateWeight k) *
      ((4 : ℝ) ^ (pitmanCanonicalWord (n + 1)).length + 1)
    let C : ℝ := (L : ℝ) * (K + 1) * (n + 1)
    let l := comap (Subtype.val : {ε : ℝ // 0 < ε} → ℝ) (𝓝[>] (0 : ℝ))
    have hval : Tendsto (Subtype.val : {ε : ℝ // 0 < ε} → ℝ) l (𝓝[>] 0) :=
      tendsto_comap
    have hl : l.NeBot := by
      have he : map (Subtype.val : {ε : ℝ // 0 < ε} → ℝ) l = 𝓝[>] (0 : ℝ) :=
        map_comap_of_mem (by
          change Set.range (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) ∈ 𝓝[>] (0 : ℝ)
          rw [Subtype.range_val]
          exact self_mem_nhdsWithin)
      exact ((show (map (Subtype.val : {ε : ℝ // 0 < ε} → ℝ) l).NeBot by
        rw [he]; infer_instance)).of_map
    let U : {ε : ℝ // 0 < ε} → ProbabilityMeasure (Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ)) := fun ε
      =>
      (⟨brownianChamberDoobPathLaw T
        ⟨fun i : Fin (n + 1) => ε.1 * (i : ℝ), strictMono_spaced_start ε.2⟩,
        ⟨brownianChamberDoobPathLaw_mass T _⟩⟩ :
          ProbabilityMeasure (Fin (n + 1) → C(Set.Icc (0 : ℝ) T, ℝ)))
    -- First send positive drift to zero at each fixed positive start.
    have hfixed (ε : {ε : ℝ // 0 < ε}) : dist (I M) (I (U ε)) ≤ C * ε.1 := by
      have hdoob := tendsto_equispaced_drift_conditioned_prefix_test T
        (⟨fun i : Fin (n + 1) => ε.1 * (i : ℝ), strictMono_spaced_start ε.2⟩) f
      have hM := (ProbabilityMeasure.continuous_map
        (continuous_reversedMelonPrefix (n := n + 1) T)).continuousAt.tendsto.comp
          (tendsto_driftedMelonLaw_zero (fun i : Fin (n + 1) => (i : ℝ)))
      have htest := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        f).continuousAt.tendsto.comp
        (hM.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
      apply dist_limit_le_of_eventually_le htest hdoob.2.2
      filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with r hr
      have h := (driftedMelon_prefix_test_bound T ε.1 r ε.2 hr f L hg).2.2
      have hc : (L : ℝ) * (K + 1) * (ε.1 * (n + 1)) = C * ε.1 := by
        dsimp only [C]
        ring
      rw [← hc]
      exact h
    -- Then send the real spacing to zero, retaining the closed distance bound.
    have hU : Tendsto U l (𝓝 J) := tendsto_spaced_doob_compact T hT P hP hwindow
    have hIJ : Tendsto (I ∘ U) l (𝓝 (I J)) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).continuousAt.tendsto.comp
        hU
    have hzero : Tendsto (fun ε : {ε : ℝ // 0 < ε} => C * ε.1) l (𝓝 (C * 0)) :=
      (hval.mono_right nhdsWithin_le_nhds).const_mul C
    have hle : dist (I M) (I J) ≤ C * 0 :=
      le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hIJ) hzero (Eventually.of_forall hfixed)
    have he : I M = I J := dist_eq_zero.mp (le_antisymm (by simpa only [mul_zero] using hle)
      dist_nonneg)
    change Tendsto (fun _ : ℕ => I M) atTop (𝓝 (I J))
    exact he ▸ tendsto_const_nhds

/-- The reversed actual Wiener-row melon on each positive relative window
has the coalesced chamber entrance law, DOV SS:brownian and BBO Theorem 5.6. -/
theorem brownianMelonLaw_reversed_entranceWindow (n : ℕ) (a q : ℝ≥0) (ha : 0 < a) :
    (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).map
      (fun w => brownianChamberEntranceGlobalRestrict a q ha
        (brownianChamberEntrancePositiveRestrict (fun i => w (Fin.rev i)))) =
      brownianChamberEntranceWindow n a q := by
  -- Compare compact prefixes against the zero-pinned entrance law.
  obtain ⟨P, ⟨hP, hw⟩, _⟩ := existsUnique_brownianChamberEntranceZeroPathLaw n
  have hp := reversedMelonPrefix_eq_entrance (a + q)
    (lt_of_lt_of_le ha le_self_add) P hP hw
  -- Apply the accepted relative-clock suffix map to both compact laws.
  let R := fun (w : Fin n → NonnegativePath) i => w (Fin.rev i)
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply (Fin.rev i)
  have hm := congrArg (fun ν : ProbabilityMeasure _ =>
    (ν : Measure (Fin n → C(Set.Icc (0 : ℝ) ((a + q : ℝ≥0) : ℝ), ℝ))).map
      (brownianChamberPathSuffix a q)) hp
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map] at hm
  have hprefix : reversedMelonPrefix (a + q) = brownianChamberGlobalRestrict (a + q) ∘ R := rfl
  rw [hprefix, ← Measure.map_map (measurable_brownianChamberGlobalRestrict _) hR,
    brownianChamberGlobalRestrict_suffix_map a q ha,
    brownianChamberGlobalRestrict_suffix_map a q ha] at hm
  rw [Measure.map_map ((measurable_brownianChamberEntranceGlobalRestrict a q ha).comp
    (measurable_brownianChamberEntrancePositiveRestrict n)) hR] at hm
  exact hm.trans (hw a q ha)

/-- The reversed actual Brownian melon is the unique zero-pinned continuous
entrance law with the DOV SS:brownian windows, by BBO Theorem 5.6 and
`existsUnique_brownianChamberEntranceZeroPathLaw`. -/
theorem brownianMelonLaw_reversed_entrance (n : ℕ)
    (P : ProbabilityMeasure (Fin n → NonnegativePath))
    (hP : ∀ᵐ w ∂(P : Measure (Fin n → NonnegativePath)), ∀ i, w i 0 = 0)
    (hw : ∀ a q ha, (P : Measure (Fin n → NonnegativePath)).map
      (brownianChamberEntranceGlobalRestrict a q ha ∘ brownianChamberEntrancePositiveRestrict) =
        brownianChamberEntranceWindow n a q) :
    (brownianMelonLaw n).map (fun w i => w (Fin.rev i)) = P := by
  obtain ⟨Q, _, hQ⟩ := existsUnique_brownianChamberEntranceZeroPathLaw n
  refine (hQ _ ?_).trans (hQ P ⟨hP, hw⟩).symm
  let R := fun (w : Fin n → NonnegativePath) i => w (Fin.rev i)
  have hRm : Measurable R := Measurable.of_eval fun i => measurable_pi_apply (Fin.rev i)
  -- The canonical action and reversal preserve the zero pins of the independent rows.
  have hz : ∀ᵐ w ∂(brownianRowLaw n : Measure (Fin n → NonnegativePath)), ∀ i, w i 0 = 0 := by
    rw [ae_all_iff]
    intro i
    have h := measurePreserving_eval (μ := fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)) i
    exact h.quasiMeasurePreserving.ae standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  refine ⟨?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, brownianMelonLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hRm continuous_pitmanCanonicalAction.measurable]
    have hm : AEMeasurable (R ∘ pitmanCanonicalAction)
        (brownianRowLaw n : Measure (Fin n → NonnegativePath)) :=
      (hRm.comp continuous_pitmanCanonicalAction.measurable).aemeasurable
    have hset : MeasurableSet {w : Fin n → NonnegativePath | ∀ i, w i 0 = 0} := by
      rw [show {w : Fin n → NonnegativePath | ∀ i, w i 0 = 0} =
        ⋂ i, {w : Fin n → NonnegativePath | w i 0 = 0} from
          Set.ofPred_forall _]
      exact MeasurableSet.iInter fun i =>
        measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply i))
          measurable_const
    rw [ae_map_iff hm hset]
    filter_upwards [hz] with w h
    exact fun i => pitmanCanonicalAction_zero w h (Fin.rev i)
  -- All positive windows are the identified compact entrance windows.
  · intro a q ha
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map
      ((measurable_brownianChamberEntranceGlobalRestrict a q ha).comp
        (measurable_brownianChamberEntrancePositiveRestrict n)) hRm]
    exact brownianMelonLaw_reversed_entranceWindow n a q ha

end PathLaws.DL
