/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleInputLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleAssembly
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTailAux
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! # Brownian rectangle law -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace PathLaws.DL

/-- The finite last-passage value is measurable in its continuous row profiles
(DOV §2.1, `E:lp-gaps-cont`; `eq:BDPstatcoupling`). -/
theorem measurable_lastPassage_profiles {k : ℕ} (xy : TimeInterval) :
    Measurable (fun f : RowProfiles k => lastPassage f xy) := by
  -- A fixed weak tuple reads finitely many continuous coordinate evaluations.
  have hlength (γ : jumpSimplex k xy) :
      Continuous (fun f : RowProfiles k => pathLength f xy γ) := by
    apply continuous_finsetSum
    intro j _
    exact ((continuous_eval_const _).comp (continuous_apply j)).sub
      ((continuous_eval_const _).comp (continuous_apply j))
  -- Compact simplexes give pointwise bounds on the literal real supremum.
  have hb (f : RowProfiles k) : BddAbove (Set.range (fun γ => pathLength f xy γ)) :=
    (pathLength_range_compact_bounded_ordinary f xy).2.2.1
  exact (lowerSemicontinuous_ciSup hb (fun γ => (hlength γ).lowerSemicontinuous)).measurable

/-- Forward Brownian profiles with unit drift only on row zero (`eq:BDPstatcoupling`). -/
noncomputable def rateOneHorizontalProfiles (n : ℕ+)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) : RowProfiles n.val :=
  fun i => (g i).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩ +
    if i = 0 then ContinuousMap.id ℝ else 0

/-- The bulk profiles after the forward cutoff `n-q` (`eq:BDPstatcoupling`). -/
noncomputable def rateOneVerticalProfiles (n : ℕ+)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) (q : Fin (n.val + 1)) : RowProfiles q.val :=
  fun j => (g ⟨n.val - q.val + j.val, by omega⟩).comp
    ⟨Real.toNNReal, continuous_real_toNNReal⟩

/-- The literal rate-one rectangle maximum on its exponential and Brownian
input coordinates, including the horizontal branch at time zero
(`eq:BDPstatcoupling`; Brownian tail route, Step 1). -/
noncomputable def rateOneRectangleValue (n : ℕ+) (T : ℝ≥0)
    (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) : ℝ :=
  sSup (insert
    (lastPassage (rateOneHorizontalProfiles n eg.2) (horizontalInterval T T.val_nonneg))
    (Set.range (fun q : {q : Fin (n.val + 1) // q < Fin.last n.val} =>
      (∑ i : Fin (n.val - q.val.val), eg.1 ⟨i.val, by omega⟩) +
        lastPassage (rateOneVerticalProfiles n eg.2 q.val) (horizontalInterval T T.val_nonneg))))

/-- The finite stationary rectangle readout is Borel measurable in the actual
input coordinates (`eq:BDPstatcoupling`). -/
theorem measurable_rateOneRectangleValue (n : ℕ+) (T : ℝ≥0) :
    Measurable (rateOneRectangleValue n T) := by
  classical
  -- Precomposition by the nonnegative-time restriction is continuous.
  have hh : Continuous (rateOneHorizontalProfiles n) := by
    apply continuous_pi
    intro i
    exact ((ContinuousMap.continuous_precomp
      ⟨Real.toNNReal, continuous_real_toNNReal⟩).comp (continuous_apply i)).add
        continuous_const
  have hv (q : Fin (n.val + 1)) : Continuous (fun g => rateOneVerticalProfiles n g q) := by
    apply continuous_pi
    intro j
    exact (ContinuousMap.continuous_precomp
      ⟨Real.toNNReal, continuous_real_toNNReal⟩).comp (continuous_apply _)
  -- The nonempty finite carrier retains the inserted horizontal branch.
  let b : Unit ⊕ {q : Fin (n.val + 1) // q < Fin.last n.val} →
      ((Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) → ℝ :=
    Sum.elim
      (fun _ eg => lastPassage (rateOneHorizontalProfiles n eg.2)
          (horizontalInterval T T.val_nonneg))
      (fun q eg => (∑ i : Fin (n.val - q.val.val), eg.1 ⟨i.val, by omega⟩) +
        lastPassage (rateOneVerticalProfiles n eg.2 q.val) (horizontalInterval T T.val_nonneg))
  have hb (a) : Measurable (b a) := by
    cases a with
    | inl u => exact (measurable_lastPassage_profiles _).comp (hh.measurable.comp measurable_snd)
    | inr q =>
      exact (Finset.measurable_sum _ (fun i _ =>
        (measurable_pi_apply (⟨i.val, by omega⟩ : Fin n.val)).comp measurable_fst)).add
          ((measurable_lastPassage_profiles _).comp ((hv q.val).measurable.comp measurable_snd))
  have he : rateOneRectangleValue n T = Finset.univ.sup' Finset.univ_nonempty b := by
    funext eg
    rw [Finset.sup'_apply, Finset.sup'_eq_csSup_image]
    unfold rateOneRectangleValue
    apply congrArg sSup
    simp only [Finset.coe_univ, Set.image_univ]
    ext z
    constructor
    · rintro (rfl | ⟨q, rfl⟩)
      · exact ⟨Sum.inl (), rfl⟩
      · exact ⟨Sum.inr q, rfl⟩
    · rintro ⟨u | q, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_range_self q)
  rw [he]
  exact Finset.measurable_sup' _ (fun a _ => hb a)

private theorem lastPassage_congr_nonnegative {k : ℕ} (T : ℝ≥0)
    (f g : RowProfiles k) (h : ∀ i s, 0 ≤ s → f i s = g i s) :
    lastPassage f (horizontalInterval T T.val_nonneg) =
      lastPassage g (horizontalInterval T T.val_nonneg) := by
  -- Every endpoint-extended coordinate of a weak tuple is nonnegative.
  have hlength (γ : jumpSimplex k (horizontalInterval T T.val_nonneg)) :
      pathLength f (horizontalInterval T T.val_nonneg) γ =
        pathLength g (horizontalInterval T T.val_nonneg) γ := by
    have ht (j : Fin (k + 2)) :
        0 ≤ Simplex.withEndpoints k 0 (T : ℝ) γ.val j := by
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Simplex.withEndpoints, Fin.cons_zero, le_refl]
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last]
          exact_mod_cast T.val_nonneg
        · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
            horizontalInterval] using γ.property.1.1 i
    apply Finset.sum_congr rfl
    intro j _
    change f j (Simplex.withEndpoints k 0 (T : ℝ) γ.val j.succ) -
      f j (Simplex.withEndpoints k 0 (T : ℝ) γ.val j.castSucc) =
        g j (Simplex.withEndpoints k 0 (T : ℝ) γ.val j.succ) -
          g j (Simplex.withEndpoints k 0 (T : ℝ) γ.val j.castSucc)
    rw [h j _ (ht j.succ), h j _ (ht j.castSucc)]
  unfold lastPassage
  exact congrArg (fun v => sSup (Set.range v)) (funext hlength)

/-- Reading the actual finite inputs recovers the original KH rectangle value
pointwise (`eq:BDPstatcoupling`). -/
theorem rateOneRectangleValue_eq (n : ℕ+) (T : ℝ≥0)
    (M : StationaryOCY.LastPassageModel n.val) :
    rateOneRectangleValue n T
        (fun i => boundaryIncrement i M, fun i => rectangleBrownianInput M i) =
      (T : ℝ) + StationaryOCY.L M (-(T : ℝ)) 0 - M.val (Fin.last n.val) 0 := by
  -- On the weak simplex the horizontal profiles agree at every evaluation.
  have hh : lastPassage (rateOneHorizontalProfiles n (rectangleBrownianInput M))
      (horizontalInterval T T.val_nonneg) =
      lastPassage (horizontalProfiles M.val 0) (horizontalInterval T T.val_nonneg) := by
    apply lastPassage_congr_nonnegative
    intro i s hs
    lift s to ℝ≥0 using hs
    rw [horizontalProfiles_eq_rectangleBrownianInput]
    simp only [rateOneHorizontalProfiles, add_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, Real.toNNReal_coe]
    split_ifs <;> rfl
  -- The vertical offset is strictly positive, so its first row has no drift.
  have hv (q : Fin (n.val + 1)) (hq : q < Fin.last n.val) :
      lastPassage (rateOneVerticalProfiles n (rectangleBrownianInput M) q)
          (horizontalInterval T T.val_nonneg) =
        lastPassage (verticalProfiles M.val 0 q (Fin.zero_le q))
          (horizontalInterval T T.val_nonneg) := by
    apply lastPassage_congr_nonnegative
    intro i s hs
    lift s to ℝ≥0 using hs
    rw [verticalProfiles_eq_rectangleBrownianInput M q hq]
    simp only [rateOneVerticalProfiles, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Real.toNNReal_coe]
  have hbranch (q : Fin (n.val + 1)) (hq : q < Fin.last n.val) :
      (∑ i : Fin (n.val - q.val), boundaryIncrement ⟨i.val, by omega⟩ M) +
          lastPassage (rateOneVerticalProfiles n (rectangleBrownianInput M) q)
            (horizontalInterval T T.val_nonneg) =
        StationaryOCY.L M 0 q - M.val (Fin.last n.val) 0 +
          lastPassage (verticalProfiles M.val 0 q (Fin.zero_le q))
            (horizontalInterval T T.val_nonneg) := by
    rw [boundaryIncrement_sum n M q, hv q hq]
  -- Apply the accepted decomposition and match its restricted KH row subtype.
  rw [rectangle_sSup M 0 (T : ℝ) T.val_nonneg]
  unfold rateOneRectangleValue
  rw [hh]
  apply congrArg (fun S : Set ℝ => sSup (insert
    (lastPassage (horizontalProfiles M.val 0) (horizontalInterval T T.val_nonneg)) S))
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.val, Fin.zero_le q.val, q.property⟩, (hbranch q.val q.property).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.val, q.property.2⟩, hbranch q.val q.property.2⟩

private theorem rectangle_joint_hasLaw (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    HasLaw (fun M => (fun i => boundaryIncrement i M, fun i => rectangleBrownianInput M i))
      ((Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
        (Measure.pi (fun i : Fin (n.val + 1) => P.map (fun M => rectangleBrownianInput M i)))) P
          := by
  obtain ⟨_, _, hG, hlaw⟩ := rectangle_input_law n P hB hind
  -- Exponential coordinate laws and Brownian path laws give the joint guard.
  have hEm : AEMeasurable (fun M i => boundaryIncrement i M) P :=
    AEMeasurable.of_eval fun i =>
      ((boundaryIncrement_independent_hasLaw n P hB hind).2 i).aemeasurable
  have hGm : AEMeasurable (fun M i => rectangleBrownianInput M i) P :=
    AEMeasurable.of_eval fun i =>
      PathLaws.brownian_continuousPath_aemeasurable P _ (hG i)
  exact ⟨hEm.prodMk hGm, hlaw⟩

/-- The stationary KH rectangle has the pushforward of the literal independent
exponential and Brownian input law (`thm:BDPBurke`, `eq:BDPstatcoupling`). -/
theorem stationary_rectangle_rateOne_hasLaw (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (T : ℝ≥0) :
    HasLaw (fun M => (T : ℝ) + StationaryOCY.L M (-(T : ℝ)) 0 -
        M.val (Fin.last n.val) 0)
      (((Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
        (Measure.pi (fun i : Fin (n.val + 1) => P.map (fun M => rectangleBrownianInput M i)))).map
          (rateOneRectangleValue n T)) P := by
  -- Compose the actual joint input law with the measurable rectangle readout.
  have hlaw := rectangle_joint_hasLaw n P hB hind
  have h := (hasLaw_map
    (measurable_rateOneRectangleValue n T).aemeasurable).comp hlaw
  exact h.congr (Filter.Eventually.of_forall fun M => (rateOneRectangleValue_eq n T M).symm)

/-- Subtracting the full vertical boundary sum from the rate-one rectangle has
mean `T` and variance `T`, under its actual joint input law
(`eq:BDPstatdecomp`, `eq:BDPstatcoupling`; Brownian tail route, Step 1). -/
theorem rateOneRectangleValue_sub_boundarySum_hasLaw (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (T : ℝ≥0) :
    HasLaw (fun eg => rateOneRectangleValue n T eg - ∑ i : Fin n.val, eg.1 i)
      (gaussianReal (T : ℝ) T)
      ((Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
        (Measure.pi (fun i : Fin (n.val + 1) => P.map (fun M => rectangleBrownianInput M i)))) := by
  let μ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
    (Measure.pi (fun i : Fin (n.val + 1) => P.map (fun M => rectangleBrownianInput M i)))
  let d := fun eg => rateOneRectangleValue n T eg - ∑ i : Fin n.val, eg.1 i
  have hd : Measurable d := (measurable_rateOneRectangleValue n T).sub
    (Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).comp measurable_fst))
  have hlaw := rectangle_joint_hasLaw n P hB hind
  -- The boundary telescopes at q=0, leaving the actual horizontal increment.
  have he (M : StationaryOCY.LastPassageModel n.val) :
      d (fun i => boundaryIncrement i M, fun i => rectangleBrownianInput M i) =
        (T : ℝ) + StationaryOCY.L M (-(T : ℝ)) 0 - StationaryOCY.L M 0 0 := by
    have hsum := boundaryIncrement_sum n M 0
    simp only [Fin.val_zero, Nat.sub_zero] at hsum
    change StationaryOCY.L M 0 0 - M.val (Fin.last n.val) 0 =
      ∑ i : Fin n.val, boundaryIncrement i M at hsum
    dsimp only [d]
    rw [rateOneRectangleValue_eq, ← hsum]
    ring
  have htop := stationary_horizontal_const_sub_hasLaw n P hB hind (-(T : ℝ)) T
  simp only [neg_add_cancel] at htop
  have hcomp : HasLaw
      (fun M => d (fun i => boundaryIncrement i M, fun i => rectangleBrownianInput M i))
      (gaussianReal (T : ℝ) T) P :=
    htop.congr (Filter.Eventually.of_forall he)
  -- Transport the difference itself; no independence of derived outputs is used.
  exact HasLaw.comp_of_hasLaw_comp hd.aemeasurable hlaw (HasLaw.id (μ := μ)) hcomp

end PathLaws.DL

end
