/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteReversal
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.TwoSided
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicContinuumFloor
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumSlabIndependence
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLimitSlabIndependence
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
import Mathlib.Tactic.Ring

/-! # Brownian continuum limit spatial stationarity -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace PathLaws.DL

/-- Translate the physical interval of DOV §11 by a common spatial offset. -/
def spatialTranslateInterval (h : ℝ) (xy : TimeInterval) : TimeInterval :=
  ⟨(xy.val.1 + h, xy.val.2 + h), by have := xy.property; linarith⟩

/-- Translating all jump times preserves the simplex of DOV §2.1. -/
def spatialTranslateSimplex {k : ℕ} (h : ℝ) (xy : TimeInterval) :
    jumpSimplex k xy ≃ jumpSimplex k (spatialTranslateInterval h xy) where
  toFun t := ⟨fun i => t.val i + h, by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      have := t.property.1.1 i
      dsimp [spatialTranslateInterval]
      linarith
    · intro i
      have := t.property.1.2 i
      dsimp [spatialTranslateInterval]
      linarith
    · intro i j hij
      have := t.property.2 hij
      dsimp
      linarith⟩
  invFun t := ⟨fun i => t.val i - h, by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      have := t.property.1.1 i
      dsimp [spatialTranslateInterval] at this
      linarith
    · intro i
      have := t.property.1.2 i
      dsimp [spatialTranslateInterval] at this
      linarith
    · intro i j hij
      exact sub_le_sub_right (t.property.2 hij) h⟩
  left_inv t := by
    apply Subtype.ext
    funext i
    exact add_sub_cancel_right _ _
  right_inv t := by
    apply Subtype.ext
    funext i
    exact sub_add_cancel _ _

/-- All endpoint-extended jump coordinates translate together (DOV §11). -/
theorem spatialTranslate_withEndpoints {k : ℕ} (h : ℝ) (xy : TimeInterval)
    (t : jumpSimplex k xy) (i : Fin (k + 2)) :
    PathLaws.Simplex.withEndpoints k (spatialTranslateInterval h xy).val.1
      (spatialTranslateInterval h xy).val.2 (spatialTranslateSimplex h xy t).val i =
    PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val i + h := by
  -- Check the initial endpoint, the terminal endpoint, and interior jumps.
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_zero, spatialTranslateInterval]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [PathLaws.Simplex.withEndpoints, Fin.succ_last, Fin.cons_last,
        Fin.snoc_last, spatialTranslateInterval]
    · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
        spatialTranslateSimplex]
      rfl

/-- Translating a path has the same length as reanchoring every row, since the
rowwise constants cancel from its increments (DOV §11). -/
theorem pathLength_spatialTranslate {k : ℕ} (h : ℝ) (f : RowProfiles k)
    (xy : TimeInterval) (t : jumpSimplex k xy) :
    pathLength f (spatialTranslateInterval h xy) (spatialTranslateSimplex h xy t) =
      pathLength (fun j => reanchorPath h (f j)) xy t := by
  -- Translate both endpoints of each increment and cancel the anchor value.
  unfold pathLength
  apply Finset.sum_congr rfl
  intro j _
  rw [spatialTranslate_withEndpoints, spatialTranslate_withEndpoints]
  change _ = (f j (_ + h) - f j h) - (f j (_ + h) - f j h)
  ring

/-- The literal last-passage value on a translated interval is the original
value for reanchored rows (DOV §11). -/
theorem lastPassage_spatialTranslate {k : ℕ} (h : ℝ) (f : RowProfiles k)
    (xy : TimeInterval) :
    lastPassage f (spatialTranslateInterval h xy) =
      lastPassage (fun j => reanchorPath h (f j)) xy := by
  -- The translated simplex gives equality of the two ranges of path lengths.
  unfold lastPassage
  congr 1
  ext a
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨t, rfl⟩ := (spatialTranslateSimplex h xy).surjective s
    exact ⟨t, (pathLength_spatialTranslate h f xy t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨spatialTranslateSimplex h xy t, pathLength_spatialTranslate h f xy t⟩

/-- The literal continuum readout translates by reanchoring its rows at the
physical offset, with the floor rows and centering unchanged (DOV §11). -/
theorem brownianPublicContinuumReadout_spatialTranslate {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (n x y t s c : ℝ)
    (hn : 1 ≤ n) (hts : t < s) (hrows : -⌊s * n⌋ ≤ -⌊t * n⌋)
    (ho : t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤ s + 2 * y * n ^ (-(1 : ℝ) / 3))
    (hos : t + 2 * (x + c) * n ^ (-(1 : ℝ) / 3) ≤
      s + 2 * (y + c) * n ^ (-(1 : ℝ) / 3)) (ω : Ω) :
    brownianPublicContinuumReadout B n (x + c) (y + c) t s hn hts hrows hos ω =
      brownianPublicContinuumReadout
        (fun j ω => reanchorPath (2 * c * n ^ (-(1 : ℝ) / 3)) (B j ω))
        n x y t s hn hts hrows ho ω := by
  -- The two physical endpoints acquire the same offset.
  let h := 2 * c * n ^ (-(1 : ℝ) / 3)
  have hx : t + 2 * (x + c) * n ^ (-(1 : ℝ) / 3) =
      (t + 2 * x * n ^ (-(1 : ℝ) / 3)) + h := by dsimp [h]; ring
  have hy : s + 2 * (y + c) * n ^ (-(1 : ℝ) / 3) =
      (s + 2 * y * n ^ (-(1 : ℝ) / 3)) + h := by dsimp [h]; ring
  -- Translate the simplex and cancel the unchanged endpoint difference.
  unfold brownianPublicContinuumReadout
  simp only [hx, hy]
  have hl := lastPassage_spatialTranslate h (fun i : Fin ((-⌊t * n⌋ - (-⌊s * n⌋)).toNat + 1)
    => B (-⌊t * n⌋ - i.val) ω) ⟨(t + 2 * x * n ^ (-(1 : ℝ) / 3), s + 2 * y * n ^ (-(1 : ℝ) / 3)),
    ho⟩
  dsimp only [spatialTranslateInterval] at hl
  rw [hl]
  congr 1
  ring

/-- Simultaneously reanchoring independent two-sided Brownian rows preserves
their joint law, by `IsTwoSidedBrownianReal.reanchor_provider` and independent
product factorization (DOV §11). -/
theorem brownianRows_reanchor_joint_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) μ)
    (hind : ProbabilityTheory.iIndepFun B μ) (h : ℝ) :
    μ.map (fun ω j => reanchorPath h (B j ω)) = μ.map (fun ω j => B j ω) := by
  -- Continuous reanchoring preserves independence of the row family.
  have hi := hind.comp (fun _ => reanchorPath h)
    (fun _ => (continuous_reanchorPath_provider h).measurable)
  have hm : ∀ j, AEMeasurable (B j) μ :=
    fun j => (hB j).aemeasurable_and_zero_provider.1
  have hmr : ∀ j, AEMeasurable (fun ω => reanchorPath h (B j ω)) μ :=
    fun j => (continuous_reanchorPath_provider h).measurable.comp_aemeasurable (hm j)
  -- Independent families have products of their marginal laws, which agree rowwise.
  rw [hi.map_fun_eq_infinitePi_map₀ (AEMeasurable.of_eval hmr), hind.map_fun_eq_infinitePi_map₀
    (AEMeasurable.of_eval hm)]
  congr 1
  funext j
  exact ((hB j).reanchor_provider h).2.map_eq

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}
local instance : LocallyCompactSpace X :=
  (isOpen_lt (continuous_apply (2 : Fin 4)) (continuous_apply (3 : Fin
    4))).isLocallyClosed.locallyCompactSpace

/-- A literal readout is measurable as a function of the entire row array, by
`measurable_lastPassage_profiles` (DOV §11). -/
theorem measurable_continuumReadout_rows (n x y t s : ℝ)
    (hn : 1 ≤ n) (hts : t < s) (hr : -⌊s * n⌋ ≤ -⌊t * n⌋)
    (ho : t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤ s + 2 * y * n ^ (-(1 : ℝ) / 3)) :
    Measurable (fun v : ℤ → C(ℝ, ℝ) =>
      brownianPublicContinuumReadout (fun j (_ : Unit) => v j) n x y t s hn hts hr ho ()) := by
  -- Project the literal descending row block, then apply finite last passage.
  have hs : Measurable (fun v : ℤ → C(ℝ, ℝ) =>
      fun i : Fin (((-⌊t*n⌋ : ℤ) - (-⌊s*n⌋)).toNat + 1) => v (-⌊t*n⌋ - i.val)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hl := (measurable_lastPassage_profiles
    ⟨(t + 2*x * n ^ (-(1 : ℝ) / 3), s + 2*y * n ^ (-(1 : ℝ) / 3)), ho⟩).comp hs
  exact measurable_const.mul (hl.sub measurable_const)

/-- The padded finite readout is a measurable map of the full row array, by
`brownianFiniteContinuumEvaluation_eq_readout` (DOV §11). -/
theorem measurable_finiteContinuumEvaluation_rows {m : ℕ} (z : Fin m → X) (n : ℕ) :
    Measurable (fun v : ℤ → C(ℝ, ℝ) =>
      brownianFiniteContinuumEvaluation (fun j (v : ℤ → C(ℝ, ℝ)) => v j) z n v) := by
  classical
  apply Measurable.of_eval
  intro j
  let r := finiteEvaluationRectangle (z j)
  let start := brownianSequenceStart (R₀ r) (a₀ r) (b₀ r) (c₀ r) (d₀ r)
    (hR₀ r) (hab₀ r) (hbc₀ r) (hcd₀ r)
  -- Beyond the threshold use the literal readout; before it the vector is zero.
  by_cases hn : start ≤ n
  · let k := n - start
    have hi : brownianSequenceIndex (R₀ r) (a₀ r) (b₀ r) (c₀ r) (d₀ r)
        (hR₀ r) (hab₀ r) (hbc₀ r) (hcd₀ r) k = n := by
      rw [brownianSequenceIndex_eq]
      exact_mod_cast Nat.add_sub_of_le hn
  -- Recover the common mesh index from the local offset and its guards.
    have hg := sequence_point_guards (R₀ r) (a₀ r) (b₀ r) (c₀ r) (d₀ r)
      (hR₀ r) (hab₀ r) (hbc₀ r) (hcd₀ r) k ⟨(z j).1, mem_finiteEvaluationRectangle (z j)⟩
    have hscale := (brownianSequence_guards (R₀ r) (a₀ r) (b₀ r) (c₀ r) (d₀ r)
      (hR₀ r) (hab₀ r) (hbc₀ r) (hcd₀ r) k).1
    rw [hi] at hg hscale
    have he : (fun v : ℤ → C(ℝ, ℝ) =>
        brownianFiniteContinuumEvaluation (fun j (v : ℤ → C(ℝ, ℝ)) => v j) z n v j) =
        fun v => brownianPublicContinuumReadout (fun j (_ : Unit) => v j) n
          ((z j).1 0) ((z j).1 1) ((z j).1 2) ((z j).1 3) hscale (z j).2 hg.2.2.2.1 hg.2.2.2.2 ()
            := by
      funext v
      exact brownianFiniteContinuumEvaluation_eq_readout (fun j (v : ℤ → C(ℝ, ℝ)) => v j)
        z n j hn hscale hg.2.2.2.1 hg.2.2.2.2 v
    rw [he]
    exact measurable_continuumReadout_rows _ _ _ _ _ _ _ _ _
  · dsimp [start, r] at hn
    simp only [brownianFiniteContinuumEvaluation, ite_eq_right hn]
    exact measurable_const

/-- A common reanchoring preserves each padded finite vector law on the
completed source, by `brownianRows_reanchor_joint_law` (DOV §11). -/
theorem finiteContinuumEvaluation_reanchor_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    {m : ℕ} (z : Fin m → X) (n : ℕ) (h : ℝ) :
    μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
      brownianFiniteContinuumEvaluation (fun j ω => reanchorPath h (W j ω)) z n ω) =
    μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
      brownianFiniteContinuumEvaluation W z n ω) := by
  let F := fun v : ℤ → C(ℝ, ℝ) =>
    brownianFiniteContinuumEvaluation (fun j (v : ℤ → C(ℝ, ℝ)) => v j) z n v
  let R := fun ω j => reanchorPath h (W j ω)
  let S := fun ω j => W j ω
  have hF : Measurable F := measurable_finiteContinuumEvaluation_rows z n
  have hS : AEMeasurable S μ := AEMeasurable.of_eval fun j =>
    (hW j).aemeasurable_and_zero_provider.1
  have hR : AEMeasurable R μ := AEMeasurable.of_eval fun j =>
    (continuous_reanchorPath_provider h).measurable.comp_aemeasurable
      ((hW j).aemeasurable_and_zero_provider.1)
  have hl : μ.map (F ∘ R) = μ.map (F ∘ S) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hR,
      ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hS,
      brownianRows_reanchor_joint_law μ W hW hind h]
  -- Completion leaves pushforwards of almost everywhere measurable maps unchanged.
  have hc (G : Ω → Fin m → ℝ) (hG : AEMeasurable G μ) :
      μ.completion.map (fun ω : NullMeasurableSpace Ω μ => G ω) = μ.map G := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hG.nullMeasurable hA, Measure.map_apply_of_aemeasurable hG hA]
    rfl
  change μ.completion.map (fun ω : NullMeasurableSpace Ω μ => F (R ω)) = μ.completion.map (fun ω :
    NullMeasurableSpace Ω μ => F (S ω))
  calc
    _ = μ.map (F ∘ R) := hc (F ∘ R) (hF.comp_aemeasurable hR)
    _ = μ.map (F ∘ S) := hl
    _ = _ := (hc (F ∘ S) (hF.comp_aemeasurable hS)).symm

/-- Shift both spatial coordinates while preserving the two times (DOV §11). -/
def spatialShiftPoint (c : ℝ) (z : X) : X :=
  ⟨![z.1 0 + c, z.1 1 + c, z.1 2, z.1 3], by simpa using z.2⟩

/-- The literal guards and padding thresholds hold eventually for every point
in a finite family, by `sequence_point_guards` (DOV §11). -/
theorem finiteContinuumEvaluation_eventually_guards {m : ℕ} (z : Fin m → X) :
    ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ n ∧ ∀ j,
      brownianSequenceStart (R₀ (finiteEvaluationRectangle (z j)))
        (a₀ (finiteEvaluationRectangle (z j))) (b₀ (finiteEvaluationRectangle (z j)))
        (c₀ (finiteEvaluationRectangle (z j))) (d₀ (finiteEvaluationRectangle (z j)))
        (hR₀ _) (hab₀ _) (hbc₀ _) (hcd₀ _) ≤ n ∧
      -⌊(z j).1 3 * (n : ℝ)⌋ ≤ -⌊(z j).1 2 * (n : ℝ)⌋ ∧
      (z j).1 2 + 2 * (z j).1 0 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
        (z j).1 3 + 2 * (z j).1 1 * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  -- A finite collection of rectangle thresholds has a common upper bound.
  let start := fun j =>
    let r := finiteEvaluationRectangle (z j)
    brownianSequenceStart (R₀ r) (a₀ r) (b₀ r) (c₀ r) (d₀ r)
      (hR₀ r) (hab₀ r) (hbc₀ r) (hcd₀ r)
  have hs : ∀ᶠ n : ℕ in atTop, ∀ j, start j ≤ n :=
    eventually_all.mpr (fun j => eventually_ge_atTop (start j))
  filter_upwards [hs, eventually_ge_atTop 1] with n hn hn1
  refine ⟨by exact_mod_cast hn1, fun j => ⟨hn j, ?_⟩⟩
  let r := finiteEvaluationRectangle (z j)
  -- Recover the common mesh index from the local offset and its guards.
  have hg := sequence_point_guards (R₀ r) (a₀ r) (b₀ r) (c₀ r) (d₀ r)
    (hR₀ r) (hab₀ r) (hbc₀ r) (hcd₀ r) (n - start j)
    ⟨(z j).1, mem_finiteEvaluationRectangle (z j)⟩
  have hi : brownianSequenceIndex (R₀ r) (a₀ r) (b₀ r) (c₀ r) (d₀ r)
      (hR₀ r) (hab₀ r) (hbc₀ r) (hcd₀ r) (n - start j) = n := by
    rw [brownianSequenceIndex_eq]
    exact_mod_cast Nat.add_sub_of_le (hn j)
  simpa only [hi] using hg.2.2.2

/-- A common spatial shift gives the same finite readout law eventually, by
`brownianPublicContinuumReadout_spatialTranslate` and
`finiteContinuumEvaluation_reanchor_law` (DOV §11). -/
theorem finiteContinuumEvaluation_eventually_spatial_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    {m : ℕ} (z : Fin m → X) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
        brownianFiniteContinuumEvaluation W (fun j => spatialShiftPoint c (z j)) n ω) =
      μ.completion.map (fun ω : NullMeasurableSpace Ω μ => brownianFiniteContinuumEvaluation W z n
        ω) := by
  let zz := fun j => spatialShiftPoint c (z j)
  -- Use one physical offset for every coordinate of the vector.
  filter_upwards [finiteContinuumEvaluation_eventually_guards z,
    finiteContinuumEvaluation_eventually_guards zz] with n hn hs
  let h := 2 * c * (n : ℝ) ^ (-(1 : ℝ) / 3)
  have he : (fun ω : NullMeasurableSpace Ω μ => brownianFiniteContinuumEvaluation W zz n ω) =
      (fun ω : NullMeasurableSpace Ω μ => brownianFiniteContinuumEvaluation
        (fun j ω => reanchorPath h (W j ω)) z n ω) := by
    funext ω j
    have ha := brownianFiniteContinuumEvaluation_eq_readout W zz n j
      (hs.2 j).1 hs.1 (hs.2 j).2.1 (hs.2 j).2.2 ω
    have hb := brownianFiniteContinuumEvaluation_eq_readout
      (fun j ω => reanchorPath h (W j ω)) z n j (hn.2 j).1 hn.1
      (hn.2 j).2.1 (hn.2 j).2.2 ω
    rw [ha, hb]
    exact brownianPublicContinuumReadout_spatialTranslate W n ((z j).1 0) ((z j).1 1)
      ((z j).1 2) ((z j).1 3) c hn.1 (z j).2 (hn.2 j).2.1 (hn.2 j).2.2
      (by simpa [zz, spatialShiftPoint] using (hs.2 j).2.2) ω
  rw [he]
  exact finiteContinuumEvaluation_reanchor_law μ W hW hind z n h

local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- Every global law with the exact finite-distribution certificate is invariant
under a common spatial shift of any finite evaluation family, by
`finiteContinuumEvaluation_eventually_spatial_law` and uniqueness of weak
limits (DOV §11). -/
theorem brownian_limit_spatial_finite_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → X),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure)
    {m : ℕ} (z : Fin m → X) (c : ℝ) :
    P.toMeasure.map (fun g => fun j => g (spatialShiftPoint c (z j))) =
      P.toMeasure.map (fun g => fun j => g (z j)) := by
  let zz := fun j => spatialShiftPoint c (z j)
  -- Use one physical offset for every coordinate of the vector.
  let Q : ℕ → ProbabilityMeasure (Fin m → ℝ) := fun n =>
    ⟨μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
      brownianFiniteContinuumEvaluation W zz (φ n) ω), inferInstance⟩
  let A : ProbabilityMeasure (Fin m → ℝ) :=
    ⟨P.toMeasure.map (fun g => fun j => g (zz j)), inferInstance⟩
  let B : ProbabilityMeasure (Fin m → ℝ) :=
    ⟨P.toMeasure.map (fun g => fun j => g (z j)), inferInstance⟩
  -- Both point families converge along the certificate’s same subsequence.
  have ha : Tendsto Q atTop (𝓝 A) := (hlim m zz).tendsto
  -- Eventual equality identifies the two limits.
  have hb : Tendsto Q atTop (𝓝 B) := by
    have ht := (hlim m z).tendsto
    apply ht.congr'
    filter_upwards [(finiteContinuumEvaluation_eventually_spatial_law μ W hW hind z c).filter_mono
      hφ.tendsto_atTop] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    exact hn.symm
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ha hb)

/-- Diagonal spatial translation is continuous on the strict-time domain
(DOV §11). -/
theorem continuous_spatialShiftPoint (c : ℝ) : Continuous (spatialShiftPoint c) := by
  -- Each coordinate is either a shifted spatial projection or a time projection.
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun z : X => z.1 0 + c)
    have hc : Continuous (fun z : X => z.1 0) := (continuous_apply (0 : Fin 4)).comp
      continuous_subtype_val
    exact hc.add_const c
  · change Continuous (fun z : X => z.1 1 + c)
    have hc : Continuous (fun z : X => z.1 1) := (continuous_apply (1 : Fin 4)).comp
      continuous_subtype_val
    exact hc.add_const c
  · change Continuous (fun z : X => z.1 2)
    exact (continuous_apply (2 : Fin 4)).comp continuous_subtype_val
  · change Continuous (fun z : X => z.1 3)
    exact (continuous_apply (3 : Fin 4)).comp continuous_subtype_val

/-- Finite evaluation determination upgrades the spatial law to the entire
global continuous field, by `identDistrib_continuous_of_fin_eval` (DOV §11). -/
theorem brownian_limit_spatial_path_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → X),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure)
    (c : ℝ) :
    P.toMeasure.map (fun g => g.comp ⟨spatialShiftPoint c, continuous_spatialShiftPoint c⟩) =
      P.toMeasure := by
  let U := fun g : C(X, ℝ) => g.comp ⟨spatialShiftPoint c, continuous_spatialShiftPoint c⟩
  have hU : AEMeasurable U P.toMeasure :=
    (aemeasurable_continuousMap_of_eval fun x =>
      (continuous_eval_const (spatialShiftPoint c x)).measurable.aemeasurable)
  -- The finite-dimensional identity is the one already proved for this same P and φ.
  have hi : IdentDistrib U id P.toMeasure P.toMeasure := by
    apply identDistrib_continuous_of_fin_eval hU measurable_id.aemeasurable
    intro m z
    refine ⟨(Measurable.of_eval fun j => (continuous_eval_const _).measurable).aemeasurable,
      (Measurable.of_eval fun j => (continuous_eval_const _).measurable).aemeasurable, ?_⟩
    exact brownian_limit_spatial_finite_law μ W hW hind P φ hφ hlim z c
  simpa only [Measure.map_id] using hi.map_eq

end PathLaws.DL
