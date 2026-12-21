/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPositiveRootOutput
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanFutureTruncation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanRootWordChoice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanTwoSidedWorkload
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianHalfFamilies
public import Mathlib.Probability.IdentDistribIndep

/-! # Brownian future word law -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Filter Set
open scoped NNReal

namespace PathLaws.DL

/-- The two-sided output pair has the joint law of its input pair. This combines
`positive_root_output_brownian_pair` with
`identDistrib_two_sided_brownian_with_drift_provider`, as in BBO §5.4. -/
theorem positive_root_output_pair_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Ω → C(ℝ, ℝ)) (a b : ℝ) (hab : a < b)
    (hA : is_two_sided_brownian_with_drift A P 1 a)
    (hB : is_two_sided_brownian_with_drift B P 1 b) (hi : IndepFun A B P) :
    IdentDistrib
      (fun ω => ((1 / 2 : ℝ) • (A ω + B ω - extendedFuturePitman (B ω - A ω)),
        (1 / 2 : ℝ) • (A ω + B ω + extendedFuturePitman (B ω - A ω))))
      (fun ω => (A ω, B ω)) P P := by
  -- The accepted root theorem supplies independent output paths with the same drifts.
  obtain ⟨hleft, hright, hout⟩ := positive_root_output_brownian_pair P A B a b hab hA hB hi
  -- Uniqueness of each Brownian law and independence identify the joint law.
  exact (identDistrib_two_sided_brownian_with_drift_provider P P _ _ 1 a hleft hA).prodMk
    (identDistrib_two_sided_brownian_with_drift_provider P P _ _ 1 b hright hB) hout hi

/-- Updating one positive root preserves the full independent vector law, including
all untouched coordinates, by `positive_root_output_pair_identDistrib` and
`iIndepFun.indepFun_finset₀` (BBO §5.4). -/
theorem positive_root_output_vector_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → C(ℝ, ℝ)) (μ : Fin n → ℝ)
    (hX : ∀ i, is_two_sided_brownian_with_drift (X i) P 1 (μ i))
    (hi : iIndepFun X P) (p q : Fin n) (hpq : p ≠ q) (hμ : μ q < μ p) :
    IdentDistrib
      (fun ω j => if j = q then
          (1 / 2 : ℝ) • (X q ω + X p ω - extendedFuturePitman (X p ω - X q ω))
        else if j = p then
          (1 / 2 : ℝ) • (X q ω + X p ω + extendedFuturePitman (X p ω - X q ω))
        else X j ω)
      (fun ω j => X j ω) P P := by
  classical
  let S : Finset (Fin n) := {p, q}
  let T : Finset (Fin n) := Finset.univ \ S
  have hp : p ∈ S := by simp [S]
  have hq : q ∈ S := by simp [S]
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i his hit
    exact (Finset.mem_sdiff.mp hit).2 his
  have hm (i : Fin n) : AEMeasurable (X i) P :=
    (identDistrib_two_sided_brownian_with_drift_provider P P _ _ 1 (μ i) (hX i) (hX
      i)).aemeasurable_fst
  -- Separate the two root coordinates from the complementary finite vector.
  have hsplit := hi.indepFun_finset₀ S T hdis hm
  let pair : (S → C(ℝ, ℝ)) → C(ℝ, ℝ) × C(ℝ, ℝ) := fun x => (x ⟨q, hq⟩, x ⟨p, hp⟩)
  have hpair : Measurable pair := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hind : IndepFun (fun ω => (X q ω, X p ω)) (fun ω (i : T) => X i ω) P :=
    hsplit.comp hpair measurable_id
  let U : C(ℝ, ℝ) × C(ℝ, ℝ) → C(ℝ, ℝ) × C(ℝ, ℝ) := fun x =>
    ((1 / 2 : ℝ) • (x.1 + x.2 - extendedFuturePitman (x.2 - x.1)),
      (1 / 2 : ℝ) • (x.1 + x.2 + extendedFuturePitman (x.2 - x.1)))
  have hpit : Measurable extendedFuturePitman := by
    exact measurable_futurePitmanPath.dite measurable_const measurableSet_futureAdmissible
  have hU : Measurable U := by
    dsimp [U]
    exact ((measurable_const : Measurable (fun _ : C(ℝ, ℝ) × C(ℝ, ℝ) => (1 / 2 : ℝ))).smul
      ((measurable_fst.add measurable_snd).sub
      (hpit.comp (measurable_snd.sub measurable_fst)))).prodMk
      ((measurable_const : Measurable (fun _ : C(ℝ, ℝ) × C(ℝ, ℝ) => (1 / 2 : ℝ))).smul
        ((measurable_fst.add measurable_snd).add
        (hpit.comp (measurable_snd.sub measurable_fst))))
  have hpairlaw := positive_root_output_pair_identDistrib P (X q) (X p) (μ q) (μ p) hμ
    (hX q) (hX p) (hi.indepFun hpq.symm)
  have hrest : AEMeasurable (fun ω (i : T) => X i ω) P := .of_eval fun i => hm i
  -- The updated pair stays independent of the unchanged complement.
  have hjoint := hpairlaw.prodMk (IdentDistrib.refl hrest) (hind.comp hU measurable_id) hind
  let assemble : (C(ℝ, ℝ) × C(ℝ, ℝ)) × (T → C(ℝ, ℝ)) → Fin n → C(ℝ, ℝ) :=
    fun z j => if hqj : j = q then z.1.1 else if hpj : j = p then z.1.2 else
      z.2 ⟨j, by simp [T, S, hqj, hpj]⟩
  have hassemble : Measurable assemble := by
    apply Measurable.of_eval
    intro j
    dsimp [assemble]
    split_ifs <;> fun_prop
  -- Reassemble the two blocks in their original coordinate order.
  convert hjoint.comp hassemble using 1 <;> funext ω j <;>
    by_cases hqj : j = q <;> by_cases hpj : j = p <;>
    simp_all [assemble]

/-- The two-sided root operation on a vector of continuous paths, BBO §5.4. -/
noncomputable def twoSidedRootUpdate {n : ℕ} (p q : Fin n)
    (f : Fin n → C(ℝ, ℝ)) (j : Fin n) : C(ℝ, ℝ) :=
  if j = q then (1 / 2 : ℝ) • (f q + f p - extendedFuturePitman (f p - f q))
  else if j = p then (1 / 2 : ℝ) • (f q + f p + extendedFuturePitman (f p - f q))
  else f j

private theorem measurable_twoSidedRootUpdate {n : ℕ} (p q : Fin n) :
    Measurable (twoSidedRootUpdate p q) := by
  classical
  -- First obtain measurability of the extended scalar transform.
  have hpit : Measurable extendedFuturePitman :=
    measurable_futurePitmanPath.dite measurable_const measurableSet_futureAdmissible
  -- Each coordinate is either a linear combination of measurable paths or a projection.
  apply Measurable.of_eval
  intro j
  by_cases hq : j = q
  · simp only [twoSidedRootUpdate, hq, ↓reduceIte]
    exact (measurable_const : Measurable (fun _ : Fin n → C(ℝ, ℝ) => (1 / 2 : ℝ))).smul
      (((measurable_pi_apply q).add (measurable_pi_apply p)).sub
        (hpit.comp ((measurable_pi_apply p).sub (measurable_pi_apply q))))
  · by_cases hp : j = p
    · subst j
      simp only [twoSidedRootUpdate, hq, ↓reduceIte]
      exact (measurable_const : Measurable (fun _ : Fin n → C(ℝ, ℝ) => (1 / 2 : ℝ))).smul
        (((measurable_pi_apply q).add (measurable_pi_apply p)).add
          (hpit.comp ((measurable_pi_apply p).sub (measurable_pi_apply q))))
    · simpa only [twoSidedRootUpdate, hq, hp, ↓reduceIte] using measurable_pi_apply j

/-- A finite list of two-sided root operations, applied from the end, BBO §5.4. -/
noncomputable def twoSidedRootWord {n : ℕ} : List (Fin n × Fin n) →
    (Fin n → C(ℝ, ℝ)) → (Fin n → C(ℝ, ℝ))
  | [], f => f
  | (p, q) :: w, f => twoSidedRootUpdate p q (twoSidedRootWord w f)

/-- Every finite word of strictly positive roots preserves the entire two-sided
vector law, by repeated application of `positive_root_output_vector_identDistrib`
(BBO §5.4). -/
theorem positive_root_word_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → C(ℝ, ℝ)) (μ : Fin n → ℝ)
    (hX : ∀ i, is_two_sided_brownian_with_drift (X i) P 1 (μ i))
    (hi : iIndepFun X P) (w : List (Fin n × Fin n))
    (hw : ∀ r ∈ w, r.1 ≠ r.2 ∧ μ r.2 < μ r.1) :
    IdentDistrib (fun ω => twoSidedRootWord w (fun i => X i ω))
      (fun ω i => X i ω) P P := by
  induction w with
  | nil =>
    -- The empty word is the input vector.
    exact IdentDistrib.refl (.of_eval fun i =>
      (identDistrib_two_sided_brownian_with_drift_provider P P _ _ 1 (μ i)
        (hX i) (hX i)).aemeasurable_fst)
  | cons r w ih =>
    -- Apply the next measurable root to the law of the remaining word.
    obtain ⟨hpq, hμ⟩ := hw r (by simp)
    have htail : ∀ s ∈ w, s.1 ≠ s.2 ∧ μ s.2 < μ s.1 :=
      fun s hs => hw s (by simp [hs])
    have hstep := positive_root_output_vector_identDistrib P X μ hX hi r.1 r.2 hpq hμ
    exact ((ih htail).comp (measurable_twoSidedRootUpdate r.1 r.2)).trans hstep


private theorem futureAdmissible_of_forward_gap {n : ℕ} (c : ℝ)
    (f : Fin n → C(ℝ, ℝ)) (p q : Fin n)
    (hg : Tendsto (fun t : ℝ≥0 => forwardIncrementHalfPath c (f p) t -
      forwardIncrementHalfPath c (f q) t) atTop atTop) :
    FutureAdmissible (f p - f q) := by
  -- Reparametrize the forward tail by the elapsed time from the cut.
  apply tendsto_atTop.2
  intro b
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (hg.eventually_ge_atTop (b - (f p c - f q c)))
  filter_upwards [eventually_ge_atTop (c + (R : ℝ))] with s hs
  have hs0 : 0 ≤ s - c := by linarith [R.property]
  let r : ℝ≥0 := ⟨s - c, hs0⟩
  have hr : R ≤ r := show (R : ℝ) ≤ s - c by linarith
  have hh : b - (f p c - f q c) ≤ forwardIncrementHalfPath c (f p) r -
      forwardIncrementHalfPath c (f q) r := hR r hr
  simp only [forwardIncrementHalfPath_apply] at hh
  change b - (f p c - f q c) ≤ f p (c + (s - c)) - f p c -
    (f q (c + (s - c)) - f q c) at hh
  rw [show c + (s - c) = s by ring] at hh
  change b ≤ f p s - f q s
  linarith

private theorem futureMin_forward_gap {n : ℕ} (c : ℝ)
    (f : Fin n → C(ℝ, ℝ)) (p q : Fin n) (t : ℝ≥0)
    (hg : FutureAdmissible (f p - f q)) :
    sInf ((fun s : ℝ≥0 => forwardIncrementHalfPath c (f p) s -
      forwardIncrementHalfPath c (f q) s) '' Ici t) =
      futureMin ⟨f p - f q, hg⟩ (c + t) - (f p c - f q c) := by
  -- Translate the domain and subtract the common gap at the cut.
  have he : (fun s : ℝ≥0 => forwardIncrementHalfPath c (f p) s -
        forwardIncrementHalfPath c (f q) s) '' Ici t =
      (fun x : ℝ => x - (f p c - f q c)) '' ((f p - f q) '' Ici (c + t)) := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨f p (c + s) - f q (c + s), ⟨c + s, ?_, rfl⟩, ?_⟩
      · exact add_le_add_right (show (t : ℝ) ≤ s from hs) c
      · simp only [forwardIncrementHalfPath_apply]
        ring
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have hs' : c + (t : ℝ) ≤ s := hs
      let r : ℝ≥0 := ⟨s - c, by linarith [t.property]⟩
      refine ⟨r, ?_, ?_⟩
      · change (t : ℝ) ≤ s - c
        linarith
      · simp only [forwardIncrementHalfPath_apply, ContinuousMap.sub_apply]
        change f p (c + (s - c)) - f p c - (f q (c + (s - c)) - f q c) =
          f p s - f q s - (f p c - f q c)
        rw [show c + (s - c) = s by ring]
        ring
  rw [he]
  change sInf _ = sInf _ - _
  have hn : (((f p - f q) : C(ℝ, ℝ)) '' Ici (c + t : ℝ)).Nonempty := nonempty_Ici.image _
  have hl := pitman_future_ray_bddBelow (f p - f q) hg (c + t)
  exact ((OrderIso.subRight (f p c - f q c)).map_csInf' hn hl).symm

/-- BBO (5.5) at a cut, using futureWordDInfinite_apply and futurePitmanPath. -/
theorem forward_twoSidedRootUpdate {n : ℕ} (c : ℝ)
    (f : Fin n → C(ℝ, ℝ)) (p q : Fin n) (hpq : p ≠ q)
    (hg : Tendsto (fun t : ℝ≥0 => forwardIncrementHalfPath c (f p) t -
      forwardIncrementHalfPath c (f q) t) atTop atTop) :
    (fun j => forwardIncrementHalfPath c (twoSidedRootUpdate p q f j)) =
      futureWordDInfinite p q (fun j => forwardIncrementHalfPath c (f j)) hg := by
  -- Identify the two minima and cancel the cut-dependent centering terms.
  have ha := futureAdmissible_of_forward_gap c f p q hg
  funext j
  ext t
  rw [futureWordDInfinite_apply, futureMin_forward_gap c f p q t ha,
    futureMin_forward_gap c f p q 0 ha, NNReal.coe_zero, add_zero]
  by_cases hq : j = q
  · subst j
    simp only [forwardIncrementHalfPath_apply, twoSidedRootUpdate, eq_self, ite_true,
      extendedFuturePitman, dite_eq_left ha, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.sub_apply, ContinuousMap.add_apply, futurePitmanPath,
      ContinuousMap.coe_mk, futureWordRoot, ite_eq_right hpq.symm, Equiv.swap_apply_right]
    ring
  · by_cases hp : j = p
    · subst j
      simp only [forwardIncrementHalfPath_apply, twoSidedRootUpdate, ite_eq_right hpq, eq_self,
        ite_true,
        extendedFuturePitman, dite_eq_left ha, ContinuousMap.smul_apply, smul_eq_mul,
        ContinuousMap.sub_apply, ContinuousMap.add_apply, futurePitmanPath,
        ContinuousMap.coe_mk, futureWordRoot, Equiv.swap_apply_left]
      ring
    · simp [twoSidedRootUpdate, futureWordRoot, hp, hq,
        Equiv.swap_apply_of_ne_of_ne hp hq]


/-- The conjugated roots of the adjacent word in BBO (5.3)–(5.5), in the
same order as futureWordDAction. -/
def twoSidedConjugatedRoots {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    List ℕ → List (Fin n × Fin n)
  | [] => []
  | i :: w => if h : i + 1 < n then
      (σ ⟨i, by omega⟩, σ ⟨i + 1, h⟩) ::
        twoSidedConjugatedRoots ((futureWordFinSwap n i).trans σ) w
    else twoSidedConjugatedRoots σ w

private theorem futureWordDInfinite_congr {n : ℕ} (p q : Fin n)
    (f g : Fin n → NonnegativePath) (h : f = g)
    (hf : Tendsto (fun t : ℝ≥0 => f p t - f q t) atTop atTop)
    (hg : Tendsto (fun t : ℝ≥0 => g p t - g q t) atTop atTop) :
    futureWordDInfinite p q f hf = futureWordDInfinite p q g hg := by
  -- The path equality identifies the operators by proof irrelevance.
  subst g
  rfl

/-- BBO Lemma 5.4 at an arbitrary cut. The full forward half of the two-sided
word is the stage supplied by futureWordDInfiniteStageOfPositiveWord. -/
theorem forward_twoSidedRootWord {n : ℕ} (c : ℝ)
    (F : Fin n → C(ℝ, ℝ)) (μ : Fin n → ℝ) (hμ : StrictAnti μ)
    (hs : ∀ ε > 0, ∃ b : ℝ≥0, ∀ j t, b ≤ t →
      |forwardIncrementHalfPath c (F j) t - μ j * (t : ℝ)| ≤ ε * (t : ℝ))
    (whole : List ℕ) (hpositive : RootWordPositive n whole)
    (u w : List ℕ) (hw : whole = u ++ w) :
    let f := fun j => forwardIncrementHalfPath c (F j)
    let hz : ∀ j, f j 0 = 0 := fun j => by simp [f, forwardIncrementHalfPath_apply]
    (fun j => forwardIncrementHalfPath c
      (twoSidedRootWord (twoSidedConjugatedRoots (futureWordFinSwaps n u) w) F j)) =
      (futureWordDInfiniteStageOfPositiveWord f μ hμ hz hs whole hpositive u w hw).val := by
  intro f hz
  induction w generalizing u with
  | nil =>
    -- Both empty words retain the forward half of the input.
    rfl
  | cons i w ih =>
    -- Use the tail stage at the next conjugating prefix.
    have hroot := hpositive u w i hw
    let hi := hroot.choose
    let p : Fin n := futureWordFinSwaps n u ⟨i, by have := hi; omega⟩
    let q : Fin n := futureWordFinSwaps n u ⟨i + 1, hi⟩
    have hpq : p < q := hroot.choose_spec
    have hw' : whole = (u ++ [i]) ++ w := by simpa using hw
    let g := futureWordDInfiniteStageOfPositiveWord f μ hμ hz hs whole hpositive
      (u ++ [i]) w hw'
    let G := twoSidedRootWord
      (twoSidedConjugatedRoots (futureWordFinSwaps n (u ++ [i])) w) F
    have hG : (fun j => forwardIncrementHalfPath c (G j)) = g.val := ih _ hw'
    have hg := futureWordGap_tendsto_atTop g.val μ p q (hμ hpq) g.property.2.1
    let H := fun j => forwardIncrementHalfPath c (G j)
    have hg' : Tendsto (fun t : ℝ≥0 => H p t - H q t) atTop atTop := by
      rw [show H = g.val from hG]
      exact hg
    -- Replace the single outer update by its actual infinite-forward restriction.
    have hstep := forward_twoSidedRootUpdate c G p q hpq.ne hg'
    have hleft :
        twoSidedRootWord (twoSidedConjugatedRoots (futureWordFinSwaps n u) (i :: w)) F =
          twoSidedRootUpdate p q G := by
      simp only [twoSidedConjugatedRoots, dite_eq_left hi, twoSidedRootWord,
        G, futureWordFinSwaps_append, futureWordFinSwaps, Equiv.refl_trans, p, q]
    rw [hleft, hstep]
    rw [futureWordDInfinite_congr p q H g.val hG hg' hg]
    -- The positive infinite stage uses precisely the same outer root.
    rfl


/-- BBO Lemma 5.4. The Brownian linear growth estimate gives the uniform
forward slope hypothesis for the infinite stage at any fixed cut. This uses
brownian_two_sided_ae_linear_growth_provider. -/
theorem brownian_forward_word_slopes
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → C(ℝ, ℝ)) (μ : Fin n → ℝ)
    (hX : ∀ j, is_two_sided_brownian_with_drift (X j) P 1 (μ j)) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ b : ℝ≥0, ∀ j t, b ≤ t →
      |forwardIncrementHalfPath c (X j ω) t - μ j * (t : ℝ)| ≤ ε * (t : ℝ) := by
  let Z (j : Fin n) (ω : Ω) := X j ω - linearDriftPath (μ j)
  have hZ (j : Fin n) : IsTwoSidedBrownianReal (Z j) P := by
    simpa only [Real.sqrt_one, inv_one, one_smul] using (hX j).2
  filter_upwards [brownian_two_sided_ae_linear_growth_provider P Z
    (fun j => (hZ j).1) (fun j => (hZ j).2.1)] with ω hω
  intro ε hε
  obtain ⟨R, hR⟩ := (hω (ε / 2) (by positivity)).1
  -- Bound the finite collection of errors at the cut by one constant.
  let K : ℝ := ∑ j : Fin n, |Z j ω c|
  have hK (j : Fin n) : |Z j ω c| ≤ K :=
    Finset.single_le_sum (fun k _ => abs_nonneg (Z k ω c)) (Finset.mem_univ j)
  refine ⟨(max ((R : ℝ) + |c|) (|c| + 2 * K / ε)).toNNReal, ?_⟩
  intro j t ht
  have ht' : max ((R : ℝ) + |c|) (|c| + 2 * K / ε) ≤ (t : ℝ) :=
    le_trans (Real.le_coe_toNNReal _) (show _ ≤ (t : ℝ) from ht)
  have htime : 0 ≤ c + (t : ℝ) := by
    linarith [le_max_left ((R : ℝ) + |c|) (|c| + 2 * K / ε), neg_abs_le c, R.property]
  have htail := hR j (c + (t : ℝ)) (by
    rw [abs_of_nonneg htime]
    linarith [le_max_left ((R : ℝ) + |c|) (|c| + 2 * K / ε), neg_abs_le c])
  have hcut : 2 * K ≤ ((t : ℝ) - |c|) * ε := by
    apply (div_le_iff₀ hε).mp
    linarith [le_max_right ((R : ℝ) + |c|) (|c| + 2 * K / ε)]
  -- The linear drift cancels in the centered increment.
  have he : forwardIncrementHalfPath c (X j ω) t - μ j * (t : ℝ) =
      Z j ω (c + (t : ℝ)) - Z j ω c := by
    simp only [Z, forwardIncrementHalfPath_apply, ContinuousMap.sub_apply,
      linearDriftPath, ContinuousMap.coe_mk]
    ring
  rw [he]
  calc
    _ ≤ |Z j ω (c + (t : ℝ))| + |Z j ω c| := abs_sub _ _
    _ ≤ ε / 2 * (c + (t : ℝ)) + K := by
      rw [abs_of_nonneg htime] at htail
      exact add_le_add htail (hK j)
    _ ≤ ε * (t : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self c) hε.le]

/-- BBO Lemma 5.4. Each complete positive word agrees with the canonical
infinite forward stage almost surely at the specified cut. Uses
futureWordQAction_eq and pitmanWordAction_eq_canonical_of_positive. -/
theorem brownian_forward_word_eq_canonical
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → C(ℝ, ℝ)) (μ : Fin n → ℝ)
    (hX : ∀ j, is_two_sided_brownian_with_drift (X j) P 1 (μ j))
    (hμ : StrictAnti μ) (c : ℝ)
    (w : List ℕ) (hw : RootWordPositive n w)
    (hrev : futureWordFinSwaps n w = Fin.revPerm) :
    ∀ᵐ ω ∂P, ∀ (hs : ∀ ε > 0, ∃ b : ℝ≥0, ∀ j t, b ≤ t →
      |forwardIncrementHalfPath c (X j ω) t - μ j * (t : ℝ)| ≤ ε * (t : ℝ)),
      let f := fun j => forwardIncrementHalfPath c (X j ω)
      let hz : ∀ j, f j 0 = 0 := fun j => by simp [f, forwardIncrementHalfPath_apply]
      (fun j => forwardIncrementHalfPath c
        (twoSidedRootWord (twoSidedConjugatedRoots (Equiv.refl _) w) (fun i => X i ω) j)) =
        (futureWordDInfiniteStage f μ hμ hz hs [] (pitmanCanonicalWord n).reverse rfl).val := by
  -- Work on paths with forward slopes at this cut.
  filter_upwards [brownian_forward_word_slopes P X μ hX c] with ω hsω
  intro hs f hz
  have hword := forward_twoSidedRootWord c (fun i => X i ω) μ hμ hsω w hw [] w rfl
  change _ = (futureWordDInfiniteStageOfPositiveWord f μ hμ hz hs w hw [] w rfl).val at hword
  refine hword.trans ?_
  -- Compare both actual infinite stages at a common sufficiently large horizon.
  funext j
  ext t
  obtain ⟨B, hB⟩ :=
    (futureWordDInfiniteStageOfPositiveWord f μ hμ hz hs w hw [] w rfl).property.2.2.2 t
  obtain ⟨C, hC⟩ := futureWordDAction_canonical_truncation f μ hμ hz hs t
  let T := max t (max B C)
  have htT : t ≤ T := le_max_left _ _
  rw [hB T ((le_max_left B C).trans (le_max_right t _)) j t le_rfl,
    hC T ((le_max_right B C).trans (le_max_right t _)) j t le_rfl]
  -- Reverse the finite D words and apply the equality of the complete Pitman words.
  rw [futureWordDAction_reverse T _ w f hz j t htT,
    futureWordDAction_reverse T _ (pitmanCanonicalWord n).reverse f hz j t htT]
  have hz' (k : Fin n) : futureWordReverse T f k 0 = 0 := by simp [futureWordReverse]
  rw [show futureWordFinSwaps n [] = Equiv.refl _ from rfl]
  rw [(futureWordQAction_eq w (Equiv.refl _) _ hz').1,
    (futureWordQAction_eq (pitmanCanonicalWord n).reverse (Equiv.refl _) _ hz').1]
  simp only [hrev, futureWordFinSwaps_canonical_reverse, List.reverse_reverse]
  rw [pitmanWordAction_eq_canonical_of_positive hw hrev
    (futureWordPermute (Fin.revPerm.trans (Equiv.refl _)) (futureWordReverse T f))
    (fun k => hz' ((Fin.revPerm.trans (Equiv.refl _)) k))]
  rfl


/-- The roots used by the positive infinite stage satisfy the drift order,
by RootWordPositive and the conjugating permutations in futureWordDAction
(BBO Lemma 5.4). -/
theorem twoSidedConjugatedRoots_positive {n : ℕ} (μ : Fin n → ℝ) (hμ : StrictAnti μ)
    (whole : List ℕ) (hpositive : RootWordPositive n whole)
    (u w : List ℕ) (hw : whole = u ++ w) :
    ∀ r ∈ twoSidedConjugatedRoots (futureWordFinSwaps n u) w,
      r.1 ≠ r.2 ∧ μ r.2 < μ r.1 := by
  induction w generalizing u with
  | nil => simp [twoSidedConjugatedRoots]
  | cons i w ih =>
    -- The next root is ordered by positivity at the current prefix.
    obtain ⟨hi, hroot⟩ := hpositive u w i hw
    simp only [twoSidedConjugatedRoots, dite_eq_left hi, List.mem_cons]
    intro r hr
    rcases hr with rfl | hr
    · exact ⟨hroot.ne, hμ hroot⟩
    · exact ih (u ++ [i]) (by simpa using hw) r (by
        simpa only [futureWordFinSwaps_append, futureWordFinSwaps, Equiv.refl_trans] using hr)

/-- BBO Lemma 5.4. The full canonical forward output at any cut has the
law of the original forward vector, by positive_root_word_identDistrib and
forward_twoSidedRootWord. -/
theorem brownian_canonical_forward_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → C(ℝ, ℝ)) (μ : Fin n → ℝ)
    (hX : ∀ j, is_two_sided_brownian_with_drift (X j) P 1 (μ j))
    (hi : iIndepFun X P) (hμ : StrictAnti μ) (c : ℝ) :
    let w := (pitmanCanonicalWord n).reverse
    IdentDistrib (fun ω j => forwardIncrementHalfPath c
      (twoSidedRootWord (twoSidedConjugatedRoots (Equiv.refl _) w) (fun i => X i ω) j))
      (fun ω j => forwardIncrementHalfPath c (X j ω)) P P := by
  intro w
  have hw := twoSidedConjugatedRoots_positive μ hμ w
    (futureWordFinSwaps_canonical_positive n) [] w rfl
  -- Push the two-sided word law through the complete forward restriction.
  exact (positive_root_word_identDistrib P X μ hX hi _ hw).comp
    (Measurable.of_eval fun j =>
      (continuous_forwardIncrementHalfPath c).measurable.comp (measurable_pi_apply j))

/-- BBO Lemma 5.4. The output's reversed and forward vectors at zero are
independent, using independent_increment_half_families and the identical
two-sided word law. -/
theorem brownian_positive_word_halves_indep
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → C(ℝ, ℝ)) (μ : Fin n → ℝ)
    (hX : ∀ j, is_two_sided_brownian_with_drift (X j) P 1 (μ j))
    (hi : iIndepFun X P) (w : List (Fin n × Fin n))
    (hw : ∀ r ∈ w, r.1 ≠ r.2 ∧ μ r.2 < μ r.1) :
    let Y := fun ω => twoSidedRootWord w (fun i => X i ω)
    IndepFun (fun ω j => reversedIncrementHalfPath 0 (Y ω j))
      (fun ω j => forwardIncrementHalfPath 0 (Y ω j)) P := by
  intro Y
  let Z (j : Fin n) (ω : Ω) := X j ω - linearDriftPath (μ j)
  have hZ (j : Fin n) : IsTwoSidedBrownianReal (Z j) P := by
    simpa only [Real.sqrt_one, inv_one, one_smul] using (hX j).2
  have hZi : iIndepFun Z P :=
    hi.comp (fun j x => x - linearDriftPath (μ j)) (fun _ => measurable_id.sub measurable_const)
  -- Add back the deterministic drift on each half after using Brownian independence.
  let R (z : Fin n → NonnegativePath) j :=
    z j + reversedIncrementHalfPath 0 (linearDriftPath (μ j))
  let F (z : Fin n → NonnegativePath) j :=
    z j + forwardIncrementHalfPath 0 (linearDriftPath (μ j))
  have hR : Measurable R := Measurable.of_eval fun j => (measurable_pi_apply j).add measurable_const
  have hF : Measurable F := Measurable.of_eval fun j => (measurable_pi_apply j).add measurable_const
  have hinput : IndepFun (fun ω j => reversedIncrementHalfPath 0 (X j ω))
      (fun ω j => forwardIncrementHalfPath 0 (X j ω)) P := by
    have h := (independent_increment_half_families hZ hZi 0).symm.comp hR hF
    convert h using 1 <;> funext ω j <;> ext t <;>
      simp only [R, F, Function.comp_apply, Z, reversedIncrementHalfPath_apply,
        forwardIncrementHalfPath_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply] <;> ring
  -- Transport independence through the joint law of the two half-vectors.
  have hlaw := positive_root_word_identDistrib P X μ hX hi w hw
  have hpair : Measurable (fun x : Fin n → C(ℝ, ℝ) =>
      ((fun j => reversedIncrementHalfPath 0 (x j)), (fun j => forwardIncrementHalfPath 0 (x j))))
        :=
    (Measurable.of_eval fun j => (continuous_reversedIncrementHalfPath 0).measurable.comp
      (measurable_pi_apply j)).prodMk
    (Measurable.of_eval fun j => (continuous_forwardIncrementHalfPath 0).measurable.comp
      (measurable_pi_apply j))
  exact indepFun_of_identDistrib_pair hinput (hlaw.comp hpair).symm


/-- The terminal adjacent letter is the first applied two-sided root, with labels
transported by futureWordFinSwaps as in BBO Lemma 5.4. -/
theorem twoSidedConjugatedRoots_snoc {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : List ℕ) (i : Fin (n - 1)) :
    let p : Fin n := ⟨i.val, by omega⟩
    let q : Fin n := ⟨i.val + 1, by omega⟩
    let τ := (futureWordFinSwaps n u).trans σ
    twoSidedConjugatedRoots σ (u ++ [i.val]) =
      twoSidedConjugatedRoots σ u ++ [(τ p, τ q)] := by
  intro p q τ
  dsimp only [τ]
  -- The recursive root list accumulates exactly the same permutation as the swap word.
  induction u generalizing σ with
  | nil =>
    simp [twoSidedConjugatedRoots, futureWordFinSwaps, p, q, show i.val + 1 < n by omega]
  | cons j u ih =>
    by_cases hj : j + 1 < n
    · simp only [twoSidedConjugatedRoots, List.cons_append, dite_eq_left hj,
        ih, futureWordFinSwaps, Equiv.trans_assoc]
    · have hh : futureWordFinSwap n j = Equiv.refl _ := by simp [futureWordFinSwap, hj]
      simp only [twoSidedConjugatedRoots, List.cons_append, dite_eq_right hj,
        ih, futureWordFinSwaps, hh, Equiv.refl_trans, Equiv.trans_refl]

/-- Appending the first applied root to twoSidedRootWord composes with that
root on the input side, as in BBO Lemma 5.4. -/
theorem twoSidedRootWord_snoc {n : ℕ} (w : List (Fin n × Fin n)) (p q : Fin n)
    (f : Fin n → C(ℝ, ℝ)) :
    twoSidedRootWord (w ++ [(p, q)]) f = twoSidedRootWord w (twoSidedRootUpdate p q f) := by
  -- The word acts from the right.
  induction w with
  | nil => rfl
  | cons r w ih => cases r; simp only [List.cons_append, twoSidedRootWord, ih]

/-- The actual two-sided D word of BBO Lemma 5.4, with identity initial permutation. -/
noncomputable abbrev brownianFutureWordOutput {n : ℕ} (w : List ℕ) (f : Fin n → C(ℝ, ℝ)) :=
  twoSidedRootWord (twoSidedConjugatedRoots (Equiv.refl _) w) f

/-- BBO Lemma 5.4. Complete positive words have the same reversed half at zero.
Use brownian_forward_word_eq_canonical at the countable family of negative
integer cuts and subtract the two increments from a common cut. -/
theorem brownian_complete_word_reverse_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → C(ℝ, ℝ)) (μ : Fin n → ℝ)
    (hX : ∀ j, is_two_sided_brownian_with_drift (X j) P 1 (μ j))
    (hμ : StrictAnti μ) (w : List ℕ) (hw : RootWordPositive n w)
    (hrev : futureWordFinSwaps n w = Fin.revPerm) :
    (fun ω j => reversedIncrementHalfPath 0 (brownianFutureWordOutput w (fun i => X i ω) j)) =ᵐ[P]
      (fun ω j => reversedIncrementHalfPath 0
        (brownianFutureWordOutput (pitmanCanonicalWord n).reverse (fun i => X i ω) j)) := by
  have he (k : ℕ) :
      ∀ᵐ ω ∂P, (fun j => forwardIncrementHalfPath (-(k : ℝ))
        (brownianFutureWordOutput w (fun i => X i ω) j)) =
        (fun j => forwardIncrementHalfPath (-(k : ℝ))
          (brownianFutureWordOutput (pitmanCanonicalWord n).reverse (fun i => X i ω) j)) := by
    -- Identify both words with the same stage at this cut.
    filter_upwards [brownian_forward_word_slopes P X μ hX (-(k : ℝ)),
      brownian_forward_word_eq_canonical P X μ hX hμ (-(k : ℝ)) w hw hrev,
      brownian_forward_word_eq_canonical P X μ hX hμ (-(k : ℝ))
        (pitmanCanonicalWord n).reverse (futureWordFinSwaps_canonical_positive n)
        (futureWordFinSwaps_canonical_reverse n)] with ω hs h hw'
    exact (h hs).trans (hw' hs).symm
  filter_upwards [ae_all_iff.mpr he] with ω hω
  funext j
  ext t
  obtain ⟨k, hk⟩ := exists_nat_ge (t : ℝ)
  let s : ℝ≥0 := ⟨(k : ℝ) - t, sub_nonneg.mpr hk⟩
  let r : ℝ≥0 := k
  have h₀ := congrArg (fun f : Fin n → NonnegativePath => f j r) (hω k)
  have ht := congrArg (fun f : Fin n → NonnegativePath => f j s) (hω k)
  -- The difference of the evaluations at elapsed times k and k-t is the reversed increment.
  simp only [forwardIncrementHalfPath_apply] at h₀ ht
  have hr : -(k : ℝ) + (r : ℝ) = 0 := by simp [r]
  have hs : -(k : ℝ) + (s : ℝ) = -(t : ℝ) := by
    change -(k : ℝ) + ((k : ℝ) - (t : ℝ)) = -(t : ℝ)
    ring
  rw [hr] at h₀
  rw [hs] at ht
  simp only [reversedIncrementHalfPath_apply, zero_sub]
  linarith


end PathLaws.DL
