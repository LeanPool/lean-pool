/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessEnumeration
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessMarking
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Thinning and superposition with predictable intensities

Points of finitely many processes on one probability space are selected by predictable sets and
listed in increasing order. The list has a predictable intensity, the sum of those of the selected
points. The two main cases are the thinning of one process by independent uniform variables, and the
superposition of two independent processes.

## Main results

* `HasPredictableIntensity.select`: the points of one process that lie in a predictable set.
* `HasPredictableIntensity.thin`: **thinning to a bounded intensity**. Keep point `n` when
  `uₙ λ ≤ K`, where `uₙ` is its independent uniform mark and `λ` is evaluated at the point.
  The retained points have intensity `min(λ, K)`. No bound on `λ` is needed.
* `hasPredictableIntensity_superposition`: selected points of finitely many processes.
* `HasPredictableIntensity.super`: **superposition**. For two independent processes, the points of
  the first and those of the second in a set `D` have the intensity `λ + 1_D λ'`.

## References

* P. A. W. Lewis, G. S. Shedler, *Simulation of nonhomogeneous Poisson processes by thinning*, Naval
  Research Logistics Quarterly 26 (1979), 403–413, doi:10.1002/nav.3800260304.
* Y. Ogata, *On Lewis' simulation method for point processes*, IEEE Transactions on Information
  Theory 27 (1981), 23–31, doi:10.1109/TIT.1981.1056305.
* P. Brémaud, *Point Processes and Queues: Martingale Dynamics*, Springer 1981, Chapter II,
  doi:10.1007/978-1-4684-9477-8.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory.MarkedPointProcess

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace F]

/-! ### Selection of the points of one process -/

namespace HasPredictableIntensity

variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → F}
  {μ : Measure F} {l : (ℝ≥0∞ × Ω) × F → ℝ≥0} {r : ℝ}

/-- It is known at time `t` whether a point before `t` lies in a predictable set. -/
theorem measurableSet_point_mem (H : HasPredictableIntensity P 𝓕 T Z μ l r)
    {D : Set ((ℝ≥0∞ × Ω) × F)} (hD : MeasurableSet[predictableMark 𝓕] D) (n : ℕ) {t : ℝ≥0∞}
    (ht : t ≠ ⊤) : MeasurableSet[𝓕 t] {ω | T n ω ≤ t ∧ ((T n ω, ω), Z n ω) ∈ D} :=
  measurableSet_traceOn.1 (H.measurable_point n ht hD)

/-- Finitely many points of a process are not later than a given finite point. -/
theorem finite_time_le (H : HasPredictableIntensity P 𝓕 T Z μ l r) {n : ℕ} {ω : Ω}
    (h : T n ω ≠ ⊤) : {k | T k ω ≤ T n ω}.Finite :=
  (finite_Iic n).subset fun _ hk => not_lt.1 fun h' =>
    not_lt.2 hk (H.time_lt h' (ne_top_of_le_ne_top h hk))

/-- Finite points are distinct. -/
theorem time_injective (H : HasPredictableIntensity P 𝓕 T Z μ l r) {n k : ℕ} {ω : Ω}
    (h : T n ω ≠ ⊤) (e : T n ω = T k ω) : n = k := by
  rcases lt_trichotomy n k with h' | h' | h'
  · exact absurd e (H.time_lt h' (e ▸ h)).ne
  · exact h'
  · exact absurd e (H.time_lt h' h).ne'

/-- **Selection.** The points of a process that lie in a predictable set `D`, with the marks `π Zₙ`,
have the intensity `λ` if the selected points have the right compensator. -/
theorem select (H : HasPredictableIntensity P 𝓕 T Z μ l r) {D : Set ((ℝ≥0∞ × Ω) × F)}
    (hD : MeasurableSet[predictableMark 𝓕] D) {π : F → E} (hπ : Measurable π) {ν : Measure E}
    {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} (hlam : Measurable[predictableMark 𝓕] lam)
    (hint : ∀ G : (ℝ≥0∞ × Ω) × E → ℝ≥0∞, Measurable[predictableMark 𝓕] G →
      ∫⁻ ω, ∫⁻ q, D.indicator (fun x => G (x.1, π x.2)) ((ENNReal.ofReal q.1, ω), q.2) *
          l ((ENNReal.ofReal q.1, ω), q.2) ∂((volume.restrict (Ioc 0 r)).prod μ) ∂P =
        ∫⁻ ω, ∫⁻ q, G ((ENNReal.ofReal q.1, ω), q.2) * lam ((ENNReal.ofReal q.1, ω), q.2)
          ∂((volume.restrict (Ioc 0 r)).prod ν) ∂P) :
    HasPredictableIntensity P 𝓕
      (enumTime T (fun n ω => π (Z n ω)) fun n => {ω | ((T n ω, ω), Z n ω) ∈ D})
      (enumMark T (fun n ω => π (Z n ω)) fun n => {ω | ((T n ω, ω), Z n ω) ∈ D}) ν lam r := by
  have hA : IsAdaptedFamily 𝓕 T (fun n ω => π (Z n ω)) fun n => {ω | ((T n ω, ω), Z n ω) ∈ D} :=
    ⟨H.measurableSet_le, fun n t A ht hA => H.measurableSet_mark n t _ ht (hπ hA),
      fun n t ht => H.measurableSet_point_mem hD n ht⟩
  refine hA.hasPredictableIntensity H.pos hlam (.of_forall fun ω i _ hi => ?_)
    (.of_forall fun ω i j _ _ hi e => ?_) fun G hG => ?_
  · exact (H.finite_time_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi)).subset fun j hj => hj.2
  · exact H.time_injective (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi) e
  · have hG' : Measurable[predictableMark 𝓕] (D.indicator fun x => G (x.1, π x.2)) :=
      (hG.comp (measurable_predictableMark_map (φ := id) (fun t => @measurable_id _ (𝓕 t))
        (hπ.comp measurable_snd))).indicator hD
    rw [← hint G hG, ← H.lintegral_tsum _ hG']
    rfl

end HasPredictableIntensity

/-! ### Thinning to a bounded intensity -/

/-- The law of the independent uniform variables, one for each point. -/
noncomputable def thinLaw : Measure (ℕ → I) := Measure.infinitePi fun _ => (volume : Measure I)

instance : IsProbabilityMeasure thinLaw := by unfold thinLaw; infer_instance

/-- The event that the point `n` is kept, for the bound `K` of the intensity. -/
def thinKeep (T : ℕ → Ω → ℝ≥0∞) (Z : ℕ → Ω → E) (lam : (ℝ≥0∞ × Ω) × E → ℝ≥0) (K : ℝ≥0) (n : ℕ) :
    Set (Ω × (ℕ → I)) :=
  {x | (x.2 n : ℝ) * lam ((T n x.1, x.1), Z n x.1) ≤ K}

/-- The times of the points that are kept. -/
noncomputable def thinTime (T : ℕ → Ω → ℝ≥0∞) (Z : ℕ → Ω → E) (lam : (ℝ≥0∞ × Ω) × E → ℝ≥0)
    (K : ℝ≥0) : ℕ → Ω × (ℕ → I) → ℝ≥0∞ :=
  enumTime (fun n x => T n x.1) (fun n x => Z n x.1) (thinKeep T Z lam K)

/-- The marks of the points that are kept. -/
noncomputable def thinMark (T : ℕ → Ω → ℝ≥0∞) (Z : ℕ → Ω → E) (lam : (ℝ≥0∞ × Ω) × E → ℝ≥0)
    (K : ℝ≥0) : ℕ → Ω × (ℕ → I) → E :=
  enumMark (fun n x => T n x.1) (fun n x => Z n x.1) (thinKeep T Z lam K)

/-- The intensity `min(λ, K)`, on the larger space. -/
noncomputable def thinIntensity (lam : (ℝ≥0∞ × Ω) × E → ℝ≥0) (K : ℝ≥0)
    (x : (ℝ≥0∞ × (Ω × (ℕ → I))) × E) : ℝ≥0 :=
  min (lam ((x.1.1, x.1.2.1), x.2)) K

omit mΩ [MeasurableSpace E] in
/-- A point with `λ ≤ K` is kept. -/
theorem mem_thinKeep_of_le {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0}
    {K : ℝ≥0} {n : ℕ} {x : Ω × (ℕ → I)} (hl : lam ((T n x.1, x.1), Z n x.1) ≤ K) :
    x ∈ thinKeep T Z lam K n :=
  (mul_le_of_le_one_left (NNReal.coe_nonneg _) (x.2 n).property.2).trans (NNReal.coe_le_coe.2 hl)

/-- The probability that a point is kept, times the intensity, is `min(λ, K)`. -/
theorem volume_thinKeep_mul (l K : ℝ≥0) :
    volume {v : I | (v : ℝ) * l ≤ K} * l = (min l K : ℝ≥0) := by
  rcases le_or_gt l K with h | h
  · have e : {v : I | (v : ℝ) * l ≤ K} = univ := by
      ext v
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact (mul_le_of_le_one_left l.coe_nonneg v.property.2).trans (NNReal.coe_le_coe.2 h)
    rw [e, measure_univ, one_mul, min_eq_left h]
  · have hl : (0 : ℝ) < l := K.coe_nonneg.trans_lt (NNReal.coe_lt_coe.2 h)
    have hK : (K : ℝ) / l ≤ 1 := (div_le_one hl).2 (NNReal.coe_le_coe.2 h.le)
    have e : {v : I | (v : ℝ) * l ≤ K} = Iic ⟨(K : ℝ) / l, by positivity, hK⟩ := by
      ext v
      simp only [mem_ofPred_eq, mem_Iic, ← Subtype.coe_le_coe, le_div_iff₀ hl]
    rw [e, unitInterval.volume_Iic, min_eq_right h.le, ← ENNReal.ofReal_coe_nnreal (p := l),
      ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hl.ne', ENNReal.ofReal_coe_nnreal]

namespace HasPredictableIntensity

variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
  {ν : Measure E} {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {r : ℝ}

open Classical in
/-- **Sums over the points that are kept.** -/
theorem tsum_thin (H : HasPredictableIntensity P 𝓕 T Z ν lam r) {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] {a : ℝ≥0∞} (ha : a ≠ ⊤) (K : ℝ≥0) (x : Ω × (ℕ → I)) (f : ℝ≥0∞ → E → M) :
    ∑' n, (if thinTime T Z lam K n x ≤ a then f (thinTime T Z lam K n x) (thinMark T Z lam K n x)
      else 0) =
    ∑' n, (if T n x.1 ≤ a then (if x ∈ thinKeep T Z lam K n then f (T n x.1) (Z n x.1) else 0)
      else 0) :=
  tsum_enumPoint (τ := fun n (x : Ω × (ℕ → I)) => T n x.1) (ζ := fun n x => Z n x.1) ha
    (fun i => H.pos i x.1)
    (fun _ _ hi => (H.finite_time_le (ne_top_of_le_ne_top ha hi)).subset fun _ hj => hj.2)
    (fun _ _ _ _ hi e => H.time_injective (ne_top_of_le_ne_top ha hi) e) f

/-- **Thinning.** The points retained by the rule `uₙ λ ≤ K` have intensity `min(λ, K)`.
Here `uₙ` is the independent uniform mark of the point. No bound on `λ` is needed. -/
theorem thin [SFinite P] [SFinite ν] (H : HasPredictableIntensity P 𝓕 T Z ν lam r) (K : ℝ≥0) :
    HasPredictableIntensity (P.prod thinLaw) (markFiltration 𝓕 T) (thinTime T Z lam K)
      (thinMark T Z lam K) ν (thinIntensity lam K) r := by
  have HM := H.marking (volume : Measure I)
  have hl := HM.measurable_intensity
  have hD : MeasurableSet[predictableMark (markFiltration 𝓕 T)]
      {y : (ℝ≥0∞ × (Ω × (ℕ → I))) × (E × I) |
        (y.2.2 : ℝ) * lam ((y.1.1, y.1.2.1), y.2.1) ≤ K} := by
    let mp : MeasurableSpace (ℝ≥0∞ × (Ω × (ℕ → I))) := (markFiltration 𝓕 T).predictable
    exact _root_.measurableSet_le
      ((measurable_subtypeVal.comp measurable_snd.snd).mul hl.coe_nnreal_real) measurable_const
  refine HM.select hD measurable_fst
    ((measurable_comp_fst_markFiltration H.measurable_intensity).min
      (@measurable_const _ _ _ (predictableMark (markFiltration 𝓕 T)) _)) fun G hG => ?_
  refine lintegral_congr fun x => ?_
  have mq : Measurable fun q : ℝ × E => ((ENNReal.ofReal q.1, x), q.2) :=
    ((ENNReal.measurable_ofReal.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
  have mq' : Measurable fun q : ℝ × (E × I) => ((ENNReal.ofReal q.1, x), q.2) :=
    ((ENNReal.measurable_ofReal.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
  have mG := (hG.mono (predictableMark_le _) le_rfl)
  have m1 := (((mG.comp (measurable_fst.prodMk measurable_snd.fst)).indicator
    (predictableMark_le _ _ hD)).comp mq').mul
      ((hl.mono (predictableMark_le _) le_rfl).comp mq').coe_nnreal_ennreal
  have hp : MeasurePreserving (fun q : (ℝ × E) × I => (q.1.1, (q.1.2, q.2)))
      (((volume.restrict (Ioc 0 r)).prod ν).prod volume)
      ((volume.restrict (Ioc 0 r)).prod (ν.prod volume)) :=
    measurePreserving_prodAssoc _ _ _
  refine (hp.lintegral_comp m1).symm.trans
    ((lintegral_prod _ (m1.comp hp.measurable).aemeasurable).trans ?_)
  refine lintegral_congr fun q => ?_
  set y := lam ((ENNReal.ofReal q.1, x.1), q.2)
  have hS : MeasurableSet {v : I | (v : ℝ) * y ≤ K} :=
    _root_.measurableSet_le (measurable_subtypeVal.mul_const _) measurable_const
  have e : ∀ v : I, {y : (ℝ≥0∞ × (Ω × (ℕ → I))) × (E × I) |
        (y.2.2 : ℝ) * lam ((y.1.1, y.1.2.1), y.2.1) ≤ K}.indicator (fun x => G (x.1, x.2.1))
          ((ENNReal.ofReal q.1, x), (q.2, v)) * (y : ℝ≥0∞) =
      {v : I | (v : ℝ) * y ≤ K}.indicator (fun _ => G ((ENNReal.ofReal q.1, x), q.2) * y) v :=
    fun v => by
      by_cases hv : (v : ℝ) * y ≤ K
      · rw [indicator_of_mem (show v ∈ {v : I | (v : ℝ) * y ≤ K} from hv), indicator_of_mem]
        exact hv
      · rw [indicator_of_notMem (show v ∉ {v : I | (v : ℝ) * y ≤ K} from hv), indicator_of_notMem,
          zero_mul]
        exact hv
  refine (lintegral_congr e).trans ?_
  rw [lintegral_indicator_const hS, mul_assoc, mul_comm (y : ℝ≥0∞), volume_thinKeep_mul]
  rfl

end HasPredictableIntensity

/-! ### Superposition -/

/-- The times of a sequence of processes, in one sequence. -/
def flatTime (T : ℕ → ℕ → Ω → ℝ≥0∞) (i : ℕ) (ω : Ω) : ℝ≥0∞ := T i.unpair.1 i.unpair.2 ω

/-- The marks of a sequence of processes, in one sequence. -/
def flatMark (Z : ℕ → ℕ → Ω → F) (i : ℕ) (ω : Ω) : F := Z i.unpair.1 i.unpair.2 ω

/-- The event that the point `i` belongs to one of the processes `0, …, m`, and lies in the set `D`
of this process. -/
def flatSel (m : ℕ) (T : ℕ → ℕ → Ω → ℝ≥0∞) (Z : ℕ → ℕ → Ω → F) (D : ℕ → Set ((ℝ≥0∞ × Ω) × F))
    (i : ℕ) : Set Ω :=
  {ω | i.unpair.1 ≤ m ∧ ((flatTime T i ω, ω), flatMark Z i ω) ∈ D i.unpair.1}

section Superposition

variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → ℕ → Ω → ℝ≥0∞} {Z : ℕ → ℕ → Ω → F}
  {μ : ℕ → Measure F} {l : ℕ → (ℝ≥0∞ × Ω) × F → ℝ≥0} {r : ℝ} {m : ℕ}
  {D : ℕ → Set ((ℝ≥0∞ × Ω) × F)}

/-- The selected points up to the time `r` are distinct, and finitely many come before each. -/
theorem flatSel_finite_injective (H : ∀ j, HasPredictableIntensity P 𝓕 (T j) (Z j) (μ j) (l j) r)
    {ω : Ω}
    (hfin : ∀ j ≤ m, ∀ k ≤ m, j ≠ k → ∀ n, T j n ω ≤ ENNReal.ofReal r →
      {i | T k i ω ≤ T j n ω}.Finite)
    (hne : ∀ j ≤ m, ∀ k ≤ m, j ≠ k → ∀ n i, T j n ω ≤ ENNReal.ofReal r → T j n ω ≠ T k i ω) :
    (∀ i, ω ∈ flatSel m T Z D i → flatTime T i ω ≤ ENNReal.ofReal r →
      {j | ω ∈ flatSel m T Z D j ∧ flatTime T j ω ≤ flatTime T i ω}.Finite) ∧
    ∀ i j, ω ∈ flatSel m T Z D i → ω ∈ flatSel m T Z D j → flatTime T i ω ≤ ENNReal.ofReal r →
      flatTime T i ω = flatTime T j ω → i = j := by
  refine ⟨fun i hi hir => ?_, fun i j hi hj hir e => ?_⟩
  · have hF : ∀ k ≤ m, {n | T k n ω ≤ flatTime T i ω}.Finite := fun k hk => by
      by_cases h : i.unpair.1 = k
      · subst h
        exact (H _).finite_time_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hir)
      · exact hfin _ hi.1 k hk h _ hir
    refine ((finite_Iic m).biUnion fun k hk => (hF k hk).image (Nat.pair k)).subset fun j hj => ?_
    exact mem_biUnion (x := j.unpair.1) hj.1.1 ⟨j.unpair.2, hj.2, Nat.pair_unpair j⟩
  · have h : i.unpair.1 = j.unpair.1 := by
      by_contra h
      exact hne _ hi.1 _ hj.1 h _ _ hir e
    have h2 : i.unpair.2 = j.unpair.2 := by
      refine (H i.unpair.1).time_injective (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hir) ?_
      rw [flatTime, flatTime, ← h] at e
      exact e
    rw [← Nat.pair_unpair i, ← Nat.pair_unpair j, h, h2]

/-- **Superposition.** Let finitely many processes have predictable intensities for the same
filtration, no common point, and finitely many points before each point. The points of the process
`j` that lie in a predictable set `D j`, with the marks `π Z`, are listed in increasing order. The
list has the intensity `λ` if the sum of the compensators of the selected points is given by `λ`. -/
theorem hasPredictableIntensity_superposition
    (H : ∀ j, HasPredictableIntensity P 𝓕 (T j) (Z j) (μ j) (l j) r)
    (hD : ∀ j, MeasurableSet[predictableMark 𝓕] (D j)) {π : F → E} (hπ : Measurable π)
    (hfin : ∀ᵐ ω ∂P, ∀ j ≤ m, ∀ k ≤ m, j ≠ k → ∀ n, T j n ω ≤ ENNReal.ofReal r →
      {i | T k i ω ≤ T j n ω}.Finite)
    (hne : ∀ᵐ ω ∂P, ∀ j ≤ m, ∀ k ≤ m, j ≠ k → ∀ n i, T j n ω ≤ ENNReal.ofReal r →
      T j n ω ≠ T k i ω)
    {ν : Measure E} {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} (hlam : Measurable[predictableMark 𝓕] lam)
    (hint : ∀ G : (ℝ≥0∞ × Ω) × E → ℝ≥0∞, Measurable[predictableMark 𝓕] G →
      ∑ j ∈ Finset.range (m + 1), ∫⁻ ω, ∑' n, (if T j n ω ≤ ENNReal.ofReal r then
          (D j).indicator (fun x => G (x.1, π x.2)) ((T j n ω, ω), Z j n ω) else 0) ∂P =
        ∫⁻ ω, ∫⁻ q, G ((ENNReal.ofReal q.1, ω), q.2) * lam ((ENNReal.ofReal q.1, ω), q.2)
          ∂((volume.restrict (Ioc 0 r)).prod ν) ∂P) :
    HasPredictableIntensity P 𝓕
      (enumTime (flatTime T) (fun i ω => π (flatMark Z i ω)) (flatSel m T Z D))
      (enumMark (flatTime T) (fun i ω => π (flatMark Z i ω)) (flatSel m T Z D)) ν lam r := by
  classical
  have hA : IsAdaptedFamily 𝓕 (flatTime T) (fun i ω => π (flatMark Z i ω)) (flatSel m T Z D) := by
    refine ⟨fun i => (H _).measurableSet_le _,
      fun i t A ht hA => (H _).measurableSet_mark _ t _ ht (hπ hA), fun i t ht => ?_⟩
    by_cases h : i.unpair.1 ≤ m
    · convert (H i.unpair.1).measurableSet_point_mem (hD i.unpair.1) i.unpair.2 ht using 1
      ext ω
      simp only [flatSel, mem_ofPred_eq, h, true_and]
      rfl
    · simp [flatSel, h]
  have hsel := (hfin.and hne).mono fun ω h => flatSel_finite_injective (D := D) H h.1 h.2
  refine hA.hasPredictableIntensity (fun i => (H _).pos _) hlam (hsel.mono fun _ h => h.1)
    (hsel.mono fun _ h => h.2) fun G hG => ?_
  have hF : ∀ j, Measurable fun ω => ∑' n, (if T j n ω ≤ ENNReal.ofReal r then
      (D j).indicator (fun x => G (x.1, π x.2)) ((T j n ω, ω), Z j n ω) else 0) := fun j =>
    (H j).measurable_tsum ((hG.comp (measurable_predictableMark_map (φ := id)
      (fun t => @measurable_id _ (𝓕 t)) (hπ.comp measurable_snd))).indicator (hD j))
  rw [← hint G hG, ← lintegral_finsetSum _ fun j _ => hF j]
  refine lintegral_congr fun ω => ?_
  rw [← Nat.pairEquiv.tsum_eq, tsum_prod', tsum_eq_sum (s := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun j hj => tsum_congr fun n => ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp [flatTime, flatMark, flatSel, hj', indicator_apply]
  · intro j hj
    have hj' : ¬ j ≤ m := fun h => hj (Finset.mem_range.2 (Nat.lt_succ_iff.2 h))
    simp [flatSel, hj']

end Superposition

/-! ### Superposition of two independent processes -/

section Two

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}

/-- The times of two processes on a product space, as a sequence of processes. -/
def pairTime (T : ℕ → Ω → ℝ≥0∞) (T' : ℕ → Ω' → ℝ≥0∞) : ℕ → ℕ → Ω × Ω' → ℝ≥0∞
  | 0, n, p => T n p.1
  | _ + 1, n, p => T' n p.2

/-- The marks of two processes on a product space, as a sequence of processes. -/
def pairMark (Z : ℕ → Ω → E) (Z' : ℕ → Ω' → E) : ℕ → ℕ → Ω × Ω' → E
  | 0, n, p => Z n p.1
  | _ + 1, n, p => Z' n p.2

/-- All the points of the first process, and those of the second in `D`. -/
def pairSet (Ω Ω' : Type*) (D : Set (ℝ≥0∞ × E)) : ℕ → Set ((ℝ≥0∞ × (Ω × Ω')) × E)
  | 0 => univ
  | _ + 1 => {x | (x.1.1, x.2) ∈ D}

/-- The points of `T`, and those of `T'` in `D`, in increasing order. -/
noncomputable def superTime (T : ℕ → Ω → ℝ≥0∞) (Z : ℕ → Ω → E) (T' : ℕ → Ω' → ℝ≥0∞)
    (Z' : ℕ → Ω' → E) (D : Set (ℝ≥0∞ × E)) : ℕ → Ω × Ω' → ℝ≥0∞ :=
  enumTime (flatTime (pairTime T T')) (flatMark (pairMark Z Z'))
    (flatSel 1 (pairTime T T') (pairMark Z Z') (pairSet Ω Ω' D))

/-- The marks of the points of the superposition. -/
noncomputable def superMark (T : ℕ → Ω → ℝ≥0∞) (Z : ℕ → Ω → E) (T' : ℕ → Ω' → ℝ≥0∞)
    (Z' : ℕ → Ω' → E) (D : Set (ℝ≥0∞ × E)) : ℕ → Ω × Ω' → E :=
  enumMark (flatTime (pairTime T T')) (flatMark (pairMark Z Z'))
    (flatSel 1 (pairTime T T') (pairMark Z Z') (pairSet Ω Ω' D))

/-- The intensity `λ + 1_D λ'` of the superposition. -/
noncomputable def superIntensity (lam : (ℝ≥0∞ × Ω) × E → ℝ≥0) (lam' : (ℝ≥0∞ × Ω') × E → ℝ≥0)
    (D : Set (ℝ≥0∞ × E)) (x : (ℝ≥0∞ × (Ω × Ω')) × E) : ℝ≥0 :=
  lam ((x.1.1, x.1.2.1), x.2) + D.indicator (fun _ => lam' ((x.1.1, x.1.2.2), x.2)) (x.1.1, x.2)

namespace HasPredictableIntensity

variable {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {𝓕 : Filtration ℝ≥0∞ mΩ} {𝓖 : Filtration ℝ≥0∞ mΩ'} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
  {T' : ℕ → Ω' → ℝ≥0∞} {Z' : ℕ → Ω' → E} {ν : Measure E} [SFinite ν]
  {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {lam' : (ℝ≥0∞ × Ω') × E → ℝ≥0} {r : ℝ} {D : Set (ℝ≥0∞ × E)}
  (H : HasPredictableIntensity P 𝓕 T Z ν lam r) (H' : HasPredictableIntensity P' 𝓖 T' Z' ν lam' r)
  (hN : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n, T n ω ≤ ENNReal.ofReal r ↔ n < N)
  (hN' : ∀ᵐ ω' ∂P', ∃ N : ℕ, ∀ n, T' n ω' ≤ ENNReal.ofReal r ↔ n < N)

include H H' in
/-- Each of the two processes has its intensity on the product space. -/
theorem pair (j : ℕ) : HasPredictableIntensity (P.prod P') (prodFiltration 𝓕 𝓖)
    (pairTime T T' j) (pairMark Z Z' j) ν (fun x => j.casesOn (lam ((x.1.1, x.1.2.1), x.2))
      fun _ => lam' ((x.1.1, x.1.2.2), x.2)) r := by
  cases j with
  | zero => exact H.prod_fst
  | succ j => exact H'.prod_snd

include hN hN' in
omit H H' [MeasurableSpace E] [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [SFinite ν] in
theorem ae_finite_pair : ∀ᵐ p ∂(P.prod P'), ∀ j ≤ 1, ∀ k ≤ 1, j ≠ k →
    ∀ n, pairTime T T' j n p ≤ ENNReal.ofReal r →
      {i | pairTime T T' k i p ≤ pairTime T T' j n p}.Finite := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hN,
    Measure.quasiMeasurePreserving_snd.ae hN'] with p ⟨N, h⟩ ⟨N', h'⟩ j _ k _ _ n hn
  cases k with
  | zero => exact (finite_Iio N).subset fun i hi => (h i).1 (le_trans hi hn)
  | succ k => exact (finite_Iio N').subset fun i hi => (h' i).1 (le_trans hi hn)

include H H' in
omit [SFinite ν] in
theorem ae_pair_ne : ∀ᵐ p ∂(P.prod P'), ∀ j ≤ 1, ∀ k ≤ 1, j ≠ k → ∀ n i,
    pairTime T T' j n p ≤ ENNReal.ofReal r → pairTime T T' j n p ≠ pairTime T T' k i p := by
  filter_upwards [H.ae_prod_time_ne H'] with p h j hj k hk hjk n i hn e
  match j, k with
  | 0, 0 => exact hjk rfl
  | 0, k + 1 => exact h n i hn e
  | j + 1, 0 => exact h i n (e.symm.trans_le hn) e.symm
  | j + 1, k + 1 => omega

include H H' hN hN' in
/-- **A sum over the superposition** up to the time `r` of a function that vanishes on `D` is its
sum over the first process. -/
theorem ae_tsum_super : ∀ᵐ p ∂(P.prod P'), ∀ g : ℝ≥0∞ × E → ℝ,
    (∀ q ∈ D, 0 < q.1 → q.1 ≤ ENNReal.ofReal r → g q = 0) →
      ∑' n, (if superTime T Z T' Z' D n p ≤ ENNReal.ofReal r then
        g (superTime T Z T' Z' D n p, superMark T Z T' Z' D n p) else 0) =
      ∑' n, (if T n p.1 ≤ ENNReal.ofReal r then g (T n p.1, Z n p.1) else 0) := by
  classical
  filter_upwards [ae_finite_pair hN hN', H.ae_pair_ne H'] with p h1 h2 g hg
  obtain ⟨h3, h4⟩ := flatSel_finite_injective (D := pairSet Ω Ω' D) (H.pair H') h1 h2
  refine (tsum_enumPoint ENNReal.ofReal_ne_top (fun i => (H.pair H' _).pos _ p) h3 h4
    fun t z => g (t, z)).trans ?_
  have hinj : Function.Injective fun n : ℕ => Nat.pair 0 n := fun a b h => (Nat.pair_eq_pair.1 h).2
  refine Eq.trans (hinj.tsum_eq fun i hi => ?_).symm (tsum_congr fun n => ?_)
  · by_contra hcon
    refine hi ?_
    have h0 : i.unpair.1 ≠ 0 := fun h => hcon ⟨i.unpair.2, by
      change Nat.pair 0 i.unpair.2 = i
      rw [← h, Nat.pair_unpair]⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
    beta_reduce
    split_ifs with h5 h6
    · have h7 := (H.pair H' i.unpair.1).pos i.unpair.2 p
      have h8 := h6.2
      rw [hj] at h8
      exact hg _ h8 h7 h5
    · rfl
    · rfl
  · simp [flatTime, flatMark, flatSel, pairTime, pairMark, pairSet]

include H H' hN hN' in
/-- **Superposition of independent processes.** The points of `T`, and those of `T'` in `D`, in
increasing order, have the predictable intensity `λ + 1_D λ'`. -/
theorem super (hD : MeasurableSet D) :
    HasPredictableIntensity (P.prod P') (prodFiltration 𝓕 𝓖) (superTime T Z T' Z' D)
      (superMark T Z T' Z' D) ν (superIntensity lam lam' D) r := by
  have hD' : ∀ j, MeasurableSet[predictableMark (prodFiltration 𝓕 𝓖)] (pairSet Ω Ω' D j) :=
      fun j => by
    cases j with
    | zero => exact @MeasurableSet.univ _ (predictableMark (prodFiltration 𝓕 𝓖))
    | succ j =>
      have h := measurable_fst_predictable (prodFiltration 𝓕 𝓖)
      let mp : MeasurableSpace (ℝ≥0∞ × (Ω × Ω')) := (prodFiltration 𝓕 𝓖).predictable
      exact ((h.comp measurable_fst).prodMk measurable_snd) hD
  have hl := (H.pair H' 0).measurable_intensity
  have hl' := ((H.pair H' 1).measurable_intensity.indicator (hD' 1))
  refine hasPredictableIntensity_superposition (H.pair H') hD' measurable_id
    (ae_finite_pair hN hN') (H.ae_pair_ne H') ?_ fun G hG => ?_
  · exact Measurable.add (m := predictableMark (prodFiltration 𝓕 𝓖)) hl hl'
  · have h0 := (H.pair H' 0).lintegral_tsum _ (hG.indicator (hD' 0))
    have h1 := (H.pair H' 1).lintegral_tsum _ (hG.indicator (hD' 1))
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    refine (congrArg₂ (· + ·) h0 h1).trans ?_
    rw [← lintegral_add_left ((H.pair H' 0).measurable_lintegral_mul (hG.indicator (hD' 0)))]
    refine lintegral_congr fun p => ?_
    have mq : Measurable fun q : ℝ × E => ((ENNReal.ofReal q.1, p), q.2) :=
      ((ENNReal.measurable_ofReal.comp measurable_fst).prodMk measurable_const).prodMk
        measurable_snd
    refine (lintegral_add_left ((((hG.indicator (hD' 0)).mono (predictableMark_le _) le_rfl).comp
      mq).mul ((hl.mono (predictableMark_le _) le_rfl).comp mq).coe_nnreal_ennreal) _).symm.trans ?_
    refine lintegral_congr fun q => ?_
    by_cases h : (ENNReal.ofReal q.1, q.2) ∈ D
    · simp [superIntensity, pairSet, h, mul_add]
    · simp [superIntensity, pairSet, h]

end HasPredictableIntensity

end Two

end ProbabilityTheory.MarkedPointProcess
