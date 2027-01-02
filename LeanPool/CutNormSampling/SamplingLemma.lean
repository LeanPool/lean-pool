/-
Copyright (c) 2026 Christophe Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christophe Vuong
-/
module

public import LeanPool.CutNormSampling.RandomSubarray
public import LeanPool.CutNormSampling.VertexCutNorm
public import TauCeti.Probability.McDiarmid.Independent
public import TauCeti.Probability.Moments.SubGaussian.Maximum
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The vertex cut norm of a sample

A measurable kernel `K` with `|K| ≤ 1` is sampled at `l ≥ 1` vertices. The faces get independent
uniform variables. The sample takes the values of `K` at `k`-tuples of distinct vertices and is
zero at repeated vertices. Its norm is the largest absolute normalized sum over a box
`S_1 × ⋯ × S_k` of vertex sets. For `k > 1`, the mean of this sample norm differs from the vertex
cut norm of `K` by at most `3 k³ / l^(1/4)`. The sample norm also concentrates about its mean.

For `k = 2` this is the first sampling lemma for graphons. Two points differ from that proof.

* The sample reads the faces with up to `k - 1` vertices, so the vertices of the sample are not
  enough to be independent: each face is given to one of its vertices, and the blocks are
  independent.
* The sets that nearly reach the maximum are found from a few random positions. The faces inside the
  set `A` of the vertices of these positions are fixed first. The remaining faces that a set reads
  have one vertex outside `A`, so the sets become test functions of the vertex cut norm.

This argument does not cover the `(k-1)`-cut norm, whose sets are made of `(k-1)`-tuples: nothing is
claimed here for that norm.

## Main definitions

* `sampleArray K x`: the array of the sample.
* `arrayCutNorm B`: the norm of an array.

## Main results

* `vertexCutNorm_le_integral_arrayCutNorm_add`: the lower bound, with the error `k² / l`.
* `integral_iSup_boxSum_sampleArray_le`: the upper bound, with the number of random positions as a
  parameter.
* `abs_integral_arrayCutNorm_sub_le`: the mean norm of a sample.
* `measureReal_abs_arrayCutNorm_sub_ge_le`: the norm of a sample, with high probability.

## References

* N. Alon, W. Fernandez de la Vega, R. Kannan, M. Karpinski, *Random sampling and approximation of
  MAX-CSP problems*, Proc. 34th ACM STOC (2002), 232-239, doi:10.1145/509907.509945: the random
  positions, in Lemmas 6 and 7, and the upper bound for `k`-dimensional arrays, in Theorem 9.
  The statements here are variants: in mean, for kernels, and with other constants.
* C. Borgs, J. Chayes, L. Lovász, V. Sós, K. Vesztergombi, *Convergent sequences of dense graphs I*,
  Adv. Math. 219 (2008), 1801-1851, doi:10.1016/j.aim.2008.07.008, Theorem 4.6 (i), for `k = 2`.
  The statements here are variants: any `k > 1`, kernels that need not be symmetric, entries `0`
  at repeated vertices, other constants, and a bound for the mean apart from the concentration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators Finset NNReal

namespace HypergraphLimits

variable {V : Type*} {k : ℕ}

open Classical in
/-- The array of a sample: the entry of `k` distinct vertices is the kernel read at the variables of
their faces, and the other entries are `0`. -/
noncomputable def sampleArray (K : (LowerFace (Fin k) k → I) → ℝ) (x : LowerFace V k → I)
    (v : Fin k → V) : ℝ :=
  if h : Function.Injective v then K (pullback ⟨v, h⟩ x) else 0

theorem abs_sampleArray_le {K : (LowerFace (Fin k) k → I) → ℝ} (hK : ∀ y, |K y| ≤ 1)
    (x : LowerFace V k → I) (v : Fin k → V) : |sampleArray K x v| ≤ 1 := by
  unfold sampleArray
  split_ifs
  · exact hK _
  · simp

theorem measurable_sampleArray {K : (LowerFace (Fin k) k → I) → ℝ} (hK : Measurable K)
    (v : Fin k → V) : Measurable fun x : LowerFace V k → I => sampleArray K x v := by
  unfold sampleArray
  split_ifs
  · exact hK.comp (measurable_pullback _)
  · exact measurable_const

theorem sampleArray_neg (K : (LowerFace (Fin k) k → I) → ℝ) (x : LowerFace V k → I) :
    sampleArray (fun y => -K y) x = fun v => -sampleArray K x v := by
  funext v
  unfold sampleArray
  split_ifs <;> simp

/-- An entry only reads the faces with vertices among its indices. -/
theorem sampleArray_congr (K : (LowerFace (Fin k) k → I) → ℝ) {x x' : LowerFace V k → I}
    {v : Fin k → V} (h : ∀ t : LowerFace V k, (∀ a ∈ t.val, ∃ i, v i = a) → x t = x' t) :
    sampleArray K x v = sampleArray K x' v := by
  unfold sampleArray
  split_ifs with hv
  · refine congrArg K (funext fun s => h _ fun a ha => ?_)
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨i, rfl⟩
  · rfl

section Count

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A set of tuples where one coordinate is a function of the others. -/
theorem card_le_pow_of_determined (i : Fin k) (F : Finset (Fin k → V))
    (hF : ∀ v ∈ F, ∀ v' ∈ F, (∀ j ≠ i, v j = v' j) → v i = v' i) :
    #F ≤ Fintype.card V ^ (k - 1) := by
  classical
  have hcard : Fintype.card ({j // j ≠ i} → V) = Fintype.card V ^ (k - 1) := by
    simp [Fintype.card_subtype_compl]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun v j => v j) (fun _ _ => Finset.mem_coe.2
    (Finset.mem_univ _)) fun v hv v' hv' h => ?_
  have h' : ∀ j ≠ i, v j = v' j := fun j hj => congrFun h ⟨j, hj⟩
  funext j
  by_cases hj : j = i
  · exact hj ▸ hF v hv v' hv' h'
  · exact h' j hj

theorem card_filter_exists_mem_le (A : Finset V) :
    #{v : Fin k → V | ∃ i, v i ∈ A} ≤ k * (#A * Fintype.card V ^ (k - 1)) := by
  have : ({v : Fin k → V | ∃ i, v i ∈ A} : Finset _) ⊆
      Finset.univ.biUnion fun i => A.biUnion fun a => {v : Fin k → V | v i = a} := by
    intro v hv
    simpa using hv
  refine (Finset.card_le_card this).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (#A * Fintype.card V ^ (k - 1)) fun i _ => ?_).trans_eq
    (by simp)
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_).trans_eq
    (smul_eq_mul _ _))
  exact card_le_pow_of_determined i _ fun v hv v' hv' _ => by
    rw [(Finset.mem_filter.1 hv).2, (Finset.mem_filter.1 hv').2]

theorem card_filter_not_injective_le :
    #{v : Fin k → V | ¬ Function.Injective v} ≤ k * (k * Fintype.card V ^ (k - 1)) := by
  have : ({v : Fin k → V | ¬ Function.Injective v} : Finset _) ⊆
      Finset.univ.biUnion fun i => (Finset.univ.erase i).biUnion fun j =>
        {v : Fin k → V | v i = v j} := by
    intro v hv
    obtain ⟨i, j, h, hij⟩ := Function.not_injective_iff.1 (Finset.mem_filter.1 hv).2
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true]
    exact ⟨i, j, hij.symm, h⟩
  refine (Finset.card_le_card this).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (k * Fintype.card V ^ (k - 1)) fun i _ => ?_).trans_eq
    (by simp)
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (Fintype.card V ^ (k - 1))
    fun j hj => ?_).trans ?_)
  · refine card_le_pow_of_determined i _ fun v hv v' hv' h => ?_
    rw [(Finset.mem_filter.1 hv).2, (Finset.mem_filter.1 hv').2]
    exact h j (Finset.ne_of_mem_erase hj)
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans_eq (by simp))

end Count

section Trim

variable [Fintype V] [DecidableEq V]

/-- The sum over the box of the positive slices, without the entries that meet `A`. -/
noncomputable def trimSum (A : Finset V) (K : (LowerFace (Fin k) k → I) → ℝ)
    (R : ∀ i : Fin k, Finset ({j // j ≠ i} → V)) (x : LowerFace V k → I) : ℝ :=
  ∑ v : Fin k → V with ∀ i, v i ∉ A, sampleArray K x v *
    ∏ i, if v i ∈ posSlices (sampleArray K x) i (R i) then (1 : ℝ) else 0

theorem prod_ite_mem_Icc {ι : Type*} (s : Finset ι) (q : ι → Prop) [DecidablePred q] :
    ∏ i ∈ s, (if q i then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ => by split_ifs <;> simp,
    Finset.prod_le_one₀ (fun i _ => by split_ifs <;> simp) fun i _ => by split_ifs <;> simp⟩

theorem abs_mul_Icc_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) : |a * b| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg hb.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hb.2).trans ha

theorem boxSum_posSlices_le_trimSum_add {K : (LowerFace (Fin k) k → I) → ℝ} (hK : ∀ y, |K y| ≤ 1)
    (A : Finset V) (R : ∀ i : Fin k, Finset ({j // j ≠ i} → V)) (x : LowerFace V k → I) :
    boxSum (sampleArray K x) (fun i => posSlices (sampleArray K x) i (R i)) ≤
      trimSum A K R x + k * (#A * Fintype.card V ^ (k - 1)) := by
  rw [boxSum_eq_sum_mul_prod, trimSum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ fun v : Fin k → V => ∀ i, v i ∉ A]
  refine add_le_add_right ?_ _
  refine (Finset.sum_le_card_nsmul _ _ 1 fun v _ => (le_abs_self _).trans
    (abs_mul_Icc_le_one (abs_sampleArray_le hK x v) (prod_ite_mem_Icc _ _))).trans ?_
  rw [nsmul_eq_mul, mul_one]
  have h := card_filter_exists_mem_le (k := k) A
  simp only [not_forall, not_not]
  exact_mod_cast h

theorem measurable_trimSum (A : Finset V) {K : (LowerFace (Fin k) k → I) → ℝ} (hK : Measurable K)
    (R : ∀ i : Fin k, Finset ({j // j ≠ i} → V)) : Measurable (trimSum A K R) := by
  refine Finset.measurable_fun_sum _ fun v _ => (measurable_sampleArray hK v).mul
    (Finset.measurable_fun_prod _ fun i _ => Measurable.ite ?_ measurable_const measurable_const)
  simp only [posSlices, Finset.mem_filter, Finset.mem_univ, true_and]
  exact measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ fun y _ => measurable_sampleArray hK _)

/-- Read the faces inside `A` in `a`, and the others in `x`. -/
def mergeFaces (A : Finset V) (a x : LowerFace V k → I) : LowerFace V k → I := fun t =>
  if t.val ⊆ A then a t else x t

omit [Fintype V] in
theorem measurable_mergeFaces (A : Finset V) (a : LowerFace V k → I) :
    Measurable (mergeFaces A a) := by
  refine Measurable.of_eval fun t => ?_
  unfold mergeFaces
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply t

theorem measurePreserving_mergeFaces (A : Finset V) :
    MeasurePreserving fun q : (LowerFace V k → I) × (LowerFace V k → I) =>
      mergeFaces A q.1 q.2 := by
  have hm : Measurable fun q : (LowerFace V k → I) × (LowerFace V k → I) =>
      mergeFaces A q.1 q.2 := by
    refine Measurable.of_eval fun t => ?_
    unfold mergeFaces
    split_ifs
    · exact (measurable_pi_apply t).comp measurable_fst
    · exact (measurable_pi_apply t).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : (LowerFace V k → I) × (LowerFace V k → I) => mergeFaces A q.1 q.2) ⁻¹'
      Set.pi Set.univ s = (Set.pi Set.univ fun t => if t.val ⊆ A then s t else Set.univ) ×ˢ
        Set.pi Set.univ fun t => if t.val ⊆ A then Set.univ else s t := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod, mergeFaces,
      ← forall_and]
    refine forall_congr' fun t => ?_
    split_ifs <;> simp
  rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, volume_pi_pi,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs <;> simp

/-- The positions of `R` have their vertices in `A`. -/
def IsInside (A : Finset V) (R : ∀ i : Fin k, Finset ({j // j ≠ i} → V)) : Prop :=
  ∀ i, ∀ y ∈ R i, ∀ j, y j ∈ A

omit [DecidableEq V] in
/-- If `R` is inside `A`, a vertex `z` is tested with the faces inside `A ∪ {z}` only. -/
theorem mem_posSlices_congr (K : (LowerFace (Fin k) k → I) → ℝ) {A : Finset V}
    {R : ∀ i : Fin k, Finset ({j // j ≠ i} → V)} (hR : IsInside A R) {x x' : LowerFace V k → I}
    {z : V} (h : ∀ t : LowerFace V k, (∀ a ∈ t.val, a = z ∨ a ∈ A) → x t = x' t) (i : Fin k) :
    z ∈ posSlices (sampleArray K x) i (R i) ↔ z ∈ posSlices (sampleArray K x') i (R i) := by
  simp only [posSlices, Finset.mem_filter, Finset.mem_univ, true_and]
  refine iff_of_eq (congrArg (0 < ·) (Finset.sum_congr rfl fun y hy =>
    sampleArray_congr K fun t ht => h t fun a ha => ?_))
  obtain ⟨j, rfl⟩ := ht a ha
  by_cases hj : j = i
  · subst hj
    left
    simp [Equiv.funSplitAt]
  · right
    simpa [Equiv.funSplitAt, hj] using hR i y hy ⟨j, hj⟩

/-- **The mean of the trimmed sum**, when the faces inside `A` are fixed. -/
theorem integral_trimSum_mergeFaces_le {K : (LowerFace (Fin k) k → I) → ℝ}
    (hKm : Measurable K) (hK : ∀ y, |K y| ≤ 1) {A : Finset V}
    {R : ∀ i : Fin k, Finset ({j // j ≠ i} → V)} (hR : IsInside A R) (a : LowerFace V k → I) :
    ∫ x, trimSum A K R (mergeFaces A a x) ≤ Fintype.card V ^ k * vertexCutNorm K := by
  have hnorm : 0 ≤ vertexCutNorm K := Real.iSup_nonneg fun _ => abs_nonneg _
  let T (v : Fin k → V) (x : LowerFace V k → I) : ℝ := sampleArray K x v *
    ∏ i, if v i ∈ posSlices (sampleArray K x) i (R i) then (1 : ℝ) else 0
  have hTm : ∀ v, Measurable fun x => T v (mergeFaces A a x) := fun v => by
    refine Measurable.comp (g := T v) ((measurable_sampleArray hKm v).mul
      (Finset.measurable_fun_prod _ fun i _ => Measurable.ite ?_ measurable_const
        measurable_const)) (measurable_mergeFaces A a)
    simp only [posSlices, Finset.mem_filter, Finset.mem_univ, true_and]
    exact measurableSet_lt measurable_const
      (Finset.measurable_fun_sum _ fun y _ => measurable_sampleArray hKm _)
  have hT1 : ∀ v x, |T v x| ≤ 1 := fun v x =>
    abs_mul_Icc_le_one (abs_sampleArray_le hK x v) (prod_ite_mem_Icc _ _)
  have hterm : ∀ v ∈ ({v : Fin k → V | ∀ i, v i ∉ A} : Finset _),
      ∫ x, T v (mergeFaces A a x) ≤ vertexCutNorm K := by
    intro v hv
    have hvA := (Finset.mem_filter.1 hv).2
    by_cases hinj : Function.Injective v
    swap
    · simpa [T, sampleArray, hinj] using hnorm
    refine (le_abs_self _).trans
      (abs_integral_le_of_forall_pullback ⟨v, hinj⟩ (hTm v) (fun x => hT1 v _) ?_)
    intro G hGm hG hGdep
    -- the faces of `v` are not inside `A`
    have hpull : ∀ y, pullback ⟨v, hinj⟩ (mergeFaces A a (G y)) = y := fun y => by
      refine (funext fun s => ?_).trans (hG y)
      obtain ⟨i, hi⟩ := s.property.1
      have : ¬ (s.map ⟨v, hinj⟩).val ⊆ A := fun h =>
        hvA i (h (Finset.mem_map.2 ⟨i, hi, rfl⟩))
      rw [pullback_apply, mergeFaces, ite_eq_right this]
      rfl
    let u : Fin k → (LowerFace (Fin k) k → I) → ℝ := fun i y =>
      if v i ∈ posSlices (sampleArray K (mergeFaces A a (G y))) i (R i) then 1 else 0
    have hu : IsVertexCutTest u := by
      refine ⟨fun i => Measurable.ite ?_ measurable_const measurable_const, fun i y => ?_,
        fun i y y' h => ?_⟩
      · simp only [posSlices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact measurableSet_lt measurable_const (Finset.measurable_fun_sum _ fun w _ =>
          (measurable_sampleArray hKm _).comp ((measurable_mergeFaces A a).comp hGm))
      · simp only [u]
        split_ifs <;> simp
      · refine if_congr (mem_posSlices_congr K hR (fun t ht => ?_) i) rfl rfl
        unfold mergeFaces
        split_ifs with htA
        · rfl
        · refine hGdep y y' t fun s hs => h s ?_
          -- a face of `v` inside `A ∪ {v i}` is `{v i}`
          subst hs
          refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨s.property.1, fun j hj => ?_⟩
          rcases ht (v j) (Finset.mem_map.2 ⟨j, hj, rfl⟩) with h' | h'
          · exact hinj h'
          · exact absurd h' (hvA j)
    have h := abs_integral_mul_prod_le_vertexCutNorm hK hu
    refine le_of_eq_of_le (congrArg _ (integral_congr_ae (ae_of_all _ fun y => ?_))) h
    simp only [T, u, sampleArray, hinj, dite_true]
    rw [hpull]
  simp only [trimSum]
  rw [integral_finsetSum _ fun v _ => Integrable.of_bound (hTm v).aestronglyMeasurable 1
    (ae_of_all _ fun x => hT1 v _)]
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hnorm
  have : #({v : Fin k → V | ∀ i, v i ∉ A} : Finset _) ≤ Fintype.card V ^ k :=
    (Finset.card_le_univ _).trans_eq (by simp)
  exact_mod_cast this

/-- Changing the variables of the faces that contain a vertex `w` outside `A`. -/
theorem abs_trimSum_sub_le {K : (LowerFace (Fin k) k → I) → ℝ} (hK : ∀ y, |K y| ≤ 1)
    {A : Finset V} {R : ∀ i : Fin k, Finset ({j // j ≠ i} → V)} (hR : IsInside A R) {w : V}
    (hw : w ∉ A) {x x' : LowerFace V k → I}
    (h : ∀ t : LowerFace V k, w ∉ t.val → x t = x' t) :
    |trimSum A K R x - trimSum A K R x'| ≤ 2 * k * Fintype.card V ^ (k - 1) := by
  unfold trimSum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not _ fun v : Fin k → V => ∃ i, v i ∈ ({w} : Finset V)]
  have hzero : ∀ v ∈ ({v ∈ ({v : Fin k → V | ∀ i, v i ∉ A} : Finset _) |
      ¬ ∃ i, v i ∈ ({w} : Finset V)}),
      |sampleArray K x v *
          ∏ i, (if v i ∈ posSlices (sampleArray K x) i (R i) then (1 : ℝ) else 0) -
        sampleArray K x' v *
          ∏ i, (if v i ∈ posSlices (sampleArray K x') i (R i) then (1 : ℝ) else 0)| = 0 := by
    intro v hv
    have hv' : ∀ i, v i ≠ w := by simpa using (Finset.mem_filter.1 hv).2
    have h1 : sampleArray K x v = sampleArray K x' v := sampleArray_congr K fun t ht =>
      h t fun hwt => by
        obtain ⟨i, hi⟩ := ht w hwt
        exact hv' i hi
    have h2 : ∀ i, v i ∈ posSlices (sampleArray K x) i (R i) ↔
        v i ∈ posSlices (sampleArray K x') i (R i) := fun i =>
      mem_posSlices_congr K hR (fun t ht => h t fun hwt => by
        rcases ht w hwt with h' | h'
        · exact hv' i h'.symm
        · exact hw h') i
    simp [h1, h2]
  rw [Finset.sum_eq_zero hzero, add_zero]
  refine (Finset.sum_le_card_nsmul _ _ 2 fun v _ => ?_).trans ?_
  · have h1 := abs_mul_Icc_le_one (abs_sampleArray_le hK x v) (prod_ite_mem_Icc Finset.univ
      fun i => v i ∈ posSlices (sampleArray K x) i (R i))
    have h2 := abs_mul_Icc_le_one (abs_sampleArray_le hK x' v) (prod_ite_mem_Icc Finset.univ
      fun i => v i ∈ posSlices (sampleArray K x') i (R i))
    exact (abs_sub _ _).trans (by linarith)
  · rw [nsmul_eq_mul]
    have h1 : #({v ∈ ({v : Fin k → V | ∀ i, v i ∉ A} : Finset _) | ∃ i, v i ∈ ({w} : Finset V)}) ≤
        k * (#({w} : Finset V) * Fintype.card V ^ (k - 1)) :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
        (card_filter_exists_mem_le {w})
    rw [Finset.card_singleton, one_mul] at h1
    have h2 : (#({v ∈ ({v : Fin k → V | ∀ i, v i ∉ A} : Finset _) |
        ∃ i, v i ∈ ({w} : Finset V)}) : ℝ) ≤ k * Fintype.card V ^ (k - 1) := by exact_mod_cast h1
    linarith

end Trim

section Norm

variable [Fintype V]

/-- The **cut norm of an array**: the largest absolute value of its sum over a box, divided by the
number of entries. -/
noncomputable def arrayCutNorm (B : (Fin k → V) → ℝ) : ℝ :=
  (⨆ S : Fin k → Finset V, |boxSum B S|) / Fintype.card V ^ k

omit [Fintype V] in
theorem abs_boxSum_le_iSup [Finite V] (B : (Fin k → V) → ℝ) (S : Fin k → Finset V) :
    |boxSum B S| ≤ ⨆ S : Fin k → Finset V, |boxSum B S| :=
  le_ciSup (f := fun S => |boxSum B S|) (Set.finite_range _).bddAbove S

omit [Fintype V] in
theorem measurable_iSup_boxSum_sampleArray [Finite V] {K : (LowerFace (Fin k) k → I) → ℝ}
    (hK : Measurable K) :
    Measurable fun x : LowerFace V k → I => ⨆ S, |boxSum (sampleArray K x) S| :=
  Measurable.iSup fun _ => continuous_abs.measurable.comp
    (Finset.measurable_fun_sum _ fun v _ => measurable_sampleArray hK v)

theorem abs_boxSum_sampleArray_le {K : (LowerFace (Fin k) k → I) → ℝ} (hK : ∀ y, |K y| ≤ 1)
    (x : LowerFace V k → I) (S : Fin k → Finset V) :
    |boxSum (sampleArray K x) S| ≤ Fintype.card V ^ k := by
  classical
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun v _ =>
    abs_sampleArray_le hK x v).trans ?_)
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp)

theorem iSup_boxSum_sampleArray_mem {K : (LowerFace (Fin k) k → I) → ℝ} (hK : ∀ y, |K y| ≤ 1)
    (x : LowerFace V k → I) :
    ⨆ S, |boxSum (sampleArray K x) S| ∈ Set.Icc (0 : ℝ) (Fintype.card V ^ k) :=
  ⟨Real.iSup_nonneg fun _ => abs_nonneg _, ciSup_le fun S => abs_boxSum_sampleArray_le hK x S⟩

theorem integrable_iSup_boxSum_sampleArray {K : (LowerFace (Fin k) k → I) → ℝ}
    (hKm : Measurable K) (hK : ∀ y, |K y| ≤ 1) :
    Integrable fun x : LowerFace V k → I => ⨆ S, |boxSum (sampleArray K x) S| :=
  Integrable.of_bound (measurable_iSup_boxSum_sampleArray hKm).aestronglyMeasurable
    (Fintype.card V ^ k) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (iSup_boxSum_sampleArray_mem hK x).1]
      exact (iSup_boxSum_sampleArray_mem hK x).2)

/-- **The norm of a sample is not much smaller than the one of the kernel.** -/
theorem vertexCutNorm_le_integral_arrayCutNorm_add (hk : 1 < k) [Nonempty V]
    {K : (LowerFace (Fin k) k → I) → ℝ} (hKm : Measurable K) (hK : ∀ y, |K y| ≤ 1) :
    vertexCutNorm K ≤ (∫ x : LowerFace V k → I, arrayCutNorm (sampleArray K x)) +
      k ^ 2 / Fintype.card V := by
  classical
  have hl : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set l : ℝ := ((Fintype.card V : ℕ) : ℝ)
  have : Nonempty {u : Fin k → (LowerFace (Fin k) k → I) → ℝ // IsVertexCutTest u} :=
    ⟨⟨fun _ _ => 1, fun _ => measurable_const, fun _ _ => by simp, fun _ _ _ _ => rfl⟩⟩
  refine ciSup_le fun ⟨u, hu⟩ => ?_
  set J := ∫ y, K y * ∏ i, u i y
  have hpt : ∀ y, |K y * ∏ i, u i y| ≤ 1 := fun y => abs_mul_Icc_le_one (hK y)
    ⟨Finset.prod_nonneg fun i _ => (hu.mem_Icc i y).1,
      Finset.prod_le_one₀ (fun i _ => (hu.mem_Icc i y).1) fun i _ => (hu.mem_Icc i y).2⟩
  have hJ : |J| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (C := 1)
      (f := fun y => K y * ∏ i, u i y)
      (μ := (volume : Measure (LowerFace (Fin k) k → I))) (ae_of_all _ fun y => hpt y)
  -- the test function of the coordinate `i`, as a weight on the sampled vertices
  let w (x : LowerFace V k → I) (i : Fin k) (a : V) : ℝ := u i fun _ => x (vertexFace hk a)
  let f (v : Fin k → V) (x : LowerFace V k → I) : ℝ := sampleArray K x v * ∏ i, w x i (v i)
  have hw : ∀ x i a, w x i a ∈ Set.Icc (0 : ℝ) 1 := fun x i a => hu.mem_Icc i _
  have hf1 : ∀ v x, |f v x| ≤ 1 := fun v x => abs_mul_Icc_le_one (abs_sampleArray_le hK x v)
    ⟨Finset.prod_nonneg fun i _ => (hw x i _).1,
      Finset.prod_le_one₀ (fun i _ => (hw x i _).1) fun i _ => (hw x i _).2⟩
  have hfm : ∀ v, Measurable (f v) := fun v => (measurable_sampleArray hKm v).mul
    (Finset.measurable_fun_prod _ fun i _ => (hu.measurable i).comp
      (Measurable.of_eval fun _ => measurable_pi_apply _))
  have hfi : ∀ v, Integrable (f v) := fun v =>
    Integrable.of_bound (hfm v).aestronglyMeasurable 1 (ae_of_all _ (hf1 v))
  have hsum : ∀ x, |∑ v, f v x| ≤ ⨆ S, |boxSum (sampleArray K x) S| := by
    intro x
    refine abs_le'.2 ⟨?_, ?_⟩
    · obtain ⟨S, hS⟩ := exists_sum_mul_prod_le_boxSum (sampleArray K x) (w x) (hw x)
      exact hS.trans ((le_abs_self _).trans (abs_boxSum_le_iSup _ S))
    · obtain ⟨S, hS⟩ := exists_sum_mul_prod_le_boxSum (fun v => -sampleArray K x v) (w x) (hw x)
      rw [boxSum_neg] at hS
      simp only [neg_mul, Finset.sum_neg_distrib] at hS
      exact hS.trans ((neg_le_abs _).trans (abs_boxSum_le_iSup _ S))
  have hint : ∀ v, ∫ x, f v x = if Function.Injective v then J else 0 := by
    intro v
    split_ifs with hv
    · simp only [J]
      rw [← (measurePreserving_pullback (k := k) ⟨v, hv⟩).map_eq, integral_map
        (measurable_pullback _).aemeasurable]
      · refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [f, sampleArray, hv, dite_true]
        congr 1
        refine Finset.prod_congr rfl fun i _ => hu.dependsOn i fun s hs => ?_
        have : s = vertexFace hk i := Subtype.ext hs
        rw [this, pullback_apply, map_vertexFace]
        rfl
      · exact (hKm.mul (Finset.measurable_fun_prod _ fun i _ =>
          hu.measurable i)).aestronglyMeasurable
    · simp [f, sampleArray, hv]
  have hE : |(#{v : Fin k → V | Function.Injective v} : ℝ) * J| ≤
      ∫ x : LowerFace V k → I, ⨆ S, |boxSum (sampleArray K x) S| := by
    have h1 : ∫ x, ∑ v, f v x = (#{v : Fin k → V | Function.Injective v} : ℝ) * J := by
      rw [integral_finsetSum _ fun v _ => hfi v]
      simp [hint, ← Finset.sum_filter]
    rw [← h1]
    exact abs_integral_le_integral_abs.trans (integral_mono
      (integrable_finsetSum _ fun v _ => hfi v).abs
      (integrable_iSup_boxSum_sampleArray hKm hK) hsum)
  have hcount : l ^ k ≤ #{v : Fin k → V | Function.Injective v} + k ^ 2 * l ^ (k - 1) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k → V)))
      fun v => Function.Injective v
    have h2 := card_filter_not_injective_le (V := V) (k := k)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
    have h3 : Fintype.card V ^ k ≤ #{v : Fin k → V | Function.Injective v} +
        k ^ 2 * Fintype.card V ^ (k - 1) := by
      rw [← h1, sq, mul_assoc]
      exact Nat.add_le_add_left h2 _
    have h4 : ((Fintype.card V ^ k : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 h3
    push_cast at h4
    exact h4
  have hpow : l ^ k = l * l ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk.le]
  simp only [arrayCutNorm]
  rw [integral_div, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  rw [abs_mul, Nat.abs_cast] at hE
  refine le_trans ?_ hE
  have h1 : (k : ℝ) ^ 2 / l * l ^ k = k ^ 2 * l ^ (k - 1) := by
    rw [hpow]
    field_simp
  rw [sub_mul, h1]
  have h2 := mul_le_mul_of_nonneg_left hcount (abs_nonneg J)
  have h3 : |J| * (k ^ 2 * l ^ (k - 1)) ≤ k ^ 2 * l ^ (k - 1) :=
    mul_le_of_le_one_left (by positivity) hJ
  linarith

open Classical in
/-- A vertex to which the face `t` is given: one outside `A` if there is one. -/
noncomputable def faceOwner (A : Finset V) (t : LowerFace V k) : V :=
  if h : ∃ a ∈ t.val, a ∉ A then h.choose else t.property.1.choose

omit [Fintype V] in
theorem faceOwner_mem (A : Finset V) (t : LowerFace V k) : faceOwner A t ∈ t.val := by
  unfold faceOwner
  split_ifs with h
  · exact h.choose_spec.1
  · exact t.property.1.choose_spec

omit [Fintype V] in
theorem faceOwner_notMem {A : Finset V} {t : LowerFace V k} (h : ¬ t.val ⊆ A) :
    faceOwner A t ∉ A := by
  unfold faceOwner
  rw [dite_eq_left (Finset.not_subset.1 h)]
  exact (Finset.not_subset.1 h).choose_spec.2

/-- The kernel or its opposite. -/
def signedKernel (τ : Bool) (K : (LowerFace (Fin k) k → I) → ℝ) (y : LowerFace (Fin k) k → I) : ℝ :=
  if τ then K y else -K y

theorem abs_signedKernel_le {K : (LowerFace (Fin k) k → I) → ℝ} (hK : ∀ y, |K y| ≤ 1) (τ : Bool)
    (y : LowerFace (Fin k) k → I) : |signedKernel τ K y| ≤ 1 := by
  cases τ <;> simpa [signedKernel] using hK y

theorem vertexCutNorm_signedKernel (τ : Bool) (K : (LowerFace (Fin k) k → I) → ℝ) :
    vertexCutNorm (signedKernel τ K) = vertexCutNorm K := by
  cases τ
  · simp [vertexCutNorm, signedKernel, integral_neg]
  · simp [vertexCutNorm, signedKernel]

variable [DecidableEq V]

/-- **The mean of the maximum of finitely many trimmed sums.** -/
theorem integral_sup'_trimSum_le {K : (LowerFace (Fin k) k → I) → ℝ} (hKm : Measurable K)
    (hK : ∀ y, |K y| ≤ 1) {A : Finset V}
    (s : Finset (Bool × ∀ i : Fin k, Finset ({j // j ≠ i} → V))) (hs : s.Nonempty)
    (hsA : ∀ r ∈ s, IsInside A r.2) :
    Integrable (fun x : LowerFace V k → I =>
      s.sup' hs fun r => trimSum A (signedKernel r.1 K) r.2 x) ∧
    ∫ x : LowerFace V k → I, s.sup' hs (fun r => trimSum A (signedKernel r.1 K) r.2 x) ≤
      Fintype.card V ^ k * vertexCutNorm K +
        √(2 * (Fintype.card V * (k * Fintype.card V ^ (k - 1)) ^ 2) * Real.log #s) := by
  have hτm : ∀ τ, Measurable (signedKernel τ K) := fun τ => by
    cases τ
    · exact hKm.neg
    · exact hKm
  have hτ := fun τ => abs_signedKernel_le hK τ
  let F (r : Bool × ∀ i : Fin k, Finset ({j // j ≠ i} → V)) (x : LowerFace V k → I) : ℝ :=
    trimSum A (signedKernel r.1 K) r.2 x
  have hFm : ∀ r, Measurable (F r) := fun r => measurable_trimSum A (hτm r.1) r.2
  have hF1 : ∀ r x, |F r x| ≤ Fintype.card V ^ k := fun r x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun v _ =>
      abs_mul_Icc_le_one (abs_sampleArray_le (hτ r.1) x v) (prod_ite_mem_Icc _ _)).trans ?_)
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp)
  have hsup : ∀ {Ω : Type _} [MeasurableSpace Ω]
      {g : (Bool × ∀ i : Fin k, Finset ({j // j ≠ i} → V)) → Ω → ℝ}, (∀ r, Measurable (g r)) →
      Measurable fun ω => s.sup' hs fun r => g r ω := fun {_ _ g} hg => by
    convert Finset.measurable_sup' hs fun r _ => hg r using 1
    exact funext fun ω => (Finset.sup'_apply hs g ω).symm
  let Φ (x : LowerFace V k → I) : ℝ := s.sup' hs fun r => F r x
  have hΦm : Measurable Φ := hsup hFm
  have hΦ1 : ∀ x, |Φ x| ≤ Fintype.card V ^ k := fun x => by
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' hs fun r => F r x
    exact (congrArg abs hr).trans_le (hF1 r x)
  have hint : ∀ {Ω : Type _} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {g : Ω → LowerFace V k → I}, Measurable g → Integrable (fun ω => Φ (g ω)) μ :=
    fun hg => Integrable.of_bound (hΦm.comp hg).aestronglyMeasurable _
      (ae_of_all _ fun _ => hΦ1 _)
  refine ⟨hint measurable_id, ?_⟩
  set N : ℝ := ((Fintype.card V : ℕ) : ℝ)
  -- the faces inside `A` are fixed, and the others are given to a vertex outside `A`
  have hinner : ∀ a : LowerFace V k → I, ∫ x, Φ (mergeFaces A a x) ≤
      N ^ k * vertexCutNorm K + √(2 * (N * (k * N ^ (k - 1)) ^ 2) * Real.log #s) := by
    intro a
    let D (y : V → LowerFace V k → I) : LowerFace V k → I := fun t => y (faceOwner A t) t
    have hD : MeasurePreserving D := measurePreserving_diagonal _
    have hDm : Measurable fun y => mergeFaces A a (D y) :=
      (measurable_mergeFaces A a).comp hD.measurable
    have hchange : ∀ {g : (LowerFace V k → I) → ℝ}, Measurable g →
        ∫ x, g x = ∫ y, g (D y) := fun {g} hg => by
      rw [← hD.map_eq, integral_map hD.measurable.aemeasurable hg.aestronglyMeasurable]
    have hindep : iIndepFun (fun (v : V) (y : V → LowerFace V k → I) => y v) volume :=
      iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
    let c : ℝ≥0 := 2 * k * (Fintype.card V : ℝ≥0) ^ (k - 1)
    have hsub : ∀ r ∈ s, HasSubgaussianMGF (fun y => F r (mergeFaces A a (D y)) -
        ∫ y, F r (mergeFaces A a (D y))) (∑ _v : V, c ^ 2 / 4) volume := by
      intro r hr
      refine hindep.hasSubgaussianMGF_of_bounded_differences
        (fun v => (measurable_pi_apply v).aemeasurable) (fun y => F r (mergeFaces A a (D y)))
        ((hFm r).comp hDm) (fun _ => c) fun w y y' h => ?_
      by_cases hw : w ∈ A
      · have : mergeFaces A a (D y) = mergeFaces A a (D y') := funext fun t => by
          unfold mergeFaces
          split_ifs with ht
          · rfl
          · exact congrFun (h _ fun h' => faceOwner_notMem ht (h'.symm ▸ hw : _ ∈ A)) t
        rw [this, sub_self, abs_zero]
        exact c.coe_nonneg
      · refine (abs_trimSum_sub_le (hτ r.1) (hsA r hr) hw fun t ht => ?_).trans_eq (by simp [c])
        unfold mergeFaces
        split_ifs
        · rfl
        · exact congrFun (h _ fun h' => ht (h' ▸ faceOwner_mem A t)) t
    have hmax := TauCeti.integral_sup'_le_of_hasSubgaussianMGF hs hsub
    have hmean : ∀ r ∈ s, ∫ y, F r (mergeFaces A a (D y)) ≤ N ^ k * vertexCutNorm K :=
      fun r hr => by
        rw [← vertexCutNorm_signedKernel r.1 K]
        refine (hchange ((hFm r).comp (measurable_mergeFaces A a))).symm.trans_le ?_
        exact integral_trimSum_mergeFaces_le (hτm r.1) (hτ r.1) (hsA r hr) a
    have hYm : Measurable fun y => s.sup' hs fun r => F r (mergeFaces A a (D y)) -
        ∫ y, F r (mergeFaces A a (D y)) :=
      hsup fun r => ((hFm r).comp hDm).sub_const _
    have hYi : Integrable fun y => s.sup' hs fun r => F r (mergeFaces A a (D y)) -
        ∫ y, F r (mergeFaces A a (D y)) := by
      refine Integrable.of_bound hYm.aestronglyMeasurable (N ^ k + N ^ k) (ae_of_all _ fun y => ?_)
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' hs fun r => F r (mergeFaces A a (D y)) -
        ∫ y, F r (mergeFaces A a (D y))
      rw [hr, Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add (hF1 r _) ?_)
      simpa using norm_integral_le_of_norm_le_const (C := N ^ k)
        (f := fun y => F r (mergeFaces A a (D y)))
        (μ := (volume : Measure (V → LowerFace V k → I))) (ae_of_all _ fun y => hF1 r _)
    refine (hchange (hΦm.comp (measurable_mergeFaces A a))).trans_le ?_
    calc ∫ y, Φ (mergeFaces A a (D y)) ≤ ∫ y, (N ^ k * vertexCutNorm K +
          s.sup' hs fun r => F r (mergeFaces A a (D y)) - ∫ y, F r (mergeFaces A a (D y))) := by
          refine integral_mono (hint hDm) ((integrable_const _).add hYi) fun y => ?_
          refine Finset.sup'_le hs _ fun r hr => ?_
          have h1 := Finset.le_sup' (fun r => F r (mergeFaces A a (D y)) -
            ∫ y, F r (mergeFaces A a (D y))) hr
          have h2 := hmean r hr
          linarith
      _ ≤ _ := by
          rw [integral_add (integrable_const _) hYi, integral_const, probReal_univ, one_smul]
          refine add_le_add_right (hmax.trans_eq ?_) _
          have : ((∑ _v : V, c ^ 2 / 4 : ℝ≥0) : ℝ) = N * (k * N ^ (k - 1)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c, N]
            push_cast
            ring
          rw [this]
  have hmerge := measurePreserving_mergeFaces (k := k) A
  calc ∫ x, Φ x = ∫ q : (LowerFace V k → I) × (LowerFace V k → I), Φ (mergeFaces A q.1 q.2) := by
        rw [← hmerge.map_eq, integral_map hmerge.measurable.aemeasurable
          hΦm.aestronglyMeasurable]
    _ = ∫ a, ∫ x, Φ (mergeFaces A a x) := integral_prod _ (hint hmerge.measurable)
    _ ≤ ∫ _a : LowerFace V k → I, _ := integral_mono
        (hint hmerge.measurable).integral_prod_left (integrable_const _) hinner
    _ = _ := by simp

/-- The vertices that appear in the tuples of `Q`. -/
def verticesOf (Q : ∀ i : Fin k, Finset ({j // j ≠ i} → V)) : Finset V :=
  Finset.univ.biUnion fun i => (Q i).biUnion fun y => Finset.univ.image y

omit [Fintype V] in
theorem card_verticesOf_le {Q : ∀ i : Fin k, Finset ({j // j ≠ i} → V)} {p : ℕ}
    (hQ : ∀ i, #(Q i) = p) : #(verticesOf Q) ≤ k ^ 2 * p := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (p * k) fun i _ => ?_).trans_eq
    (by simp; ring))
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ k fun y _ => ?_).trans_eq
    (by rw [hQ, smul_eq_mul]))
  exact Finset.card_image_le.trans ((Finset.card_univ.trans_le
    (Fintype.card_subtype_le _)).trans_eq (Fintype.card_fin k))

omit [DecidableEq V] in
/-- **The norm of a sample is not much larger than the one of the kernel**, with the number `p` of
random positions as a parameter. -/
theorem integral_iSup_boxSum_sampleArray_le {K : (LowerFace (Fin k) k → I) → ℝ}
    (hKm : Measurable K) (hK : ∀ y, |K y| ≤ 1) {p : ℕ} (hp0 : 0 < p)
    (hp : p ≤ Fintype.card V ^ (k - 1)) :
    ∫ x : LowerFace V k → I, ⨆ S, |boxSum (sampleArray K x) S| ≤
      Fintype.card V ^ k * vertexCutNorm K +
        √(2 * (Fintype.card V * (k * Fintype.card V ^ (k - 1)) ^ 2) *
          Real.log (2 ^ (k * p + 1))) +
        k * (k ^ 2 * p * Fintype.card V ^ (k - 1)) + k * (Fintype.card V ^ k / √p) := by
  classical
  have hcard : ∀ i : Fin k, Fintype.card ({j // j ≠ i} → V) = Fintype.card V ^ (k - 1) :=
    fun i => by simp [Fintype.card_subtype_compl]
  have hp' : ∀ i : Fin k, p ≤ Fintype.card ({j // j ≠ i} → V) := fun i => (hcard i).symm ▸ hp
  let Ω := ∀ i : Fin k, {Q : Finset ({j // j ≠ i} → V) // #Q = p}
  have : Nonempty Ω := ⟨fun i =>
    ⟨(Finset.exists_subset_card_eq (s := Finset.univ) (hp' i)).choose,
      (Finset.exists_subset_card_eq (s := Finset.univ) (hp' i)).choose_spec.2⟩⟩
  let A (Q : Ω) : Finset V := verticesOf fun i => (Q i).val
  let P (Q : Ω) := Fintype.piFinset fun i => (Q i).val.powerset
  let s (Q : Ω) : Finset (Bool × ∀ i : Fin k, Finset ({j // j ≠ i} → V)) := Finset.univ ×ˢ P Q
  have hs : ∀ Q, (s Q).Nonempty := fun Q =>
    Finset.univ_nonempty.product (piFinset_powerset_nonempty _)
  have hscard : ∀ Q, #(s Q) = 2 ^ (k * p + 1) := fun Q => by
    simp [s, P, Finset.card_product, (Q _).property, pow_succ', ← pow_mul, mul_comm]
  have hsA : ∀ Q, ∀ r ∈ s Q, IsInside (A Q) r.2 := fun Q r hr i y hy j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨y,
      Finset.mem_powerset.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hr).2 i) hy,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  let Φ (Q : Ω) (x : LowerFace V k → I) : ℝ :=
    (s Q).sup' (hs Q) fun r => trimSum (A Q) (signedKernel r.1 K) r.2 x
  have hΦ := fun Q => integral_sup'_trimSum_le hKm hK (s Q) (hs Q) (hsA Q)
  set e₁ : ℝ := k * (k ^ 2 * p * Fintype.card V ^ (k - 1))
  set e₂ : ℝ := k * (Fintype.card V ^ k / √p)
  have hτ := fun τ => abs_signedKernel_le hK τ
  have hbox : ∀ (τ : Bool) (x : LowerFace V k → I) (S : Fin k → Finset V),
      boxSum (sampleArray (signedKernel τ K) x) S ≤ (𝔼 Q, Φ Q x) + e₁ + e₂ := by
    intro τ x S
    have h := boxSum_le_expect_sup'_add_of_abs_le (sampleArray (signedKernel τ K) x)
      (abs_sampleArray_le (hτ τ) x) S hp0 hp'
    rw [Fintype.card_fin, one_mul] at h
    refine h.trans (add_le_add_left ?_ _)
    rw [← Finset.expect_const (Finset.univ_nonempty (α := Ω)) e₁, ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun Q _ => Finset.sup'_le _ _ fun R hR => ?_
    refine (boxSum_posSlices_le_trimSum_add (hτ τ) (A Q) R x).trans (add_le_add ?_ ?_)
    · exact Finset.le_sup' (fun r => trimSum (A Q) (signedKernel r.1 K) r.2 x)
        (b := (τ, R)) (Finset.mem_product.2 ⟨Finset.mem_univ _, hR⟩)
    · have h1 : (#(A Q) : ℝ) ≤ k ^ 2 * p := by
        exact_mod_cast card_verticesOf_le fun i => (Q i).property
      simp only [e₁]
      gcongr
  have hpt : ∀ x : LowerFace V k → I,
      ⨆ S, |boxSum (sampleArray K x) S| ≤ (𝔼 Q, Φ Q x) + e₁ + e₂ := fun x =>
    ciSup_le fun S => abs_le'.2 ⟨hbox true x S, by
      have h := hbox false x S
      have h1 : sampleArray (signedKernel false K) x = fun v => -sampleArray K x v :=
        sampleArray_neg K x
      rwa [h1, boxSum_neg] at h⟩
  have hi : Integrable fun x => 𝔼 Q, Φ Q x := by
    simp only [Finset.expect_eq_sum_div_card]
    exact (integrable_finsetSum _ fun Q _ => (hΦ Q).1).div_const _
  have hE : ∫ x, 𝔼 Q, Φ Q x = 𝔼 Q, ∫ x, Φ Q x := by
    simp only [Finset.expect_eq_sum_div_card]
    rw [integral_div, integral_finsetSum _ fun Q _ => (hΦ Q).1]
  refine (integral_mono (integrable_iSup_boxSum_sampleArray hKm hK)
    ((hi.add (integrable_const e₁)).add (integrable_const e₂)) hpt).trans ?_
  have hsplit : ∫ x, ((𝔼 Q, Φ Q x) + e₁ + e₂) = (𝔼 Q, ∫ x, Φ Q x) + e₁ + e₂ := by
    rw [integral_add (f := fun x => (𝔼 Q, Φ Q x) + e₁) (hi.add (integrable_const _))
      (integrable_const _), integral_add hi (integrable_const _), hE]
    simp only [integral_const, probReal_univ, one_smul]
  refine hsplit.trans_le ?_
  refine add_le_add_left (add_le_add_left ?_ _) _
  refine Finset.expect_le Finset.univ_nonempty fun Q _ => (hΦ Q).2.trans_eq ?_
  rw [hscard]
  push_cast
  rfl

theorem sqrt_sqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) : √√x = x ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

/-- The error terms for the choice `p = ⌈√l⌉`. -/
theorem error_le {k l p : ℝ} (hk : 2 ≤ k) (hl : 1 ≤ l) (hp : √l ≤ p) (hp' : p ≤ 2 * √l) :
    k * √(2 * (k * p + 1) * Real.log 2 / l) + k ^ 3 * p / l + k / √p ≤ 3 * k ^ 3 / √√l := by
  set q := √√l
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 hl)
  have hq0 : 0 < q := one_pos.trans_le hq1
  have hs : √l = q ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have hl4 : l = q ^ 4 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hl), hs]
    ring
  rw [hs] at hp hp'
  have h1 : √(2 * (k * p + 1) * Real.log 2 / l) ≤ (4 / 3) * k / q := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, hl4, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 2 * (k * p + 1) * Real.log 2 ≤ 2 * (k * (2 * q ^ 2) + k / 2 * q ^ 2) * 0.7 := by
      have := Real.log_two_lt_d9
      have h3 : k * p + 1 ≤ k * (2 * q ^ 2) + k / 2 * q ^ 2 := by nlinarith
      gcongr
      linarith
    have h3 : 2 * (k * (2 * q ^ 2) + k / 2 * q ^ 2) * 0.7 ≤ (4 / 3 * k) ^ 2 * q ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ k) (by linarith : 0 ≤ k - 2))
        (sq_nonneg q), mul_nonneg (by linarith : (0:ℝ) ≤ k) (sq_nonneg q)]
    calc _ ≤ (4 / 3 * k) ^ 2 * q ^ 2 * q ^ 2 :=
          mul_le_mul_of_nonneg_right (h2.trans h3) (sq_nonneg q)
      _ = _ := by ring
  have h2 : k ^ 3 * p / l ≤ 2 * k ^ 3 / q := by
    rw [hl4, div_le_div_iff₀ (by positivity) hq0]
    have : q ^ 3 ≤ q ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
    calc k ^ 3 * p * q ≤ k ^ 3 * (2 * q ^ 2) * q := by gcongr
      _ = 2 * k ^ 3 * q ^ 3 := by ring
      _ ≤ _ := by gcongr
  have h3 : k / √p ≤ k / q := by
    gcongr
    exact Real.le_sqrt_of_sq_le hp
  calc _ ≤ k * (4 / 3 * k / q) + 2 * k ^ 3 / q + k / q := by gcongr
    _ = (4 / 3 * k ^ 2 + 2 * k ^ 3 + k) / q := by ring
    _ ≤ _ := by
      gcongr
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k) (by linarith : 0 ≤ k - 2),
        mul_nonneg (sq_nonneg k) (by linarith : 0 ≤ k - 2)]

omit [DecidableEq V] in
/-- **The mean norm of a sample is close to the norm of the kernel.** -/
theorem abs_integral_arrayCutNorm_sub_le (hk : 1 < k) [Nonempty V]
    {K : (LowerFace (Fin k) k → I) → ℝ} (hKm : Measurable K) (hK : ∀ y, |K y| ≤ 1) :
    |(∫ x : LowerFace V k → I, arrayCutNorm (sampleArray K x)) - vertexCutNorm K| ≤
      3 * k ^ 3 / (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) := by
  classical
  rw [← sqrt_sqrt_eq_rpow (Nat.cast_nonneg _)]
  have hl1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hl : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.2 hl1
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs1 : 1 ≤ √(Fintype.card V : ℝ) := Real.one_le_sqrt.2 hl
  have hlow := vertexCutNorm_le_integral_arrayCutNorm_add (V := V) hk hKm hK
  set p := ⌈√(Fintype.card V : ℝ)⌉₊
  have hp0 : 0 < p := Nat.ceil_pos.2 (one_pos.trans_le hs1)
  have hpV : p ≤ Fintype.card V ^ (k - 1) :=
    (Nat.ceil_le.2 (Real.sqrt_le_self_iff.2 (Or.inr hl))).trans
      (Nat.le_self_pow (Nat.sub_ne_zero_of_lt hk) _)
  have hup := integral_iSup_boxSum_sampleArray_le (V := V) hKm hK hp0 hpV
  have herr := error_le (p := p) hk2 hl (Nat.le_ceil _)
    ((Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (by linarith))
  set l : ℝ := ((Fintype.card V : ℕ) : ℝ)
  have hl0 : 0 < l := one_pos.trans_le hl
  have hpow : l ^ k = l * l ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk.le]
  have hsqrt : √(2 * (l * (k * l ^ (k - 1)) ^ 2) * Real.log (2 ^ (k * p + 1))) =
      l ^ k * (k * √(2 * (k * p + 1) * Real.log 2 / l)) := by
    have h1 : ∀ X, l ^ k * (k * √X) = √((l ^ k * k) ^ 2 * X) := fun X => by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_assoc]
    rw [h1, Real.log_pow, hpow]
    congr 1
    push_cast
    field_simp
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · refine le_trans ?_ herr
    simp only [arrayCutNorm]
    rw [integral_div, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    refine hup.trans_eq ?_
    rw [hsqrt, hpow]
    field_simp
    ring
  · have h1 : (k : ℝ) ^ 2 / l ≤ 3 * k ^ 3 / √√l := by
      have h2 : √√l ≤ l := (Real.sqrt_le_self_iff.2 (Or.inr hs1)).trans
        (Real.sqrt_le_self_iff.2 (Or.inr hl))
      calc (k : ℝ) ^ 2 / l ≤ k ^ 2 / √√l := by gcongr
        _ ≤ _ := by
          gcongr
          nlinarith [sq_nonneg (k : ℝ)]
    linarith

omit [DecidableEq V] in
/-- The variables of the faces that contain `w` change the norm of a sample by at most `2k / l`. -/
theorem abs_arrayCutNorm_sampleArray_sub_le {K : (LowerFace (Fin k) k → I) → ℝ}
    (hK : ∀ y, |K y| ≤ 1) (hk : 0 < k) (w : V) {x x' : LowerFace V k → I}
    (h : ∀ t : LowerFace V k, w ∉ t.val → x t = x' t) :
    |arrayCutNorm (sampleArray K x) - arrayCutNorm (sampleArray K x')| ≤
      2 * k / Fintype.card V := by
  classical
  have hl : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨w⟩
  have hbox : ∀ {x x' : LowerFace V k → I}, (∀ t : LowerFace V k, w ∉ t.val → x t = x' t) →
      ⨆ S, |boxSum (sampleArray K x) S| ≤ (⨆ S, |boxSum (sampleArray K x') S|) +
        2 * k * Fintype.card V ^ (k - 1) := by
    intro x x' h
    refine ciSup_le fun S => ?_
    have h1 : |boxSum (sampleArray K x) S - boxSum (sampleArray K x') S| ≤
        2 * k * Fintype.card V ^ (k - 1) := by
      unfold boxSum
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => abs_nonneg _).trans ?_)
      calc ∑ v : Fin k → V, |sampleArray K x v - sampleArray K x' v|
          ≤ ∑ v : Fin k → V, if ∃ i, v i ∈ ({w} : Finset V) then (2 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun v _ => ?_
            split_ifs with hv
            · exact (abs_sub _ _).trans (by
                linarith [abs_sampleArray_le hK x v, abs_sampleArray_le hK x' v])
            · rw [sampleArray_congr K fun t ht => h t fun hwt => hv ?_, sub_self, abs_zero]
              obtain ⟨i, hi⟩ := ht w hwt
              exact ⟨i, Finset.mem_singleton.2 hi⟩
        _ = 2 * #{v : Fin k → V | ∃ i, v i ∈ ({w} : Finset V)} := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ 2 * (k * (#({w} : Finset V) * Fintype.card V ^ (k - 1)) : ℕ) := by
            gcongr
            exact card_filter_exists_mem_le _
        _ = _ := by
            push_cast [Finset.card_singleton]
            ring
    have h2 := abs_sub_abs_le_abs_sub (boxSum (sampleArray K x) S) (boxSum (sampleArray K x') S)
    linarith [abs_boxSum_le_iSup (sampleArray K x') S]
  have h1 := hbox h
  have h2 := hbox fun t ht => (h t ht).symm
  unfold arrayCutNorm
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hl k), div_le_div_iff₀ (pow_pos hl k) hl]
  have hpow : (Fintype.card V : ℝ) ^ k = Fintype.card V ^ (k - 1) * Fintype.card V := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hpow, ← mul_assoc]
  gcongr
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

omit [DecidableEq V] in
/-- **Concentration of the norm of a sample.** -/
theorem measureReal_abs_arrayCutNorm_sub_integral_ge_le (hk : 0 < k)
    {K : (LowerFace (Fin k) k → I) → ℝ} (hKm : Measurable K) (hK : ∀ y, |K y| ≤ 1) {ε : ℝ}
    (hε : 0 ≤ ε) :
    volume.real {x : LowerFace V k → I | ε ≤ |arrayCutNorm (sampleArray K x) -
      ∫ x : LowerFace V k → I, arrayCutNorm (sampleArray K x)|} ≤
      2 * Real.exp (-ε ^ 2 * Fintype.card V / (2 * k ^ 2)) := by
  classical
  let D (y : V → LowerFace V k → I) : LowerFace V k → I := fun t => y (faceOwner ∅ t) t
  have hD : MeasurePreserving D := measurePreserving_diagonal _
  let f (x : LowerFace V k → I) : ℝ := arrayCutNorm (sampleArray K x)
  have hf : Measurable f := (measurable_iSup_boxSum_sampleArray hKm).div_const _
  have hindep : iIndepFun (fun (v : V) (y : V → LowerFace V k → I) => y v) volume :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have key := hindep.measureReal_abs_sub_integral_ge_le_of_bounded_differences
    (fun v => (measurable_pi_apply v).aemeasurable) (fun y => f (D y)) (hf.comp hD.measurable)
    (fun _ => (2 * k / Fintype.card V : ℝ≥0)) (fun w y y' h =>
      (abs_arrayCutNorm_sampleArray_sub_le hK hk w fun t ht =>
        congrFun (h _ fun h' => ht (h' ▸ faceOwner_mem ∅ t)) t).trans_eq (by simp)) hε
  have hmean : ∫ y, f (D y) = ∫ x, f x := by
    rw [← hD.map_eq, integral_map hD.measurable.aemeasurable hf.aestronglyMeasurable]
  rw [hmean] at key
  have hset : MeasurableSet {x | ε ≤ |f x - ∫ x, f x|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hf.sub_const _))
  rw [← hD.measureReal_preimage hset.nullMeasurableSet]
  refine key.trans_eq ?_
  congr 2
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · simp [h0]
  · have : (0 : ℝ) < Fintype.card V := by exact_mod_cast h0
    field_simp

omit [DecidableEq V] in
/-- **The norm of a sample is close to the norm of the kernel**, with high probability. -/
theorem measureReal_abs_arrayCutNorm_sub_ge_le (hk : 1 < k) [Nonempty V]
    {K : (LowerFace (Fin k) k → I) → ℝ} (hKm : Measurable K) (hK : ∀ y, |K y| ≤ 1) {ε : ℝ}
    (hε : 0 ≤ ε) :
    volume.real {x : LowerFace V k → I | 3 * k ^ 3 / (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) + ε ≤
      |arrayCutNorm (sampleArray K x) - vertexCutNorm K|} ≤
      2 * Real.exp (-ε ^ 2 * Fintype.card V / (2 * k ^ 2)) := by
  classical
  refine (measureReal_mono fun x hx => ?_).trans
    (measureReal_abs_arrayCutNorm_sub_integral_ge_le (V := V) (one_pos.trans hk) hKm hK hε)
  have h1 := abs_integral_arrayCutNorm_sub_le (V := V) hk hKm hK
  have h2 := abs_sub_le (arrayCutNorm (sampleArray K x))
    (∫ x : LowerFace V k → I, arrayCutNorm (sampleArray K x)) (vertexCutNorm K)
  simp only [Set.mem_ofPred_eq] at hx ⊢
  linarith

end Norm

end HypergraphLimits
