/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Arr.Abstract.Indep
import LeanPool.FPPFluctuations.Arr.Composable
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Independence of limit arrays on consecutive time intervals

On intervals with a positive gap, independence first passes to the short-pair
arrays. Countably many of their evaluations reconstruct the longer pairs via infima over
rational chains. Affine shortening opens a gap at shared endpoints, and
convergence in probability removes the shortening.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal

namespace FPPFluctuations.Arr

private def arrMeshSize (δ : ℚ) (p : TimePair) : ℕ := ⌊p.dur / δ⌋₊

private def arrMesh (δ : ℚ) (p : TimePair) (i : Fin (arrMeshSize δ p + 2)) : ℚ :=
  p.u + ((i : ℕ) : ℚ) * (p.dur / (arrMeshSize δ p + 1 : ℚ))

private theorem arrMesh_mono (δ : ℚ) (p : TimePair) : StrictMono (arrMesh δ p) := by
  intro i j hij
  have hn : (0 : ℚ) < (arrMeshSize δ p : ℚ) + 1 := by positivity
  have hh : ((i : ℕ) : ℚ) < ((j : ℕ) : ℚ) := Nat.cast_lt.mpr hij
  unfold arrMesh
  exact add_lt_add_right (mul_lt_mul_of_pos_right hh (div_pos p.dur_pos hn)) _

private theorem arrMesh_zero (δ : ℚ) (p : TimePair) : arrMesh δ p 0 = p.u := by
  simp [arrMesh]

private theorem arrMesh_last (δ : ℚ) (p : TimePair) :
    arrMesh δ p (Fin.last (arrMeshSize δ p + 1)) = p.v := by
  have hn : (arrMeshSize δ p + 1 : ℚ) ≠ 0 := by positivity
  simp only [arrMesh, Fin.val_last, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_comm
    (arrMeshSize δ p + 1 : ℚ) p.dur, mul_div_cancel_right₀ _ hn]
  change p.u + (p.v - p.u) = p.v
  ring

private def arrShortPairs (a b δ : ℚ) : Set TimePair := {p | p ∈ pairsIn a b ∧ p.dur ≤ δ}

private def arrMeshStep (δ : ℚ) (p : TimePair) (i : Fin (arrMeshSize δ p + 1)) : TimePair :=
  pair (arrMesh δ p i.castSucc) (arrMesh δ p i.succ)
    (arrMesh_mono δ p i.castSucc_lt_succ)

private theorem arrMeshStep_mem {a b δ : ℚ} (hδ : 0 < δ) (p : pairsIn a b)
    (i : Fin (arrMeshSize δ p + 1)) : arrMeshStep δ p i ∈ arrShortPairs a b δ := by
  have hu : a ≤ (p : TimePair).u := p.property.1
  have hv : (p : TimePair).v ≤ b := p.property.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact hu.trans ((arrMesh_zero δ p) ▸ (arrMesh_mono δ p).monotone (Fin.zero_le i.castSucc))
  · exact ((arrMesh_last δ p) ▸ (arrMesh_mono δ p).monotone (Fin.le_last i.succ)).trans hv
  · have hs : (arrMeshStep δ p i).dur = (p : TimePair).dur / (arrMeshSize δ p + 1 : ℚ) := by
      change arrMesh δ p i.succ - arrMesh δ p i.castSucc = _
      simp only [arrMesh, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hs, div_le_iff₀ (by positivity : 0 < (arrMeshSize δ p + 1 : ℚ)), mul_comm]
    exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _) |>.le

private def arrFixedEnds {m : ℕ} (x y : ℝ) (z : Fin (m + 2) → ℝ) (i : Fin (m + 2)) : ℝ :=
  if i = 0 then x else if i = Fin.last (m + 1) then y else z i

private theorem arrFixedEnds_left {m : ℕ} (x y : ℝ) (z : Fin (m + 2) → ℝ) :
    arrFixedEnds x y z 0 = x := ite_eq_left rfl

private theorem arrFixedEnds_right {m : ℕ} (x y : ℝ) (z : Fin (m + 2) → ℝ) :
    arrFixedEnds x y z (Fin.last (m + 1)) = y := by
  have hlast : (0 : Fin (m + 2)) < Fin.last (m + 1) := Fin.last_pos
  rw [arrFixedEnds, ite_eq_right hlast.ne', ite_eq_left rfl]

private theorem arrFixedEnds_eq_of_endpoints {m : ℕ} {x y : ℝ} {z : Fin (m + 2) → ℝ}
    (hx : z 0 = x) (hy : z (Fin.last (m + 1)) = y) : arrFixedEnds x y z = z := by
  funext i
  by_cases hi : i = 0
  · subst i
    exact (arrFixedEnds_left x y z).trans hx.symm
  by_cases hi' : i = Fin.last (m + 1)
  · subst i
    exact (arrFixedEnds_right x y z).trans hy.symm
  exact (ite_eq_right hi).trans (ite_eq_right hi')

private theorem arr_continuous_fixed_ends_eval {m : ℕ} (x y : ℝ) (i : Fin (m + 2)) :
    Continuous fun z : Fin (m + 2) → ℝ => arrFixedEnds x y z i := by
  unfold arrFixedEnds
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · exact continuous_apply i

private theorem arr_eq_ciInf_rational_chains {m : ℕ} {ζ : FieldArray} (hζ : IsComposable ζ)
    (t : Fin (m + 2) → ℚ) (ht : StrictMono t) (x y : ℝ) :
    ζ (pair (t 0) (t (Fin.last (m + 1))) (ht Fin.last_pos)) (x, y) =
      ⨅ r : Fin (m + 2) → ℚ, ∑ i : Fin (m + 1),
        ζ (pair (t i.castSucc) (t i.succ) (ht i.castSucc_lt_succ))
          (arrFixedEnds x y (fun j => (r j : ℝ)) i.castSucc,
           arrFixedEnds x y (fun j => (r j : ℝ)) i.succ) := by
  let c := ζ (pair (t 0) (t (Fin.last (m + 1))) (ht Fin.last_pos)) (x, y)
  let f (z : Fin (m + 2) → ℝ) := ∑ i : Fin (m + 1),
      ζ (pair (t i.castSucc) (t i.succ) (ht i.castSucc_lt_succ))
        (arrFixedEnds x y z i.castSucc, arrFixedEnds x y z i.succ)
  let e (r : Fin (m + 2) → ℚ) (i : Fin (m + 2)) := (r i : ℝ)
  have he : DenseRange e := DenseRange.piMap fun _ => Rat.denseRange_cast
  have hf : Continuous f := continuous_finsetSum _ fun i _ =>
    (ζ _).continuous.comp ((arr_continuous_fixed_ends_eval x y i.castSucc).prodMk
      (arr_continuous_fixed_ends_eval x y i.succ))
  have hl (z) : c ≤ f z :=
    (hζ.iter m t ht x y).1 _ (arrFixedEnds_left x y z) (arrFixedEnds_right x y z)
  have hb : BddBelow (range fun r => f (e r)) := ⟨c, by rintro _ ⟨r, rfl⟩; exact hl (e r)⟩
  change c = ⨅ r, f (e r)
  apply le_antisymm (le_ciInf fun r => hl (e r))
  obtain ⟨z, hx, hy, hz⟩ := (hζ.iter m t ht x y).2
  -- Extend the lower bound on rational chains to all real chains by continuity.
  have hclosed : IsClosed {z | (⨅ r, f (e r)) ≤ f z} := isClosed_le continuous_const hf
  have hsub : range e ⊆ {z | (⨅ r, f (e r)) ≤ f z} := by
    rintro _ ⟨r, rfl⟩
    exact ciInf_le hb r
  have hineq := closure_minimal hsub hclosed (he z)
  change (⨅ r, f (e r)) ≤ f z at hineq
  dsimp only [f] at hineq
  rw [arrFixedEnds_eq_of_endpoints hx hy, ← hz] at hineq
  exact hineq

private noncomputable def arrRecoverEval {a b δ : ℚ} (hδ : 0 < δ) (p : pairsIn a b)
    (x y : ℝ) (A : arrShortPairs a b δ → FieldMap) : ℝ :=
  ⨅ r : Fin (arrMeshSize δ p + 2) → ℚ, ∑ i : Fin (arrMeshSize δ p + 1),
    A ⟨arrMeshStep δ p i, arrMeshStep_mem hδ p i⟩
      (arrFixedEnds x y (fun j => (r j : ℝ)) i.castSucc,
       arrFixedEnds x y (fun j => (r j : ℝ)) i.succ)

private theorem arr_measurable_recover_eval {a b δ : ℚ} (hδ : 0 < δ) (p : pairsIn a b) (x y : ℝ) :
    Measurable (arrRecoverEval hδ p x y) :=
  Measurable.iInf fun _ => Finset.measurable_sum _ fun _ _ =>
    (continuous_eval_const _).measurable.comp (measurable_pi_apply _)

private theorem arr_recover_eval_eq {a b δ : ℚ} (hδ : 0 < δ) (p : pairsIn a b) (x y : ℝ)
    {ζ : FieldArray} (hζ : IsComposable ζ) :
    arrRecoverEval hδ p x y (fun q => ζ q) = ζ p (x, y) := by
  have he : pair (arrMesh δ p 0) (arrMesh δ p (Fin.last (arrMeshSize δ p + 1)))
      (arrMesh_mono δ p Fin.last_pos) = (p : TimePair) := by
    apply Subtype.ext
    apply Prod.ext
    · exact arrMesh_zero δ p
    · exact arrMesh_last δ p
  simpa only [he, arrRecoverEval, arrMeshStep] using (arr_eq_ciInf_rational_chains hζ (arrMesh δ p)
    (arrMesh_mono δ p) x y).symm

private theorem arr_exists_eval_bound {n : ℕ} {S : Fin n → Set TimePair}
    (F : ∀ i, Finset (S i × (ℚ × ℚ))) :
    ∃ B : ℝ, ∀ i (z : F i), |(z.val.2.1 : ℝ)| ≤ B ∧ |(z.val.2.2 : ℝ)| ≤ B := by
  let f (z : Σ i, F i) := max |(z.2.val.2.1 : ℝ)| |(z.2.val.2.2 : ℝ)|
  obtain ⟨B, hB⟩ := (Set.finite_range f).bddAbove
  exact ⟨B, fun i z => ⟨(le_max_left _ _).trans (hB ⟨⟨i, z⟩, rfl⟩),
    (le_max_right _ _).trans (hB ⟨⟨i, z⟩, rfl⟩)⟩⟩

private theorem arr_indep_after_gaps {ν : ℕ → ProbabilityMeasure FieldArray}
    {μ : ProbabilityMeasure FieldArray} (hν : Tendsto ν atTop (𝓝 μ))
    (hcomp : ∀ᵐ ζ ∂(μ : Measure FieldArray), IsComposable ζ)
    {n : ℕ} (a b : Fin n → ℚ) {g δ : ℚ} (hδ : 0 < δ)
    (hgap : ∀ i j, i ≠ j → b i + g ≤ a j ∨ b j + g ≤ a i)
    (hshort : ∀ (N : ℝ) (n : ℕ) (S : Fin n → Finset (TimePair × (ℝ × ℝ))),
      (∀ i, ∀ q ∈ S i, q.1.dur ≤ δ ∧ |q.2.1| ≤ N ∧ |q.2.2| ≤ N) →
      (∀ i j, i ≠ j → ∀ q ∈ S i, ∀ q' ∈ S j, q.1.v + g ≤ q'.1.u ∨ q'.1.v + g ≤ q.1.u) →
      ∀ᶠ k in atTop, iIndepFun (fun i (ζ : FieldArray) (q : S i) =>
        ζ (q : TimePair × (ℝ × ℝ)).1 (q : TimePair × (ℝ × ℝ)).2) (ν k : Measure FieldArray)) :
    iIndepFun (fun i ζ => restrictIn (a i) (b i) ζ) (μ : Measure FieldArray) := by
  classical
  let S (i : Fin n) := arrShortPairs (a i) (b i) δ
  have hi : iIndepFun (fun i (ζ : FieldArray) (p : S i) => ζ p) (μ : Measure FieldArray) := by
    apply iIndepFun_restrict_of_finite (μ : Measure FieldArray) S
    intro F
    obtain ⟨B, hB⟩ := arr_exists_eval_bound F
    let e (i : Fin n) (z : S i × (ℚ × ℚ)) : TimePair × (ℝ × ℝ) :=
      (z.1, (z.2.1, z.2.2))
    let T (i : Fin n) := (F i).image (e i)
    let intoT (i : Fin n) (z : F i) : T i := ⟨e i z, Finset.mem_image_of_mem _ z.property⟩
    have hT₁ (i) (z) (hz : z ∈ T i) : z.1.dur ≤ δ ∧ |z.2.1| ≤ B ∧ |z.2.2| ≤ B := by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨w.1.property.2, hB i ⟨w, hw⟩⟩
    have hT₂ (i) (j) (hij : i ≠ j) (z) (hz : z ∈ T i) (w) (hw : w ∈ T j) :
        z.1.v + g ≤ w.1.u ∨ w.1.v + g ≤ z.1.u := by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
      rcases hgap i j hij with h | h
      · exact Or.inl (((add_le_add_left u.1.property.1.2 g).trans h).trans v.1.property.1.1)
      · exact Or.inr (((add_le_add_left v.1.property.1.2 g).trans h).trans u.1.property.1.1)
    let eval (i : Fin n) (ζ : FieldArray) (z : T i) := ζ z.val.1 z.val.2
    have hc (i : Fin n) : Continuous (eval i) := continuous_pi fun z =>
      (continuous_eval_const z.val.2).comp (continuous_apply z.val.1)
    have hpre : ∀ᶠ k in atTop, iIndepFun eval (ν k : Measure FieldArray) :=
      hshort B n T hT₁ hT₂
    have hlim : iIndepFun eval (μ : Measure FieldArray) :=
      iIndepFun_of_tendsto (E := fun i => T i → ℝ) (f := eval) hc hν hpre
    exact hlim.comp (fun i (u : T i → ℝ) z => u (intoT i z))
      (fun i => measurable_pi_iff.mpr fun z => measurable_pi_apply (intoT i z))
  apply iIndepFun_restrict_of_finite (μ : Measure FieldArray) (fun i => pairsIn (a i) (b i))
  intro F
  let recover (i : Fin n) (A : S i → FieldMap) (z : F i) : ℝ :=
    arrRecoverEval hδ z.val.1 z.val.2.1 z.val.2.2 A
  have hr : ∀ i, Measurable (recover i) := fun i =>
    measurable_pi_iff.mpr fun z => arr_measurable_recover_eval hδ z.val.1 z.val.2.1 z.val.2.2
  refine (hi.comp recover hr).congr fun i => ?_
  filter_upwards [hcomp] with ζ hζ
  funext z
  exact arr_recover_eval_eq hδ z.val.1 z.val.2.1 z.val.2.2 hζ

private theorem arr_eval_vec_tendstoInMeasure {μ : Measure FieldArray}
    {I : Type*} [Fintype I] {f : ℕ → FieldArray → I → ℝ} {g : FieldArray → I → ℝ}
    (h : ∀ i, TendstoInMeasure μ (fun k ζ => f k ζ i) atTop (fun ζ => g ζ i)) :
    TendstoInMeasure μ f atTop g := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  have hsum : Tendsto (fun k => ∑ i, μ {ζ | ε ≤ dist (f k ζ i) (g ζ i)}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => tendstoInMeasure_iff_dist.mp (h i) ε hε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
  intro k
  calc
    _ ≤ μ (⋃ i, {ζ | ε ≤ dist (f k ζ i) (g ζ i)}) := by
      apply measure_mono
      intro ζ hζ
      simp only [mem_iUnion, mem_ofPred_eq]
      by_contra! hsmall
      exact (not_lt_of_ge hζ) ((dist_pi_lt_iff hε).mpr hsmall)
    _ ≤ _ := by
      simpa only [tsum_fintype] using
        (measure_iUnion_le (μ := μ) fun i => {ζ | ε ≤ dist (f k ζ i) (g ζ i)})

private def arrShrinkWeight (k : ℕ) : ℚ := ((k : ℚ) + 3)⁻¹

private theorem arrShrinkWeight_pos (k : ℕ) : 0 < arrShrinkWeight k := by
  unfold arrShrinkWeight
  positivity

private theorem arrShrinkWeight_lt_half (k : ℕ) : arrShrinkWeight k < 1 / 2 := by
  unfold arrShrinkWeight
  rw [inv_eq_one_div, one_div_lt_one_div (by positivity) (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℚ) k]

private def arrShrinkTime (a b : ℚ) (k : ℕ) (u : ℚ) : ℚ :=
  a + (b - a) * arrShrinkWeight k + (1 - 2 * arrShrinkWeight k) * (u - a)

private theorem arrShrinkTime_mono (a b : ℚ) (k : ℕ) : StrictMono (arrShrinkTime a b k) := by
  have hp : 0 < 1 - 2 * arrShrinkWeight k := by linarith only [arrShrinkWeight_lt_half k]
  intro u v huv
  have h := mul_lt_mul_of_pos_left (sub_lt_sub_right huv a) hp
  unfold arrShrinkTime
  linarith only [h]

private theorem arrShrinkTime_tendsto (a b u : ℚ) :
    Tendsto (fun k => (arrShrinkTime a b k u : ℝ)) atTop (𝓝 (u : ℝ)) := by
  have htop : Tendsto (fun k : ℕ => (k : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hw : Tendsto (fun k => (arrShrinkWeight k : ℝ)) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp htop).congr
    intro k
    change ((k : ℝ) + 3)⁻¹ = (arrShrinkWeight k : ℝ)
    rw [arrShrinkWeight, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat]
  have he (k : ℕ) : (arrShrinkTime a b k u : ℝ) =
      (u : ℝ) + ((b : ℝ) + (a : ℝ) - 2 * (u : ℝ)) * (arrShrinkWeight k : ℝ) := by
    push_cast [arrShrinkTime]
    ring
  simpa only [← he, mul_zero, add_zero] using
    (tendsto_const_nhds (x := (u : ℝ))).add (hw.const_mul ((b : ℝ) + (a : ℝ) - 2 * (u : ℝ)))

private def arrShrinkPair (a b : ℚ) (k : ℕ) (p : TimePair) : TimePair :=
  pair (arrShrinkTime a b k p.u) (arrShrinkTime a b k p.v) (arrShrinkTime_mono a b k p.u_lt_v)

private theorem arrShrinkPair_mem {a b : ℚ} (k : ℕ) (p : pairsIn a b) :
    arrShrinkPair a b k p ∈ pairsIn (a + (b - a) * arrShrinkWeight k)
      (b - (b - a) * arrShrinkWeight k) := by
  have hu := (arrShrinkTime_mono a b k).monotone (show a ≤ (p : TimePair).u from p.property.1)
  have hv := (arrShrinkTime_mono a b k).monotone (show (p : TimePair).v ≤ b from p.property.2)
  have ha : arrShrinkTime a b k a = a + (b - a) * arrShrinkWeight k := by
    simp only [arrShrinkTime, sub_self, mul_zero, add_zero]
  have hb : arrShrinkTime a b k b = b - (b - a) * arrShrinkWeight k := by
    unfold arrShrinkTime
    ring
  exact ⟨ha ▸ hu, hb ▸ hv⟩

private theorem arr_exists_pos_le_durations {n : ℕ} (t : Fin (n + 1) → ℚ) (ht : StrictMono t) :
    ∃ d : ℚ, 0 < d ∧ ∀ i : Fin n, d ≤ t i.succ - t i.castSucc := by
  classical
  let D := insert (1 : ℚ) (Finset.univ.image fun i : Fin n => t i.succ - t i.castSucc)
  have hD : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨D.min' hD, ?_, fun i => Finset.min'_le _ _ ?_⟩
  · have hm := Finset.min'_mem D hD
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact hm ▸ one_pos
    · obtain ⟨i, _, he⟩ := Finset.mem_image.mp hm
      exact he ▸ sub_pos.mpr (ht i.castSucc_lt_succ)
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- Independence of the sub-arrays of consecutive intervals in the limit (l.286): finite families of
short steps with positive gaps are eventually independent (`hshort`, from locality), composition
rebuilds the long pairs (`hcomp`), and time continuity in probability closes the gaps (`htime`). -/
theorem iIndepFun_restrictIn_of_tendsto {ν : ℕ → ProbabilityMeasure FieldArray}
    {μ : ProbabilityMeasure FieldArray} (hν : Tendsto ν atTop (𝓝 μ))
    (hshort : ∀ g : ℚ, 0 < g → ∃ δ : ℚ, 0 < δ ∧ ∀ (N : ℝ) (n : ℕ)
      (S : Fin n → Finset (TimePair × (ℝ × ℝ))),
      (∀ i, ∀ q ∈ S i, q.1.dur ≤ δ ∧ |q.2.1| ≤ N ∧ |q.2.2| ≤ N) →
      (∀ i j, i ≠ j → ∀ q ∈ S i, ∀ q' ∈ S j, q.1.v + g ≤ q'.1.u ∨ q'.1.v + g ≤ q.1.u) →
      ∀ᶠ k in atTop, iIndepFun (fun i (ζ : FieldArray) (q : S i) =>
        ζ (q : TimePair × (ℝ × ℝ)).1 (q : TimePair × (ℝ × ℝ)).2) (ν k : Measure FieldArray))
    (hcomp : ∀ᵐ ζ ∂(μ : Measure FieldArray), IsComposable ζ)
    (htime : ∀ (p : TimePair) (x y : ℝ) (q : ℕ → TimePair),
      Tendsto (fun k => ((q k).u : ℝ)) atTop (𝓝 (p.u : ℝ)) →
      Tendsto (fun k => ((q k).v : ℝ)) atTop (𝓝 (p.v : ℝ)) →
      TendstoInMeasure (μ : Measure FieldArray) (fun k (ζ : FieldArray) => ζ (q k) (x, y)) atTop
        (fun ζ => ζ p (x, y)))
    (n : ℕ) (t : Fin (n + 1) → ℚ) (ht : StrictMono t) :
    iIndepFun (fun (i : Fin n) (ζ : FieldArray) => restrictIn (t i.castSucc) (t i.succ) ζ)
      (μ : Measure FieldArray) := by
  classical
  let a (i : Fin n) := t i.castSucc
  let b (i : Fin n) := t i.succ
  let S (i : Fin n) := pairsIn (a i) (b i)
  apply iIndepFun_restrict_of_finite (μ : Measure FieldArray) S
  intro F
  obtain ⟨d, hd, hdur⟩ := arr_exists_pos_le_durations t ht
  let f (k : ℕ) (i : Fin n) (ζ : FieldArray) (z : F i) :=
    ζ (arrShrinkPair (a i) (b i) k z.val.1) (z.val.2.1, z.val.2.2)
  let g (i : Fin n) (ζ : FieldArray) (z : F i) := ζ z.val.1 (z.val.2.1, z.val.2.2)
  have hmeas (p : TimePair) (xy : ℝ × ℝ) : Measurable fun ζ : FieldArray => ζ p xy :=
    ((continuous_eval_const xy).comp (continuous_apply p)).measurable
  apply iIndepFun_of_tendstoInMeasure (μ : Measure FieldArray) (f := f) (g := g)
  · exact fun k i => (measurable_pi_iff.mpr fun z => hmeas _ _).aemeasurable
  · exact fun i => (measurable_pi_iff.mpr fun z => hmeas _ _).aemeasurable
  · intro i
    apply arr_eval_vec_tendstoInMeasure
    intro z
    exact htime z.val.1 z.val.2.1 z.val.2.2 (fun k => arrShrinkPair (a i) (b i) k z.val.1)
      (arrShrinkTime_tendsto _ _ _) (arrShrinkTime_tendsto _ _ _)
  · intro k
    let w := arrShrinkWeight k
    let a' (i : Fin n) := a i + (b i - a i) * w
    let b' (i : Fin n) := b i - (b i - a i) * w
    have hw : 0 < w := arrShrinkWeight_pos k
    obtain ⟨δ, hδ, hshort'⟩ := hshort (d * w) (mul_pos hd hw)
    have horder (i j : Fin n) (hij : i < j) : b' i + d * w ≤ a' j := by
      have hbij : b i ≤ a j := ht.monotone (show i.succ ≤ j.castSucc from by
        change i.val + 1 ≤ j.val
        exact hij)
      have hd' := mul_le_mul_of_nonneg_right (hdur i) hw.le
      have hj' : 0 ≤ (b j - a j) * w := mul_nonneg ((hd.le).trans (hdur j)) hw.le
      dsimp only [a', b', a, b] at *
      linarith only [hbij, hd', hj']
    have hind := arr_indep_after_gaps hν hcomp a' b' hδ
      (fun i j hij => (lt_or_gt_of_ne hij).imp (horder i j) (horder j i)) hshort'
    let read (i : Fin n) (A : pairsIn (a' i) (b' i) → FieldMap) (z : F i) : ℝ :=
      A ⟨arrShrinkPair (a i) (b i) k z.val.1, arrShrinkPair_mem k z.val.1⟩ (z.val.2.1, z.val.2.2)
    exact hind.comp read fun i =>
      measurable_pi_iff.mpr fun z => (continuous_eval_const _).measurable.comp (measurable_pi_apply
      _)

end FPPFluctuations.Arr
