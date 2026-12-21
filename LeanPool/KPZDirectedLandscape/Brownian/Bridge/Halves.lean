/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Bridge.Standardization
public import Mathlib.Probability.BrownianMotion.Basic

import LeanPool.KPZDirectedLandscape.Brownian.Fdd.GridLaw
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Probability.Independence.Process.Basic

/-! Equivalence of the real-line increment law and independent standardized Brownian rays. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

private theorem measurable_half (d : ℝ≥0) (m : ℝ) (time : ℝ≥0 → ℝ) (t : ℝ≥0) :
    Measurable (standardizedHalf d m time t) :=
  ((ContinuousMap.measurable_eval (time t)).sub_const _).const_mul _

private theorem sqrt_diffusion_pos {d : ℝ≥0} (hd : 0 < d) :
    0 < Real.sqrt (d : ℝ) :=
  Real.sqrt_pos.2 (by exact_mod_cast hd)

private theorem sqrt_diffusion_sq (d : ℝ≥0) :
    (NNReal.mk (Real.sqrt (d : ℝ) ^ 2) (sq_nonneg _) : ℝ≥0) = d :=
  NNReal.eq (Real.sq_sqrt d.coe_nonneg)

private theorem half_point_law {d : ℝ≥0} (hd : 0 < d) {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W) (time : ℝ≥0 → ℝ) (t : ℝ≥0)
    (ht : |time t| = (t : ℝ)) :
    HasLaw (standardizedHalf d m time t) (gaussianReal 0 t) (W : Measure C(ℝ, ℝ)) := by
  have h := hasLaw_increment hW 0 (time t)
  rw [sub_zero, ht, Real.toNNReal_coe] at h
  have hc := gaussianReal_sub_const h (m * time t)
  rw [sub_self] at hc
  have hs := gaussianReal_div_const hc (Real.sqrt (d : ℝ))
  rw [zero_div, sqrt_diffusion_sq d, mul_div_cancel_left₀ _ (ne_of_gt hd)] at hs
  apply hs.congr
  filter_upwards [hW.1] with f hf
  simp [standardizedHalf, hf, div_eq_mul_inv, mul_comm]

private theorem disjoint_ordered_cells {n : ℕ} (u v : Fin n → ℝ)
    (h : ∀ i j, i < j → v i ≤ u j) :
    Pairwise fun i j => Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact Set.disjoint_left.2 fun _ hi hj => (hi.2.trans_le (h i j hlt)).not_gt hj.1
  · exact (Set.disjoint_left.2 fun _ hj hi => (hj.2.trans_le (h j i hlt)).not_gt hi.1).symm

private theorem half_independent_increments {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W) (time : ℝ≥0 → ℝ)
    (htime : Monotone time ∨ Antitone time) :
    HasIndepIncrements (standardizedHalf d m time) (W : Measure C(ℝ, ℝ)) := by
  intro n t ht
  let a (i : Fin n) := time (t i.castSucc)
  let b (i : Fin n) := time (t i.succ)
  have hstep (i : Fin n) : t i.castSucc ≤ t i.succ :=
    ht (by change i.val ≤ i.val + 1; omega)
  have hgap (i j : Fin n) (hij : i < j) : t i.succ ≤ t j.castSucc :=
    ht (by change i.val + 1 ≤ j.val; omega)
  rcases htime with hm | hm
  · have hi := iIndepFun_increments hW n a b (fun i => hm (hstep i))
      (disjoint_ordered_cells a b fun i j hij => hm (hgap i j hij))
    have hc := hi.comp (fun i z => (Real.sqrt (d : ℝ))⁻¹ * (z - m * (b i - a i)))
      (fun i => (measurable_id.sub_const (m * (b i - a i))).const_mul _)
    convert hc using 1
    ext i f
    dsimp [standardizedHalf, a, b]
    ring
  · have hdis : Pairwise fun i j => Disjoint (Ioo (b i) (a i)) (Ioo (b j) (a j)) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact Set.disjoint_left.2 fun _ hi hj => (hj.2.trans_le (hm (hgap i j hlt))).not_gt hi.1
      · exact Set.disjoint_left.2 fun _ hi hj => (hi.2.trans_le (hm (hgap j i hlt))).not_gt hj.1
    have hi := iIndepFun_increments hW n b a (fun i => hm (hstep i)) hdis
    have hc := hi.comp (fun i z => (Real.sqrt (d : ℝ))⁻¹ * (-z - m * (b i - a i)))
      (fun i => (measurable_neg.sub_const (m * (b i - a i))).const_mul _)
    convert hc using 1
    ext i f
    dsimp [standardizedHalf, a, b]
    ring

private theorem half_isBrownian {d : ℝ≥0} (hd : 0 < d) {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W) (time : ℝ≥0 → ℝ)
    (hc : Continuous time) (htime : Monotone time ∨ Antitone time)
    (ha : ∀ t, |time t| = (t : ℝ)) :
    IsBrownianReal (standardizedHalf d m time) (W : Measure C(ℝ, ℝ)) := by
  refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw
    (fun t => half_point_law hd hW time t (ha t)) (half_independent_increments hW time htime), ?_⟩
  exact ae_of_all _ fun f =>
    continuous_const.mul ((f.continuous.comp hc).sub (continuous_const.mul hc))

-- Transport a pair of finite readouts across equality of the enclosing grid laws.
private theorem grid_readouts_indep {Ω₁ Ω₂ E A B : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E]
    [MeasurableSpace A] [MeasurableSpace B]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    {U : Ω₁ → E} {V : Ω₂ → E} {g : E → A} {h : E → B}
    (hU : Measurable U) (hV : Measurable V) (hg : Measurable g) (hh : Measurable h)
    (hmap : P₁.map U = P₂.map V) (hi : IndepFun (g ∘ V) (h ∘ V) P₂) :
    IndepFun (g ∘ U) (h ∘ U) P₁ := by
  apply (indepFun_iff_map_prod_eq_prod_map_map (hg.comp hU).aemeasurable
    (hh.comp hU).aemeasurable).2
  have h₁ : P₁.map (g ∘ U) = P₂.map (g ∘ V) := by
    rw [← Measure.map_map hg hU, hmap, Measure.map_map hg hV]
  have h₂ : P₁.map (h ∘ U) = P₂.map (h ∘ V) := by
    rw [← Measure.map_map hh hU, hmap, Measure.map_map hh hV]
  change P₁.map ((fun x => (g x, h x)) ∘ U) = _
  rw [h₁, h₂, ← Measure.map_map (hg.prodMk hh) hU, hmap, Measure.map_map (hg.prodMk hh) hV]
  exact hi.map_prod_eq_prod_map_map (hg.comp hV).aemeasurable (hh.comp hV).aemeasurable

private noncomputable def fillCells {J : Finset ℝ} (S : Finset J)
    (w : S → ℝ) (x : J) : ℝ := by
  classical
  exact if hx : x ∈ S then w ⟨x, hx⟩ else 0

private theorem measurable_fillCells {J : Finset ℝ} (S : Finset J) :
    Measurable (fillCells S) := by
  classical
  apply Measurable.of_eval
  intro x
  unfold fillCells
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

private theorem gridHeights_fillCells {J : Finset ℝ} (S : Finset J)
    (m : ℝ) (w : J → ℝ) (x : J) (hx : ∀ y : J, 0 < (y : ℝ) * (x : ℝ) → y ∈ S) :
    gridHeights 0 m 0 J (fillCells S (fun y => w y)) x = gridHeights 0 m 0 J w x := by
  classical
  unfold gridHeights gridBrownian
  congr 2
  apply Finset.sum_congr rfl
  intro y _
  simp only [sub_zero]
  split_ifs with hy
  · simp [fillCells, hx y hy.1]
  · rfl

private theorem halves_independent {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W) :
    IndepFun (fun f t => standardizedHalf d m (fun u => (u : ℝ)) t f)
      (fun f t => standardizedHalf d m (fun u => -(u : ℝ)) t f) (W : Measure C(ℝ, ℝ)) := by
  classical
  apply IndepFun.process_indepFun_process (measurable_half d m _) (measurable_half d m _)
  intro I K
  let J := insert (0 : ℝ) ((I.image fun t : ℝ≥0 => (t : ℝ)) ∪ (K.image fun t : ℝ≥0 => -(t : ℝ)))
  let u (t : I) : J := ⟨t, Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ t.property))⟩
  let v (t : K) : J := ⟨-(t : ℝ), Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ t.property))⟩
  let S : Finset J := Finset.univ.filter fun x => 0 < (x : ℝ)
  let T : Finset J := Finset.univ.filter fun x => (x : ℝ) < 0
  let G := gridHeights 0 m 0 J
  let E (f : C(ℝ, ℝ)) (x : J) := f x
  let g (w : J → ℝ) (t : I) := (Real.sqrt (d : ℝ))⁻¹ * (w (u t) - m * (t : ℝ))
  let h (w : J → ℝ) (t : K) := (Real.sqrt (d : ℝ))⁻¹ * (w (v t) - m * (-(t : ℝ)))
  have hg : Measurable g := .of_eval fun t => ((measurable_pi_apply (u t)).sub_const _).const_mul _
  have hh : Measurable h := .of_eval fun t => ((measurable_pi_apply (v t)).sub_const _).const_mul _
  have hG := measurable_gridHeights 0 m 0 J
  let μ := gridGaussian d 0 J
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hi : iIndepFun (fun (x : J) (w : J → ℝ) => w x) μ :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hdis : Disjoint S T := Finset.disjoint_left.2 fun x hx hy =>
    (Finset.mem_filter.mp hy).2.not_gt (Finset.mem_filter.mp hx).2
  have hind := hi.indepFun_finset S T hdis (fun x => measurable_pi_apply x)
  have hc := hind.comp (hg.comp (hG.comp (measurable_fillCells S)))
    (hh.comp (hG.comp (measurable_fillCells T)))
  have hp (w : J → ℝ) (t : I) :
      G (fillCells S (fun x => w x)) (u t) = G w (u t) := by
    apply gridHeights_fillCells
    intro y hy
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact (mul_pos_iff.mp hy).resolve_right (fun h => t.val.coe_nonneg.not_gt h.2) |>.1
  have hn (w : J → ℝ) (t : K) :
      G (fillCells T (fun x => w x)) (v t) = G w (v t) := by
    apply gridHeights_fillCells
    intro y hy
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact (mul_pos_iff.mp hy).resolve_left (fun h => (neg_nonpos.mpr t.val.coe_nonneg).not_gt h.2)
      |>.1
  have hgh : IndepFun (g ∘ G) (h ∘ G) μ := by
    apply hc.congr
    · exact ae_of_all _ fun w => funext fun t => by
        change (Real.sqrt (d : ℝ))⁻¹ * (G (fillCells S (fun x => w x)) (u t) - m * _) = _
        rw [hp]
        rfl
    · exact ae_of_all _ fun w => funext fun t => by
        change (Real.sqrt (d : ℝ))⁻¹ * (G (fillCells T (fun x => w x)) (v t) - m * _) = _
        rw [hn]
        rfl
  change IndepFun (g ∘ E) (h ∘ E) (W : Measure C(ℝ, ℝ))
  exact grid_readouts_indep (.of_eval fun x => ContinuousMap.measurable_eval (x : ℝ)) hG hg hh
    ((is_two_sided_brownian_iff_gridLaw d m W).1 hW J) hgh

-- Interleave starts and ends of ordered intervals, so the even cells are the queried increments.
private theorem independent_ordered_increments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : HasIndepIncrements X P)
    {k : ℕ} (a b : Fin k → ℝ≥0) (hab : ∀ i, a i ≤ b i)
    (hgap : ∀ i j, i < j → b i ≤ a j) :
    iIndepFun (fun i ω => X (b i) ω - X (a i) ω) P := by
  classical
  let M := Finset.univ.sup b
  let t (j : ℕ) : ℝ≥0 :=
    if hj : j / 2 < k then
      if j % 2 = 0 then a ⟨j / 2, hj⟩ else b ⟨j / 2, hj⟩
    else M
  have ht : Monotone t := by
    apply monotone_nat_of_le_succ
    intro j
    by_cases hj : j / 2 < k
    · let i : Fin k := ⟨j / 2, hj⟩
      by_cases he : j % 2 = 0
      · have hdiv : (j + 1) / 2 = j / 2 := by omega
        have hodd : ¬ (j + 1) % 2 = 0 := by omega
        simpa only [t, hdiv, hj, dite_eq_left, he, ite_true, hodd, ite_false] using hab i
      · have hodd : (j + 1) % 2 = 0 := by omega
        by_cases hn : (j + 1) / 2 < k
        · let i' : Fin k := ⟨(j + 1) / 2, hn⟩
          have hlt : i < i' := by change j / 2 < (j + 1) / 2; omega
          simpa only [t, hj, hn, dite_eq_left, he, ite_false, hodd, ite_true] using hgap i i' hlt
        · simpa [t, hj, hn, he] using
            (Finset.le_sup (f := b) (Finset.mem_univ i))
    · have hn : ¬ (j + 1) / 2 < k := by omega
      simp [t, hj, hn]
  let e (i : Fin k) := 2 * i.val
  have he : Function.Injective e := by
    intro i j h
    apply Fin.ext
    dsimp [e] at h
    omega
  have ha (i : Fin k) : t (e i) = a i := by
    have hdiv : e i / 2 = i.val := by dsimp [e]; omega
    have hmod : e i % 2 = 0 := by dsimp [e]; omega
    simp only [t, hdiv, hmod, i.isLt, dite_eq_left, ite_true, Fin.eta]
  have hb (i : Fin k) : t (e i + 1) = b i := by
    have hdiv : (e i + 1) / 2 = i.val := by dsimp [e]; omega
    have hmod : ¬ (e i + 1) % 2 = 0 := by dsimp [e]; omega
    simp only [t, hdiv, hmod, i.isLt, dite_eq_left, ite_false, Fin.eta]
  simpa only [ha, hb] using (hX.nat ht).precomp he

-- Independent vectors of independent coordinates give independent coordinate pairs.
private theorem independent_increment_pairs {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : ι → Ω → ℝ}
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i))
    (hiA : iIndepFun A P) (hiB : iIndepFun B P)
    (hAB : IndepFun (fun ω i => A i ω) (fun ω i => B i ω) P) :
    iIndepFun (fun i ω => (A i ω, B i ω)) P := by
  let : Fintype ι := Fintype.ofFinite ι
  let F (ω : Ω) (i : ι) := (A i ω, B i ω)
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  have hm (i : ι) : Measurable (fun ω => F ω i) := (hA i).prodMk (hB i)
  have hPi (i : ι) : IsProbabilityMeasure (P.map (A i)) :=
    (Measure.isProbabilityMeasure_map_iff (hA i).aemeasurable).2 inferInstance
  have hPi' (i : ι) : IsProbabilityMeasure (P.map (B i)) :=
    (Measure.isProbabilityMeasure_map_iff (hB i).aemeasurable).2 inferInstance
  have hp (i : ι) : P.map (fun ω => F ω i) = (P.map (A i)).prod (P.map (B i)) :=
    (hAB.comp (measurable_pi_apply i) (measurable_pi_apply i)).map_prod_eq_prod_map_map
      (hA i).aemeasurable (hB i).aemeasurable
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).2
  change P.map F = _
  simp_rw [hp]
  apply e.map_measurableEquiv_injective
  rw [Measure.map_map e.measurable (.of_eval hm)]
  change P.map (fun ω => ((fun i => A i ω), (fun i => B i ω))) = _
  rw [hAB.map_prod_eq_prod_map_map (Measurable.of_eval hA).aemeasurable
    (Measurable.of_eval hB).aemeasurable, hiA.map_fun_eq_pi_map (fun i => (hA i).aemeasurable),
    hiB.map_fun_eq_pi_map (fun i => (hB i).aemeasurable)]
  exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun i => P.map (A i)) (fun i => P.map (B i))).map_eq.symm

private theorem before_of_disjoint {s t u v : ℝ} (huv : u < v)
    (hsu : s ≤ u) (h : Disjoint (Ioo s t) (Ioo u v)) : t ≤ u := by
  rw [Set.Ioo_disjoint_Ioo, max_eq_right hsu, min_le_iff] at h
  exact h.resolve_right huv.not_ge

private theorem sort_interval_starts {k : ℕ} (s t : Fin k → ℝ)
    (hst : ∀ i, s i < t i)
    (hdis : Pairwise fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) :
    ∃ e : Fin k ≃ Fin k, ∀ i j, i < j → t (e i) ≤ s (e j) := by
  classical
  have hs : Function.Injective s := by
    intro i j h
    by_contra hij
    have hle := before_of_disjoint (hst j) h.le (hdis hij)
    exact (hst i).not_ge (hle.trans h.ge)
  let J := Finset.univ.image s
  let f (i : Fin k) : J := ⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩
  let E : Fin k ≃ J := Equiv.ofBijective f ⟨fun _ _ h => hs (congrArg Subtype.val h), by
    intro x
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
    exact ⟨i, Subtype.ext hi⟩⟩
  have hcard : Fintype.card J = k := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr E).symm
  let O := Fintype.orderIsoFinOfCardEq J hcard
  let e := O.toEquiv.trans E.symm
  refine ⟨e, fun i j hij => ?_⟩
  have he (i : Fin k) : s (e i) = (O i : ℝ) :=
    congrArg Subtype.val (E.apply_symm_apply (O i))
  have hle : s (e i) ≤ s (e j) := by
    rw [he, he]
    exact (O.strictMono hij).le
  exact before_of_disjoint (hst _) hle (hdis (fun h => hij.ne (e.injective h)))

private theorem split_height {d : ℝ≥0} (hd : 0 < d) (m x : ℝ) (f : C(ℝ, ℝ)) :
    Real.sqrt (d : ℝ) *
      (standardizedHalf d m (fun u => (u : ℝ)) (Real.toNNReal x) f +
        standardizedHalf d m (fun u => -(u : ℝ)) (Real.toNNReal (-x)) f) =
      f x + f 0 - m * x := by
  unfold standardizedHalf
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (sqrt_diffusion_pos hd).ne', one_mul,
    one_mul]
  simp only [Real.coe_toNNReal']
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    simp only [neg_zero, mul_zero, sub_zero]
    ring
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), neg_neg]
    simp only [mul_zero, sub_zero]
    ring

private theorem split_increment {d : ℝ≥0} (hd : 0 < d) (m s t : ℝ) (f : C(ℝ, ℝ)) :
    Real.sqrt (d : ℝ) *
        ((standardizedHalf d m (fun u => (u : ℝ)) (Real.toNNReal t) f -
          standardizedHalf d m (fun u => (u : ℝ)) (Real.toNNReal s) f) -
         (standardizedHalf d m (fun u => -(u : ℝ)) (Real.toNNReal (-s)) f -
          standardizedHalf d m (fun u => -(u : ℝ)) (Real.toNNReal (-t)) f)) +
      m * (t - s) = f t - f s := by
  linear_combination
    split_height hd m t f - split_height hd m s f

private theorem split_length {s t : ℝ} (hst : s ≤ t) :
    nndist (Real.toNNReal t : ℝ) (Real.toNNReal s : ℝ) +
        nndist (Real.toNNReal (-s) : ℝ) (Real.toNNReal (-t) : ℝ) =
      Real.toNNReal (t - s) := by
  apply NNReal.eq
  change |(Real.toNNReal t : ℝ) - (Real.toNNReal s : ℝ)| +
    |(Real.toNNReal (-s) : ℝ) - (Real.toNNReal (-t) : ℝ)| = _
  rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_mono (Real.toNNReal_monotone hst))),
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_mono (Real.toNNReal_monotone (neg_le_neg hst)))),
    Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
  simp only [Real.coe_toNNReal']
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs, max_eq_left (hs.trans hst), max_eq_right (neg_nonpos.mpr hs),
      max_eq_right (neg_nonpos.mpr (hs.trans hst))]
    ring
  · rcases le_total 0 t with ht | ht
    · rw [max_eq_right hs, max_eq_left ht, max_eq_left (neg_nonneg.mpr hs),
        max_eq_right (neg_nonpos.mpr ht)]
      ring
    · rw [max_eq_right hs, max_eq_right ht, max_eq_left (neg_nonneg.mpr hs),
        max_eq_left (neg_nonneg.mpr ht)]
      ring

private theorem split_increment_law {d : ℝ≥0} (hd : 0 < d) {m : ℝ} {W : PathLaw}
    {X Y : ℝ≥0 → C(ℝ, ℝ) → ℝ}
    (hX : X = standardizedHalf d m (fun u => (u : ℝ)))
    (hY : Y = standardizedHalf d m (fun u => -(u : ℝ)))
    (hXp : IsPreBrownianReal X (W : Measure C(ℝ, ℝ)))
    (hYp : IsPreBrownianReal Y (W : Measure C(ℝ, ℝ)))
    (hind : IndepFun (fun f t => X t f) (fun f t => Y t f) (W : Measure C(ℝ, ℝ)))
    (s t : ℝ) (hst : s ≤ t) :
    HasLaw (fun f => f t - f s) (gaussianReal (m * (t - s)) (d * Real.toNNReal (t - s)))
      (W : Measure C(ℝ, ℝ)) := by
  let A (g : ℝ≥0 → ℝ) := g (Real.toNNReal t) - g (Real.toNNReal s)
  let B (g : ℝ≥0 → ℝ) := g (Real.toNNReal (-s)) - g (Real.toNNReal (-t))
  have hmA : Measurable A := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hmB : Measurable B := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hi := (hind.comp hmA hmB).comp measurable_id measurable_neg
  have ha := hXp.hasLaw_sub (Real.toNNReal t) (Real.toNNReal s)
  have hb := gaussianReal_neg (hYp.hasLaw_sub (Real.toNNReal (-s)) (Real.toNNReal (-t)))
  rw [neg_zero] at hb
  have hs := gaussianReal_add_gaussianReal_of_indepFun hi ha hb
  rw [zero_add] at hs
  have hl : HasLaw _ (gaussianReal 0 (Real.toNNReal (t - s))) (W : Measure C(ℝ, ℝ)) :=
    ⟨ha.aemeasurable.add hb.aemeasurable, hs.trans (congrArg (gaussianReal 0) (split_length hst))⟩
  have hmul := gaussianReal_const_mul hl (Real.sqrt (d : ℝ))
  rw [mul_zero, sqrt_diffusion_sq d] at hmul
  have hadd := gaussianReal_add_const hmul (m * (t - s))
  rw [zero_add] at hadd
  subst X Y
  apply hadd.congr
  exact ae_of_all _ fun f => by
    simpa only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, sub_eq_add_neg] using
      (split_increment hd m s t f).symm

private theorem split_increments_independent {d : ℝ≥0} (hd : 0 < d) {m : ℝ} {W : PathLaw}
    {X Y : ℝ≥0 → C(ℝ, ℝ) → ℝ}
    (hX : X = standardizedHalf d m (fun u => (u : ℝ)))
    (hY : Y = standardizedHalf d m (fun u => -(u : ℝ)))
    (hXp : IsPreBrownianReal X (W : Measure C(ℝ, ℝ)))
    (hYp : IsPreBrownianReal Y (W : Measure C(ℝ, ℝ)))
    (hind : IndepFun (fun f t => X t f) (fun f t => Y t f) (W : Measure C(ℝ, ℝ)))
    (k : ℕ) (s t : Fin k → ℝ) (hst : ∀ i, s i < t i)
    (hdis : Pairwise fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) :
    iIndepFun (fun i (f : C(ℝ, ℝ)) => f (t i) - f (s i)) (W : Measure C(ℝ, ℝ)) := by
  obtain ⟨e, he⟩ := sort_interval_starts s t hst hdis
  let a (i : Fin k) := Real.toNNReal (s (e i))
  let b (i : Fin k) := Real.toNNReal (t (e i))
  let c (i : Fin k) := Real.toNNReal (-t (e i))
  let q (i : Fin k) := Real.toNNReal (-s (e i))
  let A (g : ℝ≥0 → ℝ) (i : Fin k) := g (b i) - g (a i)
  let B (g : ℝ≥0 → ℝ) (i : Fin k) := g (q i) - g (c i)
  have hA : Measurable A := .of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hB : Measurable B := .of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hiA := independent_ordered_increments hXp.hasIndepIncrements a b
    (fun i => Real.toNNReal_monotone (hst (e i)).le)
    (fun i j hij => Real.toNNReal_monotone (he i j hij))
  have hiBr := independent_ordered_increments hYp.hasIndepIncrements (c ∘ Fin.rev) (q ∘ Fin.rev)
    (fun i => Real.toNNReal_monotone (neg_le_neg (hst (e i.rev)).le))
    (fun i j hij => Real.toNNReal_monotone (neg_le_neg (he j.rev i.rev (Fin.rev_lt_rev.mpr hij))))
  have hiB : iIndepFun (fun i f => Y (q i) f - Y (c i) f) (W : Measure C(ℝ, ℝ)) := by
    simpa only [Function.comp_apply, Fin.rev_rev] using hiBr.precomp Fin.rev_injective
  have hpair := independent_increment_pairs
    (fun i => ((measurable_pi_apply i).comp hA).comp (.of_eval fun u => hX ▸ measurable_half d m _
      u))
    (fun i => ((measurable_pi_apply i).comp hB).comp (.of_eval fun u => hY ▸ measurable_half d m _
      u))
    hiA hiB (hind.comp hA hB)
  have hi := hpair.comp
    (fun i (z : ℝ × ℝ) => Real.sqrt (d : ℝ) * (z.1 - z.2) + m * (t (e i) - s (e i)))
    (fun i => ((measurable_fst.sub measurable_snd).const_mul _).add_const (m * (t (e i) - s (e i))))
  apply iIndepFun.of_precomp (g := e) e.surjective
  subst X Y
  exact hi.congr (fun i => ae_of_all _ (split_increment hd m (s (e i)) (t (e i))))

theorem is_two_sided_brownian_iff_standardized_halves
    (d : ℝ≥0) (hd : 0 < d) (m : ℝ) (W : PathLaw) :
    let P := (W : Measure C(ℝ, ℝ))
    let positive := standardizedHalf d m (fun t => (t : ℝ))
    let negative := standardizedHalf d m (fun t => -(t : ℝ))
    is_two_sided_brownian d m W ↔
      IsBrownianReal positive P ∧ IsBrownianReal negative P ∧
        IndepFun (fun f t => positive t f) (fun f t => negative t f) P := by
  dsimp only
  constructor
  · intro hW
    refine ⟨half_isBrownian hd hW _ continuous_subtype_val (.inl NNReal.coe_mono) ?_,
      half_isBrownian hd hW _ continuous_subtype_val.neg (.inr fun _ _ h => neg_le_neg h) ?_,
      halves_independent hW⟩
    · exact fun u => abs_of_nonneg u.coe_nonneg
    · exact fun u => (abs_neg _).trans (abs_of_nonneg u.coe_nonneg)
  · rintro ⟨hpos, hneg, hind⟩
    refine ⟨?_, fun s t h => (split_increment_law hd rfl rfl
      hpos.toIsPreBrownianReal hneg.toIsPreBrownianReal hind s t h.le).map_eq,
      split_increments_independent hd rfl rfl hpos.toIsPreBrownianReal hneg.toIsPreBrownianReal
        hind⟩
    filter_upwards [hpos.toIsPreBrownianReal.eval_zero_ae_eq_zero] with f hf
    change (Real.sqrt (d : ℝ))⁻¹ * (f 0 - m * 0) = 0 at hf
    simpa only [mul_zero, sub_zero, mul_eq_zero, inv_eq_zero,
      (sqrt_diffusion_pos hd).ne', false_or] using hf

end KPZDirectedLandscape.Brownian
