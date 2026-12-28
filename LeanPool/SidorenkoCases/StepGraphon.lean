/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Lean Pool adapted the imports and updated the code for its Lean and Mathlib version. -/

module

public import LeanPool.SidorenkoCases.Graphon
public import LeanPool.SidorenkoCases.WeightedEdges
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Positivity

/-!
# Transfer of weighted matrix bounds to graphons

Uniform step approximations transfer a homomorphism-density inequality for
finite symmetric weight matrices to graphons on the unit interval.
-/

@[expose] public section

open Finset SimpleGraph MeasureTheory LimitObjects Matrix

namespace SidorenkoCases

private lemma measurable_val (W : LimitObjects.Graphon) :
    Measurable (fun p : UnitInterval × UnitInterval => (W p : ℝ)) :=
  measurable_subtypeVal.comp W.measurable

private lemma integrable_W (W : LimitObjects.Graphon) :
    Integrable (fun p : UnitInterval × UnitInterval => (W p : ℝ)) (volume.prod volume) :=
  Integrable.of_bound (measurable_val W).aestronglyMeasurable 1 <|
  Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (W p).property.1]
    exact (W p).property.2

private lemma measurable_evalEdge {V : Type*} (W : LimitObjects.Graphon) (e : Sym2 V) :
    Measurable (fun x : V → UnitInterval => W.evalEdge x e) := by
  induction e using Sym2.ind with
  | _ u v =>
    exact (measurable_val W).comp ((measurable_pi_apply u).prodMk (measurable_pi_apply v))

private lemma evalEdge_nonneg {V : Type*} (W : LimitObjects.Graphon)
    (x : V → UnitInterval) (e : Sym2 V) : 0 ≤ W.evalEdge x e := by
  induction e using Sym2.ind with
  | _ u v => exact (W (x u, x v)).property.1

private lemma evalEdge_le_one {V : Type*} (W : LimitObjects.Graphon)
    (x : V → UnitInterval) (e : Sym2 V) : W.evalEdge x e ≤ 1 := by
  induction e using Sym2.ind with
  | _ u v => exact (W (x u, x v)).property.2

private lemma integrable_homIntegrand {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : LimitObjects.Graphon) :
    Integrable (graphonHomIntegrand H W)
      (Measure.pi fun _ : V => (volume : Measure UnitInterval)) := by
  have hm : Measurable (graphonHomIntegrand H W) :=
    Finset.measurable_prod H.edgeFinset fun e _ => measurable_evalEdge W e
  refine Integrable.of_bound hm.aestronglyMeasurable 1 <| Filter.Eventually.of_forall fun x => ?_
  have h0 : 0 ≤ graphonHomIntegrand H W x :=
    Finset.prod_nonneg fun e _ => evalEdge_nonneg W x e
  have h1 : graphonHomIntegrand H W x ≤ 1 :=
    Finset.prod_le_one₀ (fun e _ => evalEdge_nonneg W x e)
      (fun e _ => evalEdge_le_one W x e)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx, sum_insert hx]
    set P := ∏ i ∈ s, a i
    set Q := ∏ i ∈ s, b i
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun i hi => ha0 i (mem_insert_of_mem hi)
    have hP1 : P ≤ 1 := Finset.prod_le_one₀
      (fun i hi => ha0 i (mem_insert_of_mem hi)) (fun i hi => ha1 i (mem_insert_of_mem hi))
    have hbx0 : 0 ≤ b x := hb0 x (mem_insert_self x s)
    have hbx1 : b x ≤ 1 := hb1 x (mem_insert_self x s)
    have hih := ih
      (fun i hi => ha0 i (mem_insert_of_mem hi)) (fun i hi => ha1 i (mem_insert_of_mem hi))
      (fun i hi => hb0 i (mem_insert_of_mem hi)) (fun i hi => hb1 i (mem_insert_of_mem hi))
    calc |a x * P - b x * Q|
        = |(a x - b x) * P + b x * (P - Q)| := by ring_nf
      _ ≤ |(a x - b x) * P| + |b x * (P - Q)| := abs_add_le _ _
      _ = |a x - b x| * |P| + |b x| * |P - Q| := by rw [abs_mul, abs_mul]
      _ = |a x - b x| * P + b x * |P - Q| := by rw [abs_of_nonneg hP0, abs_of_nonneg hbx0]
      _ ≤ |a x - b x| * 1 + 1 * |P - Q| := add_le_add
          (mul_le_mul_of_nonneg_left hP1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hbx1 (abs_nonneg _))
      _ = |a x - b x| + |P - Q| := by ring
      _ ≤ |a x - b x| + ∑ i ∈ s, |a i - b i| := add_le_add le_rfl hih

private lemma abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (m : ℕ) :
    |a ^ m - b ^ m| ≤ (m : ℝ) * |a - b| := by
  have h := abs_prod_sub_prod_le (univ : Finset (Fin m)) (fun _ => a) (fun _ => b)
    (fun _ _ => ha0) (fun _ _ => ha1) (fun _ _ => hb0) (fun _ _ => hb1)
  simpa [prod_const, sum_const, nsmul_eq_mul] using h

private lemma measurePreserving_pair_eval {V : Type*} [Fintype V]
    {u v : V} (huv : u ≠ v) :
    MeasurePreserving (fun x : V → UnitInterval => (x u, x v))
      (Measure.pi fun _ : V => (volume : Measure UnitInterval))
      (volume.prod volume) := by
  classical
  have hm : Measurable (fun x : V → UnitInterval => (x u, x v)) :=
    (measurable_pi_apply u).prodMk (measurable_pi_apply v)
  refine ⟨hm, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
  rw [Measure.map_apply hm (hs.prod ht)]
  have hpre : (fun x : V → UnitInterval => (x u, x v)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun w : V => if w = u then s else if w = v then t else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨hu, hv⟩ w
      by_cases hwu : w = u
      · subst hwu; simpa using hu
      · by_cases hwv : w = v
        · subst hwv; simpa [hwu] using hv
        · simp [hwu, hwv]
    · intro h
      exact ⟨by simpa using h u, by simpa [huv.symm] using h v⟩
  rw [hpre, Measure.pi_pi]
  rw [← Finset.mul_prod_erase univ _ (mem_univ u)]
  simp only [↓reduceIte]
  have hv_mem : v ∈ univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ v⟩
  rw [← Finset.mul_prod_erase (univ.erase u) _ hv_mem]
  simp only [huv.symm, ↓reduceIte]
  have hrest : ∏ w ∈ (univ.erase u).erase v,
      (volume : Measure UnitInterval) (if w = u then s else if w = v then t else Set.univ) = 1 := by
    refine Finset.prod_eq_one fun w hw => ?_
    have hwv : w ≠ v := (mem_erase.mp hw).1
    have hwu : w ≠ u := (mem_erase.mp (mem_erase.mp hw).2).1
    simp [hwu, hwv]
  rw [hrest, mul_one]

private lemma graphonEdgeDensity_mem_unit (W : LimitObjects.Graphon) :
    0 ≤ graphonEdgeDensity W ∧ graphonEdgeDensity W ≤ 1 := by
  refine ⟨integral_nonneg fun p => (W p).property.1, ?_⟩
  calc graphonEdgeDensity W
      ≤ ∫ _ : UnitInterval × UnitInterval, (1 : ℝ) ∂(volume.prod volume) :=
        integral_mono (integrable_W W) (integrable_const 1) fun p => (W p).property.2
    _ = 1 := by simp

private lemma graphonEdgeDensity_abs_sub_le (W₁ W₂ : LimitObjects.Graphon) :
    |graphonEdgeDensity W₁ - graphonEdgeDensity W₂| ≤
      ∫ p : UnitInterval × UnitInterval, |(W₁ p : ℝ) - (W₂ p : ℝ)| ∂(volume.prod volume) := by
  unfold graphonEdgeDensity
  rw [← integral_sub (integrable_W W₁) (integrable_W W₂)]
  exact abs_integral_le_integral_abs

private lemma graphonHomDensity_abs_sub_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W₁ W₂ : LimitObjects.Graphon) :
    |graphonHomDensity H W₁ - graphonHomDensity H W₂| ≤
      (H.edgeFinset.card : ℝ) *
        ∫ p : UnitInterval × UnitInterval, |(W₁ p : ℝ) - (W₂ p : ℝ)| ∂(volume.prod volume) := by
  let μV : Measure (V → UnitInterval) := Measure.pi fun _ => volume
  have hsub_int : ∀ e ∈ H.edgeFinset,
      Integrable (fun x : V → UnitInterval => |W₁.evalEdge x e - W₂.evalEdge x e|) μV := by
    intro e _
    have hm : Measurable (fun x : V → UnitInterval => |W₁.evalEdge x e - W₂.evalEdge x e|) :=
      (continuous_abs.measurable.comp ((measurable_evalEdge W₁ e).sub (measurable_evalEdge W₂ e)))
    refine Integrable.of_bound hm.aestronglyMeasurable 2 <| Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := evalEdge_nonneg W₁ x e
    have h2 := evalEdge_le_one W₁ x e
    have h3 := evalEdge_nonneg W₂ x e
    have h4 := evalEdge_le_one W₂ x e
    rw [abs_le]
    constructor <;> linarith
  have hdiff_int : Integrable
      (fun x : V → UnitInterval => |graphonHomIntegrand H W₁ x - graphonHomIntegrand H W₂ x|) μV :=
    ((integrable_homIntegrand H W₁).sub (integrable_homIntegrand H W₂)).abs
  calc |graphonHomDensity H W₁ - graphonHomDensity H W₂|
      = |∫ x, (graphonHomIntegrand H W₁ x - graphonHomIntegrand H W₂ x) ∂μV| := by
        unfold graphonHomDensity
        rw [← integral_sub (integrable_homIntegrand H W₁) (integrable_homIntegrand H W₂)]
    _ ≤ ∫ x, |graphonHomIntegrand H W₁ x - graphonHomIntegrand H W₂ x| ∂μV :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (∑ e ∈ H.edgeFinset, |W₁.evalEdge x e - W₂.evalEdge x e|) ∂μV := by
        refine integral_mono hdiff_int (integrable_finsetSum _ hsub_int) fun x => ?_
        exact abs_prod_sub_prod_le H.edgeFinset (W₁.evalEdge x) (W₂.evalEdge x)
          (fun e _ => evalEdge_nonneg W₁ x e) (fun e _ => evalEdge_le_one W₁ x e)
          (fun e _ => evalEdge_nonneg W₂ x e) (fun e _ => evalEdge_le_one W₂ x e)
    _ = ∑ e ∈ H.edgeFinset, ∫ x, |W₁.evalEdge x e - W₂.evalEdge x e| ∂μV :=
        integral_finsetSum _ hsub_int
    _ = ∑ _e ∈ H.edgeFinset,
          ∫ p : UnitInterval × UnitInterval, |(W₁ p : ℝ) - (W₂ p : ℝ)| ∂(volume.prod volume) := by
        refine Finset.sum_congr rfl fun e he => ?_
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := H.ne_of_adj (mem_edgeFinset.mp he)
          have hmp := measurePreserving_pair_eval (V := V) huv
          have hg : Measurable
              (fun p : UnitInterval × UnitInterval => |(W₁ p : ℝ) - (W₂ p : ℝ)|) :=
            (continuous_abs.measurable.comp ((measurable_val W₁).sub (measurable_val W₂)))
          calc ∫ x : V → UnitInterval, |W₁.evalEdge x s(u, v) - W₂.evalEdge x s(u, v)| ∂μV
              = ∫ x : V → UnitInterval, |(W₁ (x u, x v) : ℝ) - (W₂ (x u, x v) : ℝ)| ∂μV := rfl
            _ = ∫ p : UnitInterval × UnitInterval, |(W₁ p : ℝ) - (W₂ p : ℝ)|
                  ∂(Measure.map (fun x : V → UnitInterval => (x u, x v)) μV) :=
                (integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable).symm
            _ = ∫ p : UnitInterval × UnitInterval, |(W₁ p : ℝ) - (W₂ p : ℝ)|
                  ∂(volume.prod volume) := by rw [hmp.map_eq]
    _ = (H.edgeFinset.card : ℝ) *
          ∫ p : UnitInterval × UnitInterval, |(W₁ p : ℝ) - (W₂ p : ℝ)| ∂(volume.prod volume) := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma abs_sub_clamp_le {w r : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |w - max 0 (min 1 r)| ≤ |w - r| := by
  by_cases hr0 : r ≤ 0
  · rw [min_eq_right (by linarith), max_eq_left hr0, sub_zero, abs_of_nonneg hw0,
      abs_of_nonneg (by linarith)]
    linarith
  · by_cases hr1 : 1 ≤ r
    · rw [min_eq_left hr1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma exists_continuous_symm_approx (W : LimitObjects.Graphon) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : UnitInterval × UnitInterval → UnitInterval,
      Continuous g ∧ (∀ x y, g (x, y) = g (y, x)) ∧
      ∫ p : UnitInterval × UnitInterval, |(W p : ℝ) - (g p : ℝ)| ∂(volume.prod volume) ≤ ε := by
  let μ : Measure (UnitInterval × UnitInterval) := volume.prod volume
  obtain ⟨f, hf_dist, hf_int⟩ :=
    (integrable_W W).exists_boundedContinuous_integral_sub_le hε
  let clamp : ℝ → ℝ := fun r => max 0 (min 1 r)
  let gR : UnitInterval × UnitInterval → ℝ := fun p => (clamp (f p) + clamp (f p.swap)) / 2
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ r, 0 ≤ clamp r ∧ clamp r ≤ 1 := fun r =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hgR_cont : Continuous gR :=
    ((hclamp_cont.comp f.continuous).add
      (hclamp_cont.comp (f.continuous.comp continuous_swap))).div_const 2
  have hgR_mem : ∀ p, 0 ≤ gR p ∧ gR p ≤ 1 := fun p => by
    have h1 := hclamp_mem (f p)
    have h2 := hclamp_mem (f p.swap)
    constructor <;> dsimp [gR] <;> linarith
  let g : UnitInterval × UnitInterval → UnitInterval :=
    fun p => ⟨gR p, (hgR_mem p).1, (hgR_mem p).2⟩
  refine ⟨g, hgR_cont.subtype_mk _, fun x y => Subtype.ext (by dsimp [g, gR]; ring), ?_⟩
  have hpoint : ∀ p : UnitInterval × UnitInterval,
      |(W p : ℝ) - (g p : ℝ)| ≤
        |(W p : ℝ) - f p| / 2 + |(W p.swap : ℝ) - f p.swap| / 2 := fun p => by
    have hsym : (W p.swap : ℝ) = (W p : ℝ) := by
      rcases p with ⟨x, y⟩
      exact congrArg Subtype.val (W.symmetric y x)
    have h1 := abs_sub_clamp_le (W p).property.1 (W p).property.2 (r := f p)
    have h2 := abs_sub_clamp_le (W p.swap).property.1 (W p.swap).property.2 (r := f p.swap)
    calc |(W p : ℝ) - (g p : ℝ)|
        = |((W p : ℝ) - clamp (f p)) / 2 + ((W p.swap : ℝ) - clamp (f p.swap)) / 2| := by
          dsimp [g, gR]; rw [hsym]; ring_nf
      _ ≤ |((W p : ℝ) - clamp (f p)) / 2| + |((W p.swap : ℝ) - clamp (f p.swap)) / 2| :=
          abs_add_le _ _
      _ = |(W p : ℝ) - clamp (f p)| / 2 + |(W p.swap : ℝ) - clamp (f p.swap)| / 2 := by
          rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ |(W p : ℝ) - f p| / 2 + |(W p.swap : ℝ) - f p.swap| / 2 := by linarith
  have hint_lhs : Integrable (fun p : UnitInterval × UnitInterval => |(W p : ℝ) - (g p : ℝ)|) μ :=
    ((integrable_W W).sub (hgR_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace gR))).abs
  have hint_f : Integrable (fun p : UnitInterval × UnitInterval => |(W p : ℝ) - f p|) μ :=
    ((integrable_W W).sub hf_int).abs
  have hmp_swap : MeasurePreserving Prod.swap μ μ := Measure.measurePreserving_swap
  have hint_f_swap : Integrable
      (fun p : UnitInterval × UnitInterval => |(W p.swap : ℝ) - f p.swap|) μ :=
    Integrable.comp_measurable (by rw [hmp_swap.map_eq]; exact hint_f) measurable_swap
  have hswap_eq : ∫ p, |(W p.swap : ℝ) - f p.swap| ∂μ = ∫ p, |(W p : ℝ) - f p| ∂μ := by
    calc ∫ p, |(W p.swap : ℝ) - f p.swap| ∂μ
        = ∫ p, |(W p : ℝ) - f p| ∂(Measure.map Prod.swap μ) :=
          (integral_map measurable_swap.aemeasurable
            (by rw [hmp_swap.map_eq]; exact hint_f.aestronglyMeasurable)).symm
      _ = ∫ p, |(W p : ℝ) - f p| ∂μ := by rw [hmp_swap.map_eq]
  calc ∫ p, |(W p : ℝ) - (g p : ℝ)| ∂μ
      ≤ ∫ p, (|(W p : ℝ) - f p| / 2 + |(W p.swap : ℝ) - f p.swap| / 2) ∂μ :=
        integral_mono hint_lhs ((hint_f.div_const 2).add (hint_f_swap.div_const 2)) hpoint
    _ = (∫ p, |(W p : ℝ) - f p| ∂μ) / 2 + (∫ p, |(W p.swap : ℝ) - f p.swap| ∂μ) / 2 := by
        rw [integral_add (hint_f.div_const 2) (hint_f_swap.div_const 2),
          integral_div, integral_div]
    _ = ∫ p, |(W p : ℝ) - f p| ∂μ := by rw [hswap_eq]; ring
    _ = ∫ p, ‖(W p : ℝ) - f p‖ ∂μ := by simp [Real.norm_eq_abs]
    _ ≤ ε := hf_dist

private noncomputable def binIdx (N : ℕ) (hN : 0 < N) (x : UnitInterval) : Fin N :=
  ⟨min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1), by omega⟩

private noncomputable def binPt (N : ℕ) (hN : 0 < N) (i : Fin N) : UnitInterval :=
  ⟨(i.val : ℝ) / N, by positivity, by
    have hi : (i.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.isLt.le
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    exact (div_le_one hNpos).mpr hi⟩

private lemma dist_binPt_binIdx_le (N : ℕ) (hN : 0 < N) (x : UnitInterval) :
    dist x (binPt N hN (binIdx N hN x)) ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(x : ℝ) - ((min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) : ℕ) : ℝ) / N| ≤ 1 / N
  by_cases hx1 : (x : ℝ) < 1
  · have hlt : (N : ℝ) * (x : ℝ) < (N : ℝ) := by nlinarith
    have hfl : ⌊(N : ℝ) * (x : ℝ)⌋₊ < N := (Nat.floor_lt (mul_nonneg hNpos.le x.property.1)).mpr hlt
    have hmin : min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) = ⌊(N : ℝ) * (x : ℝ)⌋₊ := min_eq_left (by omega)
    rw [hmin]
    have hlo : (⌊(N : ℝ) * (x : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) * (x : ℝ) :=
      Nat.floor_le (mul_nonneg hNpos.le x.property.1)
    have hhi : (N : ℝ) * (x : ℝ) < (⌊(N : ℝ) * (x : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsub0 : 0 ≤ (x : ℝ) - (⌊(N : ℝ) * (x : ℝ)⌋₊ : ℝ) / N := by
      rw [sub_nonneg, div_le_iff₀ hNpos]; linarith
    have hsub1 : (x : ℝ) - (⌊(N : ℝ) * (x : ℝ)⌋₊ : ℝ) / N ≤ 1 / N := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]; linarith
    rw [abs_of_nonneg hsub0]
    exact hsub1
  · have hx_eq : (x : ℝ) = 1 := le_antisymm x.property.2 (not_lt.mp hx1)
    rw [hx_eq, mul_one, Nat.floor_natCast, min_eq_right (by omega : N - 1 ≤ N)]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
    rw [hcast]
    have heq : (1 : ℝ) - ((N : ℝ) - 1) / (N : ℝ) = 1 / (N : ℝ) := by field_simp; ring
    rw [heq, abs_of_pos (by positivity)]

private lemma binIdx_preimage_and_vol (N : ℕ) (hN : 0 < N) (i : Fin N) :
    MeasurableSet (binIdx N hN ⁻¹' {i}) ∧
      (volume : Measure UnitInterval) (binIdx N hN ⁻¹' {i}) = (N : ENNReal)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hinv : ENNReal.ofReal (1 / (N : ℝ)) = (N : ENNReal)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
  by_cases hi : i.val + 1 < N
  · let lo : UnitInterval := binPt N hN i
    let hiPt : UnitInterval := ⟨((i.val + 1 : ℕ) : ℝ) / N, by positivity,
      (div_le_one hNpos).mpr (by exact_mod_cast hi.le)⟩
    have hset : binIdx N hN ⁻¹' {i} = Set.Ico lo hiPt := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, Fin.ext_iff, binIdx]
      change min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) = i.val ↔
        (i.val : ℝ) / N ≤ (x : ℝ) ∧ (x : ℝ) < ((i.val + 1 : ℕ) : ℝ) / N
      have hmin_iff : min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) = i.val ↔
          ⌊(N : ℝ) * (x : ℝ)⌋₊ = i.val := by omega
      rw [hmin_iff, Nat.floor_eq_iff (mul_nonneg hNpos.le x.property.1), div_le_iff₀ hNpos,
        lt_div_iff₀ hNpos]
      push_cast
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hset]
    refine ⟨measurableSet_Ico, ?_⟩
    rw [unitInterval.volume_Ico]
    have hdiff : (hiPt : ℝ) - (lo : ℝ) = 1 / (N : ℝ) := by
      dsimp [hiPt, lo, binPt]
      push_cast
      field_simp
      ring
    rw [hdiff, hinv]
  · have hi_eq : i.val = N - 1 := by omega
    let lo : UnitInterval := binPt N hN i
    have hset : binIdx N hN ⁻¹' {i} = Set.Ici lo := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici, Fin.ext_iff, binIdx]
      change min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) = i.val ↔ (i.val : ℝ) / N ≤ (x : ℝ)
      rw [hi_eq]
      have hmin_iff : min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) = N - 1 ↔
          N - 1 ≤ ⌊(N : ℝ) * (x : ℝ)⌋₊ := by omega
      rw [hmin_iff, Nat.le_floor_iff (mul_nonneg hNpos.le x.property.1), div_le_iff₀ hNpos]
      constructor <;> intro h <;> linarith
    rw [hset]
    refine ⟨measurableSet_Ici, ?_⟩
    rw [unitInterval.volume_Ici]
    have hdiff : 1 - (lo : ℝ) = 1 / (N : ℝ) := by
      dsimp [lo, binPt]
      rw [hi_eq, Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
      field_simp
      ring
    rw [hdiff, hinv]

private lemma measurable_binIdx (N : ℕ) (hN : 0 < N) : Measurable (binIdx N hN) := by
  intro s _
  have hs : binIdx N hN ⁻¹' s = ⋃ i ∈ s, binIdx N hN ⁻¹' {i} := by ext x; simp
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable s) fun i _ =>
    (binIdx_preimage_and_vol N hN i).1

private lemma measurePreserving_binIdx (N : ℕ) (hN : 0 < N) :
    MeasurePreserving (binIdx N hN) (volume : Measure UnitInterval)
      (((N : ENNReal)⁻¹) • Measure.count) := by
  refine ⟨measurable_binIdx N hN, Measure.ext_of_singleton fun i => ?_⟩
  rw [Measure.map_apply (measurable_binIdx N hN) (measurableSet_singleton i),
    (binIdx_preimage_and_vol N hN i).2]
  simp

private lemma discreteMeasurableSpace_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : DiscreteMeasurableSpace α :=
  ⟨fun s => by
    have hs : s = ⋃ a ∈ s, {a} := by ext x; simp
    rw [hs]
    exact MeasurableSet.biUnion (Set.to_countable s) fun a _ => measurableSet_singleton a⟩

private lemma measurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f := by
  intro s _
  have hs : f ⁻¹' s = ⋃ a ∈ f ⁻¹' s, {a} := by ext x; simp
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable _) fun a _ => measurableSet_singleton a

private lemma measurable_stepFun {N : ℕ} (f : UnitInterval → Fin N) (hf : Measurable f)
    (h : Fin N × Fin N → UnitInterval) :
    Measurable (fun p : UnitInterval × UnitInterval => h (f p.1, f p.2)) :=
  (measurable_of_finite h).comp ((hf.comp measurable_fst).prodMk (hf.comp measurable_snd))

private noncomputable def stepGraphon (N : ℕ) (hN : 0 < N)
    (g : UnitInterval × UnitInterval → UnitInterval) (hg_sym : ∀ x y, g (x, y) = g (y, x)) :
    LimitObjects.Graphon where
  toFun p := g (binPt N hN (binIdx N hN p.1), binPt N hN (binIdx N hN p.2))
  measurable := measurable_stepFun (binIdx N hN) (measurable_binIdx N hN)
    (fun q => g (binPt N hN q.1, binPt N hN q.2))
  symmetric _ _ := hg_sym _ _

private lemma graphonEdgeDensity_stepGraphon (N : ℕ) (hN : 0 < N)
    (g : UnitInterval × UnitInterval → UnitInterval) (hg_sym : ∀ x y, g (x, y) = g (y, x)) :
    graphonEdgeDensity (stepGraphon N hN g hg_sym) =
      (∑ i : Fin N, ∑ j : Fin N, (g (binPt N hN i, binPt N hN j) : ℝ)) / (N : ℝ) ^ 2 := by
  let μN : Measure (Fin N) := ((N : ENNReal)⁻¹) • Measure.count
  have hmp : MeasurePreserving (binIdx N hN) (volume : Measure UnitInterval) μN :=
    measurePreserving_binIdx N hN
  have hμN_prob : IsProbabilityMeasure μN := by
    refine ⟨?_⟩
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have hmp2 : MeasurePreserving (Prod.map (binIdx N hN) (binIdx N hN))
      (volume.prod volume) (μN.prod μN) := hmp.prod hmp
  let f : Fin N × Fin N → ℝ := fun q => (g (binPt N hN q.1, binPt N hN q.2) : ℝ)
  have hf_meas : Measurable f := measurable_of_finite f
  have hf_int : Integrable f (μN.prod μN) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 <| Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (g _).property.1]
      exact (g _).property.2
  have : DiscreteMeasurableSpace (Fin N × Fin N) := discreteMeasurableSpace_of_finite
  calc graphonEdgeDensity (stepGraphon N hN g hg_sym)
      = ∫ p : UnitInterval × UnitInterval,
          f (Prod.map (binIdx N hN) (binIdx N hN) p) ∂(volume.prod volume) := rfl
    _ = ∫ q : Fin N × Fin N, f q ∂(μN.prod μN) := by
        rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable hf_meas.aestronglyMeasurable]
    _ = ∑ q : Fin N × Fin N, ((μN.prod μN).real {q}) • f q := integral_fintype hf_int
    _ = ∑ q : Fin N × Fin N, ((N : ℝ) ^ 2)⁻¹ * f q := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [smul_eq_mul, Measure.real_def]
        congr 1
        have hsing : ({q} : Set (Fin N × Fin N)) = {q.1} ×ˢ {q.2} := by
          ext ⟨a, b⟩; simp [Prod.ext_iff]
        rw [hsing, Measure.prod_prod]
        simp [μN, sq]
    _ = (∑ i : Fin N, ∑ j : Fin N, (g (binPt N hN i, binPt N hN j) : ℝ)) / (N : ℝ) ^ 2 := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type, div_eq_inv_mul]

private lemma graphonHomDensity_stepGraphon {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (N : ℕ) (hN : 0 < N)
    (g : UnitInterval × UnitInterval → UnitInterval) (hg_sym : ∀ x y, g (x, y) = g (y, x)) :
    graphonHomDensity H (stepGraphon N hN g hg_sym) =
      (∑ φ : V → Fin N, ∏ e ∈ H.edgeFinset,
        evalEdgeM (fun i j => (g (binPt N hN i, binPt N hN j) : ℝ))
          (fun _ _ => congrArg Subtype.val (hg_sym _ _)) φ e) /
        (N : ℝ) ^ Fintype.card V := by
  let μN : Measure (Fin N) := ((N : ENNReal)⁻¹) • Measure.count
  have hmp : MeasurePreserving (binIdx N hN) (volume : Measure UnitInterval) μN :=
    measurePreserving_binIdx N hN
  have hμN_prob : IsProbabilityMeasure μN := by
    refine ⟨?_⟩
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  let M : Matrix (Fin N) (Fin N) ℝ := fun i j => (g (binPt N hN i, binPt N hN j) : ℝ)
  have hMsym : ∀ i j, M i j = M j i := fun i j => congrArg Subtype.val (hg_sym _ _)
  let F : (V → Fin N) → ℝ := fun φ => ∏ e ∈ H.edgeFinset, evalEdgeM M hMsym φ e
  have hmp_pi : MeasurePreserving (fun (x : V → UnitInterval) v => binIdx N hN (x v))
      (Measure.pi fun _ : V => (volume : Measure UnitInterval))
      (Measure.pi fun _ : V => μN) :=
    measurePreserving_pi _ _ fun _ => hmp
  have hF_meas : Measurable F := measurable_of_finite F
  have hF_int : Integrable F (Measure.pi fun _ : V => μN) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 <|
      Filter.Eventually.of_forall fun φ => ?_
    have h0 : 0 ≤ F φ := Finset.prod_nonneg fun e _ => by
      induction e using Sym2.ind with | _ u v => exact (g _).property.1
    have h1 : F φ ≤ 1 := Finset.prod_le_one₀
      (fun e _ => by induction e using Sym2.ind with | _ u v => exact (g _).property.1)
      (fun e _ => by induction e using Sym2.ind with | _ u v => exact (g _).property.2)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hcomp : ∀ x : V → UnitInterval,
      graphonHomIntegrand H (stepGraphon N hN g hg_sym) x = F (fun v => binIdx N hN (x v)) := by
    intro x
    refine Finset.prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with | _ u v => rfl
  have : DiscreteMeasurableSpace (V → Fin N) := discreteMeasurableSpace_of_finite
  calc graphonHomDensity H (stepGraphon N hN g hg_sym)
      = ∫ x : V → UnitInterval, F (fun v => binIdx N hN (x v))
          ∂(Measure.pi fun _ : V => (volume : Measure UnitInterval)) := by
        unfold graphonHomDensity
        simp_rw [hcomp]
    _ = ∫ φ : V → Fin N, F φ ∂(Measure.pi fun _ : V => μN) := by
        rw [← hmp_pi.map_eq, integral_map hmp_pi.measurable.aemeasurable
          hF_meas.aestronglyMeasurable]
    _ = ∑ φ : V → Fin N, ((Measure.pi fun _ : V => μN).real {φ}) • F φ :=
        integral_fintype hF_int
    _ = ∑ φ : V → Fin N, ((N : ℝ) ^ Fintype.card V)⁻¹ * F φ := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [smul_eq_mul, Measure.real_def, Measure.pi_singleton]
        congr 1
        simp [μN, Finset.prod_const]
    _ = (∑ φ : V → Fin N, F φ) / (N : ℝ) ^ Fintype.card V := by
        rw [← Finset.mul_sum, div_eq_inv_mul]

/-- A weighted Sidorenko bound for all symmetric matrices yields a graphon bound. -/
theorem graphon_of_weighted_matrix
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hmat : ∀ (N : ℕ) (_ : 0 < N) (M : Matrix (Fin N) (Fin N) ℝ),
      (∀ i j, 0 ≤ M i j) → (∀ i j, M i j ≤ 1) → (hMsym : ∀ i j, M i j = M j i) →
      ((∑ i : Fin N, ∑ j : Fin N, M i j) / (N : ℝ) ^ 2) ^ H.edgeFinset.card ≤
        (∑ φ : V → Fin N, ∏ e ∈ H.edgeFinset, evalEdgeM M hMsym φ e) /
          (N : ℝ) ^ Fintype.card V)
    (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ H.edgeFinset.card ≤ graphonHomDensity H W := by
  apply le_of_forall_pos_le_add
  intro η hη
  let m : ℕ := H.edgeFinset.card
  let ε : ℝ := η / (4 * (m : ℝ) + 1)
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨g, hg_cont, hg_sym, hg_dist⟩ := exists_continuous_symm_approx W hε
  have hg_uc : UniformContinuous (fun p : UnitInterval × UnitInterval => (g p : ℝ)) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtypeVal.comp hg_cont)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hg_uc ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hδ
  let N : ℕ := N0 + 1
  have hN : 0 < N := Nat.succ_pos N0
  have hN_inv : 1 / (N : ℝ) < δ := by
    have : ((N0 : ℝ) + 1) = (N : ℝ) := by push_cast [N]; rfl
    rwa [this] at hN0
  let stepW := stepGraphon N hN g hg_sym
  have hstep_dist : ∀ p : UnitInterval × UnitInterval, |(g p : ℝ) - (stepW p : ℝ)| ≤ ε := by
    intro p
    have hd : dist p (binPt N hN (binIdx N hN p.1), binPt N hN (binIdx N hN p.2)) < δ := by
      rw [Prod.dist_eq]
      exact max_lt ((dist_binPt_binIdx_le N hN p.1).trans_lt hN_inv)
        ((dist_binPt_binIdx_le N hN p.2).trans_lt hN_inv)
    have hlt := huc hd
    rw [Real.dist_eq] at hlt
    exact hlt.le
  have hL1 : ∫ p : UnitInterval × UnitInterval,
      |(W p : ℝ) - (stepW p : ℝ)| ∂(volume.prod volume) ≤ 2 * ε := by
    have h1 : Integrable (fun p : UnitInterval × UnitInterval => |(W p : ℝ) - (stepW p : ℝ)|)
        (volume.prod volume) := ((integrable_W W).sub (integrable_W stepW)).abs
    have h2 : Integrable (fun p : UnitInterval × UnitInterval => |(W p : ℝ) - (g p : ℝ)|)
        (volume.prod volume) :=
      ((integrable_W W).sub ((continuous_subtypeVal.comp hg_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).abs
    calc ∫ p, |(W p : ℝ) - (stepW p : ℝ)| ∂(volume.prod volume)
        ≤ ∫ p, (|(W p : ℝ) - (g p : ℝ)| + ε) ∂(volume.prod volume) := by
          refine integral_mono h1 (h2.add (integrable_const ε)) fun p => ?_
          calc |(W p : ℝ) - (stepW p : ℝ)|
              = |((W p : ℝ) - (g p : ℝ)) + ((g p : ℝ) - (stepW p : ℝ))| := by ring_nf
            _ ≤ |(W p : ℝ) - (g p : ℝ)| + |(g p : ℝ) - (stepW p : ℝ)| := abs_add_le _ _
            _ ≤ |(W p : ℝ) - (g p : ℝ)| + ε := add_le_add le_rfl (hstep_dist p)
      _ = (∫ p, |(W p : ℝ) - (g p : ℝ)| ∂(volume.prod volume)) + ε := by
          rw [integral_add h2 (integrable_const ε)]
          simp
      _ ≤ ε + ε := add_le_add hg_dist le_rfl
      _ = 2 * ε := by ring
  have hstep_ineq : (graphonEdgeDensity stepW) ^ m ≤ graphonHomDensity H stepW := by
    rw [graphonEdgeDensity_stepGraphon, graphonHomDensity_stepGraphon]
    exact hmat N hN (fun i j => (g (binPt N hN i, binPt N hN j) : ℝ))
      (fun i j => (g _).property.1) (fun i j => (g _).property.2)
      (fun i j => congrArg Subtype.val (hg_sym _ _))
  have h1 : |(graphonEdgeDensity W) ^ m - (graphonEdgeDensity stepW) ^ m| ≤ 2 * (m : ℝ) * ε := by
    have hb1 := graphonEdgeDensity_mem_unit W
    have hb2 := graphonEdgeDensity_mem_unit stepW
    calc |(graphonEdgeDensity W) ^ m - (graphonEdgeDensity stepW) ^ m|
        ≤ (m : ℝ) * |graphonEdgeDensity W - graphonEdgeDensity stepW| :=
          abs_pow_sub_pow_le hb1.1 hb1.2 hb2.1 hb2.2 m
      _ ≤ (m : ℝ) * ∫ p, |(W p : ℝ) - (stepW p : ℝ)| ∂(volume.prod volume) :=
          mul_le_mul_of_nonneg_left (graphonEdgeDensity_abs_sub_le W stepW) (Nat.cast_nonneg m)
      _ ≤ (m : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg m)
      _ = 2 * (m : ℝ) * ε := by ring
  have h2 : |graphonHomDensity H W - graphonHomDensity H stepW| ≤ 2 * (m : ℝ) * ε := by
    calc |graphonHomDensity H W - graphonHomDensity H stepW|
        ≤ (m : ℝ) * ∫ p, |(W p : ℝ) - (stepW p : ℝ)| ∂(volume.prod volume) :=
          graphonHomDensity_abs_sub_le H W stepW
      _ ≤ (m : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg m)
      _ = 2 * (m : ℝ) * ε := by ring
  have h4m : 4 * (m : ℝ) * ε ≤ η := by
    dsimp [ε]
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ) + 1)]
    nlinarith
  have h1' := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).1
  linarith

end SidorenkoCases
