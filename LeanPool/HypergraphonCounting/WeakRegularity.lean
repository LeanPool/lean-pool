/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.HypergraphonCounting.Relabel
public import LeanPool.HypergraphonCounting.SymmetricCutNorm
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Weak regularity for hypergraphons

Every `k`-uniform hypergraphon is close, in the `(k-1)`-cut norm, to one that takes finitely many
values, constant on the cells of a partition.

The partition is not a partition of the vertices. It cuts the space of the coordinates of the
nonempty subsets of `k - 1` vertices: for `k = 3`, the triples `(x₁, x₂, x₁₂)`. A cell of
`[0, 1] ^ (2 ^ k - 2)` is given by the parts of the `k` faces of codimension one. Its volume is the
density of a coloured simplex, for `k = 3` of a coloured triangle: it is not a function of the
measures of the parts, and it can be `0` when they are all positive. The proof never computes it.

The uniformity is written `n + 1`, so that the face opposite to the vertex `i` is read along
`Fin.succAboveEmb i : Fin n ↪ Fin (n + 1)`.

## Main definitions

* `cellAverage f L`: the averages of `f` on the level sets of `L`.
* `IsSymmPartition c`: the level sets of `c` form a measurable symmetric partition.
* `Hypergraphon.step W c`: the average of `W` on the cells of `c`.

## Main results

* `integral_cellAverage_sq_add_sq_le`: the energy increment.
* `Hypergraphon.exists_symmCutNorm_sub_step_le`: **the weak regularity lemma**, for finitely many
  hypergraphons and refining a given partition.
* `Hypergraphon.exists_cutNorm_sub_step_le`: the same for `cutNorm`, with more parts.

## References

* Y. Zhao, *Hypergraph limits: a regularity approach*, Random Structures Algorithms 47 (2015),
  205-226, doi:10.1002/rsa.20537, arXiv:1302.1634, Lemma 5.2, which assumes
  `k ≥ 2`. The case `k = 1`, that is `n = 0`, is an extension: there are no nonempty proper subsets,
  so a hypergraphon is a constant and equals its average.
-/

@[expose] public section

open MeasureTheory unitInterval

namespace HypergraphLimits

section Average

variable {Ω κ κ' : Type*} [MeasurableSpace Ω]

/-- The average of `f` on the level set of `L` through `x`. It is `0` on a level set of measure
`0`. -/
noncomputable def cellAverage (μ : Measure Ω) (f : Ω → ℝ) (L : Ω → κ) (x : Ω) : ℝ :=
  ⨍ y in L ⁻¹' {L x}, f y ∂μ

variable {μ : Measure Ω} {f : Ω → ℝ} {L : Ω → κ} {L' : Ω → κ'}

/-- The averages only depend on the partition into level sets. -/
theorem cellAverage_congr (h : ∀ x y, L x = L y ↔ L' x = L' y) :
    cellAverage μ f L = cellAverage μ f L' := by
  funext x
  have : L ⁻¹' {L x} = L' ⁻¹' {L' x} := Set.ext fun y => h y x
  rw [cellAverage, this, cellAverage]

/-- A function of a label with finitely many values is measurable. -/
theorem measurable_comp_label [Finite κ] (hL : ∀ a, MeasurableSet (L ⁻¹' {a})) (h : κ → ℝ) :
    Measurable fun x => h (L x) := by
  let _ : MeasurableSpace κ := ⊤
  have : Measurable L := measurable_to_countable' hL
  exact (measurable_of_finite h).comp this

theorem measurable_cellAverage [Finite κ] (hL : ∀ a, MeasurableSet (L ⁻¹' {a})) :
    Measurable (cellAverage μ f L) :=
  measurable_comp_label hL fun a => ⨍ y in L ⁻¹' {a}, f y ∂μ

variable [IsProbabilityMeasure μ]

theorem integrable_of_mem_Icc (hf : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (h y).1]; exact (h y).2)

theorem cellAverage_mem (hf : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : Ω) :
    cellAverage μ f L x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [cellAverage, setAverage_eq, smul_eq_mul]
  rcases (measureReal_nonneg (μ := μ) (s := L ⁻¹' {L x})).eq_or_lt with h0 | h0
  · simp [← h0]
  have h1 : ∫ y in L ⁻¹' {L x}, f y ∂μ ≤ μ.real (L ⁻¹' {L x}) :=
    calc ∫ y in L ⁻¹' {L x}, f y ∂μ ≤ ∫ _ in L ⁻¹' {L x}, (1 : ℝ) ∂μ :=
          setIntegral_mono (integrable_of_mem_Icc hf h).integrableOn integrableOn_const
            fun y => (h y).2
      _ = _ := by simp
  exact ⟨mul_nonneg (inv_nonneg.2 h0.le) (integral_nonneg fun y => (h y).1),
    (inv_mul_le_iff₀ h0).2 (by simpa using h1)⟩

/-- Averaging does not change the integral against a function of the label. -/
theorem integral_cellAverage_mul [Finite κ] (hL : ∀ a, MeasurableSet (L ⁻¹' {a}))
    (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (h : κ → ℝ) :
    ∫ x, cellAverage μ f L x * h (L x) ∂μ = ∫ x, f x * h (L x) ∂μ := by
  have := Fintype.ofFinite κ
  have hU : ⋃ a, L ⁻¹' {a} = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨L x, rfl⟩
  have hdis : Pairwise (Function.onFun Disjoint fun a => L ⁻¹' {a}) := fun a b hab =>
    Set.disjoint_left.2 fun x (ha : L x = a) (hb : L x = b) => hab (ha.symm.trans hb)
  have hsplit : ∀ g : Ω → ℝ, Measurable g → (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) →
      ∫ x, g x * h (L x) ∂μ = ∑ a, (∫ x in L ⁻¹' {a}, g x ∂μ) * h a := by
    intro g hg hg01
    obtain ⟨C, hC⟩ := (Set.finite_range fun a => |h a|).bddAbove
    have hi : Integrable (fun x => g x * h (L x)) μ :=
      (integrable_of_mem_Icc hg hg01).mul_bdd (c := C)
        (measurable_comp_label hL h).aestronglyMeasurable
        (ae_of_all _ fun x => hC ⟨L x, rfl⟩)
    rw [← setIntegral_univ, ← hU, integral_iUnion_fintype hL hdis fun a => hi.integrableOn]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_mul_const]
    exact setIntegral_congr_fun (hL a) fun x (hx : L x = a) => by simp only [hx]
  rw [hsplit _ (measurable_cellAverage hL) (cellAverage_mem hf hf01), hsplit _ hf hf01]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [setIntegral_congr_fun (g := fun _ => ⨍ y in L ⁻¹' {a}, f y ∂μ) (hL a)
    fun x (hx : L x = a) => by simp only [cellAverage, hx], setIntegral_const, smul_eq_mul,
    ← smul_eq_mul, measure_smul_setAverage _ (measure_ne_top _ _)]

/-- **The energy increment.** If `L'` refines `L` and `f` minus its averages on the cells of `L`
correlates with a function of `L'`, then the averages on the cells of `L'` have a larger `L²`
norm. -/
theorem integral_cellAverage_sq_add_sq_le [Finite κ] [Finite κ']
    (hL : ∀ a, MeasurableSet (L ⁻¹' {a})) (hL' : ∀ a, MeasurableSet (L' ⁻¹' {a})) {r : κ' → κ}
    (hr : ∀ x, L x = r (L' x)) (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {h : κ' → ℝ} (hh : ∀ a, |h a| ≤ 1) :
    ∫ x, cellAverage μ f L x ^ 2 ∂μ + (∫ x, (f x - cellAverage μ f L x) * h (L' x) ∂μ) ^ 2 ≤
      ∫ x, cellAverage μ f L' x ^ 2 ∂μ := by
  set A := cellAverage μ f L
  set A' := cellAverage μ f L'
  set g : Ω → ℝ := fun x => h (L' x)
  have mA : Measurable A := measurable_cellAverage hL
  have mA' : Measurable A' := measurable_cellAverage hL'
  have mg : Measurable g := measurable_comp_label hL' h
  have bA : ∀ x, |A x| ≤ 1 := fun x => by
    have := cellAverage_mem (μ := μ) (L := L) hf hf01 x
    rw [abs_of_nonneg this.1]; exact this.2
  have bA' : ∀ x, |A' x| ≤ 1 := fun x => by
    have := cellAverage_mem (μ := μ) (L := L') hf hf01 x
    rw [abs_of_nonneg this.1]; exact this.2
  have bf : ∀ x, |f x| ≤ 1 := fun x => by rw [abs_of_nonneg (hf01 x).1]; exact (hf01 x).2
  have int : ∀ {u v : Ω → ℝ}, Measurable u → Measurable v → (∀ x, |u x| ≤ 1) → (∀ x, |v x| ≤ 1) →
      Integrable (fun x => u x * v x) μ := fun {u v} hu hv bu bv =>
    Integrable.of_bound (hu.mul hv).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (bu x)).trans (bv x))
  have bg : ∀ x, |g x| ≤ 1 := fun x => hh _
  -- the averages on the coarse cells are functions of the fine label
  have h1 : ∫ x, A' x * A x ∂μ = ∫ x, A x * A x ∂μ := by
    have e1 := integral_cellAverage_mul (μ := μ) hL' hf hf01
      fun a => ⨍ y in L ⁻¹' {r a}, f y ∂μ
    have e2 := integral_cellAverage_mul (μ := μ) hL hf hf01 fun a => ⨍ y in L ⁻¹' {a}, f y ∂μ
    simp only [← hr] at e1
    exact e1.trans e2.symm
  have h2 : ∫ x, A' x * g x ∂μ = ∫ x, f x * g x ∂μ := integral_cellAverage_mul hL' hf hf01 h
  have hc : ∫ x, (f x - A x) * h (L' x) ∂μ = ∫ x, A' x * g x ∂μ - ∫ x, A x * g x ∂μ := by
    rw [h2, ← integral_sub (int hf mg bf bg) (int mA mg bA bg)]
    exact integral_congr_ae (ae_of_all _ fun x => sub_mul _ _ _)
  set c := ∫ x, (f x - A x) * h (L' x) ∂μ
  have hgg : ∫ x, g x * g x ∂μ ≤ 1 := by
    have := integral_mono (int mg mg bg bg) (integrable_const (μ := μ) (1 : ℝ)) fun x => by
      have := (mul_le_of_le_one_left (abs_nonneg _) (bg x)).trans (bg x)
      rwa [← abs_mul, abs_mul_self] at this
    simpa using this
  have hpos : 0 ≤ ∫ x, (A' x - A x - c * g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hexp : ∫ x, (A' x - A x - c * g x) ^ 2 ∂μ =
      ∫ x, A' x * A' x ∂μ + ∫ x, A x * A x ∂μ + c ^ 2 * ∫ x, g x * g x ∂μ -
        2 * ∫ x, A' x * A x ∂μ - 2 * c * ∫ x, A' x * g x ∂μ + 2 * c * ∫ x, A x * g x ∂μ := by
    have i1 : Integrable (fun x => A' x * A' x + A x * A x) μ :=
      (int mA' mA' bA' bA').add (int mA mA bA bA)
    have i2 : Integrable (fun x => A' x * A' x + A x * A x + c ^ 2 * (g x * g x)) μ :=
      i1.add ((int mg mg bg bg).const_mul _)
    have i3 : Integrable (fun x => A' x * A' x + A x * A x + c ^ 2 * (g x * g x) -
        2 * (A' x * A x)) μ := i2.sub ((int mA' mA bA' bA).const_mul _)
    have i4 : Integrable (fun x => A' x * A' x + A x * A x + c ^ 2 * (g x * g x) -
        2 * (A' x * A x) - 2 * c * (A' x * g x)) μ := i3.sub ((int mA' mg bA' bg).const_mul _)
    simp only [← integral_const_mul]
    rw [← integral_add (int mA' mA' bA' bA') (int mA mA bA bA),
      ← integral_add i1 ((int mg mg bg bg).const_mul _),
      ← integral_sub i2 ((int mA' mA bA' bA).const_mul _),
      ← integral_sub i3 ((int mA' mg bA' bg).const_mul _),
      ← integral_add i4 ((int mA mg bA bg).const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have hcc : c ^ 2 = c * ∫ x, A' x * g x ∂μ - c * ∫ x, A x * g x ∂μ := by
    rw [← mul_sub, ← hc, sq]
  simp only [pow_two (A _), pow_two (A' _)]
  nlinarith

end Average

section Indicator

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ]

/-- Test functions with values in `[0, 1]` can be replaced by the indicators of level sets: a
product of such functions is an average of products of indicators. -/
theorem exists_abs_integral_mul_prod_le_indicator {K : Ω → ℝ} (hK : Measurable K) {C : ℝ}
    (hC : ∀ x, |K x| ≤ C) {u : κ → Ω → ℝ} (hu : ∀ i, Measurable (u i))
    (hu01 : ∀ i x, u i x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t : κ → I, |∫ x, K x * ∏ i, u i x ∂μ| ≤
      |∫ x, K x * ∏ i, {x | (t i : ℝ) < u i x}.indicator 1 x ∂μ| := by
  have hprod : ∀ x, ∏ i, u i x = ∫ t : κ → I, ∏ i, {x | (t i : ℝ) < u i x}.indicator 1 x := by
    intro x
    have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
      fun (i : κ) (s : I) => {x | (s : ℝ) < u i x}.indicator (1 : Ω → ℝ) x
    refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) h.symm
    have : (fun s : I => {x | (s : ℝ) < u i x}.indicator (1 : Ω → ℝ) x) =
        (Set.Iio (⟨u i x, hu01 i x⟩ : I)).indicator 1 := by
      ext s
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iio, ← Subtype.coe_lt_coe,
        Pi.one_apply]
    rw [this, integral_indicator_one measurableSet_Iio, measureReal_def, unitInterval.volume_Iio,
      ENNReal.toReal_ofReal (hu01 i x).1]
  have hmeas : Measurable (Function.uncurry fun (x : Ω) (t : κ → I) =>
      K x * ∏ i, {x | (t i : ℝ) < u i x}.indicator (1 : Ω → ℝ) x) := by
    refine (hK.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun i _ => ?_)
    have hs : MeasurableSet {q : Ω × (κ → I) | (q.2 i : ℝ) < u i q.1} :=
      measurableSet_lt (measurable_subtypeVal.comp ((measurable_pi_apply i).comp measurable_snd))
        ((hu i).comp measurable_fst)
    exact (measurable_const (a := (1 : ℝ))).indicator hs
  have hb : ∀ x (t : κ → I),
      |K x * ∏ i, {x | (t i : ℝ) < u i x}.indicator (1 : Ω → ℝ) x| ≤ C := fun x t => by
    have h01 : ∀ i, {x | (t i : ℝ) < u i x}.indicator (1 : Ω → ℝ) x ∈ Set.Icc (0 : ℝ) 1 :=
      fun i => by by_cases h : (t i : ℝ) < u i x <;> simp [h]
    rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => (h01 i).1)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (Finset.prod_le_one₀ (fun i _ => (h01 i).1) fun i _ => (h01 i).2)).trans (hC x)
  have hint : Integrable (Function.uncurry fun (x : Ω) (t : κ → I) =>
      K x * ∏ i, {x | (t i : ℝ) < u i x}.indicator (1 : Ω → ℝ) x) (μ.prod volume) :=
    Integrable.of_bound hmeas.aestronglyMeasurable C (ae_of_all _ fun q => hb q.1 q.2)
  have hswap : ∫ x, K x * ∏ i, u i x ∂μ =
      ∫ t : κ → I, ∫ x, K x * ∏ i, {x | (t i : ℝ) < u i x}.indicator 1 x ∂μ := by
    rw [← integral_integral_swap hint]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hprod x, integral_const_mul]
  obtain ⟨t, ht⟩ := exists_integral_le hint.integral_prod_right.abs
  exact ⟨t, hswap ▸ (abs_integral_le_integral_abs.trans ht)⟩

end Indicator

variable {n : ℕ} {ι κ κ' : Type*}

/-- The level sets of `c` form a measurable partition of the space of the coordinates of the
nonempty subsets of `n` vertices, symmetric in the vertices. -/
structure IsSymmPartition (c : (LowerFace (Fin n) (n + 1) → I) → κ) : Prop where
  measurableSet_preimage : ∀ a, MeasurableSet (c ⁻¹' {a})
  symm : ∀ (τ : Equiv.Perm (Fin n)) (y), c (pullback τ.toEmbedding y) = c y

/-- The parts of the `n + 1` faces of codimension one of a point. -/
def cellLabel (c : (LowerFace (Fin n) (n + 1) → I) → κ) (x : LowerFace (Fin (n + 1)) (n + 1) → I) :
    Fin (n + 1) → κ := fun i => c (pullback i.succAboveEmb x)

namespace IsSymmPartition

variable {c : (LowerFace (Fin n) (n + 1) → I) → κ} {c' : (LowerFace (Fin n) (n + 1) → I) → κ'}

theorem prodMk (hc : IsSymmPartition c) (hc' : IsSymmPartition c') :
    IsSymmPartition fun y => (c y, c' y) where
  measurableSet_preimage a := by
    convert (hc.measurableSet_preimage a.1).inter (hc'.measurableSet_preimage a.2) using 1
    ext y
    simp [Prod.ext_iff]
  symm τ y := by rw [hc.symm, hc'.symm]

theorem comp [Finite κ] (hc : IsSymmPartition c) (g : κ → κ') :
    IsSymmPartition fun y => g (c y) where
  measurableSet_preimage a := by
    have : (fun y => g (c y)) ⁻¹' {a} = ⋃ b ∈ {b | g b = a}, c ⁻¹' {b} := by
      ext y
      simp
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun b _ => hc.measurableSet_preimage b
  symm τ y := by rw [hc.symm]

theorem apply_pullback_eq_of_range_eq {V : Type*} (hc : IsSymmPartition c) {φ ψ : Fin n ↪ V}
    (h : Set.range φ = Set.range ψ) (x : LowerFace V (n + 1) → I) :
    c (pullback φ x) = c (pullback ψ x) := by
  let τ : Equiv.Perm (Fin n) := (Equiv.ofInjective φ φ.injective).trans
    ((Equiv.subtypeEquivRight fun v => by rw [h]).trans (Equiv.ofInjective ψ ψ.injective).symm)
  have hτ : τ.toEmbedding.trans ψ = φ := by
    ext i
    exact congrArg Subtype.val ((Equiv.ofInjective ψ ψ.injective).apply_symm_apply _)
  rw [← hτ, pullback_trans]
  exact hc.symm τ _

theorem measurableSet_cellLabel (hc : IsSymmPartition c) (a : Fin (n + 1) → κ) :
    MeasurableSet (cellLabel c ⁻¹' {a}) := by
  have : cellLabel c ⁻¹' {a} = ⋂ i, pullback (Fin.succAboveEmb i) ⁻¹' (c ⁻¹' {a i}) := by
    ext x
    simp [cellLabel, funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pullback _ (hc.measurableSet_preimage _)

/-- Permuting the vertices permutes the parts of the faces. -/
theorem cellLabel_pullback (hc : IsSymmPartition c) (τ : Equiv.Perm (Fin (n + 1)))
    (x : LowerFace (Fin (n + 1)) (n + 1) → I) :
    cellLabel c (pullback τ.toEmbedding x) = cellLabel c x ∘ τ := by
  funext i
  rw [cellLabel, ← pullback_trans, Function.comp_apply, cellLabel]
  refine hc.apply_pullback_eq_of_range_eq ?_ x
  rw [Function.Embedding.coe_trans, Set.range_comp, Fin.coe_succAboveEmb, Fin.coe_succAboveEmb,
    Fin.range_succAbove, Fin.range_succAbove]
  ext j
  simp [← Equiv.eq_symm_apply]

end IsSymmPartition

/-- A point of the simplex with a given face opposite to `i`. -/
noncomputable def extendFace (i : Fin (n + 1)) (y : LowerFace (Fin n) (n + 1) → I) :
    LowerFace (Fin (n + 1)) (n + 1) → I :=
  Function.extend (LowerFace.map i.succAboveEmb) y 0

theorem extendFace_map (i : Fin (n + 1)) (y : LowerFace (Fin n) (n + 1) → I)
    (s : LowerFace (Fin n) (n + 1)) : extendFace i y (s.map i.succAboveEmb) = y s :=
  (LowerFace.map_injective _).extend_apply _ _ s

theorem measurable_extendFace (i : Fin (n + 1)) :
    Measurable (extendFace i : (LowerFace (Fin n) (n + 1) → I) → _) :=
  Measurable.of_eval fun t => by
    by_cases ht : ∃ s : LowerFace (Fin n) (n + 1), s.map i.succAboveEmb = t
    · obtain ⟨s, rfl⟩ := ht
      simp only [extendFace_map]
      exact measurable_pi_apply s
    · simp only [extendFace, Function.extend_apply' _ _ _ ht]
      exact measurable_const

theorem exists_map_succAboveEmb {i : Fin (n + 1)} {t : LowerFace (Fin (n + 1)) (n + 1)}
    (ht : i ∉ t.val) : ∃ s : LowerFace (Fin n) (n + 1), s.map i.succAboveEmb = t := by
  have hsub : t.val ⊆ Finset.univ.map i.succAboveEmb := fun j hj => by
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := i) fun h => ht (h ▸ hj)
    exact Finset.mem_map_of_mem _ (Finset.mem_univ l)
  obtain ⟨u, -, hu⟩ := Finset.subset_map_iff.1 hsub
  have hne := t.property.1
  rw [hu] at hne
  exact ⟨⟨u, Finset.map_nonempty.1 hne,
    Nat.lt_succ_of_le ((Finset.card_le_univ u).trans_eq (Fintype.card_fin _))⟩, Subtype.ext hu.symm⟩

/-- The level sets of symmetric test functions form a symmetric partition. -/
theorem IsSymmCutTest.isSymmPartition {u : Fin (n + 1) → (LowerFace (Fin (n + 1)) (n + 1) → I) → ℝ}
    (hu : IsSymmCutTest u) (t : Fin (n + 1) → I) :
    IsSymmPartition fun y (i : Fin (n + 1)) => decide ((t i : ℝ) < u i (extendFace i y)) where
  measurableSet_preimage a := by
    have : (fun y (i : Fin (n + 1)) => decide ((t i : ℝ) < u i (extendFace i y))) ⁻¹' {a} =
        ⋂ i, {y | ((t i : ℝ) < u i (extendFace i y)) ↔ a i = true} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
      exact forall_congr' fun i => by rw [Bool.eq_iff_iff, decide_eq_true_iff]
    rw [this]
    exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const
      ((hu.measurable i).comp (measurable_extendFace i))).iff (MeasurableSet.const _)
  symm τ y := by
    funext i
    let ρ : Equiv.Perm (Fin (n + 1)) :=
      (finSuccEquiv' i).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' i).symm)
    have hρ : ρ i = i := by simp [ρ]
    have hρ' : ∀ j, ρ (i.succAbove j) = i.succAbove (τ j) := fun j => by simp [ρ]
    have : u i (extendFace i (pullback τ.toEmbedding y)) = u i (extendFace i y) := by
      rw [← hu.symm i ρ hρ (extendFace i y)]
      refine hu.dependsOn i fun s hs => ?_
      obtain ⟨s, rfl⟩ := exists_map_succAboveEmb hs
      have hs : (s.map i.succAboveEmb).map ρ.toEmbedding =
          (s.map τ.toEmbedding).map i.succAboveEmb := by
        refine Subtype.ext ?_
        simp only [LowerFace.coe_map, Finset.map_map]
        congr 1
        ext j
        exact congrArg Fin.val (hρ' j)
      rw [extendFace_map, pullback_apply, pullback_apply, hs, extendFace_map]
    simp only [this]

namespace Hypergraphon

/-- **The step hypergraphon** `W_c`: the average of `W` on the cells of the partition `c`. -/
noncomputable def step [Finite κ] (W : Hypergraphon (n + 1))
    {c : (LowerFace (Fin n) (n + 1) → I) → κ} (hc : IsSymmPartition c) : Hypergraphon (n + 1) where
  toFun x := ⟨cellAverage volume (fun y => (W y : ℝ)) (cellLabel c) x,
    cellAverage_mem (measurable_subtypeVal.comp W.measurable) (fun y => (W y).property) x⟩
  measurable' := (measurable_cellAverage hc.measurableSet_cellLabel).subtype_mk
  symm' τ x := by
    refine Subtype.ext ?_
    have hτ := measurePreserving_pullback (k := n + 1) τ.toEmbedding
    have hpre : pullback τ.toEmbedding ⁻¹'
        (cellLabel c ⁻¹' {cellLabel c (pullback τ.toEmbedding x)}) =
        cellLabel c ⁻¹' {cellLabel c x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hc.cellLabel_pullback]
      exact ⟨fun h => τ.surjective.injective_comp_right h, fun h => by rw [h]⟩
    have hS := hc.measurableSet_cellLabel (cellLabel c (pullback τ.toEmbedding x))
    have hW : Measurable fun y => (W y : ℝ) := measurable_subtypeVal.comp W.measurable
    simp only [cellAverage, setAverage_eq]
    have hint : ∫ y in cellLabel c ⁻¹' {cellLabel c (pullback τ.toEmbedding x)}, (W y : ℝ) =
        ∫ y in cellLabel c ⁻¹' {cellLabel c x}, (W y : ℝ) := by
      conv_lhs => rw [← hτ.map_eq]
      rw [setIntegral_map hS hW.aestronglyMeasurable
        hτ.measurable.aemeasurable, hpre]
      simp only [W.symm']
    rw [hint, ← hpre, measureReal_def, measureReal_def, hτ.measure_preimage hS.nullMeasurableSet]

/-- The energy of a partition: the `L²` norm of the step hypergraphon, squared. -/
noncomputable def energy (W : Hypergraphon (n + 1)) (c : (LowerFace (Fin n) (n + 1) → I) → κ) : ℝ :=
  ∫ x, cellAverage volume (fun y => (W y : ℝ)) (cellLabel c) x ^ 2

theorem measurable_coe {k : ℕ} (W : Hypergraphon k) : Measurable fun y => (W y : ℝ) :=
  measurable_subtypeVal.comp W.measurable

theorem energy_le_one [Finite κ] (W : Hypergraphon (n + 1))
    {c : (LowerFace (Fin n) (n + 1) → I) → κ} (hc : IsSymmPartition c) : W.energy c ≤ 1 := by
  have h01 := cellAverage_mem (μ := volume) (L := cellLabel c) W.measurable_coe
    fun y => (W y).property
  have hsq : ∀ x, cellAverage volume (fun y => (W y : ℝ)) (cellLabel c) x ^ 2 ∈
      Set.Icc (0 : ℝ) 1 := fun x => ⟨sq_nonneg _, pow_le_one₀ (h01 x).1 (h01 x).2⟩
  have := integral_mono (integrable_of_mem_Icc (μ := volume)
    ((measurable_cellAverage hc.measurableSet_cellLabel).pow_const 2) hsq)
    (integrable_const (1 : ℝ)) fun x => (hsq x).2
  simpa [energy] using this

/-- A refinement does not decrease the energy. -/
theorem energy_mono [Finite κ] [Finite κ'] (W : Hypergraphon (n + 1))
    {c : (LowerFace (Fin n) (n + 1) → I) → κ} {c' : (LowerFace (Fin n) (n + 1) → I) → κ'}
    (hc : IsSymmPartition c) (hc' : IsSymmPartition c') {r : κ' → κ} (hr : ∀ y, c y = r (c' y)) :
    W.energy c ≤ W.energy c' := by
  have h := integral_cellAverage_sq_add_sq_le (μ := volume) hc.measurableSet_cellLabel
    hc'.measurableSet_cellLabel (r := fun a i => r (a i)) (fun x => funext fun i => hr _)
    W.measurable_coe (fun y => (W y).property) (h := 0) fun _ => by simp
  simpa [energy] using h

/-- If `W` is far from its averages on the cells of `c`, then a partition in `2 ^ (n + 1)` parts
exists such that every common refinement with `c` has more energy. -/
theorem exists_energy_add_sq_le.{u} {κ : Type u} [Finite κ] (W : Hypergraphon (n + 1))
    {c : (LowerFace (Fin n) (n + 1) → I) → κ} (hc : IsSymmPartition c) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ε < symmCutNorm fun x => (W x : ℝ) - W.step hc x) :
    ∃ b : (LowerFace (Fin n) (n + 1) → I) → Fin (n + 1) → Bool, IsSymmPartition b ∧
      ∀ (κ' : Type u) (_ : Finite κ') (c' : (LowerFace (Fin n) (n + 1) → I) → κ')
        (_ : IsSymmPartition c') (r : κ' → κ) (r' : κ' → Fin (n + 1) → Bool),
        (∀ y, c y = r (c' y)) → (∀ y, b y = r' (c' y)) → W.energy c + ε ^ 2 ≤ W.energy c' := by
  obtain ⟨u, hu, hlt⟩ : ∃ u, IsSymmCutTest u ∧
      ε < |∫ x, ((W x : ℝ) - W.step hc x) * ∏ i, u i x| := by
    by_contra! hall
    exact h.not_ge (Real.iSup_le (fun u => hall u.val u.property) hε)
  obtain ⟨t, ht⟩ := exists_abs_integral_mul_prod_le_indicator (μ := volume)
    (W.measurable_coe.sub (W.step hc).measurable_coe) (C := 1) (fun x => abs_sub_le_iff.2
      ⟨by linarith [(W x).property.2, (W.step hc x).property.1],
        by linarith [(W x).property.1, (W.step hc x).property.2]⟩) hu.measurable hu.mem_Icc
  refine ⟨_, hu.isSymmPartition t, fun κ' _ c' hc' r r' hr hr' => ?_⟩
  let g : (Fin (n + 1) → κ') → ℝ := fun a => ∏ i, if r' (a i) i then 1 else 0
  have hg : ∀ x, ∏ i, {x | (t i : ℝ) < u i x}.indicator 1 x = g (cellLabel c' x) := by
    intro x
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : u i (extendFace i (pullback i.succAboveEmb x)) = u i x :=
      hu.dependsOn i fun s hs => by
        obtain ⟨s, rfl⟩ := exists_map_succAboveEmb hs
        rw [extendFace_map, pullback_apply]
    simp only [cellLabel, ← hr', hi, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
      decide_eq_true_eq]
  have hinc := integral_cellAverage_sq_add_sq_le (μ := volume) hc.measurableSet_cellLabel
    hc'.measurableSet_cellLabel (r := fun a i => r (a i)) (fun x => funext fun i => hr _)
    W.measurable_coe (fun y => (W y).property) (h := g) fun a => by
      have h01 : ∀ i, (if r' (a i) i then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := fun i => by
        split_ifs <;> simp
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (h01 i).1)]
      exact Finset.prod_le_one₀ (fun i _ => (h01 i).1) fun i _ => (h01 i).2
  simp only [hg] at ht
  have hsq := pow_le_pow_left₀ hε (hlt.trans_le ht).le 2
  rw [sq_abs] at hsq
  exact (add_le_add_right hsq _).trans hinc

/-- The step hypergraphon only depends on the partition. -/
theorem step_congr [Finite κ] [Finite κ'] (W : Hypergraphon (n + 1))
    {c : (LowerFace (Fin n) (n + 1) → I) → κ} {c' : (LowerFace (Fin n) (n + 1) → I) → κ'}
    (hc : IsSymmPartition c) (hc' : IsSymmPartition c') (h : ∀ y z, c y = c z ↔ c' y = c' z)
    (x : LowerFace (Fin (n + 1)) (n + 1) → I) : W.step hc x = W.step hc' x :=
  Subtype.ext (congrFun (cellAverage_congr fun y z => by
    simp only [funext_iff, cellLabel, h]) x)

/-- **The weak regularity lemma.** For `m` hypergraphons and a symmetric partition `c`, each part of
`c` can be cut in at most `⌈2 ^ (k m / ε²)⌉` parts, `k = n + 1`, so that every hypergraphon is
within `ε` of its averages on the cells, in Zhao's `(k-1)`-cut norm. Zhao's Lemma 5.2 is the case
`k ≥ 2`; the case `k = 1` is an extension, where the averages are exact. -/
theorem exists_symmCutNorm_sub_step_le [Finite κ] {m : ℕ} (W : Fin m → Hypergraphon (n + 1))
    {c : (LowerFace (Fin n) (n + 1) → I) → κ} (hc : IsSymmPartition c) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : (LowerFace (Fin n) (n + 1) → I) → Fin ⌈(2 : ℝ) ^ ((n + 1) * m / ε ^ 2)⌉₊)
      (hr : IsSymmPartition r),
      ∀ i, symmCutNorm (fun x => (W i x : ℝ) - (W i).step (hc.prodMk hr) x) ≤ ε := by
  let M := 2 ^ (n + 1)
  -- after `N` steps, either the partition is regular or the energy is at least `N ε²`
  have key : ∀ N : ℕ, (∃ s < N, ∃ (r : (LowerFace (Fin n) (n + 1) → I) → Fin (M ^ s))
      (hr : IsSymmPartition r),
      ∀ i, symmCutNorm (fun x => (W i x : ℝ) - (W i).step (hc.prodMk hr) x) ≤ ε) ∨
      ∃ r : (LowerFace (Fin n) (n + 1) → I) → Fin (M ^ N), IsSymmPartition r ∧
        N * ε ^ 2 ≤ ∑ i, (W i).energy fun y => (c y, r y) := by
    intro N
    induction N with
    | zero =>
      refine Or.inr ⟨fun _ => 0, ⟨fun a => MeasurableSet.const _, fun _ _ => rfl⟩, ?_⟩
      simpa using Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
    | succ N ih =>
      rcases ih with ⟨s, hs, h⟩ | ⟨r, hr, hN⟩
      · exact Or.inl ⟨s, hs.trans N.lt_succ_self, h⟩
      by_cases hreg : ∀ i, symmCutNorm (fun x => (W i x : ℝ) - (W i).step (hc.prodMk hr) x) ≤ ε
      · exact Or.inl ⟨N, N.lt_succ_self, r, hr, hreg⟩
      push Not at hreg
      obtain ⟨i₀, hi₀⟩ := hreg
      obtain ⟨b, hb, hinc⟩ := (W i₀).exists_energy_add_sq_le (hc.prodMk hr) hε.le hi₀
      let e : Fin (M ^ N) × (Fin (n + 1) → Bool) ≃ Fin (M ^ (N + 1)) :=
        Fintype.equivFinOfCardEq (by simp [M, pow_succ])
      have hr' : IsSymmPartition fun y => e (r y, b y) := (hr.prodMk hb).comp e
      refine Or.inr ⟨_, hr', ?_⟩
      have hstep : ∀ i, (W i).energy (fun y => (c y, r y)) + (if i = i₀ then ε ^ 2 else 0) ≤
          (W i).energy fun y => (c y, e (r y, b y)) := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [ite_true]
          exact hinc _ inferInstance _ (hc.prodMk hr') (fun a => (a.1, (e.symm a.2).1))
            (fun a => (e.symm a.2).2) (fun y => by simp) fun y => by simp
        · simp only [hi, ite_false, add_zero]
          exact (W i).energy_mono (hc.prodMk hr) (hc.prodMk hr')
            (r := fun a => (a.1, (e.symm a.2).1)) fun y => by simp
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀] at hsum
      simp only [Finset.mem_univ, ite_true] at hsum
      push_cast
      linarith
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  rcases key (⌊(m : ℝ) / ε ^ 2⌋₊ + 1) with ⟨s, hs, r, hr, hreg⟩ | ⟨r, hr, hE⟩
  · have hle : M ^ s ≤ ⌈(2 : ℝ) ^ ((n + 1) * m / ε ^ 2)⌉₊ := by
      have hs' : (s : ℝ) ≤ m / ε ^ 2 :=
        (Nat.cast_le.2 (Nat.lt_succ_iff.1 hs)).trans (Nat.floor_le (by positivity))
      have : ((M ^ s : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n + 1) * m / ε ^ 2) := by
        rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hs' (by positivity)
      exact_mod_cast this.trans (Nat.le_ceil _)
    refine ⟨fun y => Fin.castLE hle (r y), hr.comp _, fun i => ?_⟩
    have hx := fun x => (W i).step_congr (hc.prodMk hr) (hc.prodMk (hr.comp (Fin.castLE hle)))
      (fun y z => by simp [Prod.ext_iff]) x
    simpa only [hx] using hreg i
  · have h1 : ∑ i, (W i).energy (fun y => (c y, r y)) ≤ m := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        (W i).energy_le_one (hc.prodMk hr)
    have h2 := Nat.lt_floor_add_one ((m : ℝ) / ε ^ 2)
    rw [div_lt_iff₀ hε2] at h2
    push_cast at hE
    linarith

/-- The weak regularity lemma for the norm with test functions that are not symmetric. The partition
is still symmetric; the bound on the number of parts loses the square of the constant `k ^ k`. -/
theorem exists_cutNorm_sub_step_le [Finite κ] {m : ℕ} (W : Fin m → Hypergraphon (n + 1))
    {c : (LowerFace (Fin n) (n + 1) → I) → κ} (hc : IsSymmPartition c) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : (LowerFace (Fin n) (n + 1) → I) →
        Fin ⌈(2 : ℝ) ^ ((n + 1) * m / (ε / (n + 1) ^ (n + 1)) ^ 2)⌉₊) (hr : IsSymmPartition r),
      ∀ i, cutNorm (fun x => (W i x : ℝ) - (W i).step (hc.prodMk hr) x) ≤ ε := by
  have hpos : (0 : ℝ) < (n + 1) ^ (n + 1) := by positivity
  obtain ⟨r, hr, h⟩ := exists_symmCutNorm_sub_step_le W hc (div_pos hε hpos)
  refine ⟨r, hr, fun i => (cutNorm_le_symmCutNorm (C := 1) ((W i).measurable_coe.sub
    ((W i).step (hc.prodMk hr)).measurable_coe) fun x => abs_sub_le_iff.2
      ⟨by linarith [(W i x).property.2, ((W i).step (hc.prodMk hr) x).property.1],
        by linarith [(W i x).property.1, ((W i).step (hc.prodMk hr) x).property.2]⟩).trans ?_⟩
  have := mul_le_mul_of_nonneg_left (h i) hpos.le
  rw [mul_div_cancel₀ _ hpos.ne'] at this
  push_cast
  exact this

end Hypergraphon

end HypergraphLimits
