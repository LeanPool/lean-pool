/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.HypergraphonCounting.Hypergraphon
public import Mathlib.Logic.Function.DependsOn

/-!
# The `(k-1)`-cut norm and the counting lemma for hypergraphons

For a bounded kernel `K` in the coordinates of a `k`-uniform hypergraphon,

`‖K‖ = sup |∫ K(x) ∏_{i < k} u_i(x) dx|`,

over measurable `u_i` with values in `[0, 1]` that only read the coordinates `x_s` with `i ∉ s`.
The counting lemma is `|t(F, U) - t(F, W)| ≤ |F| ‖U - W‖`.

The test functions are not required to be symmetric. In the proof, the factor of an edge
`e' ≠ e`, once the coordinates outside `e` are fixed, is a function of the coordinates in
`e ∩ e'` that has no reason to be symmetric when `|e ∩ e'| ≥ 2`: relabelling `e ∩ e'` also moves the
fixed coordinates. Zhao's norm (arXiv:1302.1634) asks for symmetric test functions, so the norm here
is at least as large as his. `LeanPool.HypergraphonCounting.SymmetricCutNorm` compares the two and
deduces a counting lemma for his norm, with a larger constant.

## Main definitions

* `IsCutTest`: the admissible families of test functions.
* `cutNorm`: the `(k-1)`-cut norm.

## Main results

* `abs_integral_mul_prod_le_cutNorm`: the defining bound.
* `Hypergraphon.abs_homDensity_sub_le`: **the counting lemma**.

## References

* Y. Zhao, *Hypergraph limits: a regularity approach*, Random Structures Algorithms 47 (2015),
  205-226, doi:10.1002/rsa.20537, arXiv:1302.1634.
-/

@[expose] public section

open MeasureTheory unitInterval

namespace HypergraphLimits

variable {V : Type*} {k : ℕ}

/-- The families `(u_i)_{i < k}` of test functions of the `(k-1)`-cut norm: `u_i` is measurable, has
values in `[0, 1]` and only reads the coordinates of the faces that avoid `i`. -/
structure IsCutTest (u : Fin k → (LowerFace (Fin k) k → I) → ℝ) : Prop where
  measurable : ∀ i, Measurable (u i)
  mem_Icc : ∀ i x, u i x ∈ Set.Icc (0 : ℝ) 1
  dependsOn : ∀ i, DependsOn (u i) {s | i ∉ s.val}

/-- The **`(k-1)`-cut norm** of a kernel. It is meaningful for bounded kernels. -/
noncomputable def cutNorm (K : (LowerFace (Fin k) k → I) → ℝ) : ℝ :=
  ⨆ u : {u : Fin k → (LowerFace (Fin k) k → I) → ℝ // IsCutTest u}, |∫ x, K x * ∏ i, u.val i x|

theorem cutNorm_nonneg (K : (LowerFace (Fin k) k → I) → ℝ) : 0 ≤ cutNorm K :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- Testing a kernel bounded by `C` against functions with values in `[0, 1]` gives at most `C`. -/
theorem abs_integral_mul_prod_le_of_mem_Icc {K : (LowerFace (Fin k) k → I) → ℝ} {C : ℝ}
    (hK : ∀ x, |K x| ≤ C) {v : Fin k → (LowerFace (Fin k) k → I) → ℝ}
    (hv : ∀ i x, v i x ∈ Set.Icc (0 : ℝ) 1) : |∫ x, K x * ∏ i, v i x| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure (LowerFace (Fin k) k → I)))
    (f := fun x => K x * ∏ i, v i x) (C := C) (ae_of_all _ fun x => ?_)
  · simpa using h
  · have h0 : 0 ≤ ∏ i, v i x := Finset.prod_nonneg fun i _ => (hv i x).1
    have h1 : ∏ i, v i x ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hv i x).1) fun i _ => (hv i x).2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (hK x)

/-- The defining bound of the cut norm, for a kernel bounded by `C`. -/
theorem abs_integral_mul_prod_le_cutNorm {K : (LowerFace (Fin k) k → I) → ℝ} {C : ℝ}
    (hK : ∀ x, |K x| ≤ C) {u : Fin k → (LowerFace (Fin k) k → I) → ℝ} (hu : IsCutTest u) :
    |∫ x, K x * ∏ i, u i x| ≤ cutNorm K := by
  refine le_ciSup (f := fun u : {u : Fin k → (LowerFace (Fin k) k → I) → ℝ // IsCutTest u} =>
    |∫ x, K x * ∏ i, u.val i x|) ⟨C, ?_⟩ ⟨u, hu⟩
  rintro _ ⟨v, rfl⟩
  exact abs_integral_mul_prod_le_of_mem_Icc hK v.property.mem_Icc

namespace Hypergraphon

variable [Fintype V]

omit [Fintype V] in
/-- The factor of an edge only reads the faces of that edge. -/
theorem edgeFactor_congr (W : Hypergraphon k) (F : TauCeti.UniformHypergraph k V) (e : F.edges)
    {x y : LowerFace V k → I} (h : ∀ t : LowerFace V k, t.val ⊆ e.val → x t = y t) :
    W.edgeFactor F e x = W.edgeFactor F e y := by
  unfold edgeFactor
  congr 2
  funext s
  refine h _ fun v hv => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hv
  exact edgeEmb_mem _ _ i

/-- One step of the telescoping: replacing `U` by `W` on the edge `e`, the other edges carrying
`U` or `W`, costs at most `‖U - W‖`. -/
theorem abs_integral_sub_mul_prod_le [DecidableEq V] (F : TauCeti.UniformHypergraph k V)
    (U W : Hypergraphon k) (e : F.edges) (c : F.edges → Hypergraphon k) :
    |∫ x, (U.edgeFactor F e x - W.edgeFactor F e x) *
      ∏ e' ∈ Finset.univ.erase e, (c e').edgeFactor F e' x| ≤
      cutNorm fun y => (U y : ℝ) - W y := by
  classical
  have hUW : ∀ y, |(U y : ℝ) - W y| ≤ 1 := fun y =>
    abs_sub_le_iff.2 ⟨by linarith [(U y).property.2, (W y).property.1],
      by linarith [(U y).property.1, (W y).property.2]⟩
  set φ := edgeEmb e.val (F.edge_card e.val e.property) with hφ
  -- a vertex of `e` outside `e'`
  have hex : ∀ e' : F.edges, e' ≠ e → ∃ i : Fin k, φ i ∉ e'.val := by
    intro e' hne
    by_contra! hall
    refine hne (Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm)
    · rw [← Finset.mem_coe, ← range_edgeEmb e.val (F.edge_card e.val e.property)] at hv
      obtain ⟨i, rfl⟩ := hv
      exact hall i
    · rw [F.edge_card e.val e.property, F.edge_card e'.val e'.property]
  rcases (Finset.univ.erase e).eq_empty_or_nonempty with hE | ⟨e₀, he₀⟩
  · rw [hE]
    refine abs_integral_le_of_forall_pullback φ (C := 1) ?_ (fun x => ?_) fun G _ hG _ => ?_
    · simp only [Finset.prod_empty, mul_one]
      exact (U.measurable_edgeFactor F e).sub (W.measurable_edgeFactor F e)
    · simp only [Finset.prod_empty, mul_one]
      exact hUW _
    · have h := abs_integral_mul_prod_le_cutNorm hUW (u := fun _ _ => 1)
        ⟨fun _ => measurable_const, fun _ _ => by simp, fun _ _ _ _ => rfl⟩
      simpa [edgeFactor, ← hφ, hG] using h
  have : Nonempty (Fin k) := ⟨(hex e₀ (Finset.ne_of_mem_erase he₀)).choose⟩
  let j : F.edges → Fin k := fun e' =>
    if h : e' ≠ e then (hex e' h).choose else Classical.arbitrary _
  have hj : ∀ e' ∈ Finset.univ.erase e, φ (j e') ∉ e'.val := fun e' he' => by
    have h := Finset.ne_of_mem_erase he'
    simpa only [j, dite_eq_left h] using (hex e' h).choose_spec
  refine abs_integral_le_of_forall_pullback φ (C := 1) ?_ (fun x => ?_) fun G hGm hG hGdep => ?_
  · exact ((U.measurable_edgeFactor F e).sub (W.measurable_edgeFactor F e)).mul
      (Finset.measurable_fun_prod _ fun e' _ => (c e').measurable_edgeFactor F e')
  · have h0 := Finset.prod_nonneg (s := Finset.univ.erase e)
      fun e' _ => ((c e').edgeFactor_mem F e' x).1
    have h1 := Finset.prod_le_one₀ (s := Finset.univ.erase e)
      (fun e' _ => ((c e').edgeFactor_mem F e' x).1) fun e' _ => ((c e').edgeFactor_mem F e' x).2
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (hUW _)
  · -- group the other edges by the vertex of `e` that they miss
    have h := abs_integral_mul_prod_le_cutNorm hUW
      (u := fun i y => ∏ e' ∈ Finset.univ.erase e with j e' = i, (c e').edgeFactor F e' (G y))
      { measurable := fun i => Finset.measurable_fun_prod _ fun e' _ =>
          ((c e').measurable_edgeFactor F e').comp hGm
        mem_Icc := fun i y => ⟨Finset.prod_nonneg fun e' _ => ((c e').edgeFactor_mem F e' _).1,
          Finset.prod_le_one₀ (fun e' _ => ((c e').edgeFactor_mem F e' _).1)
            fun e' _ => ((c e').edgeFactor_mem F e' _).2⟩
        dependsOn := fun i y y' hy => Finset.prod_congr rfl fun e' he' => by
          obtain ⟨he₁, rfl⟩ := Finset.mem_filter.1 he'
          refine (c e').edgeFactor_congr F e' fun t ht => hGdep y y' t fun s hs => hy s ?_
          intro hmem
          refine hj e' he₁ (ht ?_)
          rw [← hs]
          exact Finset.mem_map_of_mem φ hmem }
    simp_rw [Finset.prod_fiberwise] at h
    simpa only [edgeFactor, ← hφ, hG] using h

/-- The telescoping: if replacing `U` by `W` on one edge costs at most `δ`, whatever `U` or `W` the
other edges carry, then `|t(F, U) - t(F, W)| ≤ |F| δ`. -/
theorem abs_homDensity_sub_le_of_forall_edge [DecidableEq V] (F : TauCeti.UniformHypergraph k V)
    (U W : Hypergraphon k) {δ : ℝ}
    (hδ : ∀ (e : F.edges) (c : F.edges → Hypergraphon k),
      |∫ x, (U.edgeFactor F e x - W.edgeFactor F e x) *
        ∏ e' ∈ Finset.univ.erase e, (c e').edgeFactor F e' x| ≤ δ) :
    |homDensity F U - homDensity F W| ≤ F.edges.card * δ := by
  classical
  let c : Finset F.edges → F.edges → Hypergraphon k := fun T e => if e ∈ T then U else W
  have hint : ∀ T, Integrable fun x => ∏ e, (c T e).edgeFactor F e x := fun T => by
    refine Integrable.of_bound (C := 1) (Finset.measurable_fun_prod _ fun e _ =>
      (c T e).measurable_edgeFactor F e).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Finset.prod_nonneg fun e _ => ((c T e).edgeFactor_mem F e x).1)]
    exact Finset.prod_le_one₀ (fun e _ => ((c T e).edgeFactor_mem F e x).1)
      fun e _ => ((c T e).edgeFactor_mem F e x).2
  have key : ∀ T : Finset F.edges, |(∫ x, ∏ e, (c T e).edgeFactor F e x) - homDensity F W| ≤
      T.card * δ := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [c, homDensity]
    | insert e T he ih =>
      have hstep : (∫ x, ∏ e', (c (insert e T) e').edgeFactor F e' x) -
          ∫ x, ∏ e', (c T e').edgeFactor F e' x =
          ∫ x, (U.edgeFactor F e x - W.edgeFactor F e x) *
            ∏ e' ∈ Finset.univ.erase e, (c T e').edgeFactor F e' x := by
        rw [← integral_sub (hint _) (hint _)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have h1 : ∏ e' ∈ Finset.univ.erase e, (c (insert e T) e').edgeFactor F e' x =
            ∏ e' ∈ Finset.univ.erase e, (c T e').edgeFactor F e' x :=
          Finset.prod_congr rfl fun e' he' => by
            simp [c, Finset.mem_insert, Finset.ne_of_mem_erase he']
        have h2 : c (insert e T) e = U := by simp [c]
        have h3 : c T e = W := by simp [c, he]
        simp only
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
          ← Finset.mul_prod_erase _ (fun e' => (c T e').edgeFactor F e' x) (Finset.mem_univ e),
          h1, h2, h3, sub_mul]
      have h := hδ e (c T)
      rw [← hstep] at h
      rw [Finset.card_insert_of_notMem he]
      push_cast
      calc _ ≤ _ := abs_sub_le _ (∫ x, ∏ e', (c T e').edgeFactor F e' x) _
        _ ≤ _ := by linarith
  simpa [c, homDensity] using key Finset.univ

/-- **Counting lemma for hypergraphons.** For a finite `k`-uniform hypergraph `F`,
`|t(F, U) - t(F, W)| ≤ |F| ‖U - W‖` with the `(k-1)`-cut norm. -/
theorem abs_homDensity_sub_le (F : TauCeti.UniformHypergraph k V) (U W : Hypergraphon k) :
    |homDensity F U - homDensity F W| ≤ F.edges.card * cutNorm fun y => (U y : ℝ) - W y := by
  classical
  exact abs_homDensity_sub_le_of_forall_edge F U W (abs_integral_sub_mul_prod_le F U W)

end Hypergraphon

end HypergraphLimits
