/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Exponential.CylindricalSobolevComposition
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Measure.L2SectionIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Function.Holder

/-! # Cylindrical sobolev integral -/

@[expose] public section

/-!
# Integration in the Gaussian Sobolev graph

Measurable `L²` sections, pointwise identification of Bochner integrals, and
closed graph integration; pinned ZH-E6 §7.5, proof of (15).
-/
open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal NNReal
namespace GaussianAnalysis.GaussianSobolev

/-- Sections of a measurable product set form a measurable family in `L²`; the rectangle and
simple-function stage of pinned ZH-E6 §7.5, proof of (15). -/
theorem stronglyMeasurable_indicator_sections {T Ω E : Type*} [MeasurableSpace T]
    [MeasurableSpace Ω] [NormedAddCommGroup E] (P : Measure Ω) [IsFiniteMeasure P]
    (s : Set (T × Ω)) (hs : MeasurableSet s) (c : E) :
    StronglyMeasurable (fun t => indicatorConstLp (μ := P) 2
      (measurable_prodMk_left (x := t) hs) (measure_ne_top P _) c) := by
  classical
  -- Begin with rectangles, then pass through complements and disjoint countable unions.
  induction s, hs using MeasurableSpace.induction_on_inter
      generateFrom_prod.symm isPiSystem_prod with
  | empty => simpa only [Set.preimage_empty, indicatorConstLp_empty] using
      (stronglyMeasurable_const : StronglyMeasurable (fun _ : T => (0 : Lp E 2 P)))
  | basic s hs =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    have he (t : T) : indicatorConstLp (μ := P) 2
        (measurable_prodMk_left (x := t) (ha.prod hb)) (measure_ne_top P _) c =
        a.indicator (fun _ => indicatorConstLp (μ := P) 2 hb (measure_ne_top P _) c) t := by
      by_cases ht : t ∈ a
      · simp only [Set.mk_preimage_prod_right_eq_if, ht, ite_true, Set.indicator_of_mem ht]
      · simp only [Set.mk_preimage_prod_right_eq_if, ht, ite_false, indicatorConstLp_empty,
          Set.indicator_of_notMem ht]
    simpa only [he] using stronglyMeasurable_const.indicator ha
  | compl s hs ih =>
    have he (t : T) : indicatorConstLp (μ := P) 2
        (measurable_prodMk_left (x := t) hs.compl) (measure_ne_top P _) c =
        Lp.const 2 P c - indicatorConstLp (μ := P) 2
          (measurable_prodMk_left (x := t) hs) (measure_ne_top P _) c := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurable_prodMk_left (x := t)
        hs.compl)
        (hμs := measure_ne_top P _) (c := c),
        Lp.coeFn_sub (Lp.const 2 P c) (indicatorConstLp (μ := P) 2
          (measurable_prodMk_left (x := t) hs) (measure_ne_top P _) c),
        Lp.coeFn_const (μ := P) (p := 2) c,
        indicatorConstLp_coeFn (p := 2) (hs := measurable_prodMk_left (x := t) hs)
          (hμs := measure_ne_top P _) (c := c)] with x h1 h2 h3 h4
      rw [h1, h2]
      change _ = (Lp.const 2 P c) x - (indicatorConstLp (μ := P) 2
        (measurable_prodMk_left (x := t) hs) (measure_ne_top P _) c) x
      rw [h3, h4]
      by_cases hx : (t,x) ∈ s <;> simp [Set.indicator, hx]
    simp only [he]
    exact stronglyMeasurable_const.sub ih
  | iUnion f hfd hfm ih =>
    let g (n : ℕ) (t : T) := ⋃ i ∈ Finset.range n, Prod.mk t ⁻¹' f i
    have hgm (n : ℕ) (t : T) : MeasurableSet (g n t) :=
      Finset.measurableSet_biUnion _ fun i _ => measurable_prodMk_left (x := t) (hfm i)
    have he (n : ℕ) (t : T) : indicatorConstLp (μ := P) 2 (hgm n t)
        (measure_ne_top P _) c = ∑ i ∈ Finset.range n,
          indicatorConstLp (μ := P) 2 (measurable_prodMk_left (x := t) (hfm i))
            (measure_ne_top P _) c := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hgm n t)
        (hμs := measure_ne_top P _) (c := c), Lp.coeFn_fun_finsetSum (Finset.range n)
          (fun i => indicatorConstLp (μ := P) 2 (measurable_prodMk_left (x := t) (hfm i))
            (measure_ne_top P _) c),
        ae_all_iff.mpr (fun i => indicatorConstLp_coeFn (p := 2)
          (hs := measurable_prodMk_left (x := t) (hfm i)) (hμs := measure_ne_top P _) (c := c))]
        with x h1 h2 h3
      rw [h1, h2]
      simp_rw [h3]
      exact Finset.indicator_biUnion_apply (Finset.range n) (fun i => Prod.mk t ⁻¹' f i)
        (fun i _ j _ hij => (hfd hij).preimage (Prod.mk t)) x
    have hsm (n : ℕ) : StronglyMeasurable (fun t => indicatorConstLp (μ := P) 2
        (hgm n t) (measure_ne_top P _) c) := by
      simpa only [he] using Finset.stronglyMeasurable_fun_sum (Finset.range n) (fun i _ => ih i)
    apply stronglyMeasurable_of_tendsto atTop hsm
    apply tendsto_pi_nhds.mpr
    intro t
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n =>
      memLp_indicator_const 2 (hgm n t).nullMeasurableSet c (Or.inr (measure_ne_top P _))) _
        (memLp_indicator_const 2
          (measurable_prodMk_left (x := t) (MeasurableSet.iUnion hfm)).nullMeasurableSet c
          (Or.inr (measure_ne_top P _)))).mpr
    apply tendsto_eLpNorm_two_of_eventually_zero _ (fun _ => 2 * ‖c‖)
      (fun n => (stronglyMeasurable_const.indicator (hgm n t)).aestronglyMeasurable.sub
        (stronglyMeasurable_const.indicator (measurable_prodMk_left (x := t) (MeasurableSet.iUnion
          hfm))).aestronglyMeasurable)
      (memLp_const _)
    · intro n
      apply Eventually.of_forall
      intro x
      calc
        _ ≤ ‖(g n t).indicator (fun _ => c) x‖ +
            ‖(Prod.mk t ⁻¹' ⋃ i, f i).indicator (fun _ => c) x‖ := norm_sub_le _ _
        _ ≤ ‖c‖ + ‖c‖ := add_le_add (norm_indicator_le_norm_self _ _) (norm_indicator_le_norm_self _
          _)
        _ = ‖2 * ‖c‖‖ := by rw [Real.norm_of_nonneg (by positivity)]; ring
    · apply Eventually.of_forall
      intro x
      by_cases hx : (t,x) ∈ ⋃ i, f i
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        filter_upwards [eventually_ge_atTop (i+1)] with n hn
        have hxg : x ∈ g n t := Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (by omega), hi⟩
        change (g n t).indicator (fun _ => c) x - (Prod.mk t ⁻¹' ⋃ i, f i).indicator (fun _ => c) x
          = 0
        simp only [Set.indicator_of_mem hxg, Set.indicator_of_mem (show x ∈ Prod.mk t ⁻¹' ⋃ i,
          f i from hx), sub_self]
      · apply Eventually.of_forall
        intro n
        have hxg : x ∉ g n t := fun h => hx (by
          obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp h
          exact Set.mem_iUnion.mpr ⟨i, hi⟩)
        change (g n t).indicator (fun _ => c) x - (Prod.mk t ⁻¹' ⋃ i, f i).indicator (fun _ => c) x
          = 0
        simp only [Set.indicator_of_notMem hxg, Set.indicator_of_notMem (show x ∉ Prod.mk t ⁻¹' ⋃ i,
          f i from hx), sub_self]


/-- Simple functions on a product have strongly measurable `L²` sections; pinned ZH-E6 §7.5,
graph-norm integration in (15). -/
theorem simple_L2_sections {T Ω E : Type*} [MeasurableSpace T]
    [MeasurableSpace Ω] [NormedAddCommGroup E] (P : Measure Ω) [IsFiniteMeasure P]
    (q : SimpleFunc (T × Ω) E) :
    ∃ u : T → Lp E 2 P, StronglyMeasurable u ∧
      ∀ t, MemLp (fun s => q (t,s)) 2 P ∧ (u t : Ω → E) =ᵐ[P] fun s => q (t,s) := by
  classical
  induction q using SimpleFunc.induction with
  | @const c a hs =>
    refine ⟨fun t => indicatorConstLp (μ := P) 2
      (measurable_prodMk_left (x := t) hs) (measure_ne_top P _) c,
      stronglyMeasurable_indicator_sections P _ hs c, fun t => ?_⟩
    have he : (fun s => (SimpleFunc.piecewise a hs (SimpleFunc.const _ c) (SimpleFunc.const _ 0))
      (t,s)) =
        (Prod.mk t ⁻¹' a).indicator (fun _ => c) := by
      funext x
      simp only [SimpleFunc.piecewise_apply, SimpleFunc.const_apply, Set.indicator_apply,
        Set.mem_preimage]
    rw [he]
    exact ⟨memLp_indicator_const 2 (measurable_prodMk_left (x := t) hs).nullMeasurableSet c
      (Or.inr (measure_ne_top P _)), indicatorConstLp_coeFn⟩
  | @add a b _ ha hb =>
    obtain ⟨u, hum, hu⟩ := ha
    obtain ⟨v, hvm, hv⟩ := hb
    refine ⟨u+v, hum.add hvm, fun t => ⟨(hu t).1.add (hv t).1, ?_⟩⟩
    filter_upwards [Lp.coeFn_add (u t) (v t), (hu t).2, (hv t).2] with s h1 h2 h3
    simpa only [Pi.add_apply, FunLike.coe_add] using h1.trans (congrArg₂ (·+·) h2 h3)


/-- Jointly measurable functions with almost everywhere `L²` sections admit measurable `L²`
representatives; pinned ZH-E6 §7.5, graph-norm integration in (15). -/
theorem exists_measurable_L2_sections {T Ω E : Type*} [MeasurableSpace T]
    [MeasurableSpace Ω] [NormedAddCommGroup E] (P : Measure Ω) [IsFiniteMeasure P]
    (ν : Measure T) [SFinite ν] (f : T → Ω → E)
    (hm : AEStronglyMeasurable (fun z : T × Ω => f z.1 z.2) (ν.prod P))
    (hf : ∀ᵐ t ∂ν, MemLp (f t) 2 P) :
    ∃ u : T → Lp E 2 P, AEStronglyMeasurable u ν ∧
      ∀ᵐ t ∂ν, (u t : Ω → E) =ᵐ[P] f t := by
  classical
  borelize E
  let F := hm.mk (fun z : T × Ω => f z.1 z.2)
  have hFm : StronglyMeasurable F := hm.stronglyMeasurable_mk
  have he : ∀ᵐ t ∂ν, f t =ᵐ[P] fun s => F (t,s) := Measure.ae_ae_of_ae_prod hm.ae_eq_mk
  have hF : ∀ᵐ t ∂ν, MemLp (fun s => F (t,s)) 2 P := by
    filter_upwards [he, hf] with t ht hft using (memLp_congr_ae ht).mp hft
  let u (t : T) : Lp E 2 P := if h : MemLp (fun s => F (t,s)) 2 P then
    h.toLp (fun s => F (t,s)) else 0
  have : SeparableSpace (Set.range F ∪ {0} : Set E) := hFm.separableSpace_range_union_singleton
  -- Product simple functions converge in the section norm by dominated convergence.
  let q (n : ℕ) := SimpleFunc.approxOn F hFm.measurable (Set.range F ∪ {0}) 0 (by simp) n
  choose v hvm hv using fun n => simple_L2_sections P (q n)
  have hum : AEStronglyMeasurable u ν := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hvm n).aestronglyMeasurable)
    filter_upwards [hF] with t ht
    have hv' (n : ℕ) : v n t = ((hv n t).1.toLp (fun s => q n (t,s))) := by
      apply Lp.ext
      exact (hv n t).2.trans ((hv n t).1.coeFn_toLp.symm)
    simp only [u, dite_eq_left ht, hv']
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (hv n t).1) _ ht).mpr
    apply tendsto_eLpNorm_two_of_dominated _ (fun s => ‖F (t,s)‖)
      (fun n => ((q n).stronglyMeasurable.comp_measurable
        measurable_prodMk_left).aestronglyMeasurable.sub
        (hFm.comp_measurable measurable_prodMk_left).aestronglyMeasurable) ht.norm
    · intro n
      apply Eventually.of_forall
      intro s
      change ‖q n (t,s) - F (t,s)‖ ≤ ‖‖F (t,s)‖‖
      rw [norm_norm]
      have hn := SimpleFunc.nnNorm_approxOn_le hFm.measurable
        (show (0 : E) ∈ Set.range F ∪ {0} by simp) (t,s) n
      simpa only [q, sub_zero] using (show ‖q n (t,s) - F (t,s)‖ ≤ ‖F (t,s) - 0‖ from hn)
    · apply Eventually.of_forall
      intro s
      have hc : Tendsto (fun n => q n (t,s)) atTop (𝓝 (F (t,s))) :=
        SimpleFunc.tendsto_approxOn hFm.measurable (by simp)
          (subset_closure (Or.inl (Set.mem_range_self (t,s))))
      change Tendsto (fun n => q n (t,s) - F (t,s)) atTop (𝓝 0)
      simpa only [sub_self] using hc.sub (tendsto_const_nhds (x := F (t,s)))
  refine ⟨u, hum, ?_⟩
  filter_upwards [hF, he] with t ht het
  simpa only [u, dite_eq_left ht] using ht.coeFn_toLp.trans het.symm

/-- The closed derivative depends only on almost everywhere classes; pinned ZH-E6 §7.5, graph-norm
integration in (15). -/
theorem has_derivative_congr {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {P : Measure Ω} {W : H → Ω → ℝ}
    {f g : Ω → ℝ} {D E : Ω → H} (hf : has_malliavin_derivative P W f D)
    (hfg : f =ᵐ[P] g) (hDE : D =ᵐ[P] E) : has_malliavin_derivative P W g E := by
  obtain ⟨hf, hD, C, hC, hc, hDc⟩ := hf
  refine ⟨(memLp_congr_ae hfg).mp hf, (memLp_congr_ae hDE).mp hD, C, hC, ?_, ?_⟩
  · exact hc.congr fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub hfg)
  · exact hDc.congr fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub hDE)

/-- Finite linear combinations obey the derivative rule; pinned ZH-E6 §7.5, graph-norm integration
in (15). -/
theorem has_derivative_linear {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) {m : ℕ} (f : Fin m → Ω → ℝ) (D : Fin m → Ω → H)
    (hf : ∀ j, has_malliavin_derivative P W (f j) (D j))
    (L : (Fin m → ℝ) →L[ℝ] ℝ) :
    has_malliavin_derivative P W (fun s => L (fun j => f j s))
      (fun s => ∑ j, L (Pi.single j 1) • D j s) := by
  simpa only [L.hasFDerivAt.fderiv] using smooth_chain P W hW f D hf L L.contDiff ‖L‖₊
    (fun x => by rw [L.hasFDerivAt.fderiv]; exact le_rfl)

/-- The cylindrical Sobolev graph as a linear subspace of the product of the actual `L²` spaces;
pinned ZH-E6 §7.5, graph-norm integration in (15). -/
noncomputable def sobolevGraph {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) : Submodule ℝ (Lp ℝ 2 P × Lp H 2 P) where
  carrier := {u | has_malliavin_derivative P W u.1 u.2}
  zero_mem' := by
    have := hW.2.1.isProbabilityMeasure
    have hz := has_derivative_smooth_coordinates P W hW.1 (fun i : Fin 0 => Fin.elim0 i)
      (fun _ => (0 : ℝ)) contDiff_const (MemLp.zero : MemLp (fun _ : Ω => (0 : ℝ)) 2 P)
      (by
        simp only [Fin.sum_univ_zero]
        change MemLp (0 : Ω → H) 2 P
        exact MemLp.zero)
    apply has_derivative_congr hz
    · exact (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)).symm
    · change (fun _ : Ω => ∑ i : Fin 0, _) =ᵐ[P] (0 : Lp H 2 P)
      simp only [Fin.sum_univ_zero]
      exact (Lp.coeFn_zero (E := H) (p := 2) (μ := P)).symm
  add_mem' := by
    intro u v hu hv
    have ht := has_derivative_linear P W hW ![(u.1 : Ω → ℝ), (v.1 : Ω → ℝ)]
      ![(u.2 : Ω → H), (v.2 : Ω → H)] (fun j => by
        fin_cases j
        · exact hu
        · exact hv)
      ((ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) + ContinuousLinearMap.proj 1)
    have ht' : has_malliavin_derivative P W (fun s => u.1 s + v.1 s)
        (fun s => u.2 s + v.2 s) := by
      simpa only [add_apply, ContinuousLinearMap.proj_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add, one_smul] using ht
    exact has_derivative_congr ht' (Lp.coeFn_add u.1 v.1).symm (Lp.coeFn_add u.2 v.2).symm
  smul_mem' := by
    intro a u hu
    have ht := has_derivative_linear P W hW (fun _ : Fin 1 => (u.1 : Ω → ℝ))
      (fun _ => (u.2 : Ω → H)) (fun _ => hu)
      (a • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ))
    have ht' : has_malliavin_derivative P W (fun s => a • u.1 s) (fun s => a • u.2 s) := by
      simpa only [smul_apply, ContinuousLinearMap.proj_apply, Fin.sum_univ_one,
        Pi.single_eq_same, smul_eq_mul, mul_one] using ht
    exact has_derivative_congr ht' (Lp.coeFn_smul a u.1).symm (Lp.coeFn_smul a u.2).symm

/-- The Sobolev graph is closed in the product norm; pinned ZH-E6 §7.5, graph-norm integration in
(15). -/
theorem isClosed_sobolevGraph {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) : IsClosed (sobolevGraph P W hW : Set (Lp ℝ 2 P × Lp H 2 P)) := by
  -- Closedness passes to limits of the two `L²` coordinates.
  apply IsSeqClosed.isClosed
  intro u z hu huz
  exact closed_graph_provider P W hW (fun n => (u n).1) (fun n => (u n).2) hu
    z.1 z.2 (Lp.memLp _) (Lp.memLp _)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ((continuous_fst.tendsto z).comp huz))
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ((continuous_snd.tendsto z).comp huz))

/-- Simple-function approximation and closedness keep a Bochner integral in the Sobolev graph;
pinned ZH-E6 §7.5, graph-norm integration in (15). -/
theorem integral_mem_sobolevGraph {H Ω T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (ν : Measure T) [IsFiniteMeasure ν] (u : T → Lp ℝ 2 P × Lp H 2 P)
    (hi : Integrable u ν) (hu : ∀ᵐ t ∂ν, u t ∈ sobolevGraph P W hW) :
    (∫ t, u t ∂ν) ∈ sobolevGraph P W hW := by
  by_cases hν : ν = 0
  · simp only [hν, integral_zero_measure, Submodule.zero_mem]
  · have : NeZero ν := ⟨hν⟩
    -- The closed-convex integral theorem is proved by graph-valued simple approximations.
    have hav := (sobolevGraph P W hW).convex.average_mem (isClosed_sobolevGraph P W hW) hu hi
    simpa only [measure_smul_average] using (sobolevGraph P W hW).smul_mem (ν.real Set.univ) hav


/-- A common `L²` majorant makes the family of section classes Bochner integrable; pinned ZH-E6
§7.5, graph-norm integration in (15). -/
theorem integrable_L2_sections_of_bound {T Ω E : Type*} [MeasurableSpace T]
    [MeasurableSpace Ω] [NormedAddCommGroup E] (P : Measure Ω) [IsFiniteMeasure P]
    (ν : Measure T) [IsFiniteMeasure ν] (f : T → Ω → E)
    (u : T → Lp E 2 P) (hm : AEStronglyMeasurable u ν)
    (he : ∀ᵐ t ∂ν, (u t : Ω → E) =ᵐ[P] f t)
    (G : Ω → ℝ) (hG : MemLp G 2 P)
    (hb : ∀ᵐ z ∂ν.prod P, ‖f z.1 z.2‖ ≤ G z.2) : Integrable u ν := by
  apply Integrable.mono' (integrable_const ‖hG.toLp G‖) hm
  filter_upwards [he, Measure.ae_ae_of_ae_prod hb] with t het hbt
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [het, hbt, hG.coeFn_toLp] with s hs hbs hGs
  rw [hs, hGs]
  exact hbs.trans (le_abs_self _)

/-- Graph-norm integration on a finite parameter measure, using the common `L²` majorant; pinned
ZH-E6 §7.5, proof of (15). -/
theorem integral_provider {H Ω T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (ν : Measure T) [IsFiniteMeasure ν] (f : T → Ω → ℝ) (D : T → Ω → H)
    (hf : ∀ᵐ t ∂ν, has_malliavin_derivative P W (f t) (D t))
    (hm : AEStronglyMeasurable (fun z : T × Ω => f z.1 z.2) (ν.prod P))
    (hDm : AEStronglyMeasurable (fun z : T × Ω => D z.1 z.2) (ν.prod P))
    (G : Ω → ℝ) (hG : MemLp G 2 P)
    (hb : ∀ᵐ z ∂ν.prod P, |f z.1 z.2| + ‖D z.1 z.2‖ ≤ G z.2) :
    (∀ᵐ sample ∂P, Integrable (fun t => f t sample) ν ∧ Integrable (fun t => D t sample) ν) ∧
    has_malliavin_derivative P W (fun sample => ∫ t, f t sample ∂ν)
      (fun sample => ∫ t, D t sample ∂ν) := by
  have := hW.2.1.isProbabilityMeasure
  -- The common majorant makes both product integrands integrable.
  have hbf : ∀ᵐ z ∂ν.prod P, ‖f z.1 z.2‖ ≤ G z.2 := hb.mono fun z hz => by
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hz
  have hbD : ∀ᵐ z ∂ν.prod P, ‖D z.1 z.2‖ ≤ G z.2 := hb.mono fun z hz =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans hz
  have hGi := (hG.integrable (by norm_num)).comp_snd ν
  have hfi : Integrable (fun z : T × Ω => f z.1 z.2) (ν.prod P) := hGi.mono' hm hbf
  have hDi : Integrable (fun z : T × Ω => D z.1 z.2) (ν.prod P) := hGi.mono' hDm hbD
  -- Joint measurability yields an integrable family of actual graph pairs.
  obtain ⟨u, hum, hue⟩ := exists_measurable_L2_sections P ν f hm (hf.mono fun _ ht => ht.1)
  obtain ⟨v, hvm, hve⟩ := exists_measurable_L2_sections P ν D hDm (hf.mono fun _ ht => ht.2.1)
  have hui := integrable_L2_sections_of_bound P ν f u hum hue G hG hbf
  have hvi := integrable_L2_sections_of_bound P ν D v hvm hve G hG hbD
  have hgraph : ∀ᵐ t ∂ν, (u t, v t) ∈ sobolevGraph P W hW := by
    filter_upwards [hf, hue, hve] with t ht hut hvt
    exact has_derivative_congr ht hut.symm hvt.symm
  -- Simple graph approximations and closedness put the integral in the graph.
  have hi := integral_mem_sobolevGraph P W hW ν (fun t => (u t, v t)) (hui.prodMk hvi) hgraph
  have hi' : has_malliavin_derivative P W (↑(∫ t, u t ∂ν)) (↑(∫ t, v t ∂ν)) := by
    change has_malliavin_derivative P W (↑(∫ t, (u t, v t) ∂ν).1) (↑(∫ t, (u t, v t) ∂ν).2) at hi
    simpa only [integral_pair hui hvi] using hi
  -- Fubini identifies these two graph coordinates with the prescribed integrals.
  obtain ⟨hfu, heu⟩ := coeFn_integral_L2_sections P ν f hfi u hui hue
  obtain ⟨hDv, hev⟩ := coeFn_integral_L2_sections P ν D hDi v hvi hve
  exact ⟨hfu.and hDv, has_derivative_congr hi' heu hev⟩


end GaussianAnalysis.GaussianSobolev
