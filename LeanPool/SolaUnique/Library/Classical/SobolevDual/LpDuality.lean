/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.FactOneLeOfReal
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# `Lᵖ`–`Lᵖ′` duality with exact norm

For a finite measure `μ`, a finite-dimensional real inner product space `E` and `1 < p < ∞`,
every continuous linear functional `L` on `Lᵖ(μ; E)` is `f ↦ ∫ ⟪g, f⟫ dμ` for some
`g ∈ Lᵖ′(μ; E)`, `p′ = p / (p - 1)`, with `‖g‖ = ‖L‖`
`PLaplace.exists_lp_inner_density_norm_eq`.

Proof. For each vector `e_j` of `stdOrthonormalBasis ℝ E`, the set function
`A ↦ L (1_A e_j)` is a real signed measure (`N1_signedMeasure`; countable additivity from
the convergence in `Lᵖ`, `p < ∞`, of disjoint indicator sums), absolutely continuous with
respect to `μ`. Radon–Nikodym gives densities `g_j`, and `g = ∑ g_j e_j` represents `L` on
indicators (`N1_apply_indicator`). On the truncation sets `{‖g‖ ≤ n}` the truncated density is
bounded, so the pairing with it is continuous on `Lᵖ`; it agrees on indicators, hence everywhere
`Lp.induction`, with `L` composed with multiplication by the indicator of the truncation set.
Testing with `‖g_n‖^{p′-2} g_n` bounds `‖g_n‖_{p′}` by `‖L‖` (`N1_norm_le_of_pairing_le`), and
Fatou's lemma for `eLpNorm` gives `g ∈ Lᵖ′` with `‖g‖_{p′} ≤ ‖L‖`. The representation then
extends from indicators to all of `Lᵖ`, and Hölder gives `‖L‖ ≤ ‖g‖_{p′}`.
-/

public section

open MeasureTheory

namespace PLaplace

section N1Helpers

open Filter
open scoped ENNReal Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- `indicatorConstLp` only depends on the set, not on the proofs attached to it. -/
theorem N1_indicatorConstLp_congr {p : ℝ≥0∞} {s t : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (ht : MeasurableSet t) (hμt : μ t ≠ ∞) (h : s = t) (c : E) :
    indicatorConstLp p hs hμs c = indicatorConstLp p ht hμt c := by
  subst h
  rfl

/-- `indicatorConstLp` is homogeneous in the constant. -/
theorem N1_indicatorConstLp_smul {p : ℝ≥0∞} {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (a : ℝ) (c : E) :
    indicatorConstLp p hs hμs (a • c) = a • indicatorConstLp p hs hμs c := by
  refine Lp.ext ?_
  filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := a • c),
    Lp.coeFn_smul a (indicatorConstLp p hs hμs c),
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := c)] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  by_cases hx : x ∈ s <;> simp [hx]

omit [InnerProductSpace ℝ E] in
/-- A finite sum of indicators of disjoint sets is the indicator of their union. -/
theorem N1_sum_indicatorConstLp {p : ℝ≥0∞} [IsFiniteMeasure μ] {A : ℕ → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) (c : E)
    (S : Finset ℕ) :
    ∑ i ∈ S, indicatorConstLp p (hA i) (measure_ne_top μ (A i)) c =
      indicatorConstLp p (Finset.measurableSet_biUnion S fun i _ => hA i)
        (measure_ne_top μ _) c := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, N1_indicatorConstLp_congr _ _ MeasurableSet.empty (by simp)
      (by simp) c, indicatorConstLp_empty]
  | insert j S hj ih =>
    have hU : MeasurableSet (⋃ i ∈ S, A i) := Finset.measurableSet_biUnion S fun i _ => hA i
    rw [Finset.sum_insert hj, ih,
      N1_indicatorConstLp_congr _ _ ((hA j).union hU) (measure_ne_top μ _)
        (Finset.set_biUnion_insert j S A) c,
      indicatorConstLp_disjoint_union (hA j) hU (measure_ne_top μ _) (measure_ne_top μ _) ?_ c]
    simp only [Set.disjoint_iUnion_right]
    intro i hi
    exact hd fun h => hj (h ▸ hi)

omit [InnerProductSpace ℝ E] in
/-- Countable additivity of `A ↦ 1_A c` in `Lᵖ`, `p < ∞`. -/
theorem N1_hasSum_indicatorConstLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) [IsFiniteMeasure μ]
    {A : ℕ → Set α} (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (c : E) :
    HasSum (fun i => indicatorConstLp p (hA i) (measure_ne_top μ (A i)) c)
      (indicatorConstLp p (MeasurableSet.iUnion hA) (measure_ne_top μ _) c) := by
  have hsum : ∑' i, μ (A i) ≠ ∞ := by
    rw [← measure_iUnion hd hA]
    exact measure_ne_top μ _
  have hμ : Tendsto (fun S : Finset ℕ => μ (symmDiff (⋃ i ∈ S, A i) (⋃ i, A i))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_tsum_compl_atTop_zero hsum) (fun _ => bot_le) (fun S => ?_)
    calc μ (symmDiff (⋃ i ∈ S, A i) (⋃ i, A i)) ≤ μ (⋃ i : {i // i ∉ S}, A i) := by
          refine measure_mono fun x hx => ?_
          rw [Set.mem_symmDiff] at hx
          rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
          · obtain ⟨i, -, hi⟩ := Set.mem_iUnion₂.1 hx1
            exact absurd (Set.mem_iUnion.2 ⟨i, hi⟩) hx2
          · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx1
            have hiS : i ∉ S := fun h => hx2 (Set.mem_biUnion h hi)
            exact Set.mem_iUnion.2 ⟨⟨i, hiS⟩, hi⟩
      _ ≤ ∑' i : {i // i ∉ S}, μ (A i) := measure_iUnion_le _
  have key : Tendsto (fun S : Finset ℕ => ∑ i ∈ S, indicatorConstLp p (hA i)
      (measure_ne_top μ (A i)) c) atTop
      (𝓝 (indicatorConstLp p (MeasurableSet.iUnion hA) (measure_ne_top μ _) c)) := by
    have hfun : (fun S : Finset ℕ => ∑ i ∈ S, indicatorConstLp p (hA i)
        (measure_ne_top μ (A i)) c) = fun S => indicatorConstLp p
          (Finset.measurableSet_biUnion S fun i _ => hA i) (measure_ne_top μ _) c :=
      funext (N1_sum_indicatorConstLp hA hd c)
    rw [hfun]
    exact tendsto_indicatorConstLp_set hp hμ
  exact key

/-- The real signed measure `A ↦ L (1_A c)` attached to a functional on `Lᵖ`, `p < ∞`. -/
noncomputable def N1_signedMeasure {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) [IsFiniteMeasure μ]
    (L : StrongDual ℝ (Lp E p μ)) (c : E) : SignedMeasure α where
  measureOf' s := by
    classical
    exact if hs : MeasurableSet s then L (indicatorConstLp p hs (measure_ne_top μ s) c) else 0
  empty' := by
    simp only [MeasurableSet.empty, ↓reduceDIte]
    rw [indicatorConstLp_empty, map_zero]
  not_measurable' s hs := by
    simp only [hs, ↓reduceDIte]
  m_iUnion' A hA hd := by
    simp only [hA, MeasurableSet.iUnion hA, ↓reduceDIte]
    exact L.hasSum (N1_hasSum_indicatorConstLp hp hA hd c)

theorem N1_signedMeasure_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) [IsFiniteMeasure μ]
    (L : StrongDual ℝ (Lp E p μ)) (c : E) {s : Set α} (hs : MeasurableSet s) :
    N1_signedMeasure hp L c s = L (indicatorConstLp p hs (measure_ne_top μ s) c) := by
  change (N1_signedMeasure hp L c).measureOf' s = _
  simp only [N1_signedMeasure, hs, ↓reduceDIte]

theorem N1_signedMeasure_absolutelyContinuous {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    [IsFiniteMeasure μ] (L : StrongDual ℝ (Lp E p μ)) (c : E) :
    N1_signedMeasure hp L c ≪ᵥ μ.toENNRealVectorMeasure := by
  intro s hs0
  by_cases hs : MeasurableSet s
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hs0
    rw [N1_signedMeasure_apply hp L c hs]
    have h0 : indicatorConstLp p hs (measure_ne_top μ s) c = 0 := by
      refine Lp.ext ?_
      filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := measure_ne_top μ s)
        (c := c), Lp.coeFn_zero E p μ, measure_eq_zero_iff_ae_notMem.1 hs0] with x h1 h2 h3
      rw [h1, h2, Set.indicator_of_notMem h3, Pi.zero_apply]
    rw [h0, map_zero]
  · exact VectorMeasure.not_measurable _ hs

/-- The Radon–Nikodym density of `A ↦ L (1_A c)` represents it on measurable sets. -/
theorem N1_setIntegral_rnDeriv {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) [IsFiniteMeasure μ]
    (L : StrongDual ℝ (Lp E p μ)) (c : E) {s : Set α} (hs : MeasurableSet s) :
    ∫ x in s, (N1_signedMeasure hp L c).rnDeriv μ x ∂μ =
      L (indicatorConstLp p hs (measure_ne_top μ s) c) := by
  rw [← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs,
    SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ (N1_signedMeasure_absolutelyContinuous hp L c),
    N1_signedMeasure_apply hp L c hs]

/-- The candidate density `∑ⱼ gⱼ eⱼ` of a functional on `Lᵖ(μ; E)`. -/
noncomputable def N1_density [FiniteDimensional ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    [IsFiniteMeasure μ] (L : StrongDual ℝ (Lp E p μ)) : α → E := fun x =>
  ∑ j, (N1_signedMeasure hp L (stdOrthonormalBasis ℝ E j)).rnDeriv μ x •
    stdOrthonormalBasis ℝ E j

theorem N1_density_stronglyMeasurable [FiniteDimensional ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) [IsFiniteMeasure μ] (L : StrongDual ℝ (Lp E p μ)) :
    StronglyMeasurable (N1_density hp L) :=
  Finset.stronglyMeasurable_fun_sum _ fun _ _ =>
    (SignedMeasure.measurable_rnDeriv _ _).stronglyMeasurable.smul_const _

/-- The density represents `L` on indicators of measurable sets. -/
theorem N1_apply_indicator [FiniteDimensional ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    [IsFiniteMeasure μ] (L : StrongDual ℝ (Lp E p μ)) {s : Set α} (hs : MeasurableSet s)
    (c : E) :
    L (indicatorConstLp p hs (measure_ne_top μ s) c) =
      ∫ x in s, inner ℝ (N1_density hp L x) c ∂μ := by
  let Ψ : E →ₗ[ℝ] ℝ :=
    { toFun := fun c => L (indicatorConstLp p hs (measure_ne_top μ s) c)
      map_add' := fun a b => by simp only [← indicatorConstLp_add, map_add]
      map_smul' := fun a b => by
        simp only [N1_indicatorConstLp_smul, map_smul, RingHom.id_apply] }
  have h1 : L (indicatorConstLp p hs (measure_ne_top μ s) c) =
      ∑ j, inner ℝ (stdOrthonormalBasis ℝ E j) c *
        L (indicatorConstLp p hs (measure_ne_top μ s) (stdOrthonormalBasis ℝ E j)) := by
    change Ψ c = _
    conv_lhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  have h2 : ∀ x, inner ℝ (N1_density hp L x) c = ∑ j, inner ℝ (stdOrthonormalBasis ℝ E j) c *
      (N1_signedMeasure hp L (stdOrthonormalBasis ℝ E j)).rnDeriv μ x := by
    intro x
    simp only [N1_density, sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  rw [h1]
  simp_rw [h2]
  rw [integral_finsetSum _ fun j _ =>
    ((SignedMeasure.integrable_rnDeriv _ _).integrableOn).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, N1_setIntegral_rnDeriv hp L _ hs]

omit [InnerProductSpace ℝ E] in
/-- The `Lʳ` norm as an integral, `0 < r < ∞`. -/
theorem N1_norm_eq_integral {r : ℝ} (hr : 0 < r) (F : Lp E (ENNReal.ofReal r) μ) :
    ‖F‖ = (∫ x, ‖F x‖ ^ r ∂μ) ^ r⁻¹ := by
  rw [Lp.norm_def, (Lp.memLp F).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hr).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal
    (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)]

/-- Hölder's inequality for the pairing `∫ ⟪G, f⟫`. -/
theorem N1_abs_integral_inner_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate q p] (G : Lp E q μ)
    (f : Lp E p μ) : |∫ x, inner ℝ (G x) (f x) ∂μ| ≤ ‖G‖ * ‖f‖ := by
  have h1 : ∫ x, inner ℝ (G x) (f x) ∂μ =
      L1.integral ((innerSL ℝ (E := E)).holder 1 G f) := by
    rw [L1.integral_eq_integral]
    exact integral_congr_ae ((innerSL ℝ (E := E)).coeFn_holder G f).symm
  have h2 : ‖innerSL ℝ (E := E)‖ ≤ 1 := norm_innerSL_le ℝ
  rw [h1, ← Real.norm_eq_abs]
  calc ‖L1.integral ((innerSL ℝ (E := E)).holder 1 G f)‖
      ≤ ‖(innerSL ℝ (E := E)).holder 1 G f‖ := L1.norm_integral_le _
    _ ≤ ‖innerSL ℝ (E := E)‖ * ‖G‖ * ‖f‖ := (innerSL ℝ (E := E)).norm_holder_apply_apply_le G f
    _ ≤ 1 * ‖G‖ * ‖f‖ := by gcongr
    _ = ‖G‖ * ‖f‖ := by rw [one_mul]

/-- Multiplication by the indicator of a measurable set, as a contraction on `Lᵖ`. -/
theorem N1_exists_indicator_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] [IsFiniteMeasure μ] {A : Set α}
    (hA : MeasurableSet A) :
    ∃ M : Lp E p μ →L[ℝ] Lp E p μ, (∀ f, ‖M f‖ ≤ ‖f‖) ∧
      ∀ (s : Set α) (hs : MeasurableSet s) (c : E),
        M (indicatorConstLp p hs (measure_ne_top μ s) c) =
          indicatorConstLp p (hA.inter hs) (measure_ne_top μ _) c := by
  refine ⟨(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).holderL μ ⊤ p p
    (indicatorConstLp ⊤ hA (measure_ne_top μ A) (1 : ℝ)), fun f => ?_, fun s hs c => ?_⟩
  · rw [ContinuousLinearMap.holderL_apply_apply]
    refine ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).norm_holder_apply_apply_le
      _ f).trans ?_
    have h1 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_lsmul_le
    have h2 : ‖indicatorConstLp ⊤ hA (measure_ne_top μ A) (1 : ℝ)‖ ≤ 1 := by
      refine norm_indicatorConstLp_le.trans ?_
      simp
    calc _ ≤ 1 * 1 * ‖f‖ := by gcongr
      _ = ‖f‖ := by ring
  · rw [ContinuousLinearMap.holderL_apply_apply]
    refine Lp.ext ?_
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).coeFn_holder (r := p)
        (indicatorConstLp ⊤ hA (measure_ne_top μ A) (1 : ℝ))
        (indicatorConstLp p hs (measure_ne_top μ s) c),
      indicatorConstLp_coeFn (p := ⊤) (hs := hA) (hμs := measure_ne_top μ A) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := measure_ne_top μ s) (c := c),
      indicatorConstLp_coeFn (p := p) (hs := hA.inter hs) (hμs := measure_ne_top μ (A ∩ s))
        (c := c)] with x h1 h2 h3 h4
    rw [h1, h4, ContinuousLinearMap.lsmul_apply, h2, h3]
    by_cases hxA : x ∈ A <;> by_cases hxs : x ∈ s <;> simp [hxA, hxs]

/-- A continuous functional that agrees on indicators with the pairing against an `Lᵠ`
function agrees with it everywhere. -/
theorem N1_eq_pairing {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate q p]
    [IsFiniteMeasure μ] (hp : p ≠ ∞) (Λ : StrongDual ℝ (Lp E p μ)) (G : Lp E q μ) (g : α → E)
    {A : Set α} (hA : MeasurableSet A) (hG : G =ᵐ[μ] A.indicator g)
    (hΛ : ∀ (s : Set α) (hs : MeasurableSet s) (c : E),
      Λ (indicatorConstLp p hs (measure_ne_top μ s) c) = ∫ x in A ∩ s, inner ℝ (g x) c ∂μ)
    (f : Lp E p μ) : Λ f = ∫ x, inner ℝ (G x) (f x) ∂μ := by
  have key : ∀ f : Lp E p μ, Λ f = (innerSL ℝ (E := E)).lpPairing μ q p G f := by
    refine Lp.induction hp (fun f => Λ f = (innerSL ℝ (E := E)).lpPairing μ q p G f) ?_ ?_ ?_
    · intro c s hs hμs
      rw [Lp.simpleFunc.coe_indicatorConst]
      refine (hΛ s hs c).trans ?_
      rw [ContinuousLinearMap.lpPairing_eq_integral, ← integral_indicator (hA.inter hs)]
      refine integral_congr_ae ?_
      filter_upwards [hG, indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs.ne)
        (c := c)] with x h1 h2
      rw [innerSL_apply_apply, h1, h2]
      by_cases hxA : x ∈ A <;> by_cases hxs : x ∈ s <;> simp [hxA, hxs]
    · intro f₁ f₂ _ _ _ h₁ h₂
      exact (map_add Λ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add _ _ _).symm)
    · exact isClosed_eq Λ.continuous ((innerSL ℝ (E := E)).lpPairing μ q p G).continuous
  rw [key f, ContinuousLinearMap.lpPairing_eq_integral]
  rfl

/-- Norming: a bounded `h` whose pairing is bounded by `C ‖f‖ₚ` has `‖h‖_q ≤ C`. -/
theorem N1_norm_le_of_pairing_le {p q : ℝ} (hpq : p.HolderConjugate q) [IsFiniteMeasure μ]
    (h : α → E) (hh : StronglyMeasurable h) (B : ℝ) (hB : ∀ x, ‖h x‖ ≤ B) (C : ℝ)
    (hC0 : 0 ≤ C)
    (hC : ∀ f : Lp E (ENNReal.ofReal p) μ, ∫ x, inner ℝ (h x) (f x) ∂μ ≤ C * ‖f‖) :
    (∫ x, ‖h x‖ ^ q ∂μ) ^ q⁻¹ ≤ C := by
  have hq1 : 1 < q := hpq.symm.lt
  have hnormH : ∀ x, ‖‖h x‖ ^ (q - 2) • h x‖ = ‖h x‖ ^ (q - 1) := by
    intro x
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases (norm_nonneg (h x)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith : q - 1 ≠ 0), mul_zero]
    · rw [show q - 2 = (q - 1) - 1 by ring, Real.rpow_sub_one hpos.ne',
        div_mul_cancel₀ _ hpos.ne']
  have hinner : ∀ x, inner ℝ (h x) (‖h x‖ ^ (q - 2) • h x) = ‖h x‖ ^ q := by
    intro x
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rcases (norm_nonneg (h x)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith : q ≠ 0)]
      simp
    · rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
      norm_num
  have hpowH : ∀ x, ‖‖h x‖ ^ (q - 2) • h x‖ ^ p = ‖h x‖ ^ q := by
    intro x
    rw [hnormH, ← Real.rpow_mul (norm_nonneg _), hpq.symm.sub_one_mul_conj]
  have hH_meas : StronglyMeasurable fun x => ‖h x‖ ^ (q - 2) • h x :=
    (hh.norm.measurable.pow_const _).stronglyMeasurable.smul hh
  have hH_mem : MemLp (fun x => ‖h x‖ ^ (q - 2) • h x) (ENNReal.ofReal p) μ := by
    refine MemLp.of_bound hH_meas.aestronglyMeasurable (B ^ (q - 1)) (ae_of_all _ fun x => ?_)
    rw [hnormH]
    exact Real.rpow_le_rpow (norm_nonneg _) (hB x) (by linarith)
  have hI0 : 0 ≤ ∫ x, ‖h x‖ ^ q ∂μ := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have h1 : ∫ x, inner ℝ (h x) (hH_mem.toLp _ x) ∂μ = ∫ x, ‖h x‖ ^ q ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hH_mem.coeFn_toLp] with x hx
    rw [hx, hinner]
  have h2 : ‖hH_mem.toLp _‖ = (∫ x, ‖h x‖ ^ q ∂μ) ^ p⁻¹ := by
    rw [N1_norm_eq_integral hpq.pos]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hH_mem.coeFn_toLp] with x hx
    rw [hx, hpowH]
  have key : ∫ x, ‖h x‖ ^ q ∂μ ≤ C * (∫ x, ‖h x‖ ^ q ∂μ) ^ p⁻¹ := by
    have := hC (hH_mem.toLp _)
    rwa [h1, h2] at this
  rcases hI0.eq_or_lt with hI | hI
  · rw [← hI, Real.zero_rpow (inv_ne_zero hpq.symm.ne_zero)]
    exact hC0
  · rw [← hpq.one_sub_inv, Real.rpow_sub hI, Real.rpow_one,
      div_le_iff₀ (Real.rpow_pos_of_pos hI _)]
    exact key

end N1Helpers

section N1Main

open Filter
open scoped ENNReal Topology

/-- The duality statement (same statement as the target below). -/
theorem N1_exists_lp_inner_density_norm_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)]
    (L : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)) :
    ∃ g : Lp E (ENNReal.ofReal (p / (p - 1))) μ,
      (∀ f : Lp E (ENNReal.ofReal p) μ, L f = ∫ x, inner ℝ (g x) (f x) ∂μ) ∧ ‖g‖ = ‖L‖ := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hq_pos : 0 < p / (p - 1) := hpq.symm.pos
  have : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
  have : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
    hpq.symm.ennrealOfReal
  have hP : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hQ0 : ENNReal.ofReal (p / (p - 1)) ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
  have hg_meas : StronglyMeasurable (N1_density hP L) := N1_density_stronglyMeasurable hP L
  have hA : ∀ n : ℕ, MeasurableSet {x | ‖N1_density hP L x‖ ≤ n} := fun n =>
    measurableSet_le hg_meas.norm.measurable measurable_const
  have hgn_meas : ∀ n : ℕ,
      StronglyMeasurable ({x | ‖N1_density hP L x‖ ≤ n}.indicator (N1_density hP L)) :=
    fun n => hg_meas.indicator (hA n)
  have hgn_bdd : ∀ (n : ℕ) x,
      ‖{x | ‖N1_density hP L x‖ ≤ n}.indicator (N1_density hP L) x‖ ≤ n := by
    intro n x
    by_cases hx : x ∈ {x | ‖N1_density hP L x‖ ≤ n}
    · rw [Set.indicator_of_mem hx]
      exact hx
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact Nat.cast_nonneg n
  have hgn_mem : ∀ n : ℕ, MemLp ({x | ‖N1_density hP L x‖ ≤ n}.indicator (N1_density hP L))
      (ENNReal.ofReal (p / (p - 1))) μ := fun n =>
    MemLp.of_bound (hgn_meas n).aestronglyMeasurable n (ae_of_all _ (hgn_bdd n))
  choose M hM_norm hM_ind using fun n : ℕ =>
    N1_exists_indicator_mul (μ := μ) (E := E) (p := ENNReal.ofReal p) (hA n)
  have hbound : ∀ n : ℕ,
      (∫ x, ‖{x | ‖N1_density hP L x‖ ≤ n}.indicator (N1_density hP L) x‖ ^ (p / (p - 1)) ∂μ)
        ^ (p / (p - 1))⁻¹ ≤ ‖L‖ := by
    intro n
    refine N1_norm_le_of_pairing_le hpq _ (hgn_meas n) n (hgn_bdd n) ‖L‖ (norm_nonneg L)
      fun f => ?_
    have hrep := N1_eq_pairing hP (L.comp (M n)) ((hgn_mem n).toLp _) (N1_density hP L) (hA n)
      (hgn_mem n).coeFn_toLp
      (fun s hs c => by
        rw [ContinuousLinearMap.comp_apply, hM_ind n s hs c]
        exact N1_apply_indicator hP L ((hA n).inter hs) c) f
    have hint : ∫ x, inner ℝ ({x | ‖N1_density hP L x‖ ≤ n}.indicator (N1_density hP L) x)
        (f x) ∂μ = ∫ x, inner ℝ (((hgn_mem n).toLp _) x) (f x) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(hgn_mem n).coeFn_toLp] with x hx
      rw [hx]
    rw [hint, ← hrep]
    calc (L.comp (M n)) f ≤ ‖(L.comp (M n)) f‖ := Real.le_norm_self _
      _ ≤ ‖L‖ * ‖M n f‖ := L.le_opNorm _
      _ ≤ ‖L‖ * ‖f‖ := by gcongr; exact hM_norm n f
  have hbound_e : ∀ n : ℕ,
      eLpNorm ({x | ‖N1_density hP L x‖ ≤ n}.indicator (N1_density hP L))
        (ENNReal.ofReal (p / (p - 1))) μ ≤ ENNReal.ofReal ‖L‖ := by
    intro n
    rw [(hgn_mem n).eLpNorm_eq_integral_rpow_norm hQ0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq_pos.le]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hconv : ∀ x, Tendsto (fun n : ℕ =>
      {x | ‖N1_density hP L x‖ ≤ n}.indicator (N1_density hP L) x) atTop
      (𝓝 (N1_density hP L x)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖N1_density hP L x‖⌉₊] with n hn
    exact (Set.indicator_of_mem
      (show x ∈ {x | ‖N1_density hP L x‖ ≤ n} from Nat.ceil_le.1 hn) _).symm
  have hgLp : eLpNorm (N1_density hP L) (ENNReal.ofReal (p / (p - 1))) μ ≤
      ENNReal.ofReal ‖L‖ :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hgn_meas n).aestronglyMeasurable) _
      hg_meas.aestronglyMeasurable (ae_of_all _ hconv)).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hbound_e))
  have hgmem : MemLp (N1_density hP L) (ENNReal.ofReal (p / (p - 1))) μ :=
    hgLp.trans_lt ENNReal.ofReal_lt_top
  have hrep : ∀ f : Lp E (ENNReal.ofReal p) μ,
      L f = ∫ x, inner ℝ (hgmem.toLp _ x) (f x) ∂μ :=
    N1_eq_pairing hP L (hgmem.toLp _) (N1_density hP L) MeasurableSet.univ
      (by rw [Set.indicator_univ]; exact hgmem.coeFn_toLp)
      (fun s hs c => by rw [Set.univ_inter]; exact N1_apply_indicator hP L hs c)
  refine ⟨hgmem.toLp _, hrep, le_antisymm ?_ ?_⟩
  · rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg L) hgLp
  · refine L.opNorm_le_bound (norm_nonneg _) fun f => ?_
    rw [hrep f, Real.norm_eq_abs]
    exact N1_abs_integral_inner_le _ f

end N1Main

/-- `Lᵖ`–`Lᵖ′` duality with exact norm for a finite measure and values in a finite-dimensional
real inner product space, `1 < p < ∞`: every continuous linear functional on `Lᵖ(μ; E)` is
`f ↦ ∫ ⟪g, f⟫ dμ` for some `g ∈ Lᵖ′(μ; E)` with `‖g‖ = ‖L‖`. -/
theorem exists_lp_inner_density_norm_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)]
    (L : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)) :
    ∃ g : Lp E (ENNReal.ofReal (p / (p - 1))) μ,
      (∀ f : Lp E (ENNReal.ofReal p) μ, L f = ∫ x, inner ℝ (g x) (f x) ∂μ) ∧ ‖g‖ = ‖L‖ := by
  exact N1_exists_lp_inner_density_norm_eq hp L

end PLaplace

end
