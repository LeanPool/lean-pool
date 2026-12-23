/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.Diffuse
public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Library.Capacity.Outer.Compact
public import LeanPool.SolaUnique.Library.Capacity.Outer.Null
public import LeanPool.SolaUnique.Library.Capacity.Outer.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation
public import LeanPool.SolaUnique.Library.Capacity.Representative.Subsequence
public import LeanPool.SolaUnique.Library.Classical.SmoothMeasureApprox.Load
public import LeanPool.SolaUnique.Library.Classical.SobolevDual.Gradient
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Dual
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.MetricSpace.Polish
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.ScalarComposition

/-!
# Data of the form `f - div g` are diffuse

On a bounded open `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 < p`, a finite signed measure `ν` on `Ω` with
`ν = f - div g` on smooth tests (`f ∈ L¹(Ω)`, `g ∈ Lᵖ'(Ω; ℝⁿ)`) charges no Borel set with polar
image: `ν.totalVariation E = 0` (`PLaplace.DMOP.diffuse_of_representsLoad`).

* Cutoffs (`DD2_exists_cutoff`). For compact `K` with polar image and a bounded open `U ⊇ K`,
  `condenser U p K = 0` (`condenser_eq_zero_iff`), so `smoothCost U p K = 0`
  (`condenser_eq_smoothCost`): there are smooth `φ`, compactly supported in `U`, `φ ≥ 1` near `K`,
  of arbitrarily small gradient energy. With the smooth transition function `s`, `ψ = s ∘ φ` is
  smooth, `[0, 1]`-valued, `= 1` on `K`, supported in `U`, and `|Dψ| ≤ L |Dφ|`; by Hölder,
  `|∫_Ω g · Dψ| ≤ n ‖g‖_{p'} ‖Dψ‖_p` is as small as we like.
* Compact sets (`DD2_apply_compact_eq_zero`). With `U_m = {dist(·, K) < 1/(m+1)} ∩ Ω`,
  `|∫ ψ dν - ν(K)| ≤ |ν|(U_m \ K)` (`DD2_abs_vintegral_sub_le`, through the Jordan decomposition)
  and `|∫_Ω f ψ| ≤ ∫_{U_m} |f|`; so `|ν(K)| ≤ |ν|(U_m \ K) + ∫_{U_m} |f|`, which tends to
  `|ν|(∅) + ∫_K |f| = 0` since `K` is Lebesgue-null (`volume_le_wholeCap`).
* Borel sets (`DD2_apply_eq_zero`): `|ν|` is inner regular on the Polish space `Ω`, and compact
  subsets of a set with polar image have polar image (`wholeCap_mono`).
* Total variation (`DD2_totalVariation_eq_zero`): on a Hahn decomposition `S`, `|ν|(E)` is
  `ν(S ∩ E) - ν(Sᶜ ∩ E)`.
-/

public section

section DD2Helpers

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

/-- Small-energy cutoffs: for compact `K` with polar image inside a bounded open `U`, and `g` in
`Lᵖ'` of a set `Ω` of finite measure, there are smooth `[0, 1]`-valued `ψ`, compactly supported
in `U`, `= 1` on `K`, with `|∫_Ω g · Dψ| ≤ ε`. -/
theorem DD2_exists_cutoff {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {Ω : Set (Fin n → ℝ)} (hΩ : volume Ω ≠ ⊤)
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (hU : Bornology.IsBounded (U : Set (Fin n → ℝ)))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKU : K ⊆ (U : Set (Fin n → ℝ)))
    (hpol : IsPolar p K) {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ (U : Set (Fin n → ℝ)) ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ K, ψ x = 1) ∧
      |∫ x in Ω, dot (g x) (fun i => fderiv ℝ ψ x (Pi.single i 1))| ≤ ε := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 1 ≤ p / (p - 1) := by
    rw [le_div_iff₀ hp1]
    linarith
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  set A : ℝ := (∫ x in Ω, ‖g x‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg (integral_nonneg fun x => by positivity) _
  set s : ℝ := ε / ((n : ℝ) * A + 1) with hs
  have hs0 : 0 < s := by positivity
  have hsε : (n : ℝ) * A * s ≤ ε := by
    rw [hs, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨L, hL0, hL⟩ := exists_bound_deriv_smoothTransition
  set M : ℝ := L ^ p with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg hL0 _
  set η : ℝ := s ^ p / (M + 1) with hη
  have hη0 : 0 < η := by positivity
  have hMη : M * η ≤ s ^ p := by
    have : 0 ≤ s ^ p := by positivity
    rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hcost : Capacity.smoothCost U p K = 0 := by
    rw [← Capacity.condenser_eq_smoothCost hp U hK hKU]
    exact (Capacity.condenser_eq_zero_iff hn hp U hU hKU).2 hpol
  have hlt : Capacity.smoothCost U p K < ENNReal.ofReal η := by
    rw [hcost]
    exact ENNReal.ofReal_pos.2 hη0
  unfold Capacity.smoothCost at hlt
  obtain ⟨φ, hlt⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hφ, hlt⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hφc, hlt⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hφs, hlt⟩ := iInf_lt_iff.1 hlt
  obtain ⟨⟨G, -, hKG, -, hG1⟩, hlt⟩ := iInf_lt_iff.1 hlt
  set ψ : (Fin n → ℝ) → ℝ := Real.smoothTransition ∘ φ with hψdef
  have hψ : ContDiff ℝ ∞ ψ := (Real.smoothTransition.contDiff (n := ⊤)).comp hφ
  have hψc : HasCompactSupport ψ := hφc.comp_left Real.smoothTransition.zero
  have hψs : tsupport ψ ⊆ (U : Set (Fin n → ℝ)) :=
    (tsupport_comp_subset Real.smoothTransition.zero φ).trans hφs
  refine ⟨ψ, hψ, hψc, hψs,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x hx => Real.smoothTransition.one_of_one_le (hG1 x (hKG hx)), ?_⟩
  -- the gradient of `ψ` is pointwise at most `L` times that of `φ`
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hfd : ∀ x, fderiv ℝ ψ x = deriv Real.smoothTransition (φ x) • fderiv ℝ φ x := fun x =>
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (φ x)).hasDerivAt.comp_hasFDerivAt x
        ((hφ1.differentiable one_ne_zero) x).hasFDerivAt).fderiv
  have hb : ∀ x, ‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖ ≤
      L * len (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    intro x
    have he : (fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ) =
        deriv Real.smoothTransition (φ x) • (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
      funext i
      rw [hfd x]
      rfl
    rw [he, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hL _) (PLaplace.norm_le_len _) (norm_nonneg _) hL0
  have hb0 : ∀ x, x ∉ tsupport ψ →
      (fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ) = 0 := by
    intro x hx
    funext i
    simp [fderiv_of_notMem_tsupport ℝ hx]
  have hbc : Continuous fun x => (fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ) :=
    continuous_pi fun i => (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hGc : Continuous fun x => ‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖ :=
    hbc.norm
  have hGs : HasCompactSupport fun x => ‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖ := by
    refine hψc.mono' fun x hx => ?_
    by_contra hxs
    exact hx (by simp only [hb0 x hxs, norm_zero])
  -- the gradient energy of `ψ` on `Ω` is at most `s ^ p`
  have hle : ∫⁻ x in (U : Set (Fin n → ℝ)),
      ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p) ≤ ENNReal.ofReal η :=
    hlt.le
  have hlint : ∫⁻ x in Ω,
      ENNReal.ofReal (‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖ ^ p) ≤
        ENNReal.ofReal (s ^ p) := by
    calc ∫⁻ x in Ω, ENNReal.ofReal (‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖ ^ p)
        ≤ ∫⁻ x, ENNReal.ofReal (‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖ ^ p) :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ x in (U : Set (Fin n → ℝ)),
          ENNReal.ofReal (‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖ ^ p) := by
          refine (setLIntegral_eq_of_support_subset fun x hx => ?_).symm
          by_contra hxU
          refine hx ?_
          simp [hb0 x fun h' => hxU (hψs h'), Real.zero_rpow hp0.ne']
      _ ≤ ∫⁻ x in (U : Set (Fin n → ℝ)), ENNReal.ofReal M *
          ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul hM0]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖ ^ p
              ≤ (L * len (fun i => fderiv ℝ φ x (Pi.single i 1))) ^ p :=
                Real.rpow_le_rpow (norm_nonneg _) (hb x) hp0.le
            _ = M * len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p :=
                Real.mul_rpow hL0 (Real.sqrt_nonneg _)
      _ = ENNReal.ofReal M * ∫⁻ x in (U : Set (Fin n → ℝ)),
          ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal η := by gcongr
      _ = ENNReal.ofReal (M * η) := (ENNReal.ofReal_mul hM0).symm
      _ ≤ ENNReal.ofReal (s ^ p) := ENNReal.ofReal_le_ofReal hMη
  have hT : ∫ x in Ω, ‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖ ^ p ≤ s ^ p := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)
      (hGc.rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint
  have hTp : (∫ x in Ω, ‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖ ^ p) ^ (1 / p) ≤
      s := by
    calc _ ≤ (s ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) hT
            (by positivity)
      _ = s := by rw [one_div, Real.rpow_rpow_inv hs0.le hp0.ne']
  -- Hölder
  have hF : MemLp (fun x => ‖g x‖) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := hg.norm
  have hGm : MemLp (fun x => ‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖)
      (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hGc.memLp_of_hasCompactSupport hGs).restrict _
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun x => norm_nonneg (g x)) (Eventually.of_forall fun x => norm_nonneg _)
    hF hGm
  obtain ⟨C, hC⟩ := hGc.bounded_above_of_compact_support hGs
  have hint : Integrable (fun x => ‖g x‖ * ‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖)
      (volume.restrict Ω) :=
    (hF.integrable (ENNReal.one_le_ofReal.2 hq1)).mul_bdd hGc.aestronglyMeasurable
      (Eventually.of_forall hC)
  calc |∫ x in Ω, dot (g x) (fun i => fderiv ℝ ψ x (Pi.single i 1))|
      ≤ ∫ x in Ω, (n : ℝ) * (‖g x‖ * ‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact abs_dot_le_dim_mul_norm _ _)
    _ = (n : ℝ) * ∫ x in Ω, ‖g x‖ * ‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖ :=
        integral_const_mul _ _
    _ ≤ (n : ℝ) * (A * s) :=
        mul_le_mul_of_nonneg_left (hH.trans (mul_le_mul_of_nonneg_left hTp hA0))
          (Nat.cast_nonneg _)
    _ ≤ ε := by
        rw [← mul_assoc]
        exact hsε

/-- For a finite measure `μ` and a `[0, 1]`-valued `ψ` that is `1` on `K` and `0` off `V ⊇ K`,
`∫ ψ dμ - μ(K)` lies in `[0, μ(V \ K)]`. -/
theorem DD2_integral_sub_mem {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {ψ : X → ℝ} (hψm : Measurable ψ) (hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    {K V : Set X} (hK : MeasurableSet K) (hV : MeasurableSet V) (hKV : K ⊆ V)
    (hK1 : ∀ x ∈ K, ψ x = 1) (hV0 : ∀ x ∉ V, ψ x = 0) :
    0 ≤ ∫ x, ψ x ∂μ - μ.real K ∧ ∫ x, ψ x ∂μ - μ.real K ≤ μ.real (V \ K) := by
  have hint : Integrable ψ μ :=
    Integrable.of_bound hψm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ x).1]
      exact (hψ x).2)
  have h1 : μ.real K ≤ ∫ x, ψ x ∂μ := by
    rw [← integral_indicator_one hK]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hK) hint fun x => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Pi.one_apply, hK1 x hx]
    · rw [Set.indicator_of_notMem hx]
      exact (hψ x).1
  have h2 : ∫ x, ψ x ∂μ ≤ μ.real V := by
    rw [← integral_indicator_one hV]
    refine integral_mono hint ((integrable_const (1 : ℝ)).indicator hV) fun x => ?_
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact (hψ x).2
    · rw [Set.indicator_of_notMem hx, hV0 x hx]
  rw [measureReal_sdiff hKV hK]
  constructor <;> linarith

/-- For a finite signed measure `ν` and a `[0, 1]`-valued `ψ` that is `1` on `K` and `0` off
`V ⊇ K`, `|∫ ψ dν - ν(K)| ≤ |ν|(V \ K)`. -/
theorem DD2_abs_vintegral_sub_le {X : Type*} [MeasurableSpace X] (ν : SignedMeasure X)
    {ψ : X → ℝ} (hψm : Measurable ψ) (hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    {K V : Set X} (hK : MeasurableSet K) (hV : MeasurableSet V) (hKV : K ⊆ V)
    (hK1 : ∀ x ∈ K, ψ x = 1) (hV0 : ∀ x ∉ V, ψ x = 0) :
    |∫ᵛ x, ψ x ∂<•ν - ν K| ≤ ν.totalVariation.real (V \ K) := by
  have hint : ∀ μ : Measure X, [IsFiniteMeasure μ] → μ.toSignedMeasure.Integrable ψ := by
    intro μ _
    change Integrable ψ μ.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hψm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ x).1]
      exact (hψ x).2)
  have hν : ν = ν.toJordanDecomposition.posPart.toSignedMeasure -
      ν.toJordanDecomposition.negPart.toSignedMeasure :=
    ν.toSignedMeasure_toJordanDecomposition.symm
  have hI : ∫ᵛ x, ψ x ∂<•ν = ∫ x, ψ x ∂ν.toJordanDecomposition.posPart -
      ∫ x, ψ x ∂ν.toJordanDecomposition.negPart := by
    calc ∫ᵛ x, ψ x ∂<•ν = ∫ᵛ x, ψ x ∂<•(ν.toJordanDecomposition.posPart.toSignedMeasure -
          ν.toJordanDecomposition.negPart.toSignedMeasure) := by
          rw [← hν]
      _ = _ := by
          rw [VectorMeasure.integral_sub_vectorMeasure (hint _) (hint _),
            VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  have hP := DD2_integral_sub_mem ν.toJordanDecomposition.posPart hψm hψ hK hV hKV hK1 hV0
  have hN := DD2_integral_sub_mem ν.toJordanDecomposition.negPart hψm hψ hK hV hKV hK1 hV0
  have hνK := ν.apply_eq_posPart_real_sub_negPart_real hK
  have hTV : ν.totalVariation.real (V \ K) = ν.toJordanDecomposition.posPart.real (V \ K) +
      ν.toJordanDecomposition.negPart.real (V \ K) := by
    simp only [SignedMeasure.totalVariation]
    exact measureReal_add_apply
  rw [hI, hνK, hTV, abs_le]
  constructor <;> linarith [hP.1, hP.2, hN.1, hN.2]

/-- Inner regularity: a finite signed measure on a Polish space that vanishes on the compact sets
of a hereditary class vanishes on its measurable sets. -/
theorem DD2_apply_eq_zero {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PolishSpace X] (ν : SignedMeasure X) (Pol : Set X → Prop)
    (hmono : ∀ E F, E ⊆ F → Pol F → Pol E) (hcpt : ∀ K, IsCompact K → Pol K → ν K = 0) :
    ∀ F, MeasurableSet F → Pol F → ν F = 0 := by
  intro F hF hpol
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨K, hKF, hKc, hlt⟩ := hF.exists_isCompact_sdiff_lt (μ := ν.totalVariation)
    (measure_ne_top _ F) (ENNReal.ofReal_pos.2 hε).ne'
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hsplit : ν F = ν K + ν (F \ K) := by
    conv_lhs => rw [← Set.union_sdiff_cancel hKF]
    exact VectorMeasure.of_union Set.disjoint_sdiff_right hKm (hF.diff hKm)
  have h1 := ν.norm_le_totalVariation (F \ K)
  have h2 : ν.totalVariation.real (F \ K) < ε := by
    rw [measureReal_def]
    exact ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hlt).trans_eq
      (ENNReal.toReal_ofReal hε.le)
  rw [hsplit, hcpt K hKc (hmono _ _ hKF hpol), zero_add, zero_add, ← Real.norm_eq_abs]
  linarith

/-- A finite signed measure that vanishes on the measurable sets of a hereditary class has total
variation zero on them. -/
theorem DD2_totalVariation_eq_zero {X : Type*} [MeasurableSpace X] (ν : SignedMeasure X)
    (Pol : Set X → Prop) (hmono : ∀ E F, E ⊆ F → Pol F → Pol E)
    (h0 : ∀ F, MeasurableSet F → Pol F → ν F = 0) :
    ∀ E, MeasurableSet E → Pol E → ν.totalVariation E = 0 := by
  intro E hE hpol
  obtain ⟨S, hS, hpos, hneg, hP, hN⟩ := ν.toJordanDecomposition_spec
  have h1 : ν (S ∩ E) = 0 := h0 _ (hS.inter hE) (hmono _ _ Set.inter_subset_right hpol)
  have h2 : ν (Sᶜ ∩ E) = 0 := h0 _ (hS.compl.inter hE) (hmono _ _ Set.inter_subset_right hpol)
  simp only [SignedMeasure.totalVariation]
  rw [add_apply, hP, hN, SignedMeasure.toMeasureOfZeroLE_apply _ hpos hS hE,
    SignedMeasure.toMeasureOfLEZero_apply _ hneg hS.compl hE, add_eq_zero]
  constructor
  · rw [ENNReal.coe_eq_zero]
    exact NNReal.eq (by simpa using h1)
  · rw [ENNReal.coe_eq_zero]
    exact NNReal.eq (by simpa using h2)

/-- A finite signed measure of the form `f - div g` on the bounded open `Ω` vanishes on compact
sets with polar image. -/
theorem DD2_apply_compact_eq_zero {n : ℕ} (hn : 0 < n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {ν : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {f : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (h : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•ν =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
    {K : Set ↥(Problem.dirichlet.carrier Ω)} (hK : IsCompact K)
    (hpol : IsPolar p (Subtype.val '' K)) : ν K = 0 := by
  set K' : Set (Fin n → ℝ) := Subtype.val '' K with hK'
  have hK'c : IsCompact K' := hK.image continuous_subtype_val
  have hK'Ω : K' ⊆ (Ω : Set (Fin n → ℝ)) := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hvol : volume K' = 0 :=
    le_antisymm ((Capacity.volume_le_wholeCap hp K').trans_eq hpol) bot_le
  have hΩfin : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤ := hΩ.measure_lt_top.ne
  -- the neighbourhoods `U m = {dist(·, K') < 1/(m+1)} ∩ Ω`
  let U : ℕ → TopologicalSpace.Opens (Fin n → ℝ) := fun m =>
    ⟨Metric.thickening (1 / ((m : ℝ) + 1)) K' ∩ (Ω : Set (Fin n → ℝ)),
      Metric.isOpen_thickening.inter Ω.isOpen⟩
  have hUΩ : ∀ m, (U m : Set (Fin n → ℝ)) ⊆ (Ω : Set (Fin n → ℝ)) :=
    fun m => Set.inter_subset_right
  have hKU : ∀ m, K' ⊆ (U m : Set (Fin n → ℝ)) := fun m =>
    Set.subset_inter (Metric.self_subset_thickening (by positivity) K') hK'Ω
  have hUanti : Antitone fun m => (U m : Set (Fin n → ℝ)) := by
    intro a b hab
    refine Set.inter_subset_inter_left _ (Metric.thickening_mono ?_ K')
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  have hUinter : ⋂ m, (U m : Set (Fin n → ℝ)) = K' := by
    refine Set.Subset.antisymm (fun x hx => ?_) (Set.subset_iInter hKU)
    rw [← hK'c.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hxm : x ∈ Metric.thickening (1 / ((m : ℝ) + 1)) K' ∩ (Ω : Set (Fin n → ℝ)) :=
      Set.mem_iInter.1 hx m
    obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 hxm.1
    exact ⟨z, hz, hxz.trans hm⟩
  have hUm : ∀ m, MeasurableSet (U m : Set (Fin n → ℝ)) := fun m => (U m).isOpen.measurableSet
  -- the variation of `ν` on `U m \ K` tends to zero
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  let V : ℕ → Set ↥(Problem.dirichlet.carrier Ω) := fun m =>
    Subtype.val ⁻¹' (U m : Set (Fin n → ℝ)) \ K
  have hVm : ∀ m, MeasurableSet (V m) := fun m => (measurable_subtype_coe (hUm m)).diff hKm
  have hVanti : Antitone V := fun a b hab =>
    Set.sdiff_subset_sdiff_left (Set.preimage_mono (hUanti hab))
  have hVinter : ⋂ m, V m = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have h1 : ∀ m, x ∈ V m := Set.mem_iInter.1 hx
    have h2 : (x : Fin n → ℝ) ∈ ⋂ m, (U m : Set (Fin n → ℝ)) :=
      Set.mem_iInter.2 fun m => (h1 m).1
    rw [hUinter] at h2
    exact (h1 0).2 (Subtype.val_injective.mem_set_image.1 h2)
  have hτ : Tendsto (fun m => ν.totalVariation.real (V m)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := ν.totalVariation)
      (fun m => (hVm m).nullMeasurableSet) hVanti ⟨0, measure_ne_top _ _⟩
    rw [hVinter, measure_empty] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at h2
    exact h2.congr fun m => rfl
  -- the integral of `|f|` over `U m` tends to zero
  have hfU : ∀ m, IntegrableOn (fun x => |f x|) (U m : Set (Fin n → ℝ)) := fun m =>
    IntegrableOn.mono_set
      (hf.abs : IntegrableOn (fun x => |f x|) (Ω : Set (Fin n → ℝ)) volume)
      (hUΩ m)
  have hfT : Tendsto (fun m => ∫ x in (U m : Set (Fin n → ℝ)), |f x|) atTop (𝓝 0) := by
    have h1 := tendsto_setIntegral_of_antitone (μ := volume) (f := fun x => |f x|) hUm hUanti
      ⟨0, hfU 0⟩
    rwa [hUinter, setIntegral_measure_zero _ hvol] at h1
  -- the estimate at level `m`
  have hest : ∀ m, |ν K| ≤
      ν.totalVariation.real (V m) + ∫ x in (U m : Set (Fin n → ℝ)), |f x| := by
    intro m
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨ψ, hψ, hψc, hψs, hψ01, hψK, hψg⟩ :=
      DD2_exists_cutoff hn hp hΩfin (U m) (hΩ.subset (hUΩ m)) hK'c (hKU m) hpol hg hε
    have heq := h ψ hψ hψc (hψs.trans (hUΩ m))
    have hν : |∫ᵛ x, ψ (x : Fin n → ℝ) ∂<•ν - ν K| ≤ ν.totalVariation.real (V m) :=
      DD2_abs_vintegral_sub_le ν (ψ := fun x => ψ (x : Fin n → ℝ))
        (hψ.continuous.measurable.comp measurable_subtype_coe) (fun x => hψ01 _) hKm
        (measurable_subtype_coe (hUm m)) (fun x hx => hKU m ⟨x, hx, rfl⟩)
        (fun x hx => hψK _ ⟨x, hx, rfl⟩)
        (fun x hx => image_eq_zero_of_notMem_tsupport fun h' => hx (hψs h'))
    have hfψ : |∫ x in (Ω : Set (Fin n → ℝ)), f x * ψ x| ≤
        ∫ x in (U m : Set (Fin n → ℝ)), |f x| := by
      calc |∫ x in (Ω : Set (Fin n → ℝ)), f x * ψ x|
          ≤ ∫ x in (Ω : Set (Fin n → ℝ)), |f x * ψ x| := abs_integral_le_integral_abs
        _ = ∫ x in (U m : Set (Fin n → ℝ)), |f x * ψ x| :=
            setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet (hUΩ m)
              fun x hx => by
                rw [image_eq_zero_of_notMem_tsupport (fun h' => hx.2 (hψs h')), mul_zero,
                  abs_zero]
        _ ≤ ∫ x in (U m : Set (Fin n → ℝ)), |f x| :=
            integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) (hfU m)
              (Eventually.of_forall fun x => by
                change |f x * ψ x| ≤ |f x|
                rw [abs_mul]
                refine mul_le_of_le_one_right (abs_nonneg _) ?_
                rw [abs_of_nonneg (hψ01 x).1]
                exact (hψ01 x).2)
    have e1 := abs_le.1 hν
    have e2 := abs_le.1 hfψ
    have e3 := abs_le.1 hψg
    rw [abs_le]
    constructor <;> linarith
  have hlim : Tendsto (fun m => ν.totalVariation.real (V m) +
      ∫ x in (U m : Set (Fin n → ℝ)), |f x|) atTop (𝓝 0) := by
    simpa using hτ.add hfT
  exact abs_nonpos_iff.1 (ge_of_tendsto' hlim hest)

end PLaplace.DMOP

end DD2Helpers

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

/-- For the converse direction of DMOP Proposition 2.4 and BGO Theorem 2.1, a finite signed
measure on the bounded open `Ω` with `ν = f - div g` on smooth tests,
`f ∈ L¹(Ω)`, `g ∈ Lᵖ'(Ω; ℝⁿ)`, charges no Borel set with polar image (small-capacity cutoffs on
compact subsets of each Hahn carrier). -/
theorem diffuse_of_representsLoad {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) {ν : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {f : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (h : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      ν.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•ν =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1))) :
    ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → ν.totalVariation E = 0 := by
  have hn0 : 0 < n := by omega
  have : PolishSpace ↥(Problem.dirichlet.carrier Ω) := Ω.isOpen.polishSpace
  have hmono : ∀ E F : Set ↥(Problem.dirichlet.carrier Ω), E ⊆ F →
      IsPolar p (Subtype.val '' F) → IsPolar p (Subtype.val '' E) := fun E F hEF hF =>
    le_antisymm ((Capacity.wholeCap_mono hp (Set.image_mono hEF)).trans_eq hF) bot_le
  exact DD2_totalVariation_eq_zero ν (fun E => IsPolar p (Subtype.val '' E)) hmono
    (DD2_apply_eq_zero ν _ hmono fun K hK hpol =>
      DD2_apply_compact_eq_zero hn0 Ω hΩ hp hf hg (fun φ h1 h2 h3 => (h φ h1 h2 h3).2.2.2) hK
        hpol)

end PLaplace.DMOP

end
