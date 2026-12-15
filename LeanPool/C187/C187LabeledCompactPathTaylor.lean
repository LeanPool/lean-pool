/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187LabeledCompactPath
public import LeanPool.C187.C187BrownianCompactMoment
public import LeanPool.C187.C187BrownianEndpointL2

/-! First-order compact-target expansion of the actual signed path action. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace C187.PassB

variable {L : ℕ} {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "Cfg" => KatoConfiguration L
local notation "Path" => BrownianConfigurationPaths L
local notation "State" => Lp ℝ 2 (volume : Measure Cfg)
local notation "μP" => configBrownianMeasure L

/-- The literal path operators have the printed first coefficient and a
quadratic operator-norm remainder on every compact target. -/
theorem exists_labeled_compact_path_taylor (x : K → Cfg) (hx : Continuous x)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U : Cfg → ℝ} (hU : Continuous U) (hU₀ : ∀ a, 0 ≤ U a)
    (T : ℝ) (hT : 0 < T) {b η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∃ (S : ℝ → State →L[ℝ] C(K, ℝ)) (S₁ : State →L[ℝ] C(K, ℝ)),
      (∀ g u k, S g u k = continuousConfigBrownianFeynmanKacValue (x k) T
        (fun a => U a + g * pairPotential w a) u) ∧
      (∀ u k, S₁ u k = ∫ ω,
        (Real.exp (-continuousConfigBrownianAction (x k) T U ω) *
          (-continuousConfigBrownianAction (x k) T (pairPotential w) ω)) *
          u (continuousConfigBrownian (x k) T.toNNReal ω) ∂μP) ∧
      C187.HasQuadraticExpansion S (S 0) S₁ := by
  obtain ⟨S, hS⟩ := exists_labeled_compact_heat_family x hx hw hKato hU hU₀ T hT
  let A (k : K) := continuousConfigBrownianAction (x k) T (pairPotential w)
  let W (k : K) (ω : Path) := Real.exp (-continuousConfigBrownianAction (x k) T U ω)
  let F (k : K) (u : State) (ω : Path) := u (continuousConfigBrownian (x k) T.toNNReal ω)
  let μ (k : K) := μP
  have hW (k : K) : AEStronglyMeasurable (W k) (μ k) :=
    (measurable_brownian_action_at hU.measurable (x k) T).neg.exp.aestronglyMeasurable
  have hA (k : K) : AEStronglyMeasurable (A k) (μ k) :=
    (measurable_brownian_action_at (measurable_pairPotential hw) (x k) T).aestronglyMeasurable
  have hW₀ (k : K) : ∀ᵐ ω ∂μ k, ‖W k ω‖ ≤ 1 := ae_of_all _ fun ω => by
    have h : 0 ≤ continuousConfigBrownianAction (x k) T U ω := integral_nonneg (fun _ => hU₀ _)
    change ‖Real.exp (-continuousConfigBrownianAction (x k) T U ω)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
  obtain ⟨M, hM, hMoment⟩ := uniform_realL2_abs_pairAction_exponential (L := L) hw hKato
      (b + η) T hT.le
  let H := Real.sqrt (((2 : ℝ) * Real.pi * T)⁻¹ ^ L)
  have hEnd (k : K) (u : State) : MemLp (F k u) 2 (μ k) ∧
      C187.realL2Size (μ k) (F k u) ≤ H * ‖u‖ := by
    have he := continuousConfigBrownian_endpoint_memLp_and_size hT (x k) (Lp.memLp u)
    simpa only [F, μ, H, Lp.toLp_coeFn] using he
  have hFK (g : ℝ) (_ : ‖g‖ ≤ b) (u : State) (k : K) :
      S g u k = ∫ ω, (W k ω * Real.exp (-g * A k ω)) * F k u ω ∂μ k := by
    refine (hS g u k).trans ((continuousConfigBrownianFeynmanKac_pair_factor hw hKato hU g T hT.le
      (x k)).trans ?_)
    apply integral_congr_ae
    refine ae_of_all _ fun ω => ?_
    change Real.exp (brownianPairExponent w g T (x k) ω) * (W k ω * F k u ω) =
      (W k ω * Real.exp (-g * A k ω)) * F k u ω
    change Real.exp (-g * A k ω) * (W k ω * F k u ω) =
      (W k ω * Real.exp (-g * A k ω)) * F k u ω
    ring
  have hExpansion := C187.feynmanKac_compact_operator_expansion S μ W A F hb hη hM
    (Real.sqrt_nonneg _) hW hA hW₀ (fun k => hMoment (x k)) hEnd hFK
  rcases hExpansion with ⟨S₁, hS₁, hExpand⟩
  exact ⟨S, S₁, hS, hS₁, hExpand⟩

end C187.PassB
