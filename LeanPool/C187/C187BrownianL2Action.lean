/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianTerminalSub
public import LeanPool.C187.C187BrownianPointwiseL2
public import LeanPool.C187.C187PathJointMeasurable

/-! The literal positive-time path action is continuous on real labeled L². -/

@[expose] public section

open Filter MeasureTheory
open scoped NNReal Topology

namespace C187.PassB

variable {L : ℕ}

local notation "Z" => KatoConfiguration L
local notation "L2" => Lp ℝ 2 (volume : Measure Z)

attribute [local irreducible] continuousConfigBrownianFeynmanKacValue in
theorem exists_continuous_brownianL2Action
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U : Z → ℝ} (hU : Continuous U) (hU₀ : ∀ x, 0 ≤ U x) (g : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ∃ P : L2 → L2, Continuous P ∧ ∀ u : L2,
      (P u : Z → ℝ) =ᵐ[volume] fun a =>
        continuousConfigBrownianFeynmanKacValue a t (fun x => U x + g * pairPotential w x) u := by
  let W (a : Z) := U a + g * pairPotential w a
  let K (u : L2) (a : Z) : ℝ := continuousConfigBrownianFeynmanKacValue a t W u
  have hW : Measurable W := hU.measurable.add ((measurable_pairPotential hw).const_mul g)
  obtain ⟨r, _, hK⟩ := memLp_continuousConfigBrownianFeynmanKacValue hw hKato hU hU₀ g
  have hRep (u : L2) : ∃ hp : MemLp (K u) 2 volume,
      ‖hp.toLp (K u)‖ ≤ Real.sqrt (2 * Real.exp (r * t)) * ‖u‖ := by
    have hm : Measurable (K u) :=
      (measurable_brownianFeynmanKacValue_start_time hW (Lp.stronglyMeasurable u).measurable).comp
        (measurable_id.prodMk measurable_const)
    obtain ⟨hp, hBound⟩ := hK t ht u (Lp.stronglyMeasurable u).measurable (Lp.memLp u) hm
    exact ⟨hp, by simpa only [Lp.toLp_coeFn] using hBound⟩
  choose hp hBound using hRep
  let P (u : L2) : L2 := (hp u).toLp (K u)
  have hP (u : L2) : (P u : Z → ℝ) =ᵐ[volume] K u := (hp u).coeFn_toLp
  have hSub (u v : L2) : P (u - v) = P u - P v := by
    apply Lp.ext
    filter_upwards [hP (u - v), hP u, hP v, Lp.coeFn_sub (P u) (P v)]
      with a hab ha hb hDiff
    rw [hab, hDiff, Pi.sub_apply, ha, hb]
    change continuousConfigBrownianFeynmanKacValue a t W (⇑(u - v)) =
      continuousConfigBrownianFeynmanKacValue a t W u - continuousConfigBrownianFeynmanKacValue
          a t W v
    exact (continuousConfigBrownianFeynmanKacValue_congr_ae_terminal ht a W
      (Lp.coeFn_sub u v)).trans
        (continuousConfigBrownianFeynmanKacValue_sub_physical_terminal hw hKato hU hU₀ g ht a
          (Lp.memLp u) (Lp.memLp v))
  refine ⟨P, ?_, hP⟩
  let C : ℝ≥0 := ⟨Real.sqrt (2 * Real.exp (r * t)), Real.sqrt_nonneg _⟩
  have hLip : LipschitzWith C P := by
    apply lipschitzWith_iff_norm_sub_le.2
    intro u v
    rw [← hSub u v]
    exact hBound (u - v)
  exact hLip.continuous

end C187.PassB
