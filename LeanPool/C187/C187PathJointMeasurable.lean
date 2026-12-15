/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianCutoffLimit

/-! Joint measurability of the literal path action and its weighted expectation. -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace C187.PassB

variable {L : ℕ}
local notation "X" => KatoConfiguration L
local notation "Ω" => BrownianConfigurationPaths L

theorem measurable_configPath_start_time :
    Measurable (fun p : (X × ℝ) × Ω =>
      continuousConfigBrownian p.1.1 p.1.2.toNNReal p.2) := by
  apply measurable_pi_iff.2
  intro i
  let pullX (p : (X × ℝ) × Ω) : ℝ≥0 × BrownianCylinder := (p.1.2.toNNReal, p.2.1 i)
  let pullY (p : (X × ℝ) × Ω) : ℝ≥0 × BrownianCylinder := (p.1.2.toNNReal, p.2.2 i)
  have hx : Measurable pullX := measurable_fst.snd.real_toNNReal.prodMk
    ((measurable_pi_apply i).comp measurable_snd.fst)
  have hy : Measurable pullY := measurable_fst.snd.real_toNNReal.prodMk
    ((measurable_pi_apply i).comp measurable_snd.snd)
  have mx := measurable_continuousBrownian.comp hx
  have my := measurable_continuousBrownian.comp hy
  have ha : Measurable (fun p : (X × ℝ) × Ω => p.1.1 i) :=
    (measurable_pi_apply i).comp measurable_fst.fst
  change Measurable (fun p : (X × ℝ) × Ω =>
    ((p.1.1 i).1 + continuousBrownian p.1.2.toNNReal (p.2.1 i),
      (p.1.1 i).2 + continuousBrownian p.1.2.toNNReal (p.2.2 i)))
  exact (ha.fst.add mx).prodMk (ha.snd.add my)

attribute [local irreducible] continuousConfigBrownian in
theorem measurable_brownianAction_start_time {W : X → ℝ} (hW : Measurable W) :
    Measurable (fun p : (X × ℝ) × Ω => continuousConfigBrownianAction p.1.1 p.1.2 W p.2) := by
  let P := (X × ℝ) × Ω
  let path (p : P × ℝ) := continuousConfigBrownian p.1.1.1 p.2.toNNReal p.1.2
  have hp : Measurable path := measurable_configPath_start_time.comp
    ((measurable_fst.fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  let S : Set (P × ℝ) := {p | p.2 ∈ Icc 0 p.1.1.2}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst.snd)
  let F := S.indicator (W ∘ path)
  have hF : Measurable F := (hW.comp hp).indicator hS
  have hI : Measurable (fun p : P => ∫ t, F (p,t)) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  convert hI using 1
  funext p
  unfold continuousConfigBrownianAction
  rw [← integral_indicator measurableSet_Icc]
  rfl

/-- Starting point and time jointly parameterize the literal weighted integral. -/
theorem measurable_brownianFeynmanKacValue_start_time {W F : X → ℝ}
    (hW : Measurable W) (hF : Measurable F) :
    Measurable (fun p : X × ℝ => continuousConfigBrownianFeynmanKacValue p.1 p.2 W F) := by
  have hA := measurable_brownianAction_start_time hW
  have hP := measurable_configPath_start_time (L := L)
  have hI := ((hA.neg.exp).mul (hF.comp hP)).stronglyMeasurable
  exact (hI.integral_prod_right' (ν := configBrownianMeasure L)).measurable

end C187.PassB
