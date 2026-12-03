/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.ElboimSly.Foundations.Brownian.Invariance
import LeanPool.ElboimSly.Foundations.ProbabilityImports

/-!
# The Markov property at a fixed time (independence part)

Path space, filtration, shifts; Markov property at a fixed time (a), (b).

* `bmFiltration B a`: the natural filtration `ℱ_a = σ(B(s) : s ≤ a)`.
* `shiftPath B a`: the shifted path `sh_a B (u) = B(a+u) - B(a)`.
* `IsStandardBrownianMotion.indep_shift`: `σ(sh_a B)` is independent of `ℱ_a` (a).
* `IsStandardBrownianMotion.hasLaw_eval`, `hasLaw_increment`, `indep_increment`: (b).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ElboimSly.Brownian

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

/-- Path space, filtration, shifts. The natural filtration `ℱ_a = σ(B(s) : 0 ≤ s ≤ a)`. -/
@[instance_reducible] def bmFiltration (B : ℝ≥0 → Ω → (Fin d → ℝ)) (a : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ (s : ℝ≥0) (_ : s ≤ a), MeasurableSpace.comap (B s) inferInstance

/-- Path space, filtration, shifts. The shifted path `sh_a B (u) = B(a+u) - B(a)`, as a path-space
valued map. -/
def shiftPath (B : ℝ≥0 → Ω → (Fin d → ℝ)) (a : ℝ≥0) (ω : Ω) : ℝ≥0 → Fin d → ℝ :=
  fun u => B (a + u) ω - B a ω

lemma bmFiltration_le {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : ∀ t, Measurable (B t)) (a : ℝ≥0) :
    bmFiltration B a ≤ mΩ :=
  iSup₂_le fun s _ => (hB s).comap_le

omit mΩ in
lemma measurable_bmFiltration {B : ℝ≥0 → Ω → (Fin d → ℝ)} {s a : ℝ≥0} (h : s ≤ a) :
    Measurable[bmFiltration B a] (B s) := by
  intro t ht
  exact (le_iSup₂_of_le s h le_rfl :
    MeasurableSpace.comap (B s) inferInstance ≤ bmFiltration B a) _ ⟨t, ht, rfl⟩

omit mΩ in
lemma bmFiltration_mono (B : ℝ≥0 → Ω → (Fin d → ℝ)) {a b : ℝ≥0} (h : a ≤ b) :
    bmFiltration B a ≤ bmFiltration B b :=
  iSup₂_le fun s hs => le_iSup₂_of_le s (hs.trans h) le_rfl

lemma measurable_shiftPath {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : ∀ t, Measurable (B t)) (a : ℝ≥0) :
    Measurable (shiftPath B a) :=
  measurable_pi_iff.2 fun u => (hB (a + u)).sub (hB a)

/-- Markov property at a fixed time (a), independence. `σ(sh_a B)` is independent of `ℱ_a`. -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.indep_shift
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) (a : ℝ≥0) :
    Indep (MeasurableSpace.comap (shiftPath B a) inferInstance) (bmFiltration B a) P := by
  let Y (ω : Ω) (i : Fin d) (u : ℝ≥0) := B (a + u) ω i - B a ω i
  let Z (ω : Ω) (i : Fin d) (u : Set.Iic a) := B u ω i
  have hind : IndepFun Y Z P := hB.toPreBrownianVector.indepFun_shift a
  have h1 : MeasurableSpace.comap (shiftPath B a) inferInstance ≤
      MeasurableSpace.comap Y inferInstance := by
    have : shiftPath B a = (fun (y : Fin d → ℝ≥0 → ℝ) (u : ℝ≥0) (i : Fin d) => y i u) ∘ Y := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact (measurable_pi_iff.2 fun u => measurable_pi_iff.2 fun i =>
      (measurable_pi_apply u).comp (measurable_pi_apply i)).comap_le
  have h2 : bmFiltration B a ≤ MeasurableSpace.comap Z inferInstance := by
    refine iSup₂_le fun s hs => ?_
    have : B s = (fun (z : Fin d → Set.Iic a → ℝ) (i : Fin d) => z i ⟨s, hs⟩) ∘ Z := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact (measurable_pi_iff.2 fun i =>
      (measurable_pi_apply (⟨s, hs⟩ : Set.Iic a)).comp (measurable_pi_apply i)).comap_le
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind h1) h2

/-- The law of `B(t)` is `N_d(0, t I)`, the product of one-dimensional Gaussians. -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.hasLaw_eval
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) (t : ℝ≥0) :
    HasLaw (B t) (Measure.pi fun _ : Fin d => gaussianReal 0 t) P := by
  have h := hB.toPreBrownianVector.hasLaw_sub_pi (s := 0) (t := t) bot_le
  have heq : (fun ω i => B t ω i - B 0 ω i) = B t := by
    funext ω i
    simp only [(hB.continuous_zero ω).2, Pi.zero_apply, sub_zero]
  simpa only [heq, tsub_zero] using h

/-- Markov property at a fixed time (b), the law of an increment: for `s ≤ t`,
`B(t) - B(s) ~ N_d(0, (t-s) I)`. -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.hasLaw_increment
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) {s t : ℝ≥0} (h : s ≤ t) :
    HasLaw (fun ω => B t ω - B s ω) (Measure.pi fun _ : Fin d => gaussianReal 0 (t - s)) P :=
  hB.toPreBrownianVector.hasLaw_sub_pi h

/-- Markov property at a fixed time (b), independence of an increment from the past. -/
theorem _root_.ElboimSly.IsStandardBrownianMotion.indep_increment
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} (hB : IsStandardBrownianMotion d B P) {s t : ℝ≥0} (h : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (bmFiltration B s) P := by
  refine indep_of_indep_of_le_left (hB.indep_shift s) ?_
  have : (fun ω => B t ω - B s ω) = (fun (w : ℝ≥0 → Fin d → ℝ) => w (t - s)) ∘ shiftPath B s := by
    funext ω
    simp [shiftPath, add_tsub_cancel_of_le h]
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

end ElboimSly.Brownian
