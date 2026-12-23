/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Appendix.A1

import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics

/-! # Qc: Whole Precise -/

public section

open Filter MeasureTheory TopologicalSpace Topology

namespace PLaplace.Paper

/-- `lem:qc#whole-precise`:
whole-space quasi continuous representatives exist and are unique up to polar sets.
For every such representative the mean absolute deviation over shrinking balls tends to zero
quasi everywhere. -/
theorem lem_qc.whole_precise {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ w : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p,
      (∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousRep p w f ∧
        ∀ g : (Fin n → ℝ) → ℝ, IsQuasiContinuousRep p w g →
          QuasiEverywhereOn p Set.univ (fun x => f x = g x)) ∧
      (∀ g : (Fin n → ℝ) → ℝ, IsQuasiContinuousRep p w g →
        QuasiEverywhereOn p Set.univ (fun x => Tendsto
          (fun r : ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w.value y - g x|)
          (𝓝[>] 0) (𝓝 0))) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro w
  obtain ⟨_, ⟨hExists, _⟩, ⟨hUnique, _⟩⟩ := A1.{0} hp hpn
  obtain ⟨f, hf, hPrecise⟩ := hExists w
  have hEq (g : (Fin n → ℝ) → ℝ) (hg : IsQuasiContinuousRep p w g) :
      QuasiEverywhereOn p Set.univ (fun x => f x = g x) := by
    have hAe : f =ᵐ[volume] g := hf.2.trans hg.2.symm
    exact hUnique ⊤ f g hf.1 hg.1 (by simpa using hAe)
  refine ⟨⟨f, hf, hEq⟩, ?_⟩
  intro g hg
  have hEqual := hEq g hg
  unfold QuasiEverywhereOn at hEqual hPrecise ⊢
  refine isPolar_mono ?_ (isPolar_union (by linarith) hEqual hPrecise)
  rintro x ⟨hx, hFail⟩
  by_cases he : f x = g x
  · exact Or.inr ⟨hx, fun h => hFail (by simpa only [he] using h)⟩
  · exact Or.inl ⟨hx, he⟩

end PLaplace.Paper

end
