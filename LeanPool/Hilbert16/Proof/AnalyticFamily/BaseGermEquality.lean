/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.AnalyticFamily
public import LeanPool.Hilbert16.Proof.PositiveWord.LegalDomain
public import Mathlib.Analysis.Analytic.Uniqueness

/-! # Equality of the short base and zero-parameter evaluator near the tube
Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1 lines 71–78
and §3.2 lines 311–319. This supplies ambient equality even at the two endpoints.
-/

@[expose] public section

namespace Hilbert16
open Set
open scoped Topology

/-- The two base representations agree as germs on a nondegenerate closed tube.
Source: §1.1 lines 71–78 and §3.2 lines 311–319.
Proof: the intersection of their maximal legal domains is open and order connected.
Both evaluations are analytic there. They agree on the nonempty open interval inside
the tube, so analytic uniqueness extends equality throughout the intersection. Its
openness then gives equality of germs at every point of the closed tube. The strict
endpoint inequality is essential: equality on a singleton does not determine a germ. -/
theorem analytic_family_base_germ {n b M : ℕ} (A : AnalyticFamily n b M)
    (hI : A.lower < A.upper) :
    ∀ x ∈ Icc A.lower A.upper,
      A.base.eval =ᶠ[𝓝 x] (A.forward.word 0).eval := by
  let D : Set ℝ := {x | A.base.LegalOn {x}}
  let E : Set ℝ := {x | (A.forward.word 0).LegalOn {x}}
  obtain ⟨_, hDo, _, _, hDc, _, _, _, hDa, _, _⟩ :=
    PositiveWord.word_legal_domain A.base
  obtain ⟨_, hEo, _, _, hEc, _, _, _, hEa, _, _⟩ :=
    PositiveWord.word_legal_domain (A.forward.word 0)
  have hID : Icc A.lower A.upper ⊆ D :=
    fun x hx ↦ A.base_legal.mono (singleton_subset_iff.mpr hx)
  have hIE : Icc A.lower A.upper ⊆ E := fun x hx ↦
    (A.forward_legal 0 (by simpa using A.radius_pos.le)).mono
      (singleton_subset_iff.mpr hx)
  obtain ⟨z, hz⟩ := nonempty_Ioo.mpr hI
  have heq : EqOn A.base.eval (A.forward.word 0).eval (D ∩ E) := by
    apply (hDa.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (hEa.mono inter_subset_right) (hDc.inter hEc).isPreconnected
      (show z ∈ D ∩ E from
        ⟨hID (Ioo_subset_Icc_self hz), hIE (Ioo_subset_Icc_self hz)⟩)
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    exact A.base_eq y (Ioo_subset_Icc_self hy)
  intro x hx
  filter_upwards [(hDo.inter hEo).mem_nhds ⟨hID hx, hIE hx⟩] with y hy
  exact heq hy

end Hilbert16
