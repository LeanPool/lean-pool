/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail

/-!
- result: Theorem 8.6 (The marked-increment working package)
- source: source/openai-tex/build/sections/08-marked-increments.tex:842-855
- step: The output class retains the eligible-subclass hypothesis.
- excerpt: On an unbounded further class of sufficiently closed eligible levels, $ C^{b} $ is again
  a working scheme, with componentwise arrows, fixed template $ F^{b}, $ and mixed arrows between
  these levels. The output class retains the eligible-subclass hypothesis.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_amalgam_eligible {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, ∃ hE : EligibleSubclass W.eligible T, T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T), General.AmalgamationAt W (hE.1 hμ) := by
  classical
  -- Convention 5.3: the testing-closed tail above the labels is again an eligible subclass.
  obtain ⟨D⟩ := infra_72_testing_tail W hpack T5 hT5
  have hE : EligibleSubclass W.eligible D.T :=
    ⟨fun μ hμ => hT5.1 (D.subclass.1 hμ), D.subclass.2.1, D.subclass.2.2⟩
  refine ⟨D.T, hE, D.subclass.1, fun μ hμT => ?_⟩
  -- Theorem 6.6: "At sufficiently closed levels, C has amalgamation."
  have hμ : μ ∈ W.eligible := hE.1 hμT
  have hSμ := D.mem hμT
  have hμC : μ ∈ D.C.tail := hSμ.1
  have hμ0 : ℵ₀ < μ := hSμ.2.1
  have hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → D.g σ < μ := hSμ.2.2
  have hμinf := W.eligible_infinite μ hμ
  have := S.vertexFinite
  have hlab (v : S.Vertex) : #(D.fs.Lab v) < μ :=
    (le_ciSup (f := fun v => #(D.fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt
      (D.lab hμT)
  have hR := retWell_card hμinf
  have : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
  have : Nonempty (RetWell μ) :=
    mk_ne_zero_iff.mp (by rw [hR]; exact (aleph0_pos.trans_le hμinf).ne')
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  intro A B D' f g hf hg
  let P := (D.N.atLevel hμ).pres (RetWell μ) hR
  -- "Consequently all objects at any one eligible level are isomorphic."
  obtain ⟨φ, hφ, -⟩ := (W.diagram_iso P A _ _ h0).1 (W.diagram_empty P A)
  have hp := W.structural_iso P A φ hφ
  obtain ⟨Z, i, j, hi, hj, hcomm⟩ := General.general_66_amalgamation hpack D.C hμC hμ0 hlab
    D.N (D.bound hμ) hclosed hR (φ.comp f) (φ.comp g) (W.comp _ _ hp hf) (W.comp _ _ hp hg)
  refine ⟨Z, i, j, hi, hj, SystemArrow.ext (fun v => ?_)⟩
  ext x
  obtain ⟨y, rfl⟩ := (W.isStructIso_bijective P A φ hφ v).surjective x
  exact hcomm v y

end
end AEC
