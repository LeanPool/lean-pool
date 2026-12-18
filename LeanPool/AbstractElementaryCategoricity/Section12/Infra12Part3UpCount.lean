/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10OrbitBound

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:112-114
- step: (h) the count: 2^ε lists of length at most σ in pairwise different orbits over at most χ
  parameters contradict the bound χ of Lemma 6.1.
- excerpt: aec.tex 4696 "so that Lemma 6.1 gives at most χ orbits of σ-lists over χ parameters";
  4720 "Consequently the 2^ε lists j_η (f_η) lie in different orbits over A. This contradicts the
  bound χ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of
  its file note).
- note: proved (Dec 15): `orbitFamily_overflow` against `infra_11_10_orbit_bound` (Lemma 6.1 in the
  scheme, `general_lemma_6_1_scheme`).
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_up_count {S : SystemShape.{u}} {K : AbstractElementaryClass.{u}}
    (W : WorkingScheme K S) (Pd : TermPresentationData W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) {sc : TreeScale μ} (hlab : #(Σ v, Pd.fs.Lab v) + sc.σ < sc.χ)
    {ι : Type u} (hι : #ι ≤ sc.σ) (F : OrbitFamily W hμ sc ι)
    (hcard : #F.Branch = (2 : Cardinal.{u}) ^ sc.ε)
    (hsep : ∀ b1 b2, b1 ≠ b2 →
      ¬ W.DiagramEq (X := F.U) (Y := F.U) (Sum.elim (F.image b1) F.param)
        (Sum.elim (F.image b2) F.param)) : False := by
  exact orbitFamily_overflow F hcard hsep (infra_11_10_orbit_bound W Pd hμ hlab hι F)

end
end AEC
