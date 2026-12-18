/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1111
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sTaMove

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:706-709
- step: the majority estimate for the free lift: outside at most |Z| + ℵ₀ approximation indices,
  the pushed approximating tuple has, with a bounded query Z in V, the diagram of the free lift
  with Z.
- excerpt: aec.tex 4454 "In the free lift to V, each coordinate has the same marginal as a. For
  each coordinate, the majority estimate gives the diagram of (a, c) outside a uniformly bounded
  set of approximation indices."
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Majority estimate (aec.tex 4454): a query `Z` in `V` is moved to a query `Z0` in `X`
(`infra_610s_ta_move`); the tied free lift answers `Z` as `p` answers `Z0`, and all but
`|Z| + ℵ₀` approximating tuples answer `Z0` as `p` does. -/
theorem infra_11_11_fl_majority {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X V : W.Object μ hμ} (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
    (hf : W.permitted (X := X) (Y := V) f) (p : TupleOver K S W hμ X)
    (q : TupleOver K S W hμ V) (e : p.idx ≃ q.idx) (htf : General.IsTiedFree f p q e)
    (seq : ApproximationSequence p) (hlen : seq.τ + ℵ₀ < #seq.κIndex) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ V)) (hι : #ι ≤ seq.τ) (hιμ : #ι < μ) :
    #{i : seq.κIndex // ¬ W.DiagramEq (X := q.host) (Y := V)
        (General.infra612Anchored e q.incl q.val Z)
        (seqJoint (fun j => (⟨(seq.family i j).1, f.onVertex (seq.family i j).1
          (seq.family i j).2⟩ : Occurrence K S (W.asSystem hμ V))) Z)} ≤ #ι + ℵ₀ := by
  classical
  obtain ⟨Z0, hmove⟩ := infra_610s_ta_move hW f hf le_rfl seq Z hιμ
  have hT := htf seq Z Z0 hlen hι hιμ hmove
  refine le_trans (Cardinal.mk_subtype_mono ?_) (seq.few_exceptions Z0 hι)
  intro i hbad hgood
  apply hbad
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hT)
    (W.diagram_trans _ _ _ _ _ _ hgood (hmove i))

end
end AEC
