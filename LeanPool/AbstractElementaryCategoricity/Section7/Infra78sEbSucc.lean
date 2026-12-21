/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sScDich
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sScClose

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the successor step of the recursion — the next stage serves the at-most-λ requests of the
  current one (level-λ pairs, Lemma 6.9 copies over the new base) and, if some list is nonisolated
  relative to b, carries a nonfree extension of it
- excerpt: aec.tex 2969-2973 "At successor stages, process all at-most-λ lists in the current
  parameter sets. There are at most ρ^λ = ρ of them. Mixed Löwenheim--Skolem supplies the requested
  level-λ pairs. Lemma 6.9 supplies copies of each top list in the current base, at the test sizes
  below λ and with the displayed exception estimate. Their total number of coordinates is at most
  ρ. ... At any such stage, if some list d of length at most λ from S_i makes tp(b, d/X_i)
  nonisolated relative to b, apply Proposition 7.3. It gives a same-level extension of X_i in which
  this joint type has a nonfree extension while the b-marginal remains free. By type-identifying
  amalgamation, extend Y_i into a common Y_{i+1}, identifying the old (b, d) with that realization.
  The new base is the extension just chosen. Transitivity preserves (5). At other stages use
  compatible extensions and the bookkeeping closures."
- note: piece of `infra_78s_eb_matrix`; general-scheme counterpart of the single-model
  SuccessorStep / RnextClosure / Bookkeeping (successor part). The levels are drawn from an
  eligible subclass (Mixed Löwenheim–Skolem, Lemma 6.9, Proposition 7.3, type-identifying
  amalgamation at κ). Pre-decomposed (Dec 8) into `infra_78s_sc_dich` (the successor extension with
  the dichotomy) and `infra_78s_sc_close` (the bookkeeping closure serving the requests, which
  keeps the pair and hence the dichotomy); assembled sorry-free. The clause definitions `BkS178`,
  `BkS278`, `DichS78` moved unchanged to `infra_78s_eb_engine`. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : TupleOver K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **The successor step.** -/
theorem infra_78s_eb_succ (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (s : General.Stage78 W hμ hκ X p seq ρ),
          ∃ t, ∃ f : General.StageArr78 s t,
            General.BkS178 s t f ∧ General.BkS278 s t f ∧ General.DichS78 s t f := by
  obtain ⟨T1, h1, H1⟩ := infra_78s_sc_dich W hW T5 hT5 Cl
  obtain ⟨T2, h2, H2⟩ := infra_78s_sc_close W hW T5 hT5 Cl
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hρμ hρκ X p θ hθ hθμ hp hν seq s
  obtain ⟨t, f, hd⟩ := H1 μ κ ρ hμT.1 hκT.1 hμ hκ hμρ hρμ hρκ X p θ hθ hθμ hp hν seq s
  obtain ⟨t', f', b1, b2, hd'⟩ := H2 μ κ ρ hμT.2 hκT.2 hμ hκ hμρ hρμ hρκ X p θ hθ hθμ hp hν seq s
    t f
  exact ⟨t', f', b1, b2, hd' hd⟩

end
end AEC
