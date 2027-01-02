/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gems.Catalog
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.LEX.Stitch

/-! # Laws for flows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W : Type*} {α : W → Type} {K : Clock}

/-- Reindexings, as in OAI.NumberTheory.RankCircuits.Flow.Raw. -/
structure Ctx.Reindex (c d : Ctx α) where
  /-- The equivalence between the index types of `c` and `d`, preserving slots. -/
  a : c.I ≃ d.I
  /-- The equivalence between the symbol carriers of `c` and `d`, compatible with symbols. -/
  b : c.Ω ≃ d.Ω
  ha : ∀ i, c.slot i = d.slot (a i)
  hb : ∀ i x, cast (congrArg α (ha i)) (c.sym i x) = d.sym (a i) (b x)

namespace Db

/-- Exact symmetry and monotonicity. -/
structure Invariant (p : Db α K) : Prop where
  mono (c) (v) {s s' t t'} :
    c.reveals s + t ≤ c.reveals s' + t' → p ⟨c, v, s, t⟩ ≤ p ⟨c, v, s', t'⟩
  reindex {c d} (r : Ctx.Reindex c d) (v s t) :
    p ⟨c, v, s ∘ r.a, t.pull r.b⟩ = p ⟨d, v, s, t⟩

/-- Zero at zero-time empty-test block; stitching with a cold block;
homogeneity in cold mode. -/
structure LocalCore (p : Db α K) (c : Ctx α) : Prop where
  zero (v) : p ⟨c, v, 0, 0⟩ = 0
  stitch {v s u r t a b} :
    (c.reveals u + a).Stitch (c.reveals r + b) (c.reveals s + t) →
    p ⟨c, v, s, t⟩ ≤ p ⟨c, v, u, a⟩ + p ⟨c, none, r, b⟩
  scale (k : ℝ) (hk : 0 ≤ k) (s : c.I → ℝ) (t : Test Clock.dry c.Ω) :
    p ⟨c, none, k • s, t.retime (k * ·)⟩ = k * p ⟨c, none, s, t⟩

/-- Also approximate rate estimate for an empty-test block. -/
structure Local (p : Db α K) (c : Ctx α) (err : ℝ) : Prop extends LocalCore p c where
  upper {s} (h : ∀ i, |s i| ≤ (1 : ℝ)) :
    p ⟨c, none, s, 0⟩ ≤ (∑ i, s i * p.rate (c.slot i)) + err

end Db
end OAI.NumberTheory.EllipticRank.Gems
