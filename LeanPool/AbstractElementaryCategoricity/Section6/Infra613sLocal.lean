/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sBounded
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sUpto

/-!
- result: Proposition 6.13 (local character and continuity), arbitrary working scheme
- step: first clause: a type over the union of a same-level chain with `|v| < cf δ` is free from
  some stage
- excerpt: aec.tex 2746 "Proposition 6.13 (Local character and continuity). Let (A_i : i < δ) be an
  increasing chain of objects at one eligible level µ, whose union A has size µ, and let δ be a
  nonzero limit ordinal. If p = tp(v/A) and either v is finite or |v| < cf(δ), then p is free from
  some A_i."
- note: "free from A_i" is tied freeness `General.IsTiedFree (A_i → A) (p ↾ A_i) p` (Theorem 6.10's
  free lift, as in the single-model `proposition_6_13`); `|v| < µ` is the bounded arity of Section
  6 ("|v| ≤ σ"); the finite case is included since `cf δ ≥ ℵ₀`. Any-scheme port of
  `infra_78_tied_local` (single model, `AEC/Section7/TiedLocalCharacter.lean`). The levels are an
  eligible subclass of `T5` (Convention 5.3). Piece of `infra_713s_cont_finite`.
- proof: local character at the testing size (`infra_613s_bounded`) and the testing reduction
  (`infra_613s_upto`), as `infra_78_tied_local`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Proposition 6.13, local character (any scheme).** -/
theorem infra_613s_local {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (C : General.SameLevelChain W hμ)
        (p : TupleOver K S W hμ C.unionObj),
        p.ν = μ → #p.idx < μ → #p.idx < C.δ.cof →
        ∃ (i : Ordinal.{u}) (hi : i < C.δ),
          General.IsTiedFree (C.toUnion i hi)
            (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) p (Equiv.refl _) := by
  obtain ⟨T1, h1, Hb⟩ := infra_613s_bounded W hW T5 hT5
  obtain ⟨T2, h2, Hu⟩ := infra_613s_upto W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ C p hpν hidx hcof
  obtain ⟨τ₀, hτ₀, hτ₀μ, Hred⟩ := Hu μ m2 hμ #p.idx hidx
  obtain ⟨i, hi, hup⟩ := Hb μ m1 hμ C p hpν hidx hcof τ₀ hτ₀ hτ₀μ
  exact ⟨i, hi, Hred (C.toUnion i hi) (C.toUnion_arrow i hi) p hpν rfl hup⟩

end
end AEC
