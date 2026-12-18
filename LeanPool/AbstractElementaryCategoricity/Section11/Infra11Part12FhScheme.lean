/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralTheorem79Scheme

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:764-765
- step: "For finite d, take an all-dominated object over X + d and embed it into Y by Proposition
  7.5."
- The hull is Theorem 7.9 (existence, finite case) for the scheme `G_L` (4482 "All the
  one-dimensional calculus and dominated-hull results are then available for G_L"); the embedding
  over `X` is Proposition 7.5 (`general_proposition_7_5_scheme_embed`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Scheme half of the hull step of Claim 11.12. -/
theorem infra_11_12_fh_scheme (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (_hD : D.ProductAxioms) (_hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (_hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FiniteHullScheme K S W Gd T' hT' := by
  obtain ⟨Cl⟩ := general_levelClosure W hpack T hTe
  obtain ⟨T79, hE, h79⟩ := general_theorem_7_9_scheme W hpack T hTe Cl
  have hEe : EligibleSubclass W.eligible T79 := EligibleSubclass.trans hE hTe
  refine ⟨T79, hE, ⟨hEe.1, hEe.2.1⟩, ?_⟩
  intro μ hμ X Y sf hsf ι d hι
  have hfin : Finite ι := Cardinal.lt_aleph0_iff_finite.mp hι
  let p : TupleOver K S W (hEe.1 hμ) X :=
    asTuple (W := W) sf hsf (fun i => (Gd.F Y).occOf (d i).1 (d i).2)
  obtain ⟨Z, sz, hsz, b, hAll, hGal⟩ := (h79 μ hμ X p).1 rfl hfin
  have hbd : #p.idx < μ := by
    have h1 : #p.idx < ℵ₀ := hι
    exact h1.trans_le (W.eligible_infinite μ (hEe.1 hμ))
  obtain ⟨sk, hsk, hcomp, hmap⟩ := (h79 μ hμ X p).2.2 rfl hbd Z sz hsz b hAll hGal μ
    (hEe.1 hμ) Y sf hsf (fun i => (Gd.F Y).occOf (d i).1 (d i).2) le_rfl (SameGaloisType.refl p)
  exact ⟨Z, sz, hsz, sk, hsk, b, hcomp, hAll, hmap⟩

end
end AEC
