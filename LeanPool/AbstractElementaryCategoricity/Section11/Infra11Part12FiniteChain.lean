/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:766-768
- step: "Suppose one complementary piece of U is infinite. Choose a sequence (a_i : i < ω) from that
  piece. It is jointly fresh"
- Purely geometric: an infinite complementary piece of `X → U` contains an injective `ω`-sequence,
  jointly fresh over `X` (Definition 11.8, 4458).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- An infinite complementary piece contains a jointly fresh `ω`-sequence. -/
theorem infra_11_12_finite_chain {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X U : GeometricSystem K n L} (g : GeometricArrow K X U)
    (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier) (hpiece : IsPieceExtension g extra)
    (s : Finset (Fin n)) (hs : s ∈ L) (hκ : ℵ₀ ≤ #(↥(extra s hs))) :
    ∃ a : ℕ → (U.vertex s).carrier,
      (∀ i, a i ∈ extra s hs) ∧ JointlyFreshIndexed g (fun _ : ℕ => s) (fun _ => hs) a := by
  classical
  have hle : #(ULift.{u} ℕ) ≤ #(↥(extra s hs)) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact hκ
  obtain ⟨seq⟩ := (Cardinal.le_def (ULift.{u} ℕ) (↥(extra s hs))).mp hle
  refine ⟨fun i => (seq (ULift.up i)).val, fun i => (seq (ULift.up i)).property,
    ⟨extra, fun t ht => (hpiece t ht).1, fun t ht => (hpiece t ht).2,
      fun i => (seq (ULift.up i)).property⟩, ?_⟩
  intro i j hij
  have h2 : (seq (ULift.up i)).val = (seq (ULift.up j)).val := eq_of_heq (Sigma.mk.inj hij).2
  have := seq.injective (Subtype.ext h2)
  exact congrArg ULift.down this

end
end AEC
