/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.CubeChainKinds
public import LeanPool.AbstractElementaryCategoricity.Section9.FaceRestrict

/-!
- result: Theorem 9.3 (Finite marked systems)
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:205
- step: For s ⊆ {1,..., n}, retaining the axes in s in their induced order gives a projection
  $ P_{s}: C_{n} \longrightarrow C_{|s|}. $ Every such projection takes objects and arrows to
  objects and arrows, including mixed arrows, ...
- excerpt: Next apply an earlier projection P: $ C_{n} → C_{k} $ to both layers of (X ≤ Y, b). The
  marginal of b over P X is the required type, by Proposition 9.1. We must verify all-domination of
  P Y over P X + b. ... The projected pair is thus all-dominated as required. ... Composing
  elementary axis deletions proves the assertion for every $ P_{s}. $
- note: the object part of the retained-axis projections, for one compatible sequence
  `C_0, C_1, …` (`CubeChain`). Retaining the axes listed by `u` gives a `C_m` object, at the same
  level, whose faces are the retained faces of `X` and whose marks are the marks of `X` located in
  the retained face, with the vertex read through `u` and the same kind. The chain constructor
  proves the required elementary deletions at each finite depth.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

open CubeScheme in
/-- **Composing elementary axis deletions** (Theorem 9.3: "Composing elementary axis deletions
proves the assertion for every `P_s`"). Retaining the axes listed by `u` is a composite of
elementary deletions of the chain: delete a missing axis `i`, and retain the rest along `u'`
with `u = succAbove i ∘ u'`. Retaining every axis is the identity. -/
theorem CubeChain.retains {W : WorkingScheme K oneVertexShape}
    {r : StationaryPrescription K _ W} (ch : CubeChain W r) (n : ℕ) :
    ∀ (m : ℕ) (u : Fin m ↪o Fin n), Retains (ch.C n) (ch.C m) u
      (chainKind ch.C ch.p ch.step n) (chainKind ch.C ch.p ch.step m) := by
  induction n with
  | zero =>
    intro m u
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero (by
      simpa using Fintype.card_le_of_injective u u.injective)
    exact Retains.self _ u
  | succ k ih =>
    intro m u
    by_cases hs : ∀ i, ∃ x, u x = i
    · obtain rfl : m = k + 1 := by
        simpa using Fintype.card_congr (Equiv.ofBijective u ⟨u.injective, fun i => hs i⟩)
      exact Retains.self _ u
    · push Not at hs
      obtain ⟨i, hi⟩ := hs
      choose f hf using fun x => Fin.exists_succAbove_eq (hi x)
      have hmono : StrictMono f := fun a b hab => by
        have h := u.strictMono hab
        rw [← hf a, ← hf b] at h
        exact (Fin.strictMono_succAbove i).lt_iff_lt.mp h
      let u' : Fin m ↪o Fin k := OrderEmbedding.ofStrictMono f hmono
      have hu : u = u'.trans (Fin.succAboveOrderEmb i) :=
        RelEmbedding.ext fun x => (hf x).symm
      rw [hu]
      exact Retains.comp (ch.del k i).some.retains (ih m u')

/-- **Theorem 9.3, retained axes (objects).** Retaining the axes listed by `u` takes a `C_n`
object to a `C_m` object at the same level. Its faces are the retained faces of `X`. Its marks
are the marks of `X` located in the retained face, with the vertex read through `u` and the same
kind (a root name, or the same component of an axis mark). -/
theorem infra_9_3_retained_objects {W : WorkingScheme K oneVertexShape}
    {r : StationaryPrescription K _ W} (ch : CubeChain W r) {m n : ℕ} (u : Fin m ↪o Fin n)
    {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C n).W.eligible} (X : (ch.C n).W.Object μ hμ) :
    ∃ (hμ' : μ ∈ (ch.C m).W.eligible) (Y : (ch.C m).W.Object μ hμ')
      (ι : ((ch.C m).faces hμ' Y).FaceIso (((ch.C n).faces hμ X).restrict u)),
      (∀ i, ∃ j, ch.kind n X j = ch.kind m Y i ∧
        CubeScheme.occOf ((ch.C n).markData.dat X j) =
          ⟨u '' (CubeScheme.occOf ((ch.C m).markData.dat Y i)).1,
            ι.on _ (CubeScheme.occOf ((ch.C m).markData.dat Y i)).2⟩) ∧
      (∀ j, (CubeScheme.occOf ((ch.C n).markData.dat X j)).1 ⊆ u '' Set.univ →
        ∃ i, ch.kind m Y i = ch.kind n X j ∧
          u '' (CubeScheme.occOf ((ch.C m).markData.dat Y i)).1 =
            (CubeScheme.occOf ((ch.C n).markData.dat X j)).1) := by
  exact ch.retains n m u X

end
end AEC
