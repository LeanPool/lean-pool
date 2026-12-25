/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.CubeChainKinds
public import LeanPool.AbstractElementaryCategoricity.Section10.PointSet
public import LeanPool.AbstractElementaryCategoricity.Section10.PointedModel
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.NamedSeedConstruction

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:457-465
- step: Choose λ at a common level for all finite marked constructions for these descriptors. ...
  We work in the pointed scheme also naming this list, with its fixed joint diagram. Write
  $ C_{n} $ for its n-fold marked iteration with the root prescription r, as in Theorem 9.3. Every
  one-step all-dominated increment of this scheme has no new P-points.
- excerpt: Take the set of anchored descriptors from Lemma 10.8. Choose λ at a common level for all
  finite marked constructions for these descriptors, using Theorem 13.5. Require also all the
  relevant single-model and pointed bounds, and $ λ > λ_{0} + $ β. This is a choice uniform in the
  possible descriptor. In particular the choice does not depend on a pair that might later be
  assumed to exist. Suppose toward a contradiction that $ A <_{K} B $ is such a pair, and choose
  $a \in B \setminus A$. Apply Lemma 10.8 to r = tp(a/A) and name its list c. We work in the
  pointed scheme also naming this list, with its fixed joint diagram. Write $ C_{n} $ for its
  n-fold marked iteration with the root prescription r, as in Theorem 9.3. Every one-step
  all-dominated increment of this scheme has no new P-points. Indeed, pointed categoricity carries
  its base, including the named list c, onto A. Transporting the witness $ A <_{K} B $ back gives
  an extension with a realization of the required r and unchanged P. Primeness embeds the
  all-dominated increment into that extension over its base and mark. Since strong maps preserve
  and reflect P and fix the base, the increment has exactly the base points.
- note: the named chain `C_0, C_1, …` at the uniform level `λ` (`NamedChainAt`): Theorem 9.8 at `λ`
  for every `C_n`, the names (the copy of `M₀`) as root marks of `C_0`, the nonalgebraic component
  of the prescription, and the one-step claim. `infra_10_9_cube_level_of_chain` reads the
  `CubeLevel` off it.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The named marked constructions at one level `λ` (Theorem 10.9, text.md 149–153).**

* `W`, `r`, `ch`: the pointed scheme also naming the list `c` of Lemma 10.8, its root prescription
  `r`, and the marked iterations `C_0 → C_1 → …` of Theorem 9.3 (`CubeChain`). `λ` is a level of
  every `C_n` (`mem`).
* `exact`: Theorem 9.8 for every `C_n` at `λ`, the common level chosen before the pair.
* `nameLabel`, `copy`: the names. The distinguished copy of `M₀` is part of the named data, so its
  entries are root marks of `C_0` (`copy_mark`), with the pointed copy invariant.
* `axisIdx`, `fresh`: the component of the prescription that realizes the nonalgebraic type. In a
  one-step increment it lies outside the base ("the old mark is the nonalgebraic mark of that layer
  and is outside its root").
* `one_step`: "Every one-step all-dominated increment of this scheme has no new P-points." -/
structure NamedChainAt (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (lam : Cardinal.{u}) where
  /-- The single-vertex working scheme used to build the named cube chain. -/
  W : WorkingScheme K oneVertexShape
  /-- The stationary prescription on the initial single-vertex scheme. -/
  r : StationaryPrescription K _ W
  /-- The cube chain obtained from the working scheme and its prescription. -/
  ch : CubeChain W r
  mem : ∀ n, lam ∈ (ch.C n).W.eligible
  exact : ∀ (n : ℕ) (J Kf : (ch.C n).W.Object lam (mem n))
    (h : BoundaryMap K ((ch.C n).faces _ J) ((ch.C n).faces _ Kf)),
    IsBoundaryIso h → h.PreservesMarks (ch.C n) →
    ∃ e : SystemArrow K (cubeShape.{u} n) ((ch.C n).W.asSystem _ J) ((ch.C n).W.asSystem _ Kf),
      (ch.C n).W.IsStructIso (X := J) (Y := Kf) e ∧
      ∀ (s : Set (Fin n)) (hs : IsProper s) (x : (((ch.C n).faces _ J).obj s).carrier),
        e.onVertex ⟨s⟩ x = h.onFace hs x
  /-- The label of each named base element in the chain's zero cube. -/
  nameLabel : D.M0.carrier → (ch.C 0).markData.Label
  /-- The selected copy of the fixed base in any eligible initial cube object. -/
  copy : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C 0).W.eligible} (X : (ch.C 0).W.Object μ hμ),
    Language.Embedding K.τ D.M0.carrier (((ch.C 0).W.asSystem hμ X).obj ⟨∅⟩).carrier
  copy_strong : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C 0).W.eligible}
    (X : (ch.C 0).W.Object μ hμ), K.Strong (copy X)
  copy_delta : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C 0).W.eligible}
    (X : (ch.C 0).W.Object μ hμ), D.Delta (((ch.C 0).W.asSystem hμ X).obj ⟨∅⟩) (copy X)
  copy_mark : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C 0).W.eligible}
    (X : (ch.C 0).W.Object μ hμ) (a : D.M0.carrier),
    ∃ i, (ch.C 0).markData.lab X i = nameLabel a ∧ (ch.C 0).markData.dat X i = ⟨⟨∅⟩, copy X a⟩
  /-- The index of the distinguished axis mark in the initial prescription. -/
  axisIdx : Fin (ch.p 0).n
  fresh : ∀ (X : (ch.C 0).W.Object lam (mem 0)) (i : ((ch.p 0).assign (mem 0) X).idx),
    (ch.p 0).arity (mem 0) X i = axisIdx →
    ((ch.p 0).assign (mem 0) X).val i ∉ Set.range ((ch.p 0).assign (mem 0) X).incl.mapOcc
  one_step : ∀ (M : MarkedPair K _ (ch.C 0).W (ch.p 0)), M.μ = lam →
    ∀ y : (((ch.C 0).W.asSystem M.hμ M.Y).obj ⟨∅⟩).carrier,
      InPointSet D (((ch.C 0).W.asSystem M.hμ M.Y).obj ⟨∅⟩) (copy M.Y) y →
      ∃ z, M.incl.onVertex ⟨∅⟩ z = y

private theorem chainAt_of_seed {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} {L : NamedChain.Levels D} {d : NamedChain.Descriptor D L.κ}
    (s : NamedChain.Seed L d) {μ : Cardinal.{u}}
    (ex : ∀ n, ∃ hμ : μ ∈ (s.chain.C n).W.eligible, NamedChain.Exact (s.chain.C n) μ hμ)
    (step : NamedChain.OneStep s μ) : Nonempty (NamedChainAt K D μ) := by
  have hsub : Subsingleton (Fin s.p.n) := s.singleton.symm ▸ (inferInstance : Subsingleton (Fin 1))
  refine ⟨⟨s.W, s.r, s.chain, fun n => (ex n).choose, fun n => (ex n).choose_spec,
    s.nameLabel, @s.copy, @s.copy_strong, ?_, @s.copy_mark, (finCongr s.singleton).symm 0,
    ?_, step⟩⟩
  · intro ν hν X
    simpa using D.Delta_strong _ _ (Language.Embedding.refl K.τ _) (s.copy X) D.inM0
      ((s.C.W.asSystem hν X).inK ⟨∅⟩) (s.copy_strong X) D.Delta_base
  · intro X i _
    obtain ⟨j, _, hj⟩ := CubeScheme.root_fresh s.iter s.newEntry X
    have he := (s.p.arity _ X).injective (hsub.elim (s.p.arity _ X j) (s.p.arity _ X i))
    exact he ▸ hj

/-- **The named marked constructions at a uniform level (Theorem 10.9).** There is `λ > λ₀`,
chosen uniformly before any pair, such that every proper strong pointed pair of size `λ` with
unchanged points yields the named marked constructions `C_n` at `λ`. -/
theorem infra_10_9_named_chain (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        ¬ Function.Surjective f →
        Nonempty (NamedChainAt K D lam) := by
  classical
  obtain ⟨L, cover⟩ := NamedChain.exists_levels D hD hD0
  let seed := fun d : {d : NamedChain.Descriptor D L.κ // NamedChain.Anchored L d} =>
    Classical.choice (NamedChain.exists_seed L d.val d.property hD0)
  obtain ⟨μ, hμ, common⟩ := NamedChain.uniform L seed
  refine ⟨μ, L.above.trans_le (L.tail μ hμ), (L.closed μ hμ).closedLevel.ls_lt.le, ?_⟩
  intro A B f hf hc hA hB hP hproper
  obtain ⟨a, ha⟩ : ∃ a, ∀ x, f x ≠ a := by
    simpa [Function.Surjective] using hproper
  obtain ⟨d, hd⟩ := cover A B f a (hA ▸ hμ) hf ha
  exact chainAt_of_seed (seed d) (common d).1 ((common d).2 A B f a hd hf hc hA hB hP)

end
end AEC
