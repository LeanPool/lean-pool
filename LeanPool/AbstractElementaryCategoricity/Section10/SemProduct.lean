/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.MinimalData

/-!
# Products of copies of the minimal type (Definition 10.3)

- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:100-105
- step: definition: a finite ordered list of points is independent when its type over M₀, computed
  in a strong section of size λ₀, is the product of the corresponding copies of p₀, built as in
  Proposition 6.12.
- excerpt: aec.tex 3961 "More explicitly, $ a \in P(M) $ means that in a strong section $ N \le\_K
  M $ of size $\lambda\_0 $ containing $ M\_0 \cup \{a\}$, the type $\mathrm{tp}(a/M\_0) $ is $
  p\_0 $. A finite ordered list of distinct points in $ P(M) $ is independent if its type over $
  M\_0 $, computed in such a section, is the product of the corresponding copies of $ p\_0 $.";
  2688 (Proposition 6.12) "For bounded types $ p(x) $, $ q(y) $ over $ A $, realize $ p $ in an
  extension $ B \ge A $ and then realize $ q^{B} $ in a further extension. The joint type of $ (x,
  y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices."; 3941 (Proposition
  10.2) "over every $ M_{0} \leq_K A ∈ K $ of size \(λ_{0},\) there is exactly one nonalgebraic
  extension of $ p_{0}.$ This extension is its free lift."
- note: INTERPRETATION (Dec 15). The product `tp(xs/M₀) ⊗ p₀` over a model is built as Proposition
  6.12 builds `p ⊗ q` (`SemProductIn`): the entries `xs` lie in a model `B ≥ M₀` of size λ₀ and the
  new entry realizes `p₀^B`, the free lift, which by Proposition 10.2 is the unique nonalgebraic
  extension of `p₀` over `B`, i.e. it realizes `p₀` outside `B`; the identification is placed by a
  strong map into an amalgam `W` holding `B` (aec.tex 3967 "an identification of two copies of that
  type is witnessed in an amalgam"). A singleton product is a realization of `p₀`.
- note: INTERPRETATION (Dec 15, repair of the definition). Independence in a model `M` is "computed
  in such a section" (aec.tex 3961): `SemProduct M f xs` holds when some strong section `S ≤ M` of
  size λ₀ containing the copy of M₀ and the entries carries the product (`SemProductIn`). The
  earlier version asked for the amalgam over all of `M`, which is not the paper's definition and
  made preservation under strong maps need amalgamation over models of arbitrary size. The empty
  list is independent outright (the empty product).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Definition 10.3** (products of copies of `p₀`) inside a model, by Proposition 6.12's
construction. -/
inductive MinimalData.SemProductIn {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier) :
    List M.carrier → Prop
  | nil : D.SemProductIn M f []
  | single (a : M.carrier) : D.realizes M f a → D.SemProductIn M f [a]
  | snoc (xs : List M.carrier) (x : M.carrier) : D.SemProductIn M f xs → D.realizes M f x →
      (∃ (W : Model K.τ) (h : Language.Embedding K.τ M.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card B = D.lam0 ∧ h.comp f = dW.comp d0 ∧
        (∀ y ∈ xs, ∃ d, dW d = h y) ∧ ∀ d, dW d ≠ h x) →
      D.SemProductIn M f (xs ++ [x])

/-- **Definition 10.3** (independence): the type over `M₀` of the list, computed in a strong
section of size `λ₀` containing `M₀` and the entries, is the product of copies of `p₀`
(aec.tex 3961). -/
def MinimalData.SemProduct {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier) (xs : List M.carrier) :
    Prop :=
  xs = [] ∨ ∃ (S : Model K.τ) (s : Language.Embedding K.τ S.carrier M.carrier)
    (fS : Language.Embedding K.τ D.M0.carrier S.carrier) (ys : List S.carrier),
    K.Mem S ∧ K.Strong s ∧ K.Strong fS ∧ Model.card S = D.lam0 ∧ (∀ m, s (fS m) = f m) ∧
    D.SemProductIn S fS ys ∧ ys.map s = xs

/-- Realization of `p₀` is invariant under strong maps: a strong map over the copy of `M₀` preserves
and reflects it (aec.tex 3963 "The embeddings into that section preserve their types over
$ M_{0}.$ ... Strong embeddings over $ M_{0}$ preserve and reflect both membership in P and finite
independence"; 3963 "These definitions do not depend on the section"). -/
def MinimalData.RealizesStrong {K : AbstractElementaryClass.{u}} (D : MinimalData K) : Prop :=
  ∀ (M N : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (g : Language.Embedding K.τ M.carrier N.carrier) (a : M.carrier),
    K.Mem M → K.Mem N → K.Strong f → K.Strong g →
    (D.realizes M f a ↔ D.realizes N (g.comp f) (g a))

/-- Realization of `p₀` is witnessed in a strong section of size `λ₀` (aec.tex 3961 "$ a \in P(M) $
means that in a strong section $ N \le\_K M $ of size $\lambda\_0 $ containing $ M\_0 \cup \{a\}$,
the
type $\mathrm{tp}(a/M\_0) $ is $ p\_0 $"). -/
def MinimalData.RealizesLocal {K : AbstractElementaryClass.{u}} (D : MinimalData K) : Prop :=
  ∀ (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier) (a : M.carrier),
    D.realizes M f a →
    ∃ (S : Model K.τ) (s : Language.Embedding K.τ S.carrier M.carrier)
      (fS : Language.Embedding K.τ D.M0.carrier S.carrier) (b : S.carrier),
      K.Mem S ∧ K.Strong s ∧ K.Strong fS ∧ Model.card S = D.lam0 ∧ (∀ m, s (fS m) = f m) ∧
      s b = a ∧ D.realizes S fS b

namespace MinimalData.SemProductIn

variable {K : AbstractElementaryClass.{u}} (D : MinimalData K)

/-- A singleton product is a realization of `p₀`. -/
theorem singleton_iff (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (a : M.carrier) : D.SemProductIn M f [a] ↔ D.realizes M f a := by
  constructor
  · intro h
    generalize hl : [a] = l at h
    cases h with
    | nil => cases hl
    | single b hb =>
      cases hl
      exact hb
    | snoc xs x _ hx _ =>
      rcases xs with _ | ⟨y, ys⟩
      · simp only [List.nil_append, List.cons.injEq, and_true] at hl
        exact hl ▸ hx
      · simp at hl
  · exact single a

end MinimalData.SemProductIn

namespace MinimalData.SemProduct

variable {K : AbstractElementaryClass.{u}} (D : MinimalData K)

/-- A singleton list is independent exactly when its entry realizes `p₀`. -/
theorem singleton_iff (hreal : D.RealizesStrong) (hloc : D.RealizesLocal) (M : Model K.τ)
    (f : Language.Embedding K.τ D.M0.carrier M.carrier) (a : M.carrier) :
    D.SemProduct M f [a] ↔ D.realizes M f a := by
  constructor
  · rintro (h | ⟨S, s, fS, ys, hS, hs, hfS, -, hsf, hp, hys⟩)
    · cases h
    · rcases ys with _ | ⟨b, _ | ⟨c, t⟩⟩
      · simp at hys
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hys
        subst hys
        have hb := (MinimalData.SemProductIn.singleton_iff D S fS b).mp hp
        have h2 := (hreal S M fS s b hS (K.strong_mem_cod _ hs) hfS hs).mp hb
        have he : s.comp fS = f := by
          ext m
          exact hsf m
        rwa [he] at h2
      · simp at hys
  · intro ha
    obtain ⟨S, s, fS, b, hS, hs, hfS, hSc, hsf, hb, hr⟩ := hloc M f a ha
    exact Or.inr ⟨S, s, fS, [b], hS, hs, hfS, hSc, hsf,
      (MinimalData.SemProductIn.singleton_iff D S fS b).mpr hr, by simp [hb]⟩

/-- The empty list is independent. -/
theorem nil (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier) :
    D.SemProduct M f [] :=
  Or.inl rfl

end MinimalData.SemProduct

end
end AEC
