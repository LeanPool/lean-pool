/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2FreeExt

/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:85-86
- step: A minimal p₀ therefore exists. Its unique nonalgebraic extensions are free by existence of
  free lifts.
- excerpt: A minimal $ p_{0}$ therefore exists. Its unique nonalgebraic extensions are free by
  existence of free lifts.
- note: K is categorical in λ₀, so the minimal type found over some λ₀-model is carried to the given
  `M₀` by an isomorphism. Realization of `p₀` is read as in Definition 10.3: "in a strong section
  N ≤_K M of size λ₀ containing M₀ ∪ {a}, the type tp(a/M₀) is p₀". Existence of nonalgebraic
  extensions is `infra_10_2_free_ext`; uniqueness is minimality.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the statement also exports that realization is
  preserved and reflected by strong maps over the copy of M₀ (aec.tex 3963 "These definitions do
  not depend on the section. Two sections lie in a third section of size \(λ_{0},\) by the
  Löwenheim--Skolem axiom and coherence. ... Strong embeddings over $ M_{0}$ preserve and reflect
  both membership in P and finite independence"), needed by `infra_10_3_data`; and that a
  realization is witnessed in a strong section of size λ₀ (aec.tex 3961 "in a strong section $ N
  \le\_K M $ of size $\lambda\_0 $ containing $ M\_0 \cup \{a\}$"), which is how `realizes` is
  built. Forward composes the section with the strong map; backward takes a Löwenheim-Skolem
  section of the smaller model around M₀ and the point, and identifies the two types in the larger
  model.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A minimal λ₀-type over some λ₀-model gives the realization predicate of Proposition 10.2 over
any λ₀-model `M₀`. -/
theorem infra_10_2_transport (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hlam0 : LamClosedLevel K lam0) {As : Model K.τ} (hAs : K.Mem As)
    (hAsc : Model.card As = lam0) (ps : LamType K lam0 As) (hmin : ps.Minimal)
    {M0 : Model K.τ} (hM : K.Mem M0) (hcard : Model.card M0 = lam0) :
    ∃ realizes : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier → M.carrier → Prop,
      (∀ a : M0.carrier, ¬ realizes M0 (Language.Embedding.refl K.τ M0.carrier) a) ∧
      (∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier),
        K.Mem A → K.Strong f → Model.card A = lam0 →
        ∃ (N : Model K.τ) (g : Language.Embedding K.τ A.carrier N.carrier) (a : N.carrier),
          K.Mem N ∧ K.Strong g ∧ Model.card N = lam0 ∧ realizes N (g.comp f) a ∧ ∀ b, g b ≠ a) ∧
      (∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier)
        (N1 N2 : Model K.τ)
        (g1 : Language.Embedding K.τ A.carrier N1.carrier)
        (g2 : Language.Embedding K.τ A.carrier N2.carrier)
        (a1 : N1.carrier) (a2 : N2.carrier),
        K.Mem A → K.Strong f → Model.card A = lam0 →
        K.Mem N1 → K.Mem N2 → Model.card N1 = lam0 → Model.card N2 = lam0 →
        K.Strong g1 → K.Strong g2 →
        realizes N1 (g1.comp f) a1 → realizes N2 (g2.comp f) a2 →
        (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
        ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
          (h2 : Language.Embedding K.τ N2.carrier N.carrier),
          K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
      (∀ (M N : Model K.τ) (f : Language.Embedding K.τ M0.carrier M.carrier)
        (g : Language.Embedding K.τ M.carrier N.carrier) (a : M.carrier),
        K.Mem M → K.Mem N → K.Strong f → K.Strong g →
        (realizes M f a ↔ realizes N (g.comp f) (g a))) ∧
      (∀ (M : Model K.τ) (f : Language.Embedding K.τ M0.carrier M.carrier) (a : M.carrier),
        realizes M f a →
        ∃ (S : Model K.τ) (s : Language.Embedding K.τ S.carrier M.carrier)
          (fS : Language.Embedding K.τ M0.carrier S.carrier) (b : S.carrier),
          K.Mem S ∧ K.Strong s ∧ K.Strong fS ∧ Model.card S = lam0 ∧ (∀ m, s (fS m) = f m) ∧
          s b = a ∧ realizes S fS b) := by
  classical
  -- K is categorical in λ₀: carry `ps` to `M₀`
  obtain ⟨φ⟩ := hlam0.closedLevel.cat.unique_model M0 As hM hAs hcard hAsc
  have hφ : K.Strong φ.toEmbedding := strong_of_equiv K φ hM
  have hφs : K.Strong φ.symm.toEmbedding := strong_of_equiv K φ.symm hAs
  let p0 : LamType K lam0 M0 := ⟨ps.N, ps.g.comp φ.toEmbedding, ps.c, ps.mem,
    K.strong_trans _ _ hφ ps.strong, ps.card, fun y => ps.out (φ y)⟩
  have hmin0 : p0.Minimal := by
    intro B e hB he hBc q1 q2 h1 h2
    have conv : ∀ q, LamType.Extends e p0 q → LamType.Extends (e.comp φ.symm.toEmbedding) ps q := by
      rintro q ⟨P, k1, k2, hP, hk1, hk2, hcomm, hc⟩
      refine ⟨P, k1, k2, hP, hk1, hk2, fun y => ?_, hc⟩
      have := hcomm (φ.symm y)
      calc k1 (ps.g y) = k1 (ps.g (φ (φ.symm y))) := by rw [φ.apply_symm_apply]
        _ = _ := this
    exact hmin B _ hB (K.strong_trans _ _ hφs he) hBc q1 q2 (conv q1 h1) (conv q2 h2)
  -- Definition 10.3: `a` realizes `p₀` over `M₀` (via `h`) when a λ₀-model of `M₀` and `a`, strong
  -- in `M`, carries a type equal to `p₀`
  let realizes : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier → M.carrier → Prop :=
    fun M h a => ∃ (q : LamType K lam0 M0) (t : Language.Embedding K.τ q.N.carrier M.carrier),
      K.Strong t ∧ (∀ x, t (q.g x) = h x) ∧ t q.c = a ∧ p0.Same q
  have toExt : ∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier)
      (N1 : Model K.τ) (g1 : Language.Embedding K.τ A.carrier N1.carrier) (a1 : N1.carrier)
      (hN1 : K.Mem N1) (hg1 : K.Strong g1) (hN1c : Model.card N1 = lam0) (ho : ∀ b, g1 b ≠ a1),
      K.Strong f → realizes N1 (g1.comp f) a1 →
      LamType.Extends f p0 ⟨N1, g1, a1, hN1, hg1, hN1c, ho⟩ := by
    intro A f N1 g1 a1 hN1 hg1 hN1c ho hf ⟨q, t, ht, htg, htc, hS⟩
    let R : LamType K lam0 M0 := ⟨N1, g1.comp f, a1, hN1, K.strong_trans _ _ hf hg1, hN1c,
      fun y => ho (f y)⟩
    have hW : LamType.WExt (Language.Embedding.refl K.τ M0.carrier) q R :=
      ⟨t, ht, fun x => htg x, htc⟩
    have h2 := LamType.Extends.trans hlam0 hS hW.toExtends
    obtain ⟨P, k1, k2, hP, hk1, hk2, hcomm, hc⟩ := h2
    exact ⟨P, k1, k2, hP, hk1, hk2, fun x => hcomm x, hc⟩
  refine ⟨realizes, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a ⟨q, t, ht, htg, htc, -⟩
    apply q.out a
    apply t.injective
    rw [htc, htg]; rfl
  · intro A f hA hf hAc
    obtain ⟨q, m, hm, hmg, hmc⟩ := infra_10_2_free_ext K hlam0 hM hA hcard hAc f hf p0
    refine ⟨q.N, q.g, q.c, q.mem, q.strong, q.card, ?_, q.out⟩
    let R : LamType K lam0 M0 := ⟨q.N, q.g.comp f, q.c, q.mem, K.strong_trans _ _ hf q.strong,
      q.card, fun y => q.out (f y)⟩
    refine ⟨R, Language.Embedding.refl K.τ q.N.carrier, K.strong_refl _ q.mem, fun x => rfl,
      rfl, ?_⟩
    exact (show LamType.WExt (Language.Embedding.refl K.τ M0.carrier) p0 R from
      ⟨m, hm, fun x => hmg x, hmc⟩).toExtends
  · intro A f N1 N2 g1 g2 a1 a2 hA hf hAc hN1 hN2 hN1c hN2c hg1 hg2 hr1 hr2 ho1 ho2
    obtain ⟨P, k1, k2, hP, hk1, hk2, hcomm, hc⟩ := hmin0 A f hA hf hAc _ _
      (toExt A f N1 g1 a1 hN1 hg1 hN1c ho1 hf hr1) (toExt A f N2 g2 a2 hN2 hg2 hN2c ho2 hf hr2)
    exact ⟨P, k1, k2, hP, hk1, hk2, hc, fun x => by simpa using hcomm x⟩
  · intro M N f g a hMM hN hf hg
    constructor
    · rintro ⟨q, t, ht, htg, htc, hS⟩
      refine ⟨q, g.comp t, K.strong_trans _ _ ht hg, fun x => ?_, ?_, hS⟩
      · change g (t (q.g x)) = g (f x)
        rw [htg]
      · change g (t q.c) = g a
        rw [htc]
    · rintro ⟨q, t, ht, htg, htc, hS⟩
      have hcl := hlam0.closedLevel
      have hne : ∀ y, f y ≠ a := fun y hy => q.out y (t.injective (by
        rw [htg, htc]
        change g (f y) = g a
        rw [hy]))
      have hMc : lam0 ≤ Model.card M := by
        rw [← hcard]; exact Cardinal.mk_le_of_injective f.injective
      obtain ⟨S, s, hS', hs, hSc, hcov⟩ := exists_strong_hull_exact_card K lam0 hcl.ls_lt.le
        hcl.inf M hMM hMc (Set.range f ∪ {a}) (by
          refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hcl.inf ?_ ?_)
          · exact Cardinal.mk_range_le.trans hcard.le
          · rw [Cardinal.mk_singleton]; exact Cardinal.one_le_aleph0.trans hcl.inf)
      have c1 : ∀ x, ∃ y, s y = f x := fun x => hcov _ (Or.inl ⟨x, rfl⟩)
      obtain ⟨a', ha'⟩ := hcov a (Or.inr (Set.mem_singleton a))
      have hf' : ∀ x, s (factorEmbedding f s c1 x) = f x :=
        fun x => congrArg (fun e => e x) (factorEmbedding_comp f s c1)
      let q' : LamType K lam0 M0 := ⟨S, factorEmbedding f s c1, a', hS',
        strongFactorEmbedding f s hf hs c1, hSc, fun y h => hne y (by rw [← hf' y, h, ha'])⟩
      refine ⟨q', s, hs, hf', ha', ?_⟩
      have hSame : LamType.Same q q' := ⟨N, t, g.comp s, hN, ht, K.strong_trans _ _ hs hg,
        fun x => by
          change t (q.g x) = g (s (factorEmbedding f s c1 x))
          rw [htg, hf']; rfl,
        by
          change t q.c = g (s a')
          rw [htc, ha']⟩
      exact LamType.Same.trans hlam0 hS hSame
  · rintro M f a ⟨q, t, ht, htg, htc, hS⟩
    exact ⟨q.N, t, q.g, q.c, q.mem, ht, q.strong, q.card, htg, htc,
      ⟨q, Language.Embedding.refl K.τ q.N.carrier, K.strong_refl _ q.mem, fun x => rfl, rfl, hS⟩⟩

end
end AEC
