/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SemTransferFwd
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:126-127
- step: product clause (tower): a product xs ++ [x] in a size-λ₀ section is realized with x outside
  a size-λ₀ model holding M₀ and xs, inside an amalgam of size λ₀.
- excerpt: aec.tex 3967 "an identification of two copies of that type is witnessed in an amalgam";
  2688 (Proposition 6.12) "realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in
  a further extension. The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is
  independent of all choices."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3
  (`MinimalData.ProductAxioms`), proved for the products `MinimalData.SemProduct` built as in
  Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses
  (`infra_14_5_point_data`).
- note: proof (Dec 15): move the product into N (`infra_10_3_sem_transfer_fwd`); the last snoc step
  gives an amalgam, cut to size λ₀ around the images of N and B by Löwenheim-Skolem
  (`exists_section_two`); a singleton uses B = M₀, the new point lying outside M₀ by
  nonalgebraicity.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): takes `hreal : D.RealizesStrong` (realization of p₀
  does not depend on the section, aec.tex 3963), supplied by `infra_10_3_data`; without it the
  clause fails for arbitrary minimal data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_sem_tower (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (N : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier N.carrier)
      (xs : List N.carrier) (x : N.carrier),
      K.Mem N → K.Strong f → Model.card N = D.lam0 → D.SemProduct N f (xs ++ [x]) →
      ∃ (W : Model K.τ) (h : Language.Embedding K.τ N.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card W = D.lam0 ∧ Model.card B = D.lam0 ∧ h.comp f = dW.comp d0 ∧
        (∀ y ∈ xs, ∃ d, dW d = h y) ∧ ∀ d, dW d ≠ h x := by
  intro N f xs x hN hf hcard hp
  have hcl := hD0.closedLevel
  have hpN : D.SemProductIn N f (xs ++ [x]) := by
    rcases hp with h0 | ⟨S, s, fS, ys, hS, hs, hfS, hSc, hsf, hp, hys⟩
    · simp at h0
    · have h1 := infra_10_3_sem_transfer_fwd K D hD0 hreal S N fS s ys hS hN hfS hs hSc hcard hp
      have he : s.comp fS = f := by
        ext m
        exact hsf m
      rwa [he, hys] at h1
  generalize hl : xs ++ [x] = l at hpN
  cases hpN with
  | nil => simp at hl
  | single a ha =>
    obtain ⟨rfl, rfl⟩ : xs = [] ∧ x = a := by
      rcases xs with _ | ⟨y, ys⟩
      · simpa using hl
      · simp at hl
    refine ⟨N, Language.Embedding.refl K.τ N.carrier, D.M0,
      Language.Embedding.refl K.τ D.M0.carrier, f, hN, D.inM0, K.strong_refl N hN,
      K.strong_refl _ D.inM0, hf, hcard, D.card_eq, by ext m; rfl, by simp, ?_⟩
    intro d hd
    apply D.nonalgebraic d
    have hfe : f.comp (Language.Embedding.refl K.τ D.M0.carrier) = f := by
      ext m
      rfl
    rw [hreal D.M0 N (Language.Embedding.refl K.τ D.M0.carrier) f d D.inM0 hN
      (K.strong_refl _ D.inM0) hf, hfe]
    have hd' : f d = x := hd
    rw [hd']
    exact ha
  | snoc xs' x' hxs' hx' hw =>
    obtain ⟨rfl, h2⟩ := List.append_inj' hl rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hcomm, hxs, hx⟩ := hw
    obtain ⟨W0, w, h0, dW0, hW0, hw, hh0, hdW0, hW0c, ew1, ew2⟩ :=
      exists_section_two K D.lam0 hcl.ls_lt.le hcl.inf hW h dW hh hdW hcard hBc
    refine ⟨W0, h0, B, d0, dW0, hW0, hB, hh0, hd0, hdW0, hW0c, hBc, ?_, ?_, ?_⟩
    · ext m
      apply w.injective
      change w (h0 (f m)) = w (dW0 (d0 m))
      rw [ew1, ew2]
      exact congrArg (fun e => e m) hcomm
    · intro y hy
      obtain ⟨d, hd⟩ := hxs y hy
      refine ⟨d, w.injective ?_⟩
      rw [ew1, ew2, hd]
    · intro d hd
      apply hx d
      rw [← ew1, ← ew2, hd]

end
end AEC
