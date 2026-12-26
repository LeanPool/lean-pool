/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqSupport

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:316-317
- step: In particular D^K(x_j, Z) is determined by p₀ and tp(Z/M₀).
- note: over any λ₀-model containing a copy of M₀ there is a product of n copies of p₀, built by
  n successive nonalgebraic extensions (Proposition 10.2 / `MinimalData.exists_ext`).
- excerpt: A product can be witnessed by successive free realizations in models containing all
  preceding entries.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Over a λ₀-model `P` with a copy of `M₀`, a product of `n` copies of `p₀` exists in a
λ₀-extension. -/
theorem infra_10_7_st_uniq_fresh (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (_hD0 : D.LamClosed) (_hls0 : ls K ≤ D.lam0)
    (P : Model K.τ) (fP : Language.Embedding K.τ D.M0.carrier P.carrier) (hP : K.Mem P)
    (hfP : K.Strong fP) (hPc : Model.card P = D.lam0) (n : ℕ) :
    ∃ (Q : Model K.τ) (e : Language.Embedding K.τ P.carrier Q.carrier) (w : List Q.carrier),
      K.Mem Q ∧ K.Strong e ∧ Model.card Q = D.lam0 ∧ w.length = n ∧
      IsProductOverModel D fP e w := by
  classical
  induction n with
  | zero =>
    refine ⟨P, Language.Embedding.refl K.τ P.carrier, [], hP, K.strong_refl _ hP, hPc, rfl, ?_, ?_⟩
    · intro x hx; cases hx
    · intro i; exact i.elim0
  | succ n ih =>
    obtain ⟨Q, e, w, hQ, he, hQc, hwl, hw1, hw2⟩ := ih
    have hef : K.Strong (e.comp fP) := K.strong_trans _ _ hfP he
    obtain ⟨Q', g, x, hQ', hg, hQ'c, hx, hxout⟩ := D.exists_ext Q (e.comp fP) hQ hef hQc
    refine ⟨Q', g.comp e, w.map g ++ [x], hQ', K.strong_trans _ _ he hg, hQ'c, by simp [hwl],
      ?_, ?_⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
        exact (D.realizes_strong hD (e.comp fP) g hQ hQ' hef hg y0).mpr (hw1 y0 hy0)
      · rw [List.mem_singleton] at hy; subst hy; exact hx
    · intro i
      by_cases hi : (i : ℕ) < w.length
      · obtain ⟨M', k, b, hM', hk, hb, hM'c, hkb, hprev, hout⟩ := hw2 ⟨i, hi⟩
        refine ⟨M', g.comp k, b, hM', K.strong_trans _ _ hk hg, hb, hM'c,
          fun z => by simp [hkb], ?_, ?_⟩
        · intro j hj
          have hjw : (j : ℕ) < w.length := lt_trans (Fin.lt_def.mp hj) hi
          obtain ⟨y, hy⟩ := hprev ⟨j, hjw⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hj))
          refine ⟨y, ?_⟩
          simp only [List.get_eq_getElem, Language.Embedding.comp_apply] at hy ⊢
          rw [List.getElem_append_left (by simpa using hjw), List.getElem_map, hy]
        · intro y hy
          apply hout y
          simp only [List.get_eq_getElem, Language.Embedding.comp_apply] at hy ⊢
          rw [List.getElem_append_left (by simpa using hi), List.getElem_map] at hy
          exact g.injective hy
      · have hi' : (i : ℕ) = w.length := by
          have := i.isLt; simp at this; omega
        refine ⟨Q, g, e, hQ, hg, he, hQc, fun z => rfl, ?_, ?_⟩
        · intro j hj
          have hjw : (j : ℕ) < w.length := by have := Fin.lt_def.mp hj; omega
          refine ⟨w[(j : ℕ)], ?_⟩
          simp only [List.get_eq_getElem]
          rw [List.getElem_append_left (by simpa using hjw), List.getElem_map]
        · intro y
          simp only [List.get_eq_getElem]
          rw [List.getElem_append_right (by simp [hi'])]
          simpa [hi'] using hxout y

end
end AEC
