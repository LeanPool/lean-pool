/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlIndepInsert

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:709-712
- step: from a family of more than ℵ₀ tuples of which, over every finite set of points, all but ℵ₀
  are points outside its relative closure, choose m of them, avoiding a countable set of indices,
  that are distinct and independent over D_s.
- excerpt: aec.tex 4454 "Choose the family longer than the union of these finitely many exceptional
  sets. One approximating tuple (a_1, ..., a_m) is independent modulo D_s(X)"
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Choice of a common good index set (aec.tex 4454). REPAIR OF ENGLISH PROOF: the `m` entries are
chosen one at a time, each a point outside the relative closure of the earlier ones, rather than
as one approximating tuple of a jointly fresh `m`-tuple (see HOLES-NOTES "infra_11_11_fl_approx
split"). -/
theorem infra_11_11_fl_choose (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (s : Finset (Fin n)) {I : Type u} (r : I → (X.vertex s).carrier) (hI : ℵ₀ < #I)
    (B : Set I) (hB : #B ≤ ℵ₀)
    (hgood : ∀ A : Set (X.vertex s).carrier, A.Finite → A ⊆ X.inP s →
      #{i : I // ¬ (r i ∈ X.inP s ∧
        ¬ InClosure (X.indep s) (A ∪ RelativeSpan K X s) (r i))} ≤ ℵ₀)
    (m : ℕ) :
    ∃ g : Fin m → I, (∀ k, g k ∉ B) ∧ Function.Injective (fun k => r (g k)) ∧
      X.IndepOver s (Set.range (fun k => r (g k))) := by
  classical
  induction m with
  | zero =>
    refine ⟨Fin.elim0, fun k => k.elim0, fun a => a.elim0, ?_⟩
    have h0 : Set.range (fun k : Fin 0 => r (Fin.elim0 k)) = ∅ := Set.range_eq_empty _
    rw [h0]
    refine ⟨Set.empty_subset _, Set.empty_disjoint _, fun G hG _ J _ _ hJ => ?_⟩
    rw [Set.subset_empty_iff.1 hG, Set.empty_union]
    exact hJ
  | succ m ih =>
    obtain ⟨g, hgB, hginj, hgind⟩ := ih
    have hAfin : (Set.range (fun k => r (g k))).Finite := Set.finite_range _
    have hbad := hgood _ hAfin hgind.1
    have hex : ∃ i, i ∉ B ∧ (r i ∈ X.inP s ∧ ¬ InClosure (X.indep s)
        (Set.range (fun k => r (g k)) ∪ RelativeSpan K X s) (r i)) := by
      by_contra hne
      push Not at hne
      have hsub : (Set.univ : Set I) ⊆ B ∪ {i | ¬ (r i ∈ X.inP s ∧ ¬ InClosure (X.indep s)
          (Set.range (fun k => r (g k)) ∪ RelativeSpan K X s) (r i))} := by
        intro i _
        by_cases hi : i ∈ B
        · exact Or.inl hi
        · right
          intro h
          exact h.2 (hne i hi h.1)
      have h1 := Cardinal.mk_le_mk_of_subset hsub
      rw [Cardinal.mk_univ] at h1
      have h2 := (h1.trans (Cardinal.mk_union_le _ _)).trans (add_le_add hB hbad)
      rw [Cardinal.aleph0_add_aleph0] at h2
      exact absurd hI (not_lt.2 h2)
    obtain ⟨i, hiB, hiP, hincl⟩ := hex
    obtain ⟨hnA, hind'⟩ :=
      infra_11_11_fl_indep_insert K hD hls0 PX s _ hAfin hgind (r i) hiP hincl
    have hfun : (fun k => r ((Fin.cons i g : Fin (m + 1) → I) k)) =
        Fin.cons (r i) (fun k => r (g k)) := by
      funext k
      exact Fin.cases rfl (fun k => rfl) k
    refine ⟨Fin.cons i g, fun k => ?_, ?_, ?_⟩
    · exact Fin.cases (by simpa using hiB) (fun k => by simpa using hgB k) k
    · rw [hfun, Fin.cons_injective_iff]
      exact ⟨hnA, hginj⟩
    · rw [hfun, Fin.range_cons]
      exact hind'

end
end AEC
