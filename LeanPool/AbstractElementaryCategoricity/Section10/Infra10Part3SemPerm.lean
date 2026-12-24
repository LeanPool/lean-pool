/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SemPermSwap
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:111-112
- step: product clause (perm): products are permutation invariant.
- excerpt: aec.tex 3963 "Products are permutation invariant, so independence is a property of the
  underlying finite set."; 2688 (Proposition 6.12) "Finite products associate, are permutation
  invariant, and commute with coordinate projections."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3
  (`MinimalData.ProductAxioms`), proved for the products `MinimalData.SemProduct` built as in
  Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses
  (`infra_14_5_point_data`).
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): assembled from the binary swap of the last two
  entries (`infra_10_3_sem_perm_swap`, the symmetry clause of Proposition 6.12); permutations of
  earlier entries pass through because a snoc witness depends only on the set of earlier entries;
  lifted from the section by injectivity of the section map.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): takes `hreal : D.RealizesStrong` (realization of p₀
  does not depend on the section, aec.tex 3963), supplied by `infra_10_3_data`; without it the
  clause fails for arbitrary minimal data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_sem_perm (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier) (xs ys : List M.carrier),
      xs.Perm ys → D.SemProduct M f xs → D.SemProduct M f ys := by
  intro M f xs ys hperm hp
  have key : ∀ (S : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier),
      K.Mem S → K.Strong fS → Model.card S = D.lam0 → ∀ l1 l2 : List S.carrier, l1.Perm l2 →
      D.SemProductIn S fS l1.reverse → D.SemProductIn S fS l2.reverse := by
    intro S fS hS hfS hSc l1 l2 h
    induction h with
    | nil => exact id
    | @cons x l1 l2 h ih =>
      intro hq
      rw [List.reverse_cons] at hq ⊢
      generalize hL : l1.reverse ++ [x] = L at hq
      cases hq with
      | nil => simp at hL
      | single a ha =>
        have h1 : l1 = [] ∧ x = a := by
          rcases l1 with _ | ⟨b, t⟩
          · simp only [List.reverse_nil, List.nil_append, List.cons.injEq, and_true] at hL
            exact ⟨rfl, hL⟩
          · have hlen := congrArg List.length hL
            simp at hlen
        obtain ⟨rfl, rfl⟩ := h1
        rw [h.nil_eq.symm]
        exact .single x ha
      | snoc zs z hzs hz hw =>
        obtain ⟨rfl, h2⟩ := List.append_inj' hL rfl
        simp only [List.cons.injEq, and_true] at h2
        subst h2
        obtain ⟨W, hh, B, d0, dW, hW, hB, hhs, hd0, hdW, hBc, hcomm, hxs, hx⟩ := hw
        exact .snoc _ _ (ih hzs) hz ⟨W, hh, B, d0, dW, hW, hB, hhs, hd0, hdW, hBc, hcomm,
          fun y hy => hxs y (by
            rw [List.mem_reverse] at hy ⊢
            exact h.mem_iff.mpr hy), hx⟩
    | swap x y l =>
      intro hq
      have e1 : (y :: x :: l).reverse = l.reverse ++ [x, y] := by simp
      have e2 : (x :: y :: l).reverse = l.reverse ++ [y, x] := by simp
      rw [e1] at hq
      rw [e2]
      exact infra_10_3_sem_perm_swap K D hD0 hreal S fS l.reverse x y hS hfS hSc hq
    | trans _ _ ih1 ih2 => exact fun hq => ih2 (ih1 hq)
  rcases hp with rfl | ⟨S, s, fS, zs, hS, hs, hfS, hSc, hsf, hz, rfl⟩
  · exact Or.inl hperm.nil_eq.symm
  · have lift : ∀ l : List M.carrier, (∀ x ∈ l, ∃ w, s w = x) →
        ∃ ws : List S.carrier, ws.map s = l := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨[], rfl⟩
      | cons x t ih =>
        intro hl
        obtain ⟨w, hw⟩ := hl x (by simp)
        obtain ⟨ws, hws⟩ := ih (fun z hz => hl z (by simp [hz]))
        exact ⟨w :: ws, by simp [hw, hws]⟩
    obtain ⟨ws, hws⟩ := lift ys (fun y hy => by
      obtain ⟨w, -, hw⟩ := List.mem_map.mp (hperm.mem_iff.mpr hy)
      exact ⟨w, hw⟩)
    have hzw : zs.Perm ws := (List.map_perm_map_iff s.injective).mp (by rw [hws]; exact hperm)
    refine Or.inr ⟨S, s, fS, ws, hS, hs, hfS, hSc, hsf, ?_, hws⟩
    have h3 := key S fS hS hfS hSc zs.reverse ws.reverse
      ((List.reverse_perm zs).trans (hzw.trans (List.reverse_perm ws).symm))
    simpa using h3 (by simpa using hz)

end
end AEC
