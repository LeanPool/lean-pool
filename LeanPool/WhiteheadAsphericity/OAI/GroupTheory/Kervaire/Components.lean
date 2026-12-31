/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.PermutationCycles

/-! Connected components of permutation diagrams and their Euler inequality. -/

@[expose] public section

namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Count the equivalence classes of a finite setoid using the quotient's cardinality. -/
def classes (r : Setoid D) : ℕ :=
  open scoped Classical in Fintype.card (Quotient r)
/-- Enlarge a setoid by identifying two more points. -/
def joinPair (r : Setoid D) (x y : D) : Setoid D := r ⊔ SameCycle.setoid (swap x y)

omit [DecidableEq D] [Fintype D] in
lemma cycle_le_of_step (σ : Equiv.Perm D) (r : Setoid D) (h : ∀ d, r (σ d) d) :
    SameCycle.setoid σ ≤ r := by
  classical
  intro x y hxy
  apply Quotient.exact (s := r)
  exact sameCycle_map_eq σ (Quotient.mk r) (fun d ↦ Quotient.sound (h d)) hxy

omit [Fintype D] in
lemma cycle_swap_le (r : Setoid D) (x y : D) (hxy : r x y) :
    SameCycle.setoid (swap x y) ≤ r := by
  apply cycle_le_of_step
  intro d
  by_cases hx : d = x
  · subst d; simpa using r.symm' hxy
  by_cases hy : d = y
  · subst d; simpa using hxy
  rw [swap_apply_of_ne_of_ne hx hy]

omit [Fintype D] in
lemma joinPair_eq (r : Setoid D) {x y : D} (h : r x y) : joinPair r x y = r :=
  sup_eq_left.mpr (cycle_swap_le r x y h)
omit [Fintype D] in
lemma le_joinPair (r : Setoid D) (x y : D) : r ≤ joinPair r x y := le_sup_left
omit [Fintype D] in
lemma joinPair_rel (r : Setoid D) (x y : D) : joinPair r x y x y := by
  apply (le_sup_right : SameCycle.setoid (swap x y) ≤ joinPair r x y)
  have h : (swap x y).SameCycle x (swap x y x) := SameCycle.rfl.apply_right
  change (swap x y).SameCycle x y
  simpa only [swap_apply_left] using h

lemma classes_joinPair (r : Setoid D) {x y : D} (hxy : ¬ r x y) :
    classes (joinPair r x y) + 1 = classes r := by
  classical
  let q : D → Quotient r := Quotient.mk r
  have hq : q x ≠ q y := fun he ↦ hxy (Quotient.exact he)
  let B := {z : Quotient r // z ≠ q y}
  let f : D → B := fun d ↦ if hd : q d = q y then ⟨q x,hq⟩ else ⟨q d,hd⟩
  have hfval (d : D) : (f d).val = if q d = q y then q x else q d := by
    dsimp [f]; split <;> simp_all
  have hfr : r ≤ Setoid.ker f := by
    intro d e h
    apply Subtype.ext
    simp only [hfval,show q d = q e from Quotient.sound h]
  have hfxy : f x = f y := by apply Subtype.ext; simp [hfval,hq]
  have hle : joinPair r x y ≤ Setoid.ker f :=
    sup_le hfr (cycle_swap_le _ x y hfxy)
  have hge : Setoid.ker f ≤ joinPair r x y := by
    intro d e he
    have hv := congrArg Subtype.val he
    simp only [hfval] at hv
    have hr (d e : D) (h : q d = q e) : joinPair r x y d e :=
      le_joinPair r x y (Quotient.exact h)
    have hh := joinPair_rel r x y
    by_cases hd : q d = q y <;> by_cases he : q e = q y
    · exact hr _ _ (hd.trans he.symm)
    · simp only [ite_eq_left hd,ite_eq_right he] at hv
      exact (joinPair r x y).trans' (hr _ _ hd)
        ((joinPair r x y).trans' ((joinPair r x y).symm' hh) (hr _ _ hv))
    · simp only [ite_eq_right hd,ite_eq_left he] at hv
      exact (joinPair r x y).trans' (hr _ _ hv)
        ((joinPair r x y).trans' hh (hr _ _ he.symm))
    · simp only [ite_eq_right hd,ite_eq_right he] at hv
      exact hr _ _ hv
  have hfs : Function.Surjective f := by
    intro ⟨z,hz⟩
    refine ⟨z.out,?_⟩
    apply Subtype.ext
    simp only [hfval]
    have he : q z.out = z := z.out_eq
    rw [he,ite_eq_right hz]
  have hc : classes (joinPair r x y) = Fintype.card B := by
    rw [le_antisymm hle hge]
    exact Fintype.card_congr (Setoid.quotientKerEquivOfSurjective f hfs)
  rw [hc]
  change Fintype.card {z : Quotient r // z ≠ q y} + 1 = Fintype.card (Quotient r)
  rw [Fintype.card_subtype_compl]
  simp only [Fintype.card_unique]
  have hc : 0 < Fintype.card (Quotient r) := Fintype.card_pos_iff.mpr ⟨q x⟩
  omega

omit [Fintype D] in
lemma cycles_swap_le (σ : Equiv.Perm D) (r : Setoid D) (h : SameCycle.setoid σ ≤ r)
    (x y : D) : SameCycle.setoid (swap x y * σ) ≤ joinPair r x y := by
  apply cycle_le_of_step
  intro d
  exact (joinPair r x y).trans'
    ((le_sup_right : SameCycle.setoid (swap x y) ≤ joinPair r x y)
      (SameCycle.rfl.apply_left : (swap x y).SameCycle (swap x y (σ d)) (σ d)))
    (le_joinPair r x y (h SameCycle.rfl.apply_left))

lemma numCycles_swap_le (σ : Equiv.Perm D) (x y : D) :
    numCycles (swap x y * σ) ≤ numCycles σ + 1 := by
  by_cases he : x = y
  · subst y
    rw [swap_self]
    change numCycles σ ≤ numCycles σ + 1
    omega
  by_cases hc : σ.SameCycle x y
  · rw [numCycles_swap_split σ he hc]
  · have h := numCycles_swap_merge σ hc
    omega

/-- Successively attach the edges, retaining the component equivalence relation. -/
def attachEdges (r : Setoid D) (l : List (D × D)) : Setoid D :=
  l.foldl (fun r p ↦ joinPair r p.1 p.2) r
/-- Compose the permutation with the transpositions prescribed by a list of edges. -/
def edgePerm (σ : Equiv.Perm D) (l : List (D × D)) : Equiv.Perm D :=
  l.foldl (fun σ p ↦ swap p.1 p.2 * σ) σ

lemma euler_edges (σ : Equiv.Perm D) (r : Setoid D) (h : SameCycle.setoid σ ≤ r)
    (l : List (D × D)) :
    numCycles (edgePerm σ l) + 2*classes r ≤
      numCycles σ + l.length + 2*classes (attachEdges r l) := by
  induction l generalizing σ r with
  | nil => simp [attachEdges,edgePerm]
  | cons p l ih =>
    have hh := ih (swap p.1 p.2 * σ) (joinPair r p.1 p.2) (cycles_swap_le σ r h _ _)
    change numCycles (edgePerm (swap p.1 p.2 * σ) l) + 2*classes r ≤
      numCycles σ + (l.length+1) + 2*classes (attachEdges (joinPair r p.1 p.2) l)
    by_cases hp : r p.1 p.2
    · rw [joinPair_eq r hp] at hh ⊢
      have hn := numCycles_swap_le σ p.1 p.2
      omega
    · have hc := classes_joinPair r hp
      have hn := numCycles_swap_merge σ (fun he ↦ hp (h he))
      omega

lemma euler_edges_connected (σ : Equiv.Perm D) (l : List (D × D))
    (hc : attachEdges (SameCycle.setoid σ) l = ⊤) [Nonempty D] :
    numCycles (edgePerm σ l) + numCycles σ ≤ l.length + 2 := by
  classical
  have hh := euler_edges σ (SameCycle.setoid σ) le_rfl l
  rw [hc] at hh
  have hcl : classes (⊤ : Setoid D) = 1 := by
    let _ : Subsingleton (Quotient (⊤ : Setoid D)) := Quotient.subsingleton_iff.mpr rfl
    exact Fintype.card_eq_one_iff.mpr ⟨Quotient.mk _ (Classical.arbitrary D),fun _ ↦
      Subsingleton.elim _ _⟩
  change numCycles (edgePerm σ l) + 2*numCycles σ ≤
    numCycles σ + l.length + 2*classes (⊤ : Setoid D) at hh
  rw [hcl] at hh
  omega
end
open Equiv Equiv.Perm
variable {D : Type*} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
lemma numCycles_one : numCycles (1 : Equiv.Perm D) = Fintype.card D := by
  exact numCycles_eq_card 1 id Function.surjective_id (fun _ _ ↦ sameCycle_one)

omit [DecidableEq D] in
lemma numCycles_conj (σ e : Equiv.Perm D) : numCycles (e*σ*e⁻¹) = numCycles σ := by
  classical
  apply numCycles_eq_card (e*σ*e⁻¹) (fun d ↦ (Quotient.mk _ (e⁻¹ d) : Cycles σ))
  · intro z
    exact ⟨e z.out,by simp⟩
  · intro x y
    rw [sameCycle_conj]
    exact @Quotient.eq D (SameCycle.setoid σ) _ _ |>.symm

omit [DecidableEq D] in
lemma numCycles_mul_comm (σ θ : Equiv.Perm D) : numCycles (σ*θ) = numCycles (θ*σ) := by
  have h := numCycles_conj (θ*σ) σ
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using h

omit [Fintype D] in
lemma cycles_swap_sup (σ : Equiv.Perm D) (x y : D) :
    SameCycle.setoid (swap x y * σ) ⊔ SameCycle.setoid (swap x y) =
      SameCycle.setoid σ ⊔ SameCycle.setoid (swap x y) := by
  apply le_antisymm
  · exact sup_le (cycles_swap_le σ _ le_rfl x y) le_sup_right
  · apply sup_le _ le_sup_right
    have h := cycles_swap_le (swap x y * σ) (SameCycle.setoid (swap x y * σ)) le_rfl x y
    simpa only [← mul_assoc,swap_mul_self,one_mul,joinPair] using h

omit [Fintype D] in
lemma edgePerm_append (σ : Equiv.Perm D) (l m : List (D × D)) :
    edgePerm σ (l++m) = edgePerm (edgePerm σ l) m := by simp [edgePerm,List.foldl_append]
omit [Fintype D] in
lemma attachEdges_append (r : Setoid D) (l m : List (D × D)) :
    attachEdges r (l++m) = attachEdges (attachEdges r l) m := by simp
      [attachEdges,List.foldl_append]

omit [Fintype D] in
lemma edgePerm_mul (σ τ : Equiv.Perm D) (l : List (D × D)) :
    edgePerm (σ*τ) l = edgePerm σ l * τ := by
  induction l generalizing σ with
  | nil => rfl
  | cons p l ih =>
    change edgePerm (swap p.1 p.2 * (σ*τ)) l = edgePerm (swap p.1 p.2 * σ) l * τ
    rw [← mul_assoc,ih]

lemma exists_minimal_edges (θ : Equiv.Perm D) :
    ∃ l : List (D × D), edgePerm 1 l = θ ∧ l.length + numCycles θ = Fintype.card D ∧
      ∀ r : Setoid D, attachEdges r l = r ⊔ SameCycle.setoid θ := by
  generalize hn : θ.supportFinset.card = n
  induction n using Nat.strong_induction_on generalizing θ with
  | ind n ih =>
    by_cases hθ : θ = 1
    · subst θ
      refine ⟨[],rfl,by simpa only [List.length_nil,zero_add] using numCycles_one,?_⟩
      intro r
      have he : SameCycle.setoid (1 : Equiv.Perm D) = ⊥ := by ext x y; exact sameCycle_one
      simp [attachEdges,he]
    · obtain ⟨x,hx⟩ : ∃ x, θ x ≠ x := by
        by_contra! h
        apply hθ
        ext x
        exact h x
      let τ := swap x (θ x) * θ
      have hτ : τ.supportFinset.card < n := hn ▸ card_supportFinset_swap_mul hx
      obtain ⟨l,hl,hcard,hjoin⟩ := ih τ.supportFinset.card hτ τ rfl
      refine ⟨l++[(x,θ x)],?_,?_,?_⟩
      · rw [edgePerm_append,hl]
        simp [edgePerm,τ,← mul_assoc]
      · have hc := numCycles_swap_split θ (Ne.symm hx) (SameCycle.rfl.apply_right)
        change numCycles τ = numCycles θ + 1 at hc
        simp only [List.length_append,List.length_singleton]
        omega
      · intro r
        rw [attachEdges_append,hjoin]
        change joinPair (r ⊔ SameCycle.setoid τ) x (θ x) = _
        rw [joinPair,sup_assoc,show SameCycle.setoid τ ⊔ SameCycle.setoid (swap x (θ x)) =
          SameCycle.setoid θ ⊔ SameCycle.setoid (swap x (θ x)) from cycles_swap_sup θ _ _]
        have hs : SameCycle.setoid (swap x (θ x)) ≤ SameCycle.setoid θ :=
          cycle_swap_le _ _ _ SameCycle.rfl.apply_right
        rw [sup_eq_left.mpr hs]

omit [DecidableEq D] in
/-- The finite combinatorial Euler inequality, including all fixed points and
all components. No surface classification or topological assertion is assumed. -/
lemma euler_inequality (σ θ : Equiv.Perm D) :
    numCycles σ + numCycles θ + numCycles (σ*θ) ≤
      Fintype.card D + 2*classes (SameCycle.setoid σ ⊔ SameCycle.setoid θ) := by
  classical
  obtain ⟨l,hl,hcard,hjoin⟩ := exists_minimal_edges θ
  have he : edgePerm σ l = θ*σ := by
    have hh := edgePerm_mul 1 σ l
    simpa only [one_mul,hl] using hh
  have h := euler_edges σ (SameCycle.setoid σ) le_rfl l
  rw [he,hjoin,← numCycles_mul_comm σ θ] at h
  change numCycles (σ*θ) + 2*numCycles σ ≤
    numCycles σ + l.length + 2*classes (SameCycle.setoid σ ⊔ SameCycle.setoid θ) at h
  omega
end KervaireRibbon

end

end OAI
