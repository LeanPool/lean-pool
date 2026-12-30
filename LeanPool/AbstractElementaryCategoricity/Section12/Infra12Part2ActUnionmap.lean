/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2ActAtomic

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:499-504
- step: (g') the union map: a matched family covering both tops whose finite parts satisfy (15) is
  a K-isomorphism of the tops restricting to the prescribed h_s on every proper face.
- excerpt: aec.tex 4786 "The union map is onto and preserves every atomic formula and its negation,
  because any finite tuple occurs in a stage. It is therefore a K-isomorphism of the tops; the same
  map criterion also supplies strongness directly. Equality tests in (15) show that its restriction
  to each proper face is the prescribed h_s."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis
  lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the
  empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward
  step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map
  `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no
  hypothesis beyond `infra_12_2_succ_active`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_act_unionmap {K : AbstractElementaryClass.{u}} (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (h : PrescribedBoundaryIso K X Y)
    (μ : Cardinal.{u}) (hμ : ls K + aleph0 < μ)
    (hXc : SD.t (ls K + aleph0) ≤ Model.card (X.vertex Finset.univ))
    (hYc : SD.t (ls K + aleph0) ≤ Model.card (Y.vertex Finset.univ))
    {ι : Type u} (a : ι → (X.vertex Finset.univ).carrier) (b : ι → (Y.vertex Finset.univ).carrier)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hm : ∀ F : Set ι, F.Finite → BoundaryMatch SD h μ (fun i : F => a i) (fun i : F => b i)) :
    ∃ e : (X.vertex Finset.univ).carrier ≃[K.τ] (Y.vertex Finset.univ).carrier,
      ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (X.vertex s).carrier),
        e (X.le (Finset.subset_univ s) x) = Y.le (Finset.subset_univ s) (h.onFace s hs x) := by
  classical
  have hσ0 : aleph0 ≤ ls K + aleph0 := le_add_left le_rfl
  have hls : ls K ≤ ls K + aleph0 := le_add_right le_rfl
  -- the joint diagram of a finite part of the family with a finite occurrence list
  have hS : ∀ (F : Set ι) (hF : F.Finite) {γ : Type u} [Finite γ]
      (occ : γ → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.val).carrier),
      ∃ hc : #(↥F ⊕ γ) ≤ ls K + aleph0,
        SD.same hc (X.inK Finset.univ) (Y.inK Finset.univ) hXc hYc
          (Sum.elim (fun i : F => a i) (fun i => X.le (Finset.subset_univ _) (occ i).2))
          (Sum.elim (fun i : F => b i) (fun i => Y.le (Finset.subset_univ _)
            (h.onFace (occ i).1.val (occ i).1.property (occ i).2))) := by
    intro F hF γ _ occ
    have := hF.to_subtype
    have hfin : #(↥F ⊕ γ) < aleph0 := Cardinal.mk_lt_aleph0 (↥F ⊕ γ)
    exact ⟨hfin.le.trans hσ0, hm F hF occ (hfin.trans_le (hσ0.trans hμ.le)) _ _ hσ0 hXc hYc⟩
  -- equality tests in (15)
  have heq : ∀ i j, a i = a j ↔ b i = b j := by
    intro i j
    obtain ⟨hc, H⟩ := hS {i, j} (Set.toFinite _) (γ := PEmpty.{u + 1}) PEmpty.elim
    have := SD.preserves_atomic hc _ _ hXc hYc _ _ H (Sum.inl ⟨i, by simp⟩) (Sum.inl ⟨j, by simp⟩)
    simpa using this
  let ia : (X.vertex Finset.univ).carrier → ι := fun x => Classical.choose (ha x)
  have hia : ∀ x, a (ia x) = x := fun x => Classical.choose_spec (ha x)
  let e0 : (X.vertex Finset.univ).carrier → (Y.vertex Finset.univ).carrier := fun x => b (ia x)
  have he0 : ∀ i, e0 (a i) = b i := fun i => (heq _ _).1 (hia (a i))
  have hinj : Function.Injective e0 := by
    intro x x' hxx'
    rw [← hia x, ← hia x']
    exact (heq _ _).2 hxx'
  have hsurj : Function.Surjective e0 := by
    intro y
    obtain ⟨i, rfl⟩ := hb y
    exact ⟨a i, he0 i⟩
  have hfun : ∀ {k : ℕ} (f : K.τ.Functions k) (xs : Fin k → (X.vertex Finset.univ).carrier),
      e0 (Language.Structure.funMap f xs) = Language.Structure.funMap f (fun l => e0 (xs l)) := by
    intro k f xs
    let is : Fin k → ι := fun l => ia (xs l)
    let j := ia (Language.Structure.funMap f xs)
    let F : Set ι := Set.range is ∪ {j}
    obtain ⟨hc, H⟩ := hS F ((Set.finite_range is).union (Set.finite_singleton j))
      (γ := PEmpty.{u + 1}) PEmpty.elim
    have hA := (infra_12_2_act_atomic SD hc hσ0 hls _ _ hXc hYc _ _ H).1 f
      (fun l => Sum.inl ⟨is l, by simp [F]⟩) (Sum.inl ⟨j, by simp [F]⟩)
    simp only [Sum.elim_inl] at hA
    have hxs : (fun l => a (is l)) = xs := funext fun l => hia (xs l)
    rw [hxs, hia] at hA
    exact (hA.1 rfl).symm
  have hrel : ∀ {k : ℕ} (R : K.τ.Relations k) (xs : Fin k → (X.vertex Finset.univ).carrier),
      Language.Structure.RelMap R (fun l => e0 (xs l)) ↔ Language.Structure.RelMap R xs := by
    intro k R xs
    let is : Fin k → ι := fun l => ia (xs l)
    obtain ⟨hc, H⟩ := hS (Set.range is) (Set.finite_range is) (γ := PEmpty.{u + 1}) PEmpty.elim
    have hA := (infra_12_2_act_atomic SD hc hσ0 hls _ _ hXc hYc _ _ H).2 R
      (fun l => Sum.inl ⟨is l, by simp⟩)
    simp only [Sum.elim_inl] at hA
    have hxs : (fun l => a (is l)) = xs := funext fun l => hia (xs l)
    rw [hxs] at hA
    exact hA.symm
  let φ : (X.vertex Finset.univ).carrier ↪[K.τ] (Y.vertex Finset.univ).carrier :=
    { toFun := e0
      inj' := hinj
      map_fun' := fun {k} f xs => hfun f xs
      map_rel' := fun {k} R xs => hrel R xs }
  refine ⟨embeddingEquivOfSurjective φ hsurj, fun s hs x => ?_⟩
  change e0 _ = _
  -- the equality test between a family member and a boundary occurrence
  obtain ⟨i, hi⟩ := ha (X.le (Finset.subset_univ s) x)
  obtain ⟨hc, H⟩ := hS {i} (Set.finite_singleton i) (γ := PUnit.{u + 1})
    (fun _ => ⟨⟨s, hs⟩, x⟩)
  have := SD.preserves_atomic hc _ _ hXc hYc _ _ H (Sum.inl ⟨i, rfl⟩) (Sum.inr PUnit.unit)
  simp only [Sum.elim_inl, Sum.elim_inr] at this
  rw [← hi, he0]
  exact this.1 hi

end
end AEC
