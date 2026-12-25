/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part8Prescription

/-! # Named descriptors -/

@[expose] public section

namespace AEC
namespace NamedChain

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {D : MinimalData K}

/-- The two clauses of 10.8(1) needed to choose and compare actual singleton realizations. -/
structure Provides (lam0 τ : Cardinal.{u}) {M : Model K.τ} {ι : Type u}
    (c : ι → M.carrier) : Prop where
  exists_realization : ∃ (N : Model K.τ) (g : Language.Embedding K.τ M.carrier N.carrier)
    (b : N.carrier), K.Mem N ∧ Model.card N = Model.card M ∧ K.Strong g ∧
      (∀ x, g x ≠ b) ∧ MajorityPrescribed K lam0 τ c g b
  amalgam : ∀ (N₁ N₂ : Model K.τ) (g₁ : Language.Embedding K.τ M.carrier N₁.carrier)
    (g₂ : Language.Embedding K.τ M.carrier N₂.carrier) (b₁ : N₁.carrier) (b₂ : N₂.carrier),
    K.Mem N₁ → K.Mem N₂ → Model.card N₁ = Model.card M → Model.card N₂ = Model.card M →
    K.Strong g₁ → K.Strong g₂ →
    MajorityPrescribed K lam0 τ c g₁ b₁ → MajorityPrescribed K lam0 τ c g₂ b₂ →
    ∃ (N : Model K.τ) (h₁ : Language.Embedding K.τ N₁.carrier N.carrier)
      (h₂ : Language.Embedding K.τ N₂.carrier N.carrier), K.Mem N ∧ K.Strong h₁ ∧ K.Strong h₂ ∧
      Model.card N = Model.card M ∧ h₁ b₁ = h₂ b₂ ∧ ∀ x, h₁ (g₁ x) = h₂ (g₂ x)

theorem majority_reindex {lam0 τ : Cardinal.{u}} {ι ι' : Type u} {M N : Model K.τ}
    {c : ι → M.carrier} {g : Language.Embedding K.τ M.carrier N.carrier} {b : N.carrier}
    (e : ι' ≃ ι) (h : MajorityPrescribed K lam0 τ c g b) :
    MajorityPrescribed K lam0 τ (c ∘ e) g b := by
  intro β hβ Z
  exact (Cardinal.mk_congr (e.subtypeEquiv (fun _ => Iff.rfl))).le.trans (h β hβ Z)

theorem Provides.reindex {lam0 τ : Cardinal.{u}} {ι ι' : Type u} {M : Model K.τ}
    {c : ι → M.carrier} (h : Provides lam0 τ c) (e : ι' ≃ ι) :
    Provides lam0 τ (c ∘ e) := by
  obtain ⟨N, g, b, hm, hc, hg, ha, hp⟩ := h.exists_realization
  refine ⟨⟨N, g, b, hm, hc, hg, ha, majority_reindex e hp⟩, ?_⟩
  intro N₁ N₂ g₁ g₂ b₁ b₂ hm₁ hm₂ hc₁ hc₂ hg₁ hg₂ hp₁ hp₂
  apply h.amalgam N₁ N₂ g₁ g₂ b₁ b₂ hm₁ hm₂ hc₁ hc₂ hg₁ hg₂
  · simpa [Function.comp_def] using majority_reindex e.symm hp₁
  · simpa [Function.comp_def] using majority_reindex e.symm hp₂

/-- The levels for reading an anchor, all chosen before the bad pair. -/
structure Levels (D : MinimalData K) where
  /-- The cardinal of the fixed model used to describe the named base. -/
  κ : Cardinal.{u}
  hκ : LamClosedLevel K κ
  above : D.lam0 < κ
  baseInf : ℵ₀ ≤ D.lam0
  /-- The cardinal bound on the names and the data needed to represent them. -/
  τ : Cardinal.{u}
  /-- The eligible levels at which the named construction is carried out. -/
  T : Set Cardinal.{u}
  eligible : EligibleSubclass (singleModelDataOfCategorical K).scheme.eligible T
  closed : ∀ μ ∈ T, LamClosedLevel K μ
  tail : ∀ μ ∈ T, κ ≤ μ

/-- A set-sized code: even the arity is coded inside one fixed set. The hull is coded
on the standard carrier at `κ`, not by a model in the next universe. -/
structure Descriptor (D : MinimalData K) (κ : Cardinal.{u}) where
  /-- The subset of bounded codes indexing the additional names. -/
  S : Set D.lam0.out
  /-- The fixed class member over which the named descriptor is defined. -/
  G : SMObject K κ
  /-- The elements assigned to the additional name codes. -/
  c : S → G.model.carrier
  /-- The distinguished embedding of the minimal base into the model of the descriptor. -/
  copy : Language.Embedding K.τ D.M0.carrier G.model.carrier
  strong : K.Strong copy

/-- Combine the additional names and the fixed minimal-base names into one tuple. -/
def Descriptor.names {κ} (d : Descriptor D κ) : d.S ⊕ D.M0.carrier → d.G.model.carrier :=
  Sum.elim d.c d.copy

/-- The condition linking the descriptor's fixed model to the eligible levels and pointed data. -/
def Anchored (L : Levels D) (d : Descriptor D L.κ) : Prop :=
  ∀ (M : Model K.τ) (j : Language.Embedding K.τ d.G.model.carrier M.carrier),
    K.Strong j → Model.card M ∈ L.T → Provides D.lam0 L.τ (fun i => j (d.c i))

/-- The condition that the two pointed models fit the same named descriptor at the chosen levels. -/
def Matches (L : Levels D) (d : Descriptor D L.κ) (A B : PointedModel K D)
    (f : Language.Embedding K.τ A.M.carrier B.M.carrier) (a : B.M.carrier) : Prop :=
  ∃ j : Language.Embedding K.τ d.G.model.carrier A.M.carrier,
    K.Strong j ∧ j.comp d.copy = A.copy ∧
    MajorityPrescribed K D.lam0 L.τ (fun i => j (d.c i)) f a

/-- Put the joint list in a hull of size `κ` and code that hull without altering any
name, even when two positions of the list have the same value. -/
private theorem code_names {κ : Cardinal.{u}} (hκ : LamClosedLevel K κ) (h0 : D.lam0 ≤ κ)
    (A : PointedModel K D) (hA : κ ≤ Model.card A.M) {ι : Type u} (c : ι → A.M.carrier)
    (hb : #(ι ⊕ D.M0.carrier) ≤ D.lam0) :
    ∃ (d : Descriptor D κ) (e : ι ≃ d.S)
      (j : Language.Embedding K.τ d.G.model.carrier A.M.carrier),
      K.Strong j ∧ j.comp d.copy = A.copy ∧ ∀ i, j (d.c (e i)) = c i := by
  classical
  have hι : #ι ≤ #D.lam0.out := by
    rw [Cardinal.mk_out]
    exact (Cardinal.mk_le_of_injective (Sum.inl_injective (β := D.M0.carrier))).trans hb
  obtain ⟨k⟩ := (Cardinal.le_def _ _).mp hι
  let e : ι ≃ Set.range k := Equiv.ofInjective k k.injective
  let ns := Sum.elim c (A.copy : D.M0.carrier → _)
  obtain ⟨H, s, hH, hs, hHc, cov⟩ := exists_strong_hull_exact_card K κ
    hκ.closedLevel.ls_lt.le hκ.1.le A.M (K.strong_mem_cod _ A.copy_strong)
    hA (Set.range ns) (Cardinal.mk_range_le.trans (hb.trans h0))
  have hc : ∀ i, ∃ y, s y = c i := fun i => cov _ ⟨Sum.inl i, rfl⟩
  have hm : ∀ x, ∃ y, s y = A.copy x := fun x => cov _ ⟨Sum.inr x, rfl⟩
  let q := SMObject.ofModelEquiv H hH hHc
  let cp := factorEmbedding A.copy s hm
  have hcp : K.Strong cp := strongFactorEmbedding _ _ A.copy_strong hs hm
  let d : Descriptor D κ := ⟨Set.range k, SMObject.ofModel H hH hHc,
    fun i => q (Classical.choose (hc (e.symm i))), q.toEmbedding.comp cp,
    K.strong_trans _ _ hcp (strong_of_equiv K q hH)⟩
  refine ⟨d, e, s.comp q.symm.toEmbedding,
    K.strong_trans _ _ (strong_of_equiv K q.symm d.G.mem) hs, ?_, ?_⟩
  · ext a
    change s (q.symm (q (cp a))) = A.copy a
    rw [Language.Equiv.symm_apply_apply]
    exact DFunLike.congr_fun (factorEmbedding_comp A.copy s hm) a
  · intro i
    change s (q.symm (q (Classical.choose (hc (e.symm (e i)))))) = c i
    simp only [Language.Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Classical.choose_spec (hc i)

/-- The small family of anchored descriptors covers every actual pair at its level.
The level of the hull and the family of codes are fixed *before* extracting names. -/
theorem exists_levels (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ L : Levels D, ∀ (A B : PointedModel K D)
      (f : Language.Embedding K.τ A.M.carrier B.M.carrier) (a : B.M.carrier),
      Model.card A.M ∈ L.T → K.Strong f → (∀ x, f x ≠ a) →
      ∃ d : {d : Descriptor D L.κ // Anchored L d}, Matches L d.val A B f a := by
  classical
  let P := singleModelDataOfCategorical K
  let l := P.D.t D.lam0
  obtain ⟨τ, _, _, T, Tu, Tc, _, anchor⟩ :=
    infra_10_8_prescription K D hD hD0 P.D hD0.1.le le_rfl (le_refl l)
  obtain ⟨κ, hκl, hκ⟩ := exists_lamClosedLevel K (max l (Order.succ D.lam0))
  have hκ0 : D.lam0 < κ := Order.succ_le_iff.mp ((le_max_right _ _).trans hκl)
  have hlκ : l ≤ κ := (le_max_left _ _).trans hκl
  have ht : EligibleSubclass Set.univ T := ⟨Set.subset_univ _, Tu, Tc⟩
  have hcl := (lamClosedLevel_eligible K).tail κ
  have ht' : EligibleSubclass Set.univ (eligibleTail {μ | LamClosedLevel K μ} κ) :=
    ⟨Set.subset_univ _, hcl.2⟩
  let L : Levels D := ⟨κ, hκ, hκ0, hD0.1.le, τ, T ∩ eligibleTail {μ | LamClosedLevel K μ} κ,
    ⟨fun _ h => hcl.1 h.2, (ht.inter ht').2⟩, fun _ h => h.2.1, fun _ h => h.2.2⟩
  refine ⟨L, ?_⟩
  intro A B f a hAT hf ha
  have hA := K.strong_mem_cod _ A.copy_strong
  have hB := K.strong_mem_cod _ B.copy_strong
  obtain ⟨ι, c, hb, _, hpres, supply, _⟩ :=
    anchor A B.M f a hA (hlκ.trans hAT.2.2) hAT.1 hB hf ha
  obtain ⟨d, e, j, hj, hjcopy, hjc⟩ := code_names hκ hκ0.le A hAT.2.2 c hb
  refine ⟨⟨d, ?_⟩, j, hj, hjcopy, ?_⟩
  · intro M k hk hMT
    let M' : PointedModel K D := ⟨M, k.comp d.copy, K.strong_trans _ _ d.strong hk, by
      simpa using D.Delta_strong _ M (Language.Embedding.refl K.τ _) (k.comp d.copy)
        D.inM0 (K.strong_mem_cod _ hk) (K.strong_trans _ _ d.strong hk) D.Delta_base⟩
    let xs := Sum.elim (fun i => d.c (e i)) (d.copy : D.M0.carrier → _)
    let ys (i : ι) := k (d.c (e i))
    have hG : l ≤ Model.card d.G.model := hlκ.trans_eq d.G.card.symm
    have S₁ := P.D.of_strong hb d.G.mem hA hG (hlκ.trans hAT.2.2) xs (Sum.elim c A.copy) j
      hD0.1.le hj (by rintro (i | m); exacts [hjc i, DFunLike.congr_fun hjcopy m])
    have S₂ := P.D.of_strong hb d.G.mem (K.strong_mem_cod _ hk) hG (hlκ.trans hMT.2.2) xs
      (Sum.elim ys M'.copy) k hD0.1.le hk (by rintro (i | m) <;> rfl)
    have hsame := P.D.trans hb hA d.G.mem (K.strong_mem_cod _ hk) _ _ _ _ _ _
      (P.D.symm hb _ _ _ _ _ _ S₁) S₂
    obtain ⟨ex, _, am⟩ := supply M' ys (K.strong_mem_cod _ hk) (hlκ.trans hMT.2.2) hMT.1 hsame
    have h : Provides D.lam0 τ ys := ⟨ex, am⟩
    simpa [ys, Function.comp_def] using h.reindex e.symm
  · have H := majority_reindex e.symm hpres
    have heq : (fun i => j (d.c i)) = c ∘ e.symm := funext fun i => by
      simpa using hjc (e.symm i)
    exact heq ▸ H

end NamedChain
end AEC
