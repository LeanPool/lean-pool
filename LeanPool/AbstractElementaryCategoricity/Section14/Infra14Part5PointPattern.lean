/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section1.LoewenheimSkolem
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Proposition116Clauses

/-!
- result: Theorem 14.5 (Categoricity on a tail)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:366-373
- step: Fix a sufficiently large categorical cardinal ρ ≥ γ at which a pointed presentation with
  the chosen diagram of M₀ exists and the stabilized K-diagrams on its enumeration are preserved by
  strong maps into larger models.
- excerpt: aec.tex 5298 "Fix a sufficiently large categorical cardinal ρ ≥ γ at which a pointed
  presentation with the chosen diagram of $ M_{0}$ exists and the stabilized K-diagrams on its
  enumeration are preserved by strong maps into larger models. Such a ρ is available from the
  single-model working levels and Proposition 10.6. We may take θ = ρ."; 5300 "Let M be any model
  of cardinality κ ≥ ρ. Choose a subset of its universe of cardinality ρ. The LS axiom gives a
  strong submodel $N \leq_K M $ containing that subset and of size at most ρ + LS(K) = ρ. Thus ‖N‖
  = ρ exactly. Categoricity in ρ identifies N with the pointed presentation just chosen. Transport
  its copy of $ M_{0}$ into N and then into M. The fixed diagram on its whole enumeration is
  preserved by the strong inclusion, so M has the required point pattern."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the point-pattern part of `infra_14_5_point`, for
  given minimal data. The pointed presentation at ρ is `E(J₀ + (λ + ρ))` over the fixed placement
  (aec.tex 4015), which has ∆ by strong transport. Proved Dec 15, following aec.tex 5300 step by
  step.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_5_point_pattern (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) :
    ∃ θ : Cardinal.{u}, ℵ₀ ≤ θ ∧ ls K ≤ θ ∧
      ∀ κ, θ ≤ κ → ∀ M : Model K.τ, K.Mem M → Model.card M = κ →
        ∃ P : PointedModel K D, P.M = M ∧ D.HasDiagram P.M P.copy := by
  have : ArbitrarilyLarge K := arbitrarilyLarge_of_categoricalUnbounded K
  obtain ⟨E, hmem, -⟩ := theorem_2_6 K
  let SP := singleModelDataOfCategorical K
  have hμ : D.lam0 ∈ SP.eligible := hD0.2.1
  have hinf : ℵ₀ ≤ D.lam0 := SP.aleph0_le hμ
  have hls : ls K < D.lam0 := SP.ls_lt hμ
  let J : Type u := lvlOrder D.lam0
  have hJ : #J = D.lam0 := mk_lvlOrder hinf
  have hcard : Model.card (E.obj J) = D.lam0 := by
    apply le_antisymm
    · calc Model.card (E.obj J) ≤ #J + E.ell := E.card_upper
        _ = D.lam0 := by rw [hJ, E.ell_eq]; exact Cardinal.add_eq_left hinf hls.le
    · calc D.lam0 = #J := hJ.symm
        _ ≤ Model.card (E.obj J) := E.card_lower (I := J)
  obtain ⟨iso⟩ := hD0.categorical.unique_model D.M0 (E.obj J) D.inM0 (hmem J) D.card_eq hcard
  have hs : K.Strong iso.toEmbedding := strong_of_equiv K iso D.inM0
  -- the fixed placement of aec.tex 4015
  have hne : Nonempty D.Placement := ⟨⟨E, J, inferInstance, inferInstance, iso.toEmbedding, hs⟩⟩
  let Pl := Classical.choice hne
  have hPl : D.HasDiagram Pl.host Pl.place := MinimalData.Placement.fixed_hasDiagram hne
  have hlsinf : ℵ₀ ≤ ls K := (isLSBound_ls K).1
  have hΔinf : ℵ₀ ≤ D.diagramBound := by
    have := (singleModelDataOfCategorical K).D.above (max #D.M0.carrier ℵ₀) (le_max_right _ _)
    exact (le_max_right _ _).trans (le_add_self.trans this.le)
  -- a categorical ρ above the placement
  obtain ⟨ρ, hρ, hcat⟩ := CategoricalUnbounded.unbounded (K := K)
    (max (max D.diagramBound (ls K)) #Pl.J₀)
  have hρΔ : D.diagramBound ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ)
  have hρls : ls K ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ)
  have hρJ : #Pl.J₀ ≤ ρ := (le_max_right _ _).trans hρ
  have hρinf : ℵ₀ ≤ ρ := hlsinf.trans hρls
  refine ⟨ρ, hρinf, hρls, ?_⟩
  intro κ hκ M hM hMκ
  -- the pointed presentation E(J₀ + (λ + ρ)) of size ρ, with ∆
  let Λ := lvlOrder D.diagramBound
  let R := lvlOrder ρ
  let f : Pl.bigOrder ↪o Pl.J₀ ⊕ₗ (Λ ⊕ₗ R) := fdLexMapRight (fdLexInl Λ R)
  let H : Model K.τ := Pl.E.obj (Pl.J₀ ⊕ₗ (Λ ⊕ₗ R))
  have hH : K.Mem H := K.strong_mem_cod _ (Pl.E.map_strong f)
  have hHd : D.HasDiagram H ((Pl.E.map f).comp Pl.place) :=
    D.HasDiagram_strong _ _ _ (Pl.E.map f) hPl.mem hH (Pl.E.map_strong f) hPl
  have hR : #R = ρ := mk_lvlOrder hρinf
  have hΛ : #Λ = D.diagramBound := mk_lvlOrder hΔinf
  have hI : #(Pl.J₀ ⊕ₗ (Λ ⊕ₗ R)) = ρ := by
    calc #(Pl.J₀ ⊕ₗ (Λ ⊕ₗ R)) = #(Pl.J₀ ⊕ (Λ ⊕ₗ R)) := (Cardinal.mk_congr toLex).symm
      _ = #Pl.J₀ + #(Λ ⊕ₗ R) := (Cardinal.add_def _ _).symm
      _ = #Pl.J₀ + #(Λ ⊕ R) := by rw [← Cardinal.mk_congr toLex]
      _ = #Pl.J₀ + (#Λ + #R) := by rw [Cardinal.add_def Λ R]
      _ = ρ := by
        rw [hΛ, hR, Cardinal.add_eq_right hρinf hρΔ, Cardinal.add_eq_right hρinf hρJ]
  have hHc : Model.card H = ρ := by
    apply le_antisymm
    · calc Model.card H ≤ #(Pl.J₀ ⊕ₗ (Λ ⊕ₗ R)) + Pl.E.ell := Pl.E.card_upper
        _ = ρ := by rw [hI, Pl.E.ell_eq]; exact Cardinal.add_eq_left hρinf hρls
    · calc ρ = #(Pl.J₀ ⊕ₗ (Λ ⊕ₗ R)) := hI.symm
        _ ≤ Model.card H := Pl.E.card_lower
  -- a strong submodel N ≤ M of size ρ (LS axiom)
  have hρM : ρ ≤ #M.carrier := by
    have : Model.card M = #M.carrier := rfl
    rw [← this, hMκ]
    exact hκ
  obtain ⟨A, hA⟩ := Cardinal.le_mk_iff_exists_set.1 hρM
  obtain ⟨N, i, hN, hi, hAi, hNc⟩ := (isLSBound_ls K).2.2 M hM A
  have hNρ : Model.card N = ρ := by
    apply le_antisymm
    · calc Model.card N ≤ #A + ls K := hNc
        _ = ρ := by rw [hA]; exact Cardinal.add_eq_left hρinf hρls
    · calc ρ = #A := hA.symm
        _ ≤ #(Set.range i) := Cardinal.mk_le_mk_of_subset (fun a ha => hAi a ha)
        _ ≤ Model.card N := Cardinal.mk_range_le
  -- categoricity in ρ identifies N with the pointed presentation; transport the copy
  obtain ⟨e⟩ := hcat.unique_model H N hH hN hHc hNρ
  have heS : K.Strong e.toEmbedding := strong_of_equiv K e hH
  have hNd := D.HasDiagram_strong H N _ e.toEmbedding hH hN heS hHd
  have hMd := D.HasDiagram_strong N M _ i hN hM hi hNd
  have hplS : K.Strong Pl.place := K.strong_trans _ _ Pl.copy_strong (Pl.E.map_strong _)
  have hc : K.Strong (i.comp (e.toEmbedding.comp ((Pl.E.map f).comp Pl.place))) :=
    K.strong_trans _ _ (K.strong_trans _ _ (K.strong_trans _ _ hplS (Pl.E.map_strong f)) heS) hi
  have hdel : D.Delta M (i.comp (e.toEmbedding.comp ((Pl.E.map f).comp Pl.place))) := by
    have := D.Delta_strong D.M0 M (Language.Embedding.refl K.τ D.M0.carrier) _ D.inM0 hM hc
      D.Delta_base
    rwa [Language.Embedding.comp_refl] at this
  exact ⟨⟨M, _, hc, hdel⟩, rfl, hMd⟩

end
end AEC
