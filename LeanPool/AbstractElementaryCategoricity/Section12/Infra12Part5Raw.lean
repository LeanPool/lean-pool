/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5Reduce
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5ColMono
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5Bound
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5Cat
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5QueryIn
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part5QueryOut

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:231-245
- step: Two placements of tuples of length at most σ in arbitrary order enlargements of J have the
  same comparison over B together with the fixed tuple c if they agree on every parameter query
  from B of size at most $ g_{A} $ (σ, τ), with c retained as fixed data.
- excerpt: Let c be a fixed tuple in E(J) of length at most τ, with fixed term representations. Two
  placements of tuples of length at most σ in arbitrary order enlargements of J have the same
  comparison over B together with the fixed tuple c if they agree on every parameter query from B
  of size at most $ g_{A} $ (σ, τ), with c retained as fixed data. Here σ and τ may be increased to
  infinite cardinals. The bound is independent of the horizontal order lengths and of µ, and is
  uniform over a fixed set of descriptors of bounded hereditary size.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_raw (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) : Lemma125Conclusion K E D := by
  -- Assembly (aec.tex 4734–4748): reduce the two candidates (with `c` retained) to a frozen
  -- record and a valid tiled configuration (`infra_12_5_reduce`), bound a disagreement by the
  -- uniform bound (`infra_12_5_bound`), and compare with the hypothesis (`infra_12_5_query_in`)
  -- and the conclusion (`infra_12_5_query_out`).
  classical
  intro J₀ _ _
  have : CategoricalUnbounded K := infra_12_5_cat K D
  obtain ⟨G, hGm, hG0, hGl, hG⟩ := infra_12_5_bound E D
  let ζ : Cardinal.{u} → Cardinal.{u} → Cardinal.{u} := fun σ τ => max (max (σ + τ) #J₀) aleph0
  refine ⟨fun σ τ => G (ζ σ τ), fun σ τ σ' τ' h1 h2 =>
      hGm (max_le_max (max_le_max (add_le_add h1 h2) le_rfl) le_rfl), Set.univ,
      ⟨subset_rfl, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩, ?_⟩
  intro μ _ m 𝒜 H _ _ hJ Istar _ _ incl α β σ τ hσ hτ hσinf _ _ _ _ t s c hyp
  refine fun κ ι q hquery _ => infra_12_5_query_out K E D 𝒜 incl σ τ hσinf t s c ?_ κ ι q
    hquery
  by_contra hbad
  have hζ : aleph0 ≤ ζ σ τ := le_max_right _ _
  have hαζ : #(α ⊕ β) ≤ ζ σ τ := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add hσ hτ).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hJζ : #J₀ ≤ ζ σ τ := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨F, ιT, ε, hbase, hcol, hcomp, hz, hz'⟩ :=
    infra_12_5_reduce (lab := E.lab) (arity := E.arity) hζ hαζ hJζ incl
      (Sum.elim t (fun b => SupportTerm.along incl (c b)))
      (Sum.elim s (fun b => SupportTerm.along incl (c b)))
  have e1 : (fun a => SupportTerm.along ιT (F.F.z (ε a))) =
      Sum.elim t (fun b => SupportTerm.along incl (c b)) := funext hz
  have e2 : (fun a => SupportTerm.along ιT (F.F.z' (ε a))) =
      Sum.elim s (fun b => SupportTerm.along incl (c b)) := funext hz'
  have hQbad : ¬ ({ J := Istar, f := incl, z := fun a => SupportTerm.along ιT (F.F.z a) } :
        Placement E.lab E.arity (TiledOrder J₀ H) ↥F.F.A).AgreeOnTerms E D
      { J := Istar, f := incl, z := fun a => SupportTerm.along ιT (F.F.z' a) }
      {y | Designated (TiledTesting.designFam 𝒜) TiledTesting.tileCol y} := by
    intro hag
    have h := hag.reindex ε
    simp only [Placement.reindex, e1, e2] at h
    exact hbad h
  obtain ⟨X, hXc, hXbad⟩ := hG m 𝒜 (ζ σ τ) F TiledTesting.tileCol infra_12_5_col_mono incl ιT
    hbase hcol hcomp hQbad
  apply hXbad
  have hYc : #{y : SupportTerm E.lab E.arity (TiledOrder J₀ H) |
      Designated (TiledTesting.designFam 𝒜) TiledTesting.tileCol y ∧ termSupport y ⊆ X} ≤
      G (ζ σ τ) := by
    let f : ↥{y : SupportTerm E.lab E.arity (TiledOrder J₀ H) |
        Designated (TiledTesting.designFam 𝒜) TiledTesting.tileCol y ∧ termSupport y ⊆ X} →
        {y : SupportTerm E.lab E.arity (TiledOrder J₀ H) // termSupport y ⊆ X} :=
      fun y => ⟨y.val, y.property.2⟩
    have hf : Function.Injective f := fun a b h => by
      have h1 : (f a).val = (f b).val := congrArg (fun x => x.val) h
      exact Subtype.ext h1
    exact (Cardinal.mk_le_of_injective hf).trans
      ((mk_terms_le X).trans (max_le (max_le hXc (hGl _)) (hG0 _)))
  have hY := infra_12_5_query_in K E D 𝒜 incl σ τ hσ hτ hσinf t s c (G (ζ σ τ)) hyp
    {y | Designated (TiledTesting.designFam 𝒜) TiledTesting.tileCol y ∧ termSupport y ⊆ X}
    (fun y hy => hy.1) hYc
  have h := hY.reindex ε.symm
  have e1' : (fun a => (Sum.elim t (fun b => SupportTerm.along incl (c b))) (ε.symm a)) =
      fun a => SupportTerm.along ιT (F.F.z a) := by
    funext a
    rw [← hz, Equiv.apply_symm_apply]
  have e2' : (fun a => (Sum.elim s (fun b => SupportTerm.along incl (c b))) (ε.symm a)) =
      fun a => SupportTerm.along ιT (F.F.z' a) := by
    funext a
    rw [← hz', Equiv.apply_symm_apply]
  simp only [Placement.reindex, e1', e2'] at h
  exact h

end
end AEC
