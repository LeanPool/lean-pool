/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralTheorem79Scheme
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sUnique
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sLift
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sContinuity

/-!
# Theorem 7.13 for an arbitrary working scheme

Paper (aec.tex 3270): "Theorem 7.13. Let b = (b_i)_{i < δ} be a bounded product-independent list
of finite tuples over X at a sufficiently closed eligible level. 1. Its whole type is determined
by the product data on finite sublists. Its free lift is product-independent and is the unique
whole type with the lifted finite data. 2. The marked marginal tp(b/X) satisfies Definition 7.7.
3. There is an all-dominated object over X + b, and it embeds over these data into an actual
ambient containing the given list."

Section 7 is stated for an arbitrary working scheme (aec.tex 2802). `general_theorem_7_13` is the
Path-A packaging (`oneVertexShape`, `W = Cl.P.scheme`). The proof follows aec.tex 3075–3079:
* `infra_713s_unique`: Lemma 7.12 witnesses identify the whole types;
* `infra_713s_lift`: Proposition 6.12 for the finite projections of the free lift, then witnessed
  uniqueness at the receiving base;
* `infra_713s_continuity`: Definition 7.7 from the finite data and the first assertion;
* clause (3): "We may now apply the general forms of Proposition 7.8 and Theorem 7.9 … Primeness
  gives the assertion about the actual ambient" — here `general_theorem_7_9_scheme` (bounded
  marginal satisfying Definition 7.7, and its Proposition 7.5 embedding clause with the actual
  ambient the host of the list).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Theorem 7.13 (arbitrary working scheme).** At the levels of an eligible subclass `T` of the
Convention 5.3 class `T5`, a bounded product-independent well-ordered list `L` of finite tuples
over `X`: (1a) has its whole type determined by the finite product data; (1b) its tied free lift
is product-independent and the unique whole type with the lifted finite data; (2) its whole type
satisfies Definition 7.7; (3) has an all-dominated realization `Y` over `X + b`, which embeds over
these data into the host of `L`. -/
theorem general_theorem_7_13_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        -- (1a) uniqueness from finite product data
        (∀ (L' : TupleList W hμ X) [L'.FiniteEach] (e : L.δ ≃ L'.δ)
            (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
          General.ProductIndependentTied L' →
          (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
          SameGaloisType L.whole L'.whole (Equiv.sigmaCongr e ei) (Equiv.refl _)) ∧
        -- (1b) the tied free lift is product-independent and determined by its finite data
        (∀ (B : W.Object μ hμ)
            (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
            (_hf : W.permitted (X := X) (Y := B) f)
            (q : TupleOver K S W hμ B) (eq : L.whole.idx ≃ q.idx),
          General.IsTiedFree f L.whole q eq → q.ν = μ →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            ∃ (joint : TupleOver K S W hμ B)
              (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                joint.idx),
              General.IsFiniteProductTied n
                (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) joint E ∧
              SameGaloisType
                (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                (Equiv.refl _)) ∧
          ∀ (q' : TupleOver K S W hμ B) (eq' : q.idx ≃ q'.idx),
            q'.ν = μ →
            (∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
              SameGaloisType (q.reindex ix) (q'.reindex (fun s => eq' (ix s)))
                (Equiv.refl _) (Equiv.refl _)) →
            SameGaloisType q q' eq' (Equiv.refl _)) ∧
        -- (2) continuity (Definition 7.7, tied)
        General.SatisfiesContinuityTied Cl L.whole ∧
        -- (3) all-dominated realization, embedding into an ambient containing the list
        (∃ (Y : W.Object μ hμ)
          (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
          (hf : W.permitted (X := X) (Y := Y) f)
          (b : L.whole.idx → Occurrence K S (W.asSystem _ Y)),
          AllDominated f hf L.whole.idx b ∧
          SameGaloisType L.whole (asTuple f hf b) (Equiv.refl _) (Equiv.refl _) ∧
          ∃ (N : W.Object μ hμ)
            (h : SystemArrow K S (W.asSystem _ L.host) (W.asSystem _ N))
            (g : SystemArrow K S (W.asSystem _ Y) (W.asSystem _ N)),
            (∀ v, (g.onVertex v).comp (f.onVertex v) = (h.onVertex v).comp (L.incl.onVertex v)) ∧
            ∀ a, g.mapOcc (b a) = h.mapOcc (L.whole.val a)) := by
  obtain ⟨T1, h1, hU⟩ := infra_713s_unique W hW T5 hT5 Cl
  obtain ⟨T2, h2, hL⟩ := infra_713s_lift W hW T5 hT5 Cl
  obtain ⟨T3, h3, hC⟩ := infra_713s_continuity W hW T5 hT5 Cl
  obtain ⟨T4, h4, h79⟩ := general_theorem_7_9_scheme W hW T5 hT5 Cl
  refine ⟨T1 ∩ T2 ∩ T3 ∩ T4, ((h1.inter h2).inter h3).inter h4, ?_⟩
  rintro μ ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩ hμ X L _ _ _ hPI hS
  have hcont := hC μ m3 hμ X L hPI hS
  refine ⟨fun L' _ e ei hPI' hm => hU μ m1 hμ X L hPI hS L' e ei hPI' hm,
    hL μ m2 hμ X L hPI hS, hcont, ?_⟩
  obtain ⟨-, hex, hemb⟩ := h79 μ m4 X L.whole
  obtain ⟨Y, f, hf, b, hAll, hgal⟩ := hex rfl hS hcont
  obtain ⟨h, -, hcomp, hb⟩ := hemb rfl hS Y f hf b hAll hgal μ hμ L.host L.incl L.incl_arrow
    L.whole.val le_rfl (SameGaloisType.refl _)
  refine ⟨Y, f, hf, b, hAll, hgal, L.host, SystemArrow.refl _, h, fun v => ?_, fun a => ?_⟩
  · have := congrArg (fun z => z.onVertex v) hcomp
    exact this
  · rw [hb]
    rfl

end
end AEC
