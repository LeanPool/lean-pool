/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section14.BasisPartition
public import LeanPool.AbstractElementaryCategoricity.Section10.PointMatroid
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part2SuUnion

/-!
# Hole tip `infra_14_2_su_small` (Lemma 14.2, retained vertices fit in `χ`)

aec.tex 5306 (Lemma 14.2, proof): "Their sizes are at most χ: the LS bound, point, retained
smaller vertices, and requested data all fit within that cardinal." A vertex of size below `κ`
has size at most `χ`. This is formula (16) of Section 14 (aec.tex 5274): "The span identities and
monotonicity imply rk P(X_t) = max{κ_s : s ∈ L, s ⊆ t} = κ_{a_L(t)}. All these ranks are at least
γ, so Corollary 10.10 shows that the same formula gives ‖X_t‖."

Hypothesis `hγbasis` (interpretation, not a repair) is Section 14's standing choice of `γ`
(aec.tex 5266): "Choose it strictly above the no-growth threshold λ of Corollary 10.10 ... In
every pointed model of cardinality at least γ, model cardinality equals the cardinality of a basis
of its point geometry." It is stated in the form of Corollary 10.10's rank clause.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_2_su_small (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ χ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hγ : aleph0 ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    (hχ : γ ≤ χ) (_hχκ : χ < κ)
    (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) :
    ∀ t, Model.card (X.vertex t) < κ → Model.card (X.vertex t) ≤ χ := by
  classical
  intro t hlt
  by_cases hγt : γ ≤ Model.card (X.vertex t)
  swap
  · exact (le_of_lt (not_le.1 hγt)).trans hχ
  let Q : Set (X.vertex t).carrier :=
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y}
  have hXmem : K.Mem (X.vertex t) := X.inK t
  have hcardt : D.lam0 ≤ Model.card (X.vertex t) := hγ0.le.trans hγt
  let PM : PointedModel K D := ⟨X.vertex t, PX.copy t, PX.copy_strong t, PX.copy_delta t⟩
  have hQind : ∀ F : Set (X.vertex t).carrier, F.Finite → F ⊆ Q →
      pointIndep D (X.vertex t) (PX.copy t) F := by
    intro F hF hFQ
    refine (infra_pm_indep_map K D hD (X.vertex t) (PX.copy t) hXmem (PX.copy_strong t) hcardt
      hls0 (X.vertex Finset.univ) (PX.copy Finset.univ) (X.le (Finset.subset_univ t))
      (X.inK _) (PX.copy_strong _) (X.le_strong _) (PX.copy_comm _) F).2 ?_
    refine hbasX.2 _ (hF.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨s, hs, hst, z, hz, rfl⟩ := hFQ hy
    exact ⟨s, hs, z, hz, congrArg (fun e => e z) (X.le_trans hst (Finset.subset_univ t))⟩
  have hind : X.indep t = pointIndep D (X.vertex t) (PX.copy t) :=
    funext fun S => propext (PX.indep_eq t S)
  have hspan : {x | InPointSet D (X.vertex t) (PX.copy t) x} =
      PointClosureOf (pointIndep D (X.vertex t) (PX.copy t)) Q := by
    rw [← PX.inP_eq t, hspanX t, hind]
  have hQ : #Q = Model.card (X.vertex t) := hγbasis PM hXmem hγt Q hQind hspan
  have hlow : ∀ s (hs : s ∈ L), s ⊆ t → A.kappa s ≤ χ := by
    intro s hs hst
    have h1 : #(HX s hs) ≤ #Q :=
      mk_le_of_injective (f := fun z : HX s hs =>
        (⟨X.le hst z, s, hs, hst, z, z.property, rfl⟩ : Q))
        (fun a b hab => Subtype.ext ((X.le hst).injective (congrArg Subtype.val hab)))
    have hk : A.kappa s < κ := by
      rw [← hcard s hs]; exact (h1.trans hQ.le).trans_lt hlt
    exact hsmall s hs hk
  rw [← hQ]
  refine (mk_le_of_surjective (f := fun p : Σ s : {s : Finset (Fin n) // s ⊆ t ∧ s ∈ L},
      HX s.val s.property.2 =>
        (⟨X.le p.1.property.1 p.2.val, p.1.val, p.1.property.2, p.1.property.1,
          p.2.val, p.2.property, rfl⟩ : Q))
      ?_).trans
        (su_card_sigma (fun s : {s : Finset (Fin n) // s ⊆ t ∧ s ∈ L} =>
          HX s.val s.property.2)
          (hγ.trans hχ) fun s => (hcard s.val s.property.2).le.trans
            (hlow s.val s.property.2 s.property.1))
  rintro ⟨_, s, hs, hst, z, hz, rfl⟩
  exact ⟨⟨⟨s, hst, hs⟩, z, hz⟩, rfl⟩

end
end AEC
