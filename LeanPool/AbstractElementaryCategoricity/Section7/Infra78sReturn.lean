/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sMatrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: homogeneity return — A ≃ X carrying tp(b/A) to p
- excerpt: aec.tex 2999-3001 "Finally, I_p still determines the marginal on b: it did so at X_0,
  the matrix preserved its free lift, and the same approximation answers hold on restriction to
  A. Bounded diagram homogeneity gives an isomorphism A ≃ X carrying these anchors to themselves.
  Transport of approximation evaluations carries tp(b/A) to p."
- note: piece of `infra_78s_pair`; general-scheme counterpart of
  `infra_78_marginal_identify_level` (MarginalAnchor.lean). Proof: the anchors and their copies in
  A have one diagram (arrows preserve bounded diagrams), so `diagram_iso` gives φ : X ≅ A matching
  them; then the mark answers every query Z of size ≤ the anchors' test size as p (invariant (5)
  on the move of I_p along X → A → X_i, which agrees with X → X_i on I_p), and I_p determines p.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Homogeneity return.** -/
theorem infra_78s_return {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (_Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible), μ ≤ κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        #p.idx ≤ θ → p.ν = μ →
        ∀ (seq : ApproximationSequence p), General.Determines78 seq →
        ∀ (M : General.Matrix78 W hμ hκ X p seq ρ) i (A U : W.Object μ hμ)
          (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
          (hincl : W.permitted (X := A) (Y := U) incl)
          (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ (M.Xs i)))
          (_hfa : W.permitted (X := A) (Y := M.Xs i) fa)
          (fu : SystemArrow K S (W.asSystem hμ U) (W.asSystem hκ (M.Ys i)))
          (_hfu : W.permitted (X := U) (Y := M.Ys i) fu)
          (b : p.idx → Occurrence K S (W.asSystem hμ U)),
          SystemArrow.comp incl fu = SystemArrow.comp fa (M.j i) →
          (∀ a k, ∃ y, fa.mapOcc y = (M.ι i).mapOcc (seq.family a k)) →
          (∀ a, fu.mapOcc (b a) = M.b i a) →
          ∃ (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
            (hφ : W.IsStructIso (X := X) (Y := A) φ),
            SameGaloisType p (asTuple (SystemArrow.comp φ incl)
              (W.comp φ incl (W.structural_iso X A φ hφ) hincl) b) (Equiv.refl _)
                (Equiv.refl _) := by
  classical
  refine ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, ?_⟩
  intro μ hμT κ ρ hμ hκ hμκ X p θ hθ hθμ hpθ hpν seq hdet M i A U incl hincl fa hfa fu hfu b hsq
    hanch hb
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  -- the anchors `I_p` as one bounded list in `X`, and their copies in `A`
  let L : seq.κIndex × p.idx → Occurrence K S (W.asSystem hμ X) := fun ak => seq.family ak.1 ak.2
  have hLμ : #(seq.κIndex × p.idx) < μ := seq.concat_bounded
  have hLκ : #(seq.κIndex × p.idx) < κ := hLμ.trans_le hμκ
  choose y hy using fun ak : seq.κIndex × p.idx => hanch ak.1 ak.2
  have d1 := W.diagram_preserved X (M.Xs i) (M.ι i) (M.ι_arrow i) L hLμ hLκ
  have d2 := W.diagram_preserved A (M.Xs i) fa hfa y hLμ hLκ
  have hfy : (fun ak => (⟨(y ak).1, fa.onVertex (y ak).1 (y ak).2⟩ :
      Occurrence K S (W.asSystem hκ (M.Xs i)))) =
      fun ak => ⟨(L ak).1, (M.ι i).onVertex (L ak).1 (L ak).2⟩ := funext fun ak => hy ak
  rw [hfy] at d2
  have d3 := W.diagram_trans _ _ _ _ _ _ d1 (W.diagram_symm _ _ _ _ d2)
  -- "Bounded diagram homogeneity gives an isomorphism A ≃ X carrying these anchors to themselves."
  obtain ⟨φ, hφ, hφy⟩ := (W.diagram_iso X A L y hLμ).1 d3
  refine ⟨φ, hφ, ?_⟩
  let ψ := SystemArrow.comp φ fa
  have hψ : W.permitted (X := X) (Y := M.Xs i) ψ := W.comp φ fa (W.structural_iso X A φ hφ) hfa
  have hψι : ∀ a k, ψ.mapOcc (seq.family a k) = (M.ι i).mapOcc (seq.family a k) := by
    intro a k
    have h1 := hφy (a, k)
    have h2 := hy (a, k)
    change (⟨(seq.family a k).1, fa.onVertex _ (φ.onVertex _ (seq.family a k).2)⟩ :
      Occurrence K S (W.asSystem hκ (M.Xs i))) = _
    rw [← h2]
    simp only [L] at h1
    rw [h1]
    rfl
  -- "Transport of approximation evaluations carries tp(b/A) to p": I_p determines p.
  have key := hdet.2.2 (asTuple (SystemArrow.comp φ incl)
    (W.comp φ incl (W.structural_iso X A φ hφ) hincl) b) (Equiv.refl _) rfl ?_
  · exact key
  intro β Z hβ
  have hβμ : #β < μ := hβ.trans_lt hdet.1
  have hsum : #(p.idx ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμ0 (hpθ.trans_lt hθμ) hβμ
  let Zk : β → Occurrence K S (W.asSystem hκ (M.Xs i)) := fun j => ψ.mapOcc (Z j)
  have hmove : General.infra78IsMoveMixed (M.ι i) seq Zk Z := by
    intro k
    have h := W.diagram_preserved X (M.Xs i) ψ hψ (seqJoint (seq.family k) Z) hsum
      (hsum.trans_le hμκ)
    convert h using 1
    funext t
    cases t with
    | inl a => exact (hψι k a).symm
    | inr j => rfl
  have dA := M.inv5 i seq Zk Z hdet.2.1 hβ hβμ hmove
  have dB := W.diagram_preserved U (M.Ys i) fu hfu
    (typeJoint (p := asTuple (SystemArrow.comp φ incl)
      (W.comp φ incl (W.structural_iso X A φ hφ) hincl) b) Z) hsum (hsum.trans_le hμκ)
  have hsq' : ∀ v x, fu.onVertex v (incl.onVertex v x) = (M.j i).onVertex v (fa.onVertex v x) :=
    fun v x => congrArg (fun g : SystemArrow K S _ _ => g.onVertex v x) hsq
  have hpush : (fun t => (⟨(typeJoint (p := asTuple (SystemArrow.comp φ incl)
      (W.comp φ incl (W.structural_iso X A φ hφ) hincl) b) Z t).1,
      fu.onVertex _ (typeJoint (p := asTuple (SystemArrow.comp φ incl)
      (W.comp φ incl (W.structural_iso X A φ hφ) hincl) b) Z t).2⟩ :
        Occurrence K S (W.asSystem hκ (M.Ys i)))) =
      General.infra612Anchored (Equiv.refl _) (M.j i) (M.b i) Zk := by
    funext t
    cases t with
    | inl a => exact hb a
    | inr j =>
      change (⟨(Z j).1, fu.onVertex _ (incl.onVertex _ (φ.onVertex _ (Z j).2))⟩ :
        Occurrence K S (W.asSystem hκ (M.Ys i))) = ⟨(Z j).1, (M.j i).onVertex _ (fa.onVertex _
          (φ.onVertex _ (Z j).2))⟩
      rw [hsq']
  rw [hpush] at dB
  have dC := W.diagram_trans _ _ _ _ _ _ dA (W.diagram_symm _ _ _ _ dB)
  have hal : ∀ xs : p.idx ⊕ β → Occurrence K S (W.asSystem hμ U),
      alignJoint (Equiv.refl p.idx).symm xs = xs := by
    intro xs
    funext t
    cases t <;> rfl
  erw [hal]
  exact dC

end
end AEC
