/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEbEngine
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralProposition7Part3
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sTypeAmalgam
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sElGalois
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedTrans

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the successor extension — if some list d of length ≤ λ from S_i makes tp(b, d/X_i)
  nonisolated relative to b, a new base where this joint type has a nonfree extension while the
  b-marginal stays free, and Y_{i+1} by type-identifying amalgamation; otherwise a compatible
  extension
- excerpt: aec.tex 2969-2973 "At any such stage, if some list d of length at most λ from S_i makes
  tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3. It gives a same-level extension of
  X_i in which this joint type has a nonfree extension while the b-marginal remains free. By
  type-identifying amalgamation, extend Y_i into a common Y_{i+1}, identifying the old (b, d) with
  that realization. The new base is the extension just chosen. Transitivity preserves (5). At other
  stages use compatible extensions"
- note: piece of `infra_78s_eb_succ`; general-scheme counterpart of the single-model SuccessorStep.
  Proved (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : TupleOver K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **The successor extension and the dichotomy.** -/
theorem infra_78s_sc_dich (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (_Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (s : General.Stage78 W hμ hκ X p seq ρ),
          ∃ t, ∃ f : General.StageArr78 s t, General.DichS78 s t f := by
  classical
  obtain ⟨h73, T1, h1, H73⟩ := general_proposition_7_3 W hW T5 hT5
  obtain ⟨T2, h2, HG⟩ := infra_78s_el_galois W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hpow hρκ X p θ hθ hθμ hp hν seq s
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  have hκ0 := W.eligible_infinite κ hκ
  have hpμ : #p.idx < μ := by
    rcases hp with hfin | ⟨hle, -⟩
    · exact (Cardinal.lt_aleph0_of_finite p.idx).trans_le (hθ.trans hθμ.le)
    · exact hle.trans_lt hθμ
  -- "At other stages use compatible extensions": no failing list, keep the stage
  by_cases hfail : ∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ s.Yo)), #J ≤ μ ∧
      (∀ a, d a ∈ s.Sb) ∧
      ¬ IsRelativelyIsolated (asTuple s.j s.j_arrow (seqJoint s.b d)) (Equiv.refl _)
  swap
  · exact ⟨s, General.StageArr78.refl s, fun h => absurd h hfail⟩
  obtain ⟨J, d, hJ, hdS, hni⟩ := hfail
  let q := asTuple s.j s.j_arrow (seqJoint s.b d)
  have hqκ : #q.idx < κ := by
    change #(p.idx ⊕ J) < κ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hκ0 (hpμ.trans hμκ) (hJ.trans_lt hμκ)
  -- "apply Proposition 7.3": a same-level extension with a nonfree extension of tp(b, d/X_i),
  -- the b-marginal staying free
  obtain ⟨B, f, hf, qB, eB, hqBν, hS, hmarg, hnf⟩ : ∃ (B : W.Object κ hκ)
      (f : SystemArrow K S (W.asSystem hκ s.Xo) (W.asSystem hκ B))
      (hf : W.permitted (X := s.Xo) (Y := B) f) (qB : TupleOver K S W hκ B)
      (eB : q.idx ≃ qB.idx),
      qB.ν = κ ∧ SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) ∧
      General.IsTiedFreeMixed f (q.marginal (Equiv.refl _))
        (qB.marginal (eB.symm.trans (Equiv.refl _))) (Equiv.refl _) ∧
      ¬ General.IsTiedFreeMixed f q qB eB := by
    rcases H73 κ hκT.1 hκ q (Equiv.refl _) rfl hqκ with ⟨⟨ι, Z, -, hZ⟩, -⟩ | ⟨hb, -⟩
    · exact absurd (IsRelativelyIsolated.of_fragment hZ) hni
    · exact hb
  -- "By type-identifying amalgamation, extend Y_i into a common Y_{i+1}"
  obtain ⟨top, f1, f2, hf1, hf2, hcomm, hvals⟩ :=
    infra_75s_type_amalgam hW q (qB.restrict f hf) eB (Equiv.refl _) rfl hqBν hS
  have hv : ∀ k : q.idx, f1.mapOcc (q.val k) = f2.mapOcc (qB.val (eB k)) := by
    intro k; have h := hvals (eB k); rw [Equiv.symm_apply_apply] at h; exact h
  let jt : SystemArrow K S (W.asSystem hκ B) (W.asSystem hκ top) := SystemArrow.comp qB.incl f2
  have hjt : W.permitted (X := B) (Y := top) jt := W.comp _ _ qB.incl_arrow hf2
  have hsqv : ∀ v x, f1.onVertex v (s.j.onVertex v x) =
      jt.onVertex v (f.onVertex v x) := fun v x => DFunLike.congr_fun (hcomm v) x
  have hsq : SystemArrow.comp f jt = SystemArrow.comp s.j f1 :=
    SystemArrow.ext fun v => by ext x; exact (hsqv v x).symm
  have hRS : jt.mapOcc '' (f.mapOcc '' s.R) ⊆ f1.mapOcc '' s.Sb := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨s.j.mapOcc x, s.R_sub_S ⟨x, hx, rfl⟩, ?_⟩
    change (⟨x.1, f1.onVertex x.1 (s.j.onVertex x.1 x.2)⟩ : Occurrence K S (W.asSystem hκ top)) =
      ⟨x.1, jt.onVertex x.1 (f.onVertex x.1 x.2)⟩
    rw [hsqv]
  -- "The new base is the extension just chosen": the mark type is kept
  have hmt := HG μ κ hμT.2 hκT.2 hμκ hμ hκ p hν hpμ s.ι s.ι_arrow s.j s.j_arrow s.b f hf f1 hf1
    jt hjt hsq.symm s.mark_type
  -- "Transitivity preserves (5)"
  have hm := infra_79s_tied_trans hW s.ι s.ι_arrow f hf p (asTuple s.j s.j_arrow s.b)
    (qB.marginal (eB.symm.trans (Equiv.refl _))) (Equiv.refl _) (Equiv.refl _) hμκ.le le_rfl
    s.inv5 hmarg
  have hSm : SameGaloisType (qB.marginal (eB.symm.trans (Equiv.refl _)))
      (asTuple jt hjt (f1.mapOcc ∘ s.b)) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨κ, hκ, top, f2, SystemArrow.refl _, hf2,
      W.structural_iso top top _ (W.isStructIso_refl top), fun v => ?_, fun a => ?_⟩
    · ext x; rfl
    · exact (hv (Sum.inl a)).symm
  have hm2 := infra_79s_tiedFreeMixed_right_congr (q := p)
    (qB := qB.marginal (eB.symm.trans (Equiv.refl _)))
    (qB' := asTuple jt hjt (f1.mapOcc ∘ s.b)) (SystemArrow.comp s.ι f)
    ((Equiv.refl _).trans (Equiv.refl _)) (Equiv.refl _) hm hSm hpμ
    (by change μ ≤ qB.ν; rw [hqBν]; exact hμκ.le) hμκ.le
  have key : ∀ e' : p.idx ≃ p.idx, e' = Equiv.refl _ →
      General.IsTiedFreeMixed (SystemArrow.comp s.ι f) p (asTuple jt hjt (f1.mapOcc ∘ s.b)) e' →
      General.IsTiedFreeMixed (SystemArrow.comp s.ι f) p (asTuple jt hjt (f1.mapOcc ∘ s.b))
        (Equiv.refl _) := by
    rintro e' rfl h; exact h
  have hinv := key _ (by ext t; rfl) hm2
  let t : General.Stage78 W hμ hκ X p seq ρ :=
    { Xo := B, Yo := top, j := jt, j_arrow := hjt, ι := SystemArrow.comp s.ι f,
      ι_arrow := W.comp _ _ s.ι_arrow hf, b := f1.mapOcc ∘ s.b,
      R := f.mapOcc '' s.R, Sb := f1.mapOcc '' s.Sb,
      R_card := Cardinal.mk_image_le.trans s.R_card,
      S_card := Cardinal.mk_image_le.trans s.S_card,
      R_sub_S := hRS,
      anchors := fun a k => ⟨_, s.anchors a k, rfl⟩,
      b_mem := fun a => ⟨_, s.b_mem a, rfl⟩,
      mark_type := hmt, inv5 := hinv }
  refine ⟨t, ⟨f, f1, hf, hf1, hsq, rfl, fun a => rfl, fun _ hx => hx, fun _ hx => hx⟩,
    fun _ => ⟨J, d, hJ, hdS, hni, fun H => ?_⟩⟩
  -- the joint type has a nonfree extension: transfer `¬ free` from Proposition 7.3
  let r := asTuple jt hjt (f1.mapOcc ∘ seqJoint s.b d)
  have H' : General.IsTiedFreeMixed f (r.restrict f hf) r (Equiv.refl _) := H
  have hL := infra_79s_tiedFreeMixed_left_congr (q := r.restrict f hf) (q' := q) (qB := r) f
    (Equiv.refl _) (Equiv.refl _) H' (fun {β} Z hβ => by
      have hs : #(q.idx ⊕ β) < κ := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt hκ0 hqκ hβ
      have D := W.diagram_preserved s.Yo top f1 hf1 (typeJoint (p := q) Z) hs hs
      refine infra_613s_diagramEq_of_eq D (fun _ => rfl) (fun x => ?_)
      rcases x with x | x
      · rfl
      · change (⟨(Z x).1, f1.onVertex (Z x).1 (s.j.onVertex (Z x).1 (Z x).2)⟩ :
            Occurrence K S (W.asSystem hκ top)) =
          ⟨(Z x).1, jt.onVertex (Z x).1 (f.onVertex (Z x).1 (Z x).2)⟩
        rw [hsqv])
  have hSr : SameGaloisType r qB eB (Equiv.refl _) :=
    ⟨κ, hκ, top, SystemArrow.refl _, f2, W.structural_iso top top _ (W.isStructIso_refl top), hf2,
      fun v => by ext x; rfl, fun i => hvals i⟩
  have hR := infra_79s_tiedFreeMixed_right_congr (q := q) (qB := r) (qB' := qB) f
    ((Equiv.refl _).trans (Equiv.refl _)) eB hL hSr hqκ le_rfl (by rw [hqBν])
  have key2 : ∀ e' : q.idx ≃ qB.idx, e' = eB → General.IsTiedFreeMixed f q qB e' →
      General.IsTiedFreeMixed f q qB eB := by
    rintro e' rfl h; exact h
  exact hnf (key2 _ (by ext t; rfl) hR)

end
end AEC
