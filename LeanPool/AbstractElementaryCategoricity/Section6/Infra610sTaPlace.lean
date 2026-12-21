/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.General615
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sTaMove
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sTaGood
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sTaAnswer
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sTaChart

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: Lemma 6.4 realizes the majority prescriptions on a well-ordered chart of B
- excerpt: eventual.pdf p. 45 "Use τ = c(σ) and κ = τ⁺. In a well-ordered chart of B prescribe the
  majority answers on every query of size at most τ. For each single query these are realized by
  some v_i ∈ A ⊆ B, since fewer than κ indices are exceptional. Thus they have local placements.
  Lemma 6.4 gives a placement realizing all of them in an order enlargement of B. This is an actual
  tuple in an extension object".
- note: piece of `infra_610s_tied_at`; Lemma 6.4 is `General.general_64_wellOrdered` with `χ = τ`
  (aec.tex 2630 "χ > b + σ, χ^σ = χ"). Coherence of the prescriptions is `infra_610s_ta_answer`
  ("It also proves coherence under restrictions and reindexing of queries"). Not an interpretation,
  not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Majority placement at a fixed sequence (Theorem 6.10 proof).** For an approximation
sequence of size `τ` with `σ < τ`, `τ^σ = τ` and the labels below `τ` (Lemma 6.4's
hypotheses), there is a tuple over `B`, hosted at `μ`, whose answer on every query of size at
most `τ` is the majority of the sequence on a move of the query into `A`. -/
theorem infra_610s_ta_place {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (hνμ : ν ≤ μ) {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (p : TupleOver K S W hν A) (_hpν : p.ν = ν)
    (seq : ApproximationSequence p) (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hτν : seq.τ < ν)
    (hστ : max (#p.idx) ℵ₀ < seq.τ) (hpow : seq.τ ^ max (#p.idx) ℵ₀ = seq.τ)
    (hlab : ∀ v, #(tail.fs.Lab v) < seq.τ) :
    ∃ (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx), qB.ν = μ ∧
      ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ B)), #ι ≤ seq.τ →
        ∃ Z0 : ι → Occurrence K S (W.asSystem hν A),
          General.infra78IsMoveMixed f seq Z Z0 ∧
          IsMajorityValue seq Z0 qB.hν qB.host
            (General.infra612Anchored eB qB.incl qB.val Z) := by
  classical
  have hμC : μ ∈ tail.C.tail := (tail.mem hμT).1
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hτμ : seq.τ < μ := hτν.trans_le hνμ
  have hlabμ : ∀ v, #(tail.fs.Lab v) < μ := fun v => (hlab v).trans hτμ
  let σ : Cardinal.{u} := max (#p.idx) ℵ₀
  have hidxμ : #p.idx < μ := (le_max_left _ _).trans_lt (hστ.trans hτμ)
  have hlen : ∀ {β : Type u}, #β ≤ seq.τ → #(p.idx ⊕ β) < μ := fun {β} hβ => by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμ0.le hidxμ (hβ.trans_lt hτμ)
  -- a well-ordered chart of `B`
  obtain ⟨I, _, _, _, _, hI, ψ, hψ⟩ := infra_610s_ta_chart tail B
  let P := (tail.N.atLevel hμ).pres I hI
  have hbij := W.isStructIso_bijective B P ψ hψ
  let back : Occurrence K S (W.asSystem hμ P) → Occurrence K S (W.asSystem hμ B) :=
    fun o => ⟨o.1, Function.surjInv (hbij o.1).2 o.2⟩
  have hback : ∀ o, ψ.mapOcc (back o) = o := by
    rintro ⟨v, x⟩
    change (⟨v, ψ.onVertex v (Function.surjInv (hbij v).2 x)⟩ :
      Occurrence K S (W.asSystem hμ P)) = ⟨v, x⟩
    rw [Function.surjInv_eq (hbij v).2 x]
  have hback' : ∀ o, back (ψ.mapOcc o) = o := by
    rintro ⟨v, x⟩
    exact congrArg (Sigma.mk v) ((hbij v).1 (Function.surjInv_eq (hbij v).2 _))
  -- the image in `B` of a row
  let fimg : seq.κIndex → p.idx → Occurrence K S (W.asSystem hμ B) := fun i j =>
    ⟨(seq.family i j).1, f.onVertex (seq.family i j).1 (seq.family i j).2⟩
  -- every query of the chart is moved into `A` ("saturation moves it into A over the entire
  -- sequence") and has a row answering it as `p` ("fewer than κ indices are exceptional")
  have hmv : ∀ (β : Type u) (hβ : #β ≤ seq.τ) (pl : β → Occurrence K S (W.asSystem hμ P)),
      ∃ Z0, General.infra78IsMoveMixed f seq (fun b => back (pl b)) Z0 :=
    fun β hβ pl => infra_610s_ta_move hW f hf hνμ seq _ (hβ.trans_lt hτν)
  choose Z0f hZ0f using hmv
  have hrow : ∀ (β : Type u) (hβ : #β ≤ seq.τ) (pl : β → Occurrence K S (W.asSystem hμ P)),
      ∃ j, W.DiagramEq (X := p.host) (Y := A) (typeJoint (p := p) (Z0f β hβ pl))
        (seqJoint (seq.family j) (Z0f β hβ pl)) := fun β hβ pl => by
    obtain ⟨j, hj, -⟩ := infra_610s_ta_good seq hlong (Z0f β hβ pl) (Z0f β hβ pl) hβ hβ
    exact ⟨j, hj⟩
  choose jf hjf using hrow
  -- the majority prescription on the chart
  let d : ∀ (β : Type u) (hβ : #β ≤ seq.τ) (pl : β → Occurrence K S (W.asSystem hμ P)),
      p.idx → Occurrence K S (W.asSystem hμ P) := fun β hβ pl a => ψ.mapOcc (fimg (jf β hβ pl) a)
  -- transport along the chart isomorphism
  have hψD : ∀ {γ : Type u} (xs ys : γ → Occurrence K S (W.asSystem hμ B)), #γ < μ →
      W.DiagramEq (X := B) (Y := B) xs ys →
      W.DiagramEq (X := P) (Y := P) (fun c => ψ.mapOcc (xs c)) (fun c => ψ.mapOcc (ys c)) := by
    intro γ xs ys hγ h
    have hx := (W.diagram_iso B P xs _ hγ).2 ⟨ψ, hψ, fun _ => rfl⟩
    have hy := (W.diagram_iso B P ys _ hγ).2 ⟨ψ, hψ, fun _ => rfl⟩
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hx)
      (W.diagram_trans _ _ _ _ _ _ h hy)
  -- coherence ("It also proves coherence under restrictions and reindexing of queries")
  have hcoh : ∀ {β β' : Type u} (hβ : #β ≤ seq.τ) (hβ' : #β' ≤ seq.τ)
      (pl : β → Occurrence K S (W.asSystem hμ P)) (ι : β' → β),
      W.DiagramEq (X := P) (Y := P)
        (fun i => Sum.elim (d β hβ pl) (fun b => General.occMap (SystemArrow.refl _) (pl b))
          (Sum.map id ι i))
        (Sum.elim (d β' hβ' (fun b => pl (ι b)))
          (fun b => General.occMap (SystemArrow.refl _) (pl (ι b)))) := by
    intro β β' hβ hβ' pl ι
    let ZB : β → Occurrence K S (W.asSystem hμ B) := fun b => back (pl b)
    let ZB' : β' → Occurrence K S (W.asSystem hμ B) := fun b => back (pl (ι b))
    obtain ⟨k, hk1, hk2⟩ := infra_610s_ta_good seq hlong (Z0f β hβ pl)
      (Z0f β' hβ' (fun b => pl (ι b))) hβ hβ'
    have h1 := infra_610s_ta_answer f seq ZB (Z0f β hβ pl) (hZ0f β hβ pl) (jf β hβ pl) k
      (hjf β hβ pl) hk1
    have h1' := General.diagEq_comp_map (Sum.map id ι) _ _ (hlen hβ) (hlen hβ') h1
    have h2 := infra_610s_ta_answer f seq ZB' (Z0f β' hβ' (fun b => pl (ι b)))
      (hZ0f β' hβ' (fun b => pl (ι b))) k (jf β' hβ' (fun b => pl (ι b))) hk2
      (hjf β' hβ' (fun b => pl (ι b)))
    have hk : (fun c => seqJoint (fimg k) ZB (Sum.map id ι c)) = seqJoint (fimg k) ZB' := by
      funext c; cases c <;> rfl
    rw [hk] at h1'
    have hB := W.diagram_trans _ _ _ _ _ _ h1' h2
    have hP := hψD _ _ (hlen hβ') hB
    convert hP using 1 <;> funext c <;> rcases c with a | b
    · rfl
    · exact (hback _).symm
    · rfl
    · exact (hback _).symm
  -- Lemma 6.4: one order enlargement realizes all the prescriptions
  obtain ⟨J', _, _, _, hJ', slot, z, hz⟩ := General.general_64_wellOrdered hW.core tail.C hμC hμ0
    hlabμ tail.N hI σ seq.τ (le_max_right _ _) hστ hτμ hpow hlab (α := p.idx) (le_max_left _ _)
    (fun {β} _ _ => P) (fun {β} _ _ => SystemArrow.refl _)
    (fun {β} _ _ => W.structural_iso _ _ _ (W.isStructIso_refl _))
    (fun {β} hβ pl => d β hβ pl) hcoh
  obtain ⟨arr, harr, hspec⟩ := (tail.N.atLevel hμ).arrow I J' slot hI hJ'
  let incl := SystemArrow.comp ψ arr
  have hincl : W.permitted (X := B) (Y := (tail.N.atLevel hμ).pres J' hJ') incl :=
    W.comp _ _ (W.structural_iso _ _ _ hψ) harr
  refine ⟨⟨μ, hμ, (tail.N.atLevel hμ).pres J' hJ', incl, hincl, p.idx, z⟩, Equiv.refl _, rfl, ?_⟩
  intro ι Z hι
  let pl : ι → Occurrence K S (W.asSystem hμ P) := fun b => ψ.mapOcc (Z b)
  have hZ : (fun b => back (pl b)) = Z := funext fun b => hback' (Z b)
  have hmove : General.infra78IsMoveMixed f seq Z (Z0f ι hι pl) := hZ ▸ hZ0f ι hι pl
  refine ⟨Z0f ι hι pl, hmove, ?_⟩
  refine (mk_subtype_mono ?_).trans (seq.few_exceptions (Z0f ι hι pl) hι)
  intro i hbad hgood
  apply hbad
  have c1 := hmove i
  have c2 := infra_610s_ta_answer f seq Z (Z0f ι hι pl) hmove i (jf ι hι pl) hgood (hjf ι hι pl)
  have c3 := (W.diagram_iso B P (seqJoint (fimg (jf ι hι pl)) Z) _ (hlen hι)).2
    ⟨ψ, hψ, fun _ => rfl⟩
  have c4 := hz hι pl
  have e3 : (fun c => (⟨(seqJoint (fimg (jf ι hι pl)) Z c).1,
      ψ.onVertex _ (seqJoint (fimg (jf ι hι pl)) Z c).2⟩ : Occurrence K S (W.asSystem hμ P))) =
      Sum.elim (d ι hι pl) (fun b => General.occMap (SystemArrow.refl _) (pl b)) := by
    funext c; cases c <;> rfl
  rw [e3] at c3
  have e4 : Sum.elim z (fun b => (tail.N.atLevel hμ).pushOcc slot hI hJ' (pl b)) =
      General.infra612Anchored (Equiv.refl p.idx) incl z Z := by
    funext c
    rcases c with a | b
    · rfl
    · exact ((tail.N.atLevel hμ).occMap_arrow_eq_pushOcc slot hI hJ' arr hspec (pl b)).symm
  rw [e4] at c4
  exact W.diagram_trans _ _ _ _ _ _ c1 (W.diagram_trans _ _ _ _ _ _ c2
    (W.diagram_trans _ _ _ _ _ _ c3 c4))

end
end AEC
