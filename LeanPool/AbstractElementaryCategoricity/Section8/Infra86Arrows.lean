/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86Scheme

/-!
- result: Definition 8.1 (A stationary prescription and its marked pairs)
- source: source/openai-tex/build/sections/08-marked-increments.tex:4-28
- step: An arrow is a commuting pair of componentwise strong embeddings taking the mark to the mark.
- excerpt: Throughout this Section, C is a working scheme whose arrows are precisely the
  componentwise strong embeddings preserving its specified maps and distinguished data. ... The
  inclusions and the mark are part of the structure. An arrow is a commuting pair of componentwise
  strong embeddings taking the mark to the mark.

The arrows of `C^b` are exactly the componentwise strong embeddings preserving its distinguished
data (the mark and `C`'s data on both copies), from `permitted_iff` and `C`'s own convention.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

namespace Infra86

/-- Labels on a three-summand index family: none on the mark, tagged labels on the two copies. -/
def lab3 {L A B C : Type u} (lb : B → L) (lc : C → L) : A ⊕ (B ⊕ C) → Option (L ⊕ L)
  | Sum.inl _ => none
  | Sum.inr (Sum.inl b) => some (Sum.inl (lb b))
  | Sum.inr (Sum.inr c) => some (Sum.inr (lc c))

/-- A label-preserving bijection of three-summand families maps each summand onto the same
summand. -/
theorem split3 {L A B C A' B' C' : Type u} (lb : B → L) (lc : C → L) (lb' : B' → L)
    (lc' : C' → L) (σ : A ⊕ (B ⊕ C) ≃ A' ⊕ (B' ⊕ C'))
    (hσ : ∀ t, lab3 (A := A') lb' lc' (σ t) = lab3 (A := A) lb lc t) :
    ∃ (σA : A ≃ A') (σB : B ≃ B') (σC : C ≃ C'),
      (∀ a, σ (Sum.inl a) = Sum.inl (σA a)) ∧
      (∀ b, σ (Sum.inr (Sum.inl b)) = Sum.inr (Sum.inl (σB b))) ∧
      (∀ c, σ (Sum.inr (Sum.inr c)) = Sum.inr (Sum.inr (σC c))) := by
  have hσ' : ∀ t, lab3 (A := A) lb lc (σ.symm t) = lab3 (A := A') lb' lc' t := by
    intro t
    have := hσ (σ.symm t)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have hA : ∀ a, ∃ a', σ (Sum.inl a) = Sum.inl a' := by
    intro a
    have h := hσ (Sum.inl a)
    rcases hv : σ (Sum.inl a) with a' | b' | c'
    · exact ⟨a', rfl⟩
    all_goals (rw [hv] at h; simp [lab3] at h)
  have hB : ∀ b, ∃ b', σ (Sum.inr (Sum.inl b)) = Sum.inr (Sum.inl b') := by
    intro b
    have h := hσ (Sum.inr (Sum.inl b))
    rcases hv : σ (Sum.inr (Sum.inl b)) with a' | b' | c'
    · rw [hv] at h; simp [lab3] at h
    · exact ⟨b', rfl⟩
    · rw [hv] at h; simp [lab3] at h
  have hC : ∀ c, ∃ c', σ (Sum.inr (Sum.inr c)) = Sum.inr (Sum.inr c') := by
    intro c
    have h := hσ (Sum.inr (Sum.inr c))
    rcases hv : σ (Sum.inr (Sum.inr c)) with a' | b' | c'
    · rw [hv] at h; simp [lab3] at h
    · rw [hv] at h; simp [lab3] at h
    · exact ⟨c', rfl⟩
  choose fA hfA using hA
  choose fB hfB using hB
  choose fC hfC using hC
  have bijA : Function.Bijective fA := by
    refine ⟨fun x y h => ?_, fun a' => ?_⟩
    · have := σ.injective ((hfA x).trans ((congrArg Sum.inl h).trans (hfA y).symm))
      exact Sum.inl_injective this
    · have h := hσ' (Sum.inl a')
      rcases hv : σ.symm (Sum.inl a') with a | b | c
      · refine ⟨a, ?_⟩
        have := hfA a
        rw [← hv, Equiv.apply_symm_apply] at this
        simpa using this.symm
      all_goals (rw [hv] at h; simp [lab3] at h)
  have bijB : Function.Bijective fB := by
    refine ⟨fun x y h => ?_, fun b' => ?_⟩
    · have := σ.injective ((hfB x).trans ((congrArg (fun z => Sum.inr (Sum.inl z)) h).trans
        (hfB y).symm))
      simpa using this
    · have h := hσ' (Sum.inr (Sum.inl b'))
      rcases hv : σ.symm (Sum.inr (Sum.inl b')) with a | b | c
      · rw [hv] at h; simp [lab3] at h
      · refine ⟨b, ?_⟩
        have := hfB b
        rw [← hv, Equiv.apply_symm_apply] at this
        simpa using this.symm
      · rw [hv] at h; simp [lab3] at h
  have bijC : Function.Bijective fC := by
    refine ⟨fun x y h => ?_, fun c' => ?_⟩
    · have := σ.injective ((hfC x).trans ((congrArg (fun z => Sum.inr (Sum.inr z)) h).trans
        (hfC y).symm))
      simpa using this
    · have h := hσ' (Sum.inr (Sum.inr c'))
      rcases hv : σ.symm (Sum.inr (Sum.inr c')) with a | b | c
      · rw [hv] at h; simp [lab3] at h
      · rw [hv] at h; simp [lab3] at h
      · refine ⟨c, ?_⟩
        have := hfC c
        rw [← hv, Equiv.apply_symm_apply] at this
        simpa using this.symm
  exact ⟨Equiv.ofBijective fA bijA, Equiv.ofBijective fB bijB, Equiv.ofBijective fC bijC,
    hfA, hfB, hfC⟩


section transport

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {P : StationaryPrescription K S W} (W' : MarkedPairScheme W P)

theorem iso_strong {M N : Model K.τ} (hM : K.Mem M) (e : M.carrier ≃[K.τ] N.carrier) :
    K.Strong e.toEmbedding :=
  K.transport_strong (Language.Embedding.refl K.τ M.carrier) e (K.strong_refl _ hM)

/-- The lower component of an arrow of `C^b`, read through the presentations: an arrow of `C`
between the lower models `X`. -/
def onX {μ ν : Cardinal.{u}} {hμ : μ ∈ W'.scheme.eligible} {hν : ν ∈ W'.scheme.eligible}
    {X' : W'.scheme.Object μ hμ} {Y' : W'.scheme.Object ν hν}
    (f : SystemArrow K S.doubled (W'.scheme.asSystem hμ X') (W'.scheme.asSystem hν Y')) :
    SystemArrow K S (W.asSystem (W'.pres X').hμ (W'.pres X').X)
      (W.asSystem (W'.pres Y').hμ (W'.pres Y').X) where
  onVertex v := (W'.isoX Y' v).toEmbedding.comp
    ((f.onVertex (Sum.inl v)).comp (W'.isoX X' v).symm.toEmbedding)
  onVertex_strong v :=
    K.transport_strong _ _ (K.strong_trans _ _
      (iso_strong ((W.asSystem _ (W'.pres X').X).inK v) _) (f.onVertex_strong _))
  comm := by
    intro i j h
    ext x
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
    have e1 := W'.isoX_edge X' h ((W'.isoX X' i).symm x)
    rw [Language.Equiv.apply_symm_apply] at e1
    rw [← e1, Language.Equiv.symm_apply_apply]
    have e2 := DFunLike.congr_fun (f.comm (i := Sum.inl i) (j := Sum.inl j) h)
      ((W'.isoX X' i).symm x)
    simp only [Language.Embedding.comp_apply] at e2
    rw [e2, W'.isoX_edge Y' h]

/-- The upper component of an arrow of `C^b`: an arrow of `C` between the upper models `Y`. -/
def onY {μ ν : Cardinal.{u}} {hμ : μ ∈ W'.scheme.eligible} {hν : ν ∈ W'.scheme.eligible}
    {X' : W'.scheme.Object μ hμ} {Y' : W'.scheme.Object ν hν}
    (f : SystemArrow K S.doubled (W'.scheme.asSystem hμ X') (W'.scheme.asSystem hν Y')) :
    SystemArrow K S (W.asSystem (W'.pres X').hμ (W'.pres X').Y)
      (W.asSystem (W'.pres Y').hμ (W'.pres Y').Y) where
  onVertex v := (W'.isoY Y' v).toEmbedding.comp
    ((f.onVertex (Sum.inr v)).comp (W'.isoY X' v).symm.toEmbedding)
  onVertex_strong v :=
    K.transport_strong _ _ (K.strong_trans _ _
      (iso_strong ((W.asSystem _ (W'.pres X').Y).inK v) _) (f.onVertex_strong _))
  comm := by
    intro i j h
    ext x
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
    have e1 := W'.isoY_edge X' h ((W'.isoY X' i).symm x)
    rw [Language.Equiv.apply_symm_apply] at e1
    rw [← e1, Language.Equiv.symm_apply_apply]
    have e2 := DFunLike.congr_fun (f.comm (i := Sum.inr i) (j := Sum.inr j) h)
      ((W'.isoY X' i).symm x)
    simp only [Language.Embedding.comp_apply] at e2
    rw [e2, W'.isoY_edge Y' h]

end transport

end Infra86

theorem infra_86_arrows {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (W' : MarkedPairScheme W P) :
    Section8Arrows W'.scheme (W'.data DD) := by
  intro μ ν hμ hν X' Y' f
  have hl : ∀ {ρ : Cardinal.{u}} {hρ : ρ ∈ W'.scheme.eligible} (Z' : W'.scheme.Object ρ hρ) t,
      (W'.data DD).lab Z' t = Infra86.lab3 (DD.lab _) (DD.lab _) t := by
    intro ρ hρ Z' t
    rcases t with _ | _ | _ <;> rfl
  constructor
  · intro hf
    refine ⟨f.onVertex_strong, ?_⟩
    obtain ⟨a, hX, hY⟩ := (W'.permitted_iff X' Y' f).1 hf
    obtain ⟨σX, hσX⟩ := ((harr _ _ a.onX).1 a.onX_arrow).2
    obtain ⟨σY, hσY⟩ := ((harr _ _ a.onY).1 a.onY_arrow).2
    refine ⟨Equiv.sumCongr a.markMap (Equiv.sumCongr σX σY), ?_⟩
    rintro (i | j | j)
    · refine ⟨rfl, ?_⟩
      change f.mapOcc ⟨Sum.inr ((W'.pres X').b i).1, (W'.isoY X' _).symm ((W'.pres X').b i).2⟩ =
        ⟨Sum.inr ((W'.pres Y').b (a.markMap i)).1,
          (W'.isoY Y' _).symm ((W'.pres Y').b (a.markMap i)).2⟩
      rw [← a.preserves_mark i]
      generalize (W'.pres X').b i = o
      obtain ⟨v, y⟩ := o
      have h := hY v ((W'.isoY X' v).symm y)
      rw [Language.Equiv.apply_symm_apply] at h
      have hfx : f.onVertex (Sum.inr v) ((W'.isoY X' v).symm y) =
          (W'.isoY Y' v).symm (a.onY.onVertex v y) := by
        rw [h, Language.Equiv.symm_apply_apply]
      exact Sigma.ext rfl (heq_of_eq hfx)
    · refine ⟨congrArg (fun l => some (Sum.inl l)) (hσX j).1, ?_⟩
      change f.mapOcc ⟨Sum.inl (DD.dat _ j).1, (W'.isoX X' _).symm (DD.dat _ j).2⟩ =
        ⟨Sum.inl (DD.dat _ (σX j)).1, (W'.isoX Y' _).symm (DD.dat _ (σX j)).2⟩
      rw [← (hσX j).2]
      generalize DD.dat _ j = o
      obtain ⟨v, y⟩ := o
      have h := hX v ((W'.isoX X' v).symm y)
      rw [Language.Equiv.apply_symm_apply] at h
      have hfx : f.onVertex (Sum.inl v) ((W'.isoX X' v).symm y) =
          (W'.isoX Y' v).symm (a.onX.onVertex v y) := by
        rw [h, Language.Equiv.symm_apply_apply]
      exact Sigma.ext rfl (heq_of_eq hfx)
    · refine ⟨congrArg (fun l => some (Sum.inr l)) (hσY j).1, ?_⟩
      change f.mapOcc ⟨Sum.inr (DD.dat _ j).1, (W'.isoY X' _).symm (DD.dat _ j).2⟩ =
        ⟨Sum.inr (DD.dat _ (σY j)).1, (W'.isoY Y' _).symm (DD.dat _ (σY j)).2⟩
      rw [← (hσY j).2]
      generalize DD.dat _ j = o
      obtain ⟨v, y⟩ := o
      have h := hY v ((W'.isoY X' v).symm y)
      rw [Language.Equiv.apply_symm_apply] at h
      have hfx : f.onVertex (Sum.inr v) ((W'.isoY X' v).symm y) =
          (W'.isoY Y' v).symm (a.onY.onVertex v y) := by
        rw [h, Language.Equiv.symm_apply_apply]
      exact Sigma.ext rfl (heq_of_eq hfx)
  · rintro ⟨-, σ, hσ⟩
    have hlab : ∀ t, Infra86.lab3 (A := (W'.pres Y').bIdx) (DD.lab _) (DD.lab _) (σ t) =
        Infra86.lab3 (A := (W'.pres X').bIdx) (DD.lab _) (DD.lab _) t := by
      intro t
      rw [← hl, ← hl]
      exact (hσ t).1
    obtain ⟨σA, σB, σC, hA, hB, hC⟩ := Infra86.split3 _ _ _ _ σ hlab
    have hXp : W.permitted (X := (W'.pres X').X) (Y := (W'.pres Y').X) (Infra86.onX W' f) := by
      refine (harr _ _ _).2 ⟨(Infra86.onX W' f).onVertex_strong, σB, fun j => ⟨?_, ?_⟩⟩
      · have h := (hσ (Sum.inr (Sum.inl j))).1
        erw [hB j] at h
        exact Sum.inl_injective (Option.some_injective _ h)
      · have h := (hσ (Sum.inr (Sum.inl j))).2
        erw [hB j] at h
        change f.mapOcc ⟨Sum.inl (DD.dat _ j).1, (W'.isoX X' _).symm (DD.dat _ j).2⟩ =
          ⟨Sum.inl (DD.dat _ (σB j)).1, (W'.isoX Y' _).symm (DD.dat _ (σB j)).2⟩ at h
        generalize DD.dat _ j = o at h ⊢
        generalize DD.dat _ (σB j) = o' at h ⊢
        obtain ⟨v, y⟩ := o
        obtain ⟨v', y'⟩ := o'
        simp only [SystemArrow.mapOcc] at h
        obtain ⟨hv, hy⟩ := Sigma.mk.inj_iff.mp h
        cases Sum.inl_injective hv
        have hy' := eq_of_heq hy
        have hfx : (Infra86.onX W' f).onVertex v y = y' := by
          change (W'.isoX Y' v) (f.onVertex _ ((W'.isoX X' v).symm y)) = y'
          erw [hy', Language.Equiv.apply_symm_apply]
        exact Sigma.ext rfl (heq_of_eq hfx)
    have hYp : W.permitted (X := (W'.pres X').Y) (Y := (W'.pres Y').Y) (Infra86.onY W' f) := by
      refine (harr _ _ _).2 ⟨(Infra86.onY W' f).onVertex_strong, σC, fun j => ⟨?_, ?_⟩⟩
      · have h := (hσ (Sum.inr (Sum.inr j))).1
        erw [hC j] at h
        exact Sum.inr_injective (Option.some_injective _ h)
      · have h := (hσ (Sum.inr (Sum.inr j))).2
        erw [hC j] at h
        change f.mapOcc ⟨Sum.inr (DD.dat _ j).1, (W'.isoY X' _).symm (DD.dat _ j).2⟩ =
          ⟨Sum.inr (DD.dat _ (σC j)).1, (W'.isoY Y' _).symm (DD.dat _ (σC j)).2⟩ at h
        generalize DD.dat _ j = o at h ⊢
        generalize DD.dat _ (σC j) = o' at h ⊢
        obtain ⟨v, y⟩ := o
        obtain ⟨v', y'⟩ := o'
        simp only [SystemArrow.mapOcc] at h
        obtain ⟨hv, hy⟩ := Sigma.mk.inj_iff.mp h
        cases Sum.inr_injective hv
        have hy' := eq_of_heq hy
        have hfx : (Infra86.onY W' f).onVertex v y = y' := by
          change (W'.isoY Y' v) (f.onVertex _ ((W'.isoY X' v).symm y)) = y'
          erw [hy', Language.Equiv.apply_symm_apply]
        exact Sigma.ext rfl (heq_of_eq hfx)
    refine (W'.permitted_iff X' Y' f).2 ⟨
      { onX := Infra86.onX W' f, onY := Infra86.onY W' f, onX_arrow := hXp, onY_arrow := hYp,
        comm := ?_, markMap := σA, preserves_mark := ?_ }, ?_, ?_⟩
    · refine SystemArrow.ext fun v => ?_
      ext x
      simp only [SystemArrow.comp, Infra86.onX, Infra86.onY, Language.Embedding.comp_apply,
        Language.Equiv.coe_toEmbedding]
      have e1 := W'.isoIncl X' v ((W'.isoX X' v).symm x)
      rw [Language.Equiv.apply_symm_apply] at e1
      rw [← e1, Language.Equiv.symm_apply_apply]
      have e2 := DFunLike.congr_fun
        (f.comm (i := Sum.inl v) (j := Sum.inr v) (rfl : v = v)) ((W'.isoX X' v).symm x)
      simp only [Language.Embedding.comp_apply] at e2
      rw [e2, W'.isoIncl Y' v]
    · intro i
      have h := (hσ (Sum.inl i)).2
      erw [hA i] at h
      change f.mapOcc ⟨Sum.inr ((W'.pres X').b i).1, (W'.isoY X' _).symm ((W'.pres X').b i).2⟩ =
        ⟨Sum.inr ((W'.pres Y').b (σA i)).1, (W'.isoY Y' _).symm ((W'.pres Y').b (σA i)).2⟩ at h
      generalize (W'.pres X').b i = o at h ⊢
      generalize (W'.pres Y').b (σA i) = o' at h ⊢
      obtain ⟨v, y⟩ := o
      obtain ⟨v', y'⟩ := o'
      simp only [SystemArrow.mapOcc] at h
      obtain ⟨hv, hy⟩ := Sigma.mk.inj_iff.mp h
      cases Sum.inr_injective hv
      have hy' := eq_of_heq hy
      have hfx : (Infra86.onY W' f).onVertex v y = y' := by
        change (W'.isoY Y' v) (f.onVertex _ ((W'.isoY X' v).symm y)) = y'
        erw [hy', Language.Equiv.apply_symm_apply]
      exact Sigma.ext rfl (heq_of_eq hfx)
    · intro v x
      simp [Infra86.onX]
    · intro v x
      simp [Infra86.onY]

end
end AEC
