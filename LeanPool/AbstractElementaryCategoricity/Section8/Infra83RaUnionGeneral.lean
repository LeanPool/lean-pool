/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.RemoveArity83
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sEsLists


/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Removing the arity restriction: the union map.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The union map** (proof of Lemma 8.3, aec.tex 3387, 3392): "We construct an arrow Y_H → V over
X_H, taking b to b'. ... The included vertex witness models give strongness of the union map."
Nested matches `d n` of an exhausting list `c n` with the correct full types over `X` glue to a
permitted arrow `Y → N` over `X` sending `b` to `b'`: strong at each vertex by the witness
cover (`StageCover83`, `LS83.strong_of_directed_cover`), permitted by the exhaustion criterion of
the working package (Definition 5.2(4)); the any-list form of the union step of
`infra_75s_es_lists`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): fourth piece of
`infra_83_remove_arity_general`. -/
theorem infra_83_ra_union_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X Y N : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)) (hf : W.permitted (X := X) (Y := Y) f)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N)) (hg : W.permitted (X := X) (Y := N) g)
    {bIdx : Type u} (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b' : bIdx → Occurrence K S (W.asSystem hμ N))
    {α : ℕ → Type u} (c : ∀ n, α n → Occurrence K S (W.asSystem hμ Y)) (e : ∀ n, α n → α (n + 1))
    (hcard : ∀ n, #(α n) < μ) (hce : ∀ n i, c (n + 1) (e n i) = c n i)
    (hcov : ∀ o, ∃ n i, c n i = o) (hSC : StageCover83 c)
    (d : ∀ n, α n → Occurrence K S (W.asSystem hμ N)) (hd : ∀ n i, d (n + 1) (e n i) = d n i)
    (hGal : ∀ n, SameGaloisType (asTuple f hf (seqJoint b (c n)))
      (⟨μ, hμ, N, g, hg, bIdx ⊕ α n, seqJoint b' (d n)⟩ : TupleOver K S W hμ X)
      (Equiv.refl _) (Equiv.refl _)) :
    ∃ h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N),
      W.permitted (X := Y) (Y := N) h ∧ SystemArrow.comp f h = g ∧
      ∀ i, h.mapOcc (b i) = b' i := by
  classical
  -- each stage is matched by a structural isomorphism `Y ≃ N` (one-level diagram criterion),
  -- as in `infra_75s_es_lists`
  have hGalc : ∀ n, SameGaloisType (asTuple f hf (c n))
      (⟨μ, hμ, N, g, hg, α n, d n⟩ : TupleOver K S W hμ X) (Equiv.refl _) (Equiv.refl _) := by
    intro n
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal n
    exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, fun k => hval (Sum.inr k)⟩
  have hDn : ∀ n, W.DiagramEq (X := Y) (Y := N) (c n) (d n) := by
    intro n
    have h0 : #(α n ⊕ PEmpty.{u+1}) < μ := by
      simpa using hcard n
    have h := infra_79s_diagramEq_of_sameGalois (hGalc n)
      (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ X)) h0 h0
    exact infra_75s_dEq_sub h Sum.inl Sum.inl_injective (fun k => rfl) (fun k => rfl)
  have hφex : ∀ n, ∃ φ : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N),
      W.IsStructIso (X := Y) (Y := N) φ ∧
        ∀ i, d n i = ⟨(c n i).1, φ.onVertex (c n i).1 (c n i).2⟩ := fun n =>
    (W.diagram_iso Y N (c n) (d n) (hcard n)).1 (hDn n)
  choose φ hφiso hφ using hφex
  -- the stage maps agree on common entries
  let Φ : ℕ → Occurrence K S (W.asSystem hμ Y) → Occurrence K S (W.asSystem hμ N) :=
    fun n o => ⟨o.1, (φ n).onVertex o.1 o.2⟩
  let InSt : ℕ → Occurrence K S (W.asSystem hμ Y) → Prop := fun n o => ∃ i, c n i = o
  have hst1 : ∀ n o, InSt n o → InSt (n + 1) o ∧ Φ (n + 1) o = Φ n o := by
    rintro n o ⟨i, rfl⟩
    refine ⟨⟨e n i, hce n i⟩, ?_⟩
    have h1 : d (n + 1) (e n i) = Φ (n + 1) (c (n + 1) (e n i)) := hφ (n + 1) (e n i)
    rw [hce n i] at h1
    exact h1.symm.trans ((hd n i).trans (hφ n i))
  have hup : ∀ n k, n ≤ k → ∀ o, InSt n o → InSt k o ∧ Φ k o = Φ n o := by
    intro n k hnk
    induction k, hnk using Nat.le_induction with
    | base => exact fun o h => ⟨h, rfl⟩
    | succ k _ ih =>
      intro o h
      obtain ⟨h1, h2⟩ := ih o h
      obtain ⟨h3, h4⟩ := hst1 k o h1
      exact ⟨h3, h4.trans h2⟩
  have hagree : ∀ n m o, InSt n o → InSt m o → Φ n o = Φ m o := by
    intro n m o hn hm
    rw [← (hup n (max n m) (le_max_left _ _) o hn).2, ← (hup m (max n m) (le_max_right _ _) o hm).2]
  let n0 : Occurrence K S (W.asSystem hμ Y) → ℕ := fun o => Classical.choose (hcov o)
  have hn0 : ∀ o, InSt (n0 o) o := fun o => Classical.choose_spec (hcov o)
  have hcommon : ∀ {m : ℕ} (os : Fin m → Occurrence K S (W.asSystem hμ Y)),
      ∃ k, ∀ t, InSt k (os t) := fun os =>
    ⟨Finset.univ.sup (fun t => n0 (os t)),
      fun t => (hup _ _ (Finset.le_sup (Finset.mem_univ t)) _ (hn0 _)).1⟩
  -- the union map at each vertex
  let F : ∀ v, ((W.asSystem hμ Y).obj v).carrier → ((W.asSystem hμ N).obj v).carrier :=
    fun v y => (φ (n0 ⟨v, y⟩)).onVertex v y
  have hF : ∀ k v y, InSt k ⟨v, y⟩ → F v y = (φ k).onVertex v y := fun k v y hk =>
    infra_75s_occ_snd (hagree _ _ _ (hn0 ⟨v, y⟩) hk)
  have hFxs : ∀ k v {m : ℕ} (xs : Fin m → ((W.asSystem hμ Y).obj v).carrier),
      (∀ t, InSt k ⟨v, xs t⟩) → (fun t => F v (xs t)) = fun t => (φ k).onVertex v (xs t) :=
    fun k v m xs hk => funext fun t => hF k v (xs t) (hk t)
  have hemb : ∀ v, ∃ Fe : Language.Embedding K.τ ((W.asSystem hμ Y).obj v).carrier
      ((W.asSystem hμ N).obj v).carrier, ∀ y, Fe y = F v y := by
    intro v
    refine ⟨{ toFun := F v, inj' := ?_, map_fun' := ?_, map_rel' := ?_ }, fun y => rfl⟩
    · intro y y' hyy'
      obtain ⟨k, hk⟩ := hcommon ![(⟨v, y⟩ : Occurrence K S (W.asSystem hμ Y)), ⟨v, y'⟩]
      have h0 := hF k v y (by simpa using hk 0)
      have h1 := hF k v y' (by simpa using hk 1)
      exact ((φ k).onVertex v).injective (h0.symm.trans (hyy'.trans h1))
    · intro m fn xs
      obtain ⟨k, hk⟩ := hcommon (Fin.cons (⟨v, Language.Structure.funMap fn xs⟩ :
        Occurrence K S (W.asSystem hμ Y)) (fun t => ⟨v, xs t⟩))
      have h0 := hF k v _ (by simpa using hk 0)
      have hxs := hFxs k v xs (fun t => by simpa using hk t.succ)
      change F v _ = Language.Structure.funMap fn (fun t => F v (xs t))
      rw [h0, hxs, Language.Embedding.map_fun]
      rfl
    · intro m r xs
      obtain ⟨k, hk⟩ := hcommon (fun t => (⟨v, xs t⟩ : Occurrence K S (W.asSystem hμ Y)))
      change Language.Structure.RelMap r (fun t => F v (xs t)) ↔ _
      rw [hFxs k v xs hk]
      exact ((φ k).onVertex v).map_rel r xs
  choose Fe hFe using hemb
  -- "The included vertex witness models give strongness of the union map"
  have hstrong : ∀ v, K.Strong (Fe v) := by
    intro v
    obtain ⟨Sys, gj, hmem, hsys, hgs, hcompat, hcovj, hin⟩ := hSC v
    refine LS83.strong_of_directed_cover Sys hmem hsys ((W.asSystem hμ N).inK v) (Fe v) gj
      (fun j => ?_) hcompat hcovj
    obtain ⟨n, hn⟩ := hin j
    have hcj : (Fe v).comp (gj j) = ((φ n).onVertex v).comp (gj j) := by
      ext y
      simp only [Language.Embedding.comp_apply]
      rw [hFe]
      obtain ⟨i, hi⟩ := hn y
      exact hF n v _ ⟨i, hi⟩
    rw [hcj]
    exact K.strong_trans _ _ (hgs j) ((φ n).onVertex_strong v)
  let h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N) :=
    { onVertex := Fe
      onVertex_strong := hstrong
      comm := by
        intro v w hvw
        ext y
        obtain ⟨k, hk⟩ := hcommon ![(⟨v, y⟩ : Occurrence K S (W.asSystem hμ Y)),
          ⟨w, (W.asSystem hμ Y).edge hvw y⟩]
        have e1 := hF k w _ (by simpa using hk 1)
        have e2 := hF k v y (by simpa using hk 0)
        have e3 := DFunLike.congr_fun ((φ k).comm hvw) y
        simp only [Language.Embedding.comp_apply] at e3 ⊢
        rw [hFe, hFe, e1, e2, e3] }
  have hhc : ∀ n i, h.mapOcc (c n i) = d n i := by
    intro n i
    rw [hφ n i]
    change (⟨(c n i).1, Fe _ (c n i).2⟩ : Occurrence K S (W.asSystem hμ N)) =
      ⟨(c n i).1, (φ n).onVertex (c n i).1 (c n i).2⟩
    rw [hFe, hF n _ _ ⟨i, rfl⟩]
  refine ⟨h, ?_, ?_, ?_⟩
  · -- the map criterion of the working package (Definition 5.2(4))
    refine hW.2.2.2.1.exhaustion Y N h c hcard (fun n => ⟨e n, hce n⟩) hcov (fun n => ?_)
    have hfun : (fun i => (⟨(c n i).1, h.onVertex (c n i).1 (c n i).2⟩ :
        Occurrence K S (W.asSystem hμ N))) = d n := funext fun i => hhc n i
    rw [hfun]
    exact hDn n
  · -- the union fixes `X`: equality with a parameter is part of the full type
    apply SystemArrow.ext
    intro v
    ext x
    change Fe v (f.onVertex v x) = g.onVertex v x
    obtain ⟨n, x0, hx0⟩ := hcov ⟨v, f.onVertex v x⟩
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal n
    have hv : (⟨(c n x0).1, f1.onVertex (c n x0).1 (c n x0).2⟩ :
        Occurrence K S (W.asSystem hρ top)) =
        ⟨(d n x0).1, f2.onVertex (d n x0).1 (d n x0).2⟩ := hval (Sum.inr x0)
    rw [hφ n x0] at hv
    have hv2 : (⟨(c n x0).1, f1.onVertex (c n x0).1 (c n x0).2⟩ :
        Occurrence K S (W.asSystem hρ top)) =
        ⟨(c n x0).1, f2.onVertex (c n x0).1 ((φ n).onVertex (c n x0).1 (c n x0).2)⟩ := hv
    rw [hx0] at hv2
    have hv' := infra_75s_occ_snd hv2
    have hc := DFunLike.congr_fun (hcomm v) x
    simp only [Language.Embedding.comp_apply] at hc
    change f1.onVertex v (f.onVertex v x) = f2.onVertex v (g.onVertex v x) at hc
    rw [hFe, hF n v _ ⟨x0, hx0⟩]
    apply (f2.onVertex v).injective
    exact hv'.symm.trans hc
  · -- `b ↦ b'`
    intro i
    obtain ⟨n, k, hk⟩ := hcov (b i)
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal n
    have h1 : (⟨(b i).1, f1.onVertex (b i).1 (b i).2⟩ : Occurrence K S (W.asSystem hρ top)) =
        ⟨(b' i).1, f2.onVertex (b' i).1 (b' i).2⟩ := hval (Sum.inl i)
    have h2 : (⟨(c n k).1, f1.onVertex (c n k).1 (c n k).2⟩ : Occurrence K S (W.asSystem hρ top)) =
        ⟨(d n k).1, f2.onVertex (d n k).1 (d n k).2⟩ := hval (Sum.inr k)
    rw [hk] at h2
    rw [← hk, hhc]
    exact infra_75s_occ_inj f2 (h2.symm.trans h1)

end
end AEC
