/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sLiftProjMixed
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sLiftDet
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sUnique

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the finite data determine the whole tied-free type at the union
- excerpt: aec.tex 3077 "These finite data are precisely the finite data of the free lift of the
  original whole marginal. By the first assertion they determine its whole type at the union."
- note: piece of `infra_713s_continuity`; the chain, arrow and lift are those of Definition 7.7
  (`General.SatisfiesContinuityTied`), at every level of the closure tail.
- proof: the restriction `p₀` of the mark to `C₀` is a tied free lift of the PI list `L` (from level
  `μ` to `μ'`), so its finite projections are tied finite products of its factor projections
  (`infra_713s_lift_proj_mixed`, "including its mixed-level interpretation"): the list `L₀` of the
  coordinates of `p₀` over `C₀` is product independent at `μ'`. Let `q` be a tied free lift of `p₀`
  along `C₀ → ⋃` (`infra_610s_exist`). Its finite projections are tied free lifts of those of `p₀`
  (`infra_713s_cf_project`), as are those of the mark by hypothesis, so they agree
  (`infra_610s_unique`). By the first assertion (`infra_713s_lift_det` at `μ'`), `q` and the mark
  have
  the same type, and the mark is the tied free lift (`infra_79s_tiedFreeMixed_right_congr`).
- REPAIR OF STUB DECOMPOSITION: the stub quantified over every `μ'` of the closure tail; the proof
  applies the first assertion (Theorem 7.13(1), `infra_713s_lift_det`) and Theorem 6.10 at `μ'`,
  which hold on their eligible subclasses, so `μ' ∈ T` is added, as in `infra_713s_cont_finite`.
  Definition 7.7 only asks for a tail ("at every sufficiently closed eligible level", aec.tex 2802
  "every larger auxiliary sufficiently closed level below is chosen in its unbounded refined
  subclass"), and `infra_713s_continuity` takes its tail inside this `T`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- If every finite sublist of the mark is tied free over the union, the whole mark is. -/
theorem infra_713s_cont_whole {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
      ∀ μ' (hμ' : μ' ∈ W.eligible), μ' ∈ Cl.tail → μ' ∈ T → μ ≤ μ' →
      ∀ (C' : General.SameLevelChain W hμ')
        (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ' (C'.obj 0 C'.hlim.1)))
        (_hg : W.permitted (X := X) (Y := C'.obj 0 C'.hlim.1) g)
        (b : TupleOver K S W hμ' C'.unionObj) (e : L.whole.idx ≃ b.idx),
        b.ν = μ' →
        General.IsTiedFreeMixed g L.whole
          (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) e →
        (∀ (ι : Type u) [Finite ι] (ix : ι → b.idx), Function.Injective ix →
          General.IsTiedFree (C'.toUnion 0 C'.hlim.1)
            ((b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)).reindex ix)
            (b.reindex ix) (Equiv.refl _)) →
        General.IsTiedFree (C'.toUnion 0 C'.hlim.1)
          (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) b
          (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, Hlp⟩ := infra_713s_lift_proj_mixed W hW T5 hT5
  obtain ⟨T2, h2, Hcf⟩ := infra_713s_cf_project W hW T5 hT5
  obtain ⟨T3, h3, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T4, h4, Huq⟩ := infra_610s_unique W hW T5 hT5
  obtain ⟨T6, h6, Hld⟩ := infra_713s_lift_det W hW T5 hT5 Cl
  refine ⟨(((T1 ∩ T2) ∩ T3) ∩ T4) ∩ T6, (((h1.inter h2).inter h3).inter h4).inter h6, ?_⟩
  rintro μ ⟨⟨⟨⟨m1, -⟩, -⟩, -⟩, -⟩ hμ X L _ _ _ hPI hsz μ' hμ' - ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n6⟩ hle
    C' g hg b e hb ht hfin
  have hsz' : #(Σ i, L.indexAt i) < μ' := hsz.trans_le hle
  -- the coordinates of the restriction are tied finite products (first assertion, mixed levels)
  have hpi := Hlp μ μ' m1 n1 hμ hμ' hle X L hPI hsz _ g hg
    (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) e ht hb
  obtain ⟨ν1, hν1, host, incl, hincl, idx, val⟩ := b
  dsimp only at hb
  subst hb
  let b' : TupleOver K S W hμ' C'.unionObj := ⟨ν1, hν1, host, incl, hincl, idx, val⟩
  let p0 := b'.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)
  let L0 : TupleList W hμ' (C'.obj 0 C'.hlim.1) :=
    { δ := L.δ, host := p0.host, incl := p0.incl, incl_arrow := p0.incl_arrow,
      indexAt := L.indexAt, val := fun i a => p0.val (e ⟨i, a⟩) }
  let _ : LinearOrder L0.δ := inferInstanceAs (LinearOrder L.δ)
  have _ : WellFoundedLT L0.δ := inferInstanceAs (WellFoundedLT L.δ)
  have _ : L0.FiniteEach := ⟨fun i => L.finite_each i⟩
  have hPI0 : General.ProductIndependentTied L0 := fun n ix hinj => hpi n ix hinj
  -- the tied free lift of the restriction along `C₀ → ⋃`
  obtain ⟨q, eq, hqν, -, hq⟩ := Hex ν1 ν1 n3 n3 hμ' hμ' le_rfl (C'.toUnion 0 C'.hlim.1)
    (C'.toUnion_arrow 0 C'.hlim.1) L0.whole rfl hsz'
  have hq' : General.IsTiedFree (C'.toUnion 0 C'.hlim.1) L0.whole q eq := hq
  -- its finite projections agree with those of the mark
  have hfin' : ∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
      SameGaloisType (q.reindex ix) (b'.reindex (fun s => (eq.symm.trans e) (ix s)))
        (Equiv.refl _) (Equiv.refl _) := by
    intro ι _ ix hix
    let ρ : ι → L0.whole.idx := fun s => eq.symm (ix s)
    have hρ : Function.Injective ρ := eq.symm.injective.comp hix
    have hlt : #(L0.whole.reindex ρ).idx < ν1 :=
      (Cardinal.lt_aleph0_of_finite ι).trans_le (W.eligible_infinite _ hμ')
    have H1 := Hcf ν1 n2 hμ' (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1) L0.whole q eq
      rfl hsz' hqν hq' ρ hρ
    have H2 : General.IsTiedFreeMixed (C'.toUnion 0 C'.hlim.1) (L0.whole.reindex ρ)
        (b'.reindex (fun s => e (ρ s))) (Equiv.refl ι) :=
      hfin ι (fun s => e (ρ s)) (e.injective.comp hρ)
    have H := Huq ν1 ν1 n4 n4 hμ' hμ' le_rfl (C'.toUnion 0 C'.hlim.1)
      (C'.toUnion_arrow 0 C'.hlim.1) (L0.whole.reindex ρ) (q.reindex (fun j => eq (ρ j)))
      (b'.reindex (fun s => e (ρ s))) (Equiv.refl ι) (Equiv.refl ι)
      rfl hlt hqν rfl H1 H2
    have hfun : (fun j => eq (ρ j)) = ix := funext fun j => eq.apply_symm_apply _
    rw [hfun] at H
    exact H
  -- by the first assertion they have the same type
  have hSG := Hld ν1 n6 hμ' (C'.obj 0 C'.hlim.1) L0 hPI0 hsz' C'.unionObj
    (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1) q eq hq' hqν b' (eq.symm.trans e) rfl
    hfin'
  have hR := infra_79s_tiedFreeMixed_right_congr (C'.toUnion 0 C'.hlim.1) eq (eq.symm.trans e)
    hq hSG hsz' (le_of_eq hqν.symm) le_rfl
  -- the restriction and the list of its coordinates have the same type
  have hperm : W.permitted (X := p0.host) (Y :=
    p0.host) (SystemArrow.refl (W.asSystem p0.hν p0.host)) :=
    W.structural_iso p0.host p0.host (SystemArrow.refl _) (W.isStructIso_refl p0.host)
  have hS0 : SameGaloisType p0 L0.whole e.symm (Equiv.refl _) :=
    ⟨ν1, hμ', p0.host, SystemArrow.refl _, SystemArrow.refl _, hperm, hperm, fun v => rfl,
      fun i => rfl⟩
  have hT := infra_713s_tiedFree_base_sameGalois (C'.toUnion 0 C'.hlim.1) L0.whole p0 hsz'
    e.symm hS0 b' _ hR
  have hE : e.symm.trans (eq.trans (eq.symm.trans e)) = Equiv.refl _ := by
    ext k
    change e (eq.symm (eq (e.symm k))) = k
    exact (congrArg e (eq.symm_apply_apply (e.symm k))).trans (e.apply_symm_apply k)
  exact hE ▸ hT

end
end AEC
