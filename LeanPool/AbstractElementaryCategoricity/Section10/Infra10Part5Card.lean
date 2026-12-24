/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part4OmitToIndep
public import LeanPool.AbstractElementaryCategoricity.Section4.StableDiagramConstruction
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevels

/-!
# Hole tip `infra_10_5_card`

Theorem 10.5(3): finite closure has size at most `λ₀`, and infinite closure is bounded by
`|F| + λ₀`. A finite set of points sits in one strong section of size `λ₀`, and every point
of its closure is forced into that section.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal Function

theorem infra_10_5_card (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    let P := {x | InPointSet D M incl x}
    let cl := pointClosure D M incl
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → #(cl F) ≤ D.lam0) ∧
    (∀ F : Set M.carrier, F ⊆ P → #(cl F) ≤ #F + D.lam0) := by
  classical
  intro P cl
  have hinf0 : ℵ₀ ≤ D.lam0 := by
    obtain ⟨N, g, a, _, _, hN, _, hmiss⟩ :=
      D.exists_ext D.M0 (Language.Embedding.refl K.τ D.M0.carrier) D.inM0
        (K.strong_refl _ D.inM0) D.card_eq
    have hns : ¬ Surjective (⇑g) := fun hs => by
      obtain ⟨b, hb⟩ := hs a
      exact hmiss b hb
    by_contra hsmall
    have hlt : #D.M0.carrier < ℵ₀ := by
      have hmk : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
      rw [hmk]
      exact lt_of_not_ge hsmall
    have hltN : #N.carrier < ℵ₀ := by
      have hmk : #N.carrier = D.lam0 := by simpa [Model.card] using hN
      rw [hmk]
      exact lt_of_not_ge hsmall
    have : Finite D.M0.carrier := mk_lt_aleph0_iff.mp hlt
    have : Finite N.carrier := mk_lt_aleph0_iff.mp hltN
    have heq : #D.M0.carrier = #N.carrier := by
      have h1 : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
      have h2 : #N.carrier = D.lam0 := by simpa [Model.card] using hN
      exact h1.trans h2.symm
    have eeqv : D.M0.carrier ≃ N.carrier := Classical.choice (Cardinal.eq.mp heq)
    have : Fintype D.M0.carrier := Fintype.ofFinite _
    have : Fintype N.carrier := Fintype.ofFinite _
    exact hns ((Finite.injective_iff_surjective_of_equiv eeqv).mp g.injective)
  have forces_mono {F G : Set M.carrier} {x : M.carrier} (hFG : F ⊆ G)
      (h : Forces D M incl F x) : Forces D M incl G x := by
    intro N g f0 b hN hg hf0 hcardN hcomp hb hcov W f Dmod d0 dW hW hDm hf hdW hcardW hcardD
      hface hhit
    exact h N g f0 b hN hg hf0 hcardN hcomp hb (fun a ha => hcov a (hFG ha))
      W f Dmod d0 dW hW hDm hf hdW hcardW hcardD hface
      (fun a ha c hc => hhit a (hFG ha) c hc)
  have forced_of_closure {F : Set M.carrier} {x : M.carrier}
      (hxcl : x ∈ cl F) : Forces D M incl F x := by
    have hxcl' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) F x := by
      simpa [cl, pointClosure] using hxcl
    obtain ⟨F', hF'sub, _, hInf⟩ := hxcl'.2
    obtain ⟨S, hmax, hnot⟩ := hInf
    obtain ⟨ys, hI, hys⟩ := hmax.2.1
    have hSeq : S = {y | y ∈ ys} := by
      ext z
      change z ∈ S ↔ z ∈ ys
      exact hys z
    have hnot' : ¬ IndependentlyExtends (pointIndep D M incl) x {y | y ∈ ys} := by
      simpa [hSeq] using hnot
    have hForS : Forces D M incl {y | y ∈ ys} x :=
      Classical.not_not.mp
        ((infra_10_4_omit_to_indep K D hD M incl hM hstrong hcard ys x hI hxcl'.1).mt hnot')
    have hsub : {y | y ∈ ys} ⊆ F := by
      intro z hz
      exact hF'sub (hmax.1 ((hys z).mpr hz))
    exact forces_mono hsub hForS
  have section_of (A : Set M.carrier) (hA : #A ≤ D.lam0) :
      ∃ (N : Model K.τ) (g : Language.Embedding K.τ N.carrier M.carrier),
        K.Mem N ∧ K.Strong g ∧ Model.card N = D.lam0 ∧ ∀ a ∈ A, ∃ n, g n = a :=
    exists_strong_hull_exact_card K D.lam0 hls0 hinf0 M hM hcard A hA
  have finite_bound (F : Set M.carrier) (hFin : F.Finite) (hFP : F ⊆ P) :
      #(cl F) ≤ D.lam0 := by
    let genD : Set M.carrier := Set.range incl ∪ F
    have hgenD : #genD ≤ D.lam0 := by
      have hrange : #(Set.range incl) ≤ D.lam0 := by
        have hmk : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
        exact mk_range_le.trans (le_of_eq hmk)
      have hFcard : #F ≤ D.lam0 := hFin.lt_aleph0.le.trans hinf0
      calc #genD ≤ #(Set.range incl) + #F := mk_union_le _ _
        _ ≤ D.lam0 + D.lam0 := add_le_add hrange hFcard
        _ = D.lam0 := add_eq_self hinf0
    obtain ⟨Dmod, gD, hDmem, hgD, hcardD, hcovD⟩ := section_of genD hgenD
    have hcovIncl : ∀ z0, ∃ d, gD d = incl z0 :=
      fun z0 => hcovD (incl z0) (Set.mem_union_left F (Set.mem_range_self z0))
    let fD := factorEmbedding incl gD hcovIncl
    have hcompD : gD.comp fD = incl := factorEmbedding_comp incl gD hcovIncl
    have in_section {x : M.carrier} (hx : x ∈ cl F) : ∃ d, gD d = x := by
      have hFor := forced_of_closure hx
      let genN : Set M.carrier := Set.range gD ∪ {x}
      have hgenN : #genN ≤ D.lam0 := by
        have hrange : #(Set.range gD) ≤ D.lam0 := by
          have hmk : #Dmod.carrier = D.lam0 := by simpa [Model.card] using hcardD
          exact mk_range_le.trans (le_of_eq hmk)
        have hsing : #({x} : Set M.carrier) ≤ D.lam0 := by
          rw [mk_singleton]
          exact one_le_aleph0.trans hinf0
        calc #genN ≤ #(Set.range gD) + #({x} : Set M.carrier) := mk_union_le _ _
          _ ≤ D.lam0 + D.lam0 := add_le_add hrange hsing
          _ = D.lam0 := add_eq_self hinf0
      obtain ⟨Nx, gN, hNmem, hgN, hcardN, hcovN⟩ := section_of genN hgenN
      have hfacD : ∀ d, ∃ n, gN n = gD d :=
        fun d => hcovN (gD d) (Set.mem_union_left {x} (Set.mem_range_self d))
      let dW := factorEmbedding gD gN hfacD
      have hdW : gN.comp dW = gD := factorEmbedding_comp gD gN hfacD
      have hdWs : K.Strong dW := strong_factorEmbedding gD gN hgD hgN hfacD
      obtain ⟨b, hb⟩ := hcovN x (Set.mem_union_right (Set.range gD) (Set.mem_singleton x))
      have hinclN : ∀ z0, ∃ n, gN n = incl z0 := by
        intro z0
        refine ⟨dW (fD z0), ?_⟩
        have h1 := congrFun (congrArg DFunLike.coe hdW) (fD z0)
        have h2 := congrFun (congrArg DFunLike.coe hcompD) z0
        exact h1.trans h2
      let fN := factorEmbedding incl gN hinclN
      have hfNs : K.Strong fN := strong_factorEmbedding incl gN hstrong hgN hinclN
      have hcompN : gN.comp fN = incl := factorEmbedding_comp incl gN hinclN
      have hface : (Language.Embedding.refl K.τ Nx.carrier).comp fN = dW.comp fD := by
        ext z0
        apply gN.injective
        simp only [Language.Embedding.comp_apply, Language.Embedding.refl_apply]
        have hleft := congrFun (congrArg DFunLike.coe hcompN) z0
        have hmid := congrFun (congrArg DFunLike.coe hdW) (fD z0)
        have hright := congrFun (congrArg DFunLike.coe hcompD) z0
        exact hleft.trans (hmid.trans hright).symm
      have hcovF : ∀ a ∈ F, ∃ c, gN c = a := by
        intro a ha
        obtain ⟨d, hd⟩ := hcovD a (Set.mem_union_right (Set.range incl) ha)
        exact hfacD d |>.imp fun _ hn => hn.trans hd
      have hhit : ∀ a ∈ F, ∀ c, gN c = a → ∃ d, dW d = c := by
        intro a ha c hc
        obtain ⟨d, hd⟩ := hcovD a (Set.mem_union_right (Set.range incl) ha)
        have hgd := congrFun (congrArg DFunLike.coe hdW) d
        simp only [Language.Embedding.comp_apply] at hgd
        exact ⟨d, gN.injective (hgd.trans (hd.trans hc.symm))⟩
      obtain ⟨d, hd⟩ := hFor Nx gN fN b hNmem hgN hfNs hcardN hcompN hb hcovF Nx
        (Language.Embedding.refl K.τ Nx.carrier) Dmod fD dW hNmem hDmem
        (K.strong_refl _ hNmem) hdWs hcardN hcardD hface hhit
      exact ⟨d, by
        have happ := congrFun (congrArg DFunLike.coe hdW) d
        simp only [Language.Embedding.comp_apply] at happ
        rw [hd] at happ
        exact (hb.symm.trans happ).symm⟩
    let φ : cl F → Dmod.carrier := fun z => Classical.choose (in_section z.2)
    have hinj : Injective φ := by
      intro z1 z2 hφ
      apply Subtype.ext
      have h1 := Classical.choose_spec (in_section z1.2)
      have h2 := Classical.choose_spec (in_section z2.2)
      rw [← h1, ← h2]
      exact congrArg (⇑gD) hφ
    have hmk : #Dmod.carrier = D.lam0 := by simpa [Model.card] using hcardD
    exact (mk_le_of_injective hinj).trans (le_of_eq hmk)
  refine ⟨finite_bound, ?_⟩
  intro F hFP
  by_cases hFin : F.Finite
  · exact (finite_bound F hFin hFP).trans (le_add_left le_rfl)
  · let S := {z // z ∈ F}
    have hInf : F.Infinite := hFin
    have : Infinite S := by
      rw [Set.infinite_coe_iff]
      exact hInf
    have hSinf : ℵ₀ ≤ #S := aleph0_le_mk S
    let fam (t : Finset S) : Set M.carrier := cl (Subtype.val '' (t : Set S))
    have hsub : cl F ⊆ ⋃ t : Finset S, fam t := by
      intro x hx
      have hx' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) F x := by
        simpa [cl, pointClosure] using hx
      obtain ⟨G, hGF, hGfin, hG⟩ := hx'.2
      have : Fintype G := hGfin.fintype
      let t : Finset S := (Finset.univ : Finset G).map
        ⟨fun z => ⟨z.1, hGF z.2⟩, fun a b h => by
          apply Subtype.ext
          simpa using congrArg (fun s : S => (s : M.carrier)) h⟩
      have himage : Subtype.val '' (t : Set S) = G := by
        ext z
        constructor
        · rintro ⟨s, hs, rfl⟩
          obtain ⟨g, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hs)
          exact g.2
        · intro hz
          let g : G := ⟨z, hz⟩
          refine ⟨⟨z, hGF hz⟩, ?_, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨g, Finset.mem_univ g, rfl⟩)
      have hxG : x ∈ cl G := by
        have hcl : InClosure (pointIndep D M incl) G x := ⟨G, subset_rfl, hGfin, hG⟩
        simpa [cl, pointClosure] using And.intro hx'.1 hcl
      have hxfam : x ∈ fam t := by simpa [fam, himage] using hxG
      exact Set.mem_iUnion.mpr ⟨t, hxfam⟩
    have hfam (t : Finset S) : #(fam t) ≤ D.lam0 := by
      have hFin' : (Subtype.val '' (t : Set S)).Finite := (t : Set S).toFinite.image _
      have hsubP : Subtype.val '' (t : Set S) ⊆ P := by
        intro z hz
        obtain ⟨s, -, rfl⟩ := hz
        exact hFP s.2
      exact finite_bound _ hFin' hsubP
    have hcover : #(⋃ t, fam t) ≤ #S * D.lam0 := by
      have hsum : #(⋃ t, fam t) ≤ sum fun t : Finset S => #(fam t) := mk_iUnion_le_sum_mk
      have hleSum : (sum fun t : Finset S => #(fam t)) ≤ sum fun _ : Finset S => D.lam0 :=
        sum_le_sum (fun t => #(fam t)) (fun _ => D.lam0) fun t => hfam t
      have hconst : sum (fun _ : Finset S => D.lam0) = #(Finset S) * D.lam0 := sum_const' _ _
      have hcard : #(Finset S) = #S := mk_finset_of_infinite S
      exact (hsum.trans hleSum).trans (le_of_eq (hconst.trans (by rw [hcard])))
    have hunion : #(cl F) ≤ #S * D.lam0 :=
      (mk_le_mk_of_subset hsub).trans hcover
    have hmul : #S * D.lam0 = max #S D.lam0 := mul_eq_max hSinf hinf0
    have hmax : max #S D.lam0 ≤ #S + D.lam0 := by
      refine max_le ?_ ?_
      · exact le_add_right le_rfl
      · exact le_add_left le_rfl
    have hFS : #S = #F := rfl
    exact (hunion.trans (le_of_eq hmul)).trans (hmax.trans_eq (by rw [hFS]))

end
end AEC
