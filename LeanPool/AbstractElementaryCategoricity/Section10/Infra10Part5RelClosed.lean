/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Forces
public import LeanPool.AbstractElementaryCategoricity.Section2.FiniteHull
public import LeanPool.AbstractElementaryCategoricity.Section4.StableDiagramConstruction

/-!
`P(A)` is relatively closed in `P(M)`: a point of `M` in the closure of the image of `P(A)`
already lies in that image.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private theorem closure_mono {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {A B : Set M.carrier} (hAB : A ⊆ B) :
    pointClosure D M incl A ⊆ pointClosure D M incl B := by
  intro x hx
  have hx' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) A x := by
    simpa [pointClosure] using hx
  simpa [pointClosure] using And.intro hx'.1 (InClosure.mono hAB hx'.2)

private theorem closure_iff_forces (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    ∀ G : Set M.carrier, G.Finite → G ⊆ {z | InPointSet D M incl z} →
      ∀ z, InPointSet D M incl z →
        (z ∈ pointClosure D M incl G ↔ Forces D M incl G z) := by
  simpa using infra_10_5_forces K D hD M incl hM hstrong hcard hls0

private theorem realizes_of_point {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) : D.realizes M incl x := by
  obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, _, hcomp0, hb0, hr0⟩ := hx
  have hiff := hD.map_strong N0 M f0 g0 [b0] hN0 hM hf0 hg0
  have hleft : D.productCopies N0 f0 [b0] := (D.singleton N0 f0 b0).mpr hr0
  have hright : D.productCopies M (g0.comp f0) [g0 b0] := hiff.mp hleft
  simpa [hcomp0, hb0, D.singleton] using hright

theorem infra_10_5_rel_closed (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0)
    (A : Model K.τ) (fA : Language.Embedding K.τ D.M0.carrier A.carrier)
    (g : Language.Embedding K.τ A.carrier M.carrier)
    (hA : K.Mem A) (hfA : K.Strong fA) (hg : K.Strong g) (hcomp : g.comp fA = incl)
    (hAcard : D.lam0 ≤ Model.card A) {x : M.carrier}
    (hx : x ∈ pointClosure D M incl (g '' {a | InPointSet D A fA a})) :
    ∃ a, InPointSet D A fA a ∧ g a = x := by
  classical
  have hinf : ℵ₀ ≤ D.lam0 := (isLSBound_ls K).1.trans hls0
  have hxpair : InPointSet D M incl x ∧
      InClosure (pointIndep D M incl) (g '' {a | InPointSet D A fA a}) x := by
    simpa [pointClosure] using hx
  obtain ⟨H, hHsub, hHfin, hInf⟩ := hxpair.2
  let s := hHfin.toFinset
  have hs : (s : Set M.carrier) = H := hHfin.coe_toFinset
  have hpre : ∀ z : s, ∃ a, InPointSet D A fA a ∧ g a = (z : M.carrier) := by
    intro z
    have hz : (z : M.carrier) ∈ g '' {a | InPointSet D A fA a} := hHsub (hs ▸ (z.2))
    obtain ⟨a, ha, hga⟩ := hz
    exact ⟨a, ha, hga⟩
  choose pre hpreP hpreG using hpre
  let Fset : Set A.carrier := Set.range pre
  have hFfin : Fset.Finite := Set.finite_range pre
  have hHimg : H ⊆ g '' Fset := by
    intro z hz
    have hz' : z ∈ (s : Set M.carrier) := by simpa [hs] using hz
    let zt : s := ⟨z, Finset.mem_coe.mp hz'⟩
    refine ⟨pre zt, ⟨zt, rfl⟩, ?_⟩
    simpa using hpreG zt
  let base : Set A.carrier := Set.range (⇑fA) ∪ Fset
  have hbase : #base ≤ D.lam0 := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    refine Cardinal.add_le_of_le hinf ?_ ?_
    · calc
        #(Set.range (⇑fA)) ≤ #(D.M0.carrier) := Cardinal.mk_range_le
        _ = Model.card D.M0 := by simp [Model.card]
        _ = D.lam0 := D.card_eq
    · exact (le_of_lt (Set.Finite.lt_aleph0 hFfin)).trans hinf
  obtain ⟨D0, iA, hD0, hiA, hcardD0, hcovA⟩ :=
    exists_strong_hull_exact_card K D.lam0 hls0 hinf A hA hAcard base hbase
  have himgA : ∀ a, ∃ b, iA b = fA a := fun a => hcovA (fA a) (Or.inl ⟨a, rfl⟩)
  let fD := factorEmbedding (L := K.τ) fA iA himgA
  have hfDcomp : iA.comp fD = fA := factorEmbedding_comp (L := K.τ) fA iA himgA
  have hfD : K.Strong fD := K.coherence fD fA iA hfA hiA hfDcomp
  have hMcard : D.lam0 ≤ Model.card M := hAcard.trans (by
    simpa [Model.card] using (Cardinal.mk_le_of_injective g.injective))
  let pictured : Set M.carrier := g '' Set.range iA ∪ {x}
  have hpic : #pictured ≤ D.lam0 := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    refine Cardinal.add_le_of_le hinf ?_ ?_
    · calc
        #(g '' Set.range iA) ≤ #(D0.carrier) := (Cardinal.mk_image_le).trans Cardinal.mk_range_le
        _ = Model.card D0 := by simp [Model.card]
        _ = D.lam0 := hcardD0
    · have : #({x} : Set M.carrier) ≤ ℵ₀ := le_of_lt (Set.Finite.lt_aleph0 (Set.finite_singleton x))
      exact this.trans hinf
  obtain ⟨E, e, hE, he, hcardE, hcovE⟩ :=
    exists_strong_hull_exact_card K D.lam0 hls0 hinf M hM hMcard pictured hpic
  have himgE : ∀ a, ∃ b, e b = (g.comp iA) a := fun a =>
    hcovE (g (iA a)) (Or.inl ⟨iA a, ⟨a, rfl⟩, rfl⟩)
  let k := factorEmbedding (L := K.τ) (g.comp iA) e himgE
  have hkcomp : e.comp k = g.comp iA := factorEmbedding_comp (L := K.τ) (g.comp iA) e himgE
  have hgiA : K.Strong (g.comp iA) := K.strong_trans iA g hiA hg
  have hk : K.Strong k := K.coherence k (g.comp iA) e hgiA he hkcomp
  let fE := k.comp fD
  have hfE : K.Strong fE := K.strong_trans fD k hfD hk
  have hface : e.comp fE = incl := by
    ext a
    change (e.comp k) (fD a) = incl a
    rw [hkcomp]
    have h1 : iA (fD a) = fA a := congrFun (congrArg DFunLike.coe hfDcomp) a
    have h2 : g (fA a) = incl a := congrFun (congrArg DFunLike.coe hcomp) a
    change g (iA (fD a)) = incl a
    rw [h1, h2]
  have hxE : ∃ b, e b = x := hcovE x (Or.inr rfl)
  obtain ⟨b, hb⟩ := hxE
  have hGP : g '' Fset ⊆ {z | InPointSet D M incl z} := by
    intro z hz
    obtain ⟨a, ⟨zt, rfl⟩, rfl⟩ := hz
    obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, hcard0, hcomp0, hb0, hr0⟩ := hpreP zt
    refine ⟨N0, f0, g.comp g0, b0, hN0, hf0, K.strong_trans g0 g hg0 hg, hcard0, ?_, ?_, hr0⟩
    · rw [show (g.comp g0).comp f0 = g.comp (g0.comp f0) from rfl, hcomp0, hcomp]
    · simp [hb0, hpreG]
  have hGfin : (g '' Fset).Finite := hFfin.image g
  have hxclG : x ∈ pointClosure D M incl (g '' Fset) := by
    have hxH : x ∈ pointClosure D M incl H := by
      simpa [pointClosure] using And.intro hxpair.1 ⟨H, Set.Subset.rfl, hHfin, hInf⟩
    exact closure_mono D M incl hHimg hxH
  have hFor : Forces D M incl (g '' Fset) x :=
    (closure_iff_forces K D hD M incl hM hstrong hcard hls0 (g '' Fset) hGfin hGP x hxpair.1).mp
      hxclG
  have hFin : Fset ⊆ Set.range iA := fun a ha => hcovA a (Or.inr ha)
  have hhit : ∀ a ∈ g '' Fset, ∀ c, e c = a → ∃ d, k d = c := by
    intro a ha c hc
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨d0, hd0⟩ := hFin hp
    have heq : e (k d0) = e c := by
      rw [hc]
      have hk0 : e (k d0) = g (iA d0) := congrFun (congrArg DFunLike.coe hkcomp) d0
      simpa [hd0] using hk0
    exact ⟨d0, e.injective heq⟩
  have hcovG : ∀ a ∈ g '' Fset, ∃ c, e c = a := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨d0, hd0⟩ := hFin hp
    refine ⟨k d0, ?_⟩
    simpa [hd0] using congrFun (congrArg DFunLike.coe hkcomp) d0
  have hface2 : (Language.Embedding.refl K.τ E.carrier).comp fE = k.comp fD := by
    ext a
    simp [fE]
  obtain ⟨d, hd⟩ := hFor E e fE b hE he hfE hcardE hface hb hcovG E
    (Language.Embedding.refl K.τ E.carrier) D0 fD k hE hD0 (K.strong_refl _ hE) hk
    hcardE hcardD0 hface2 hhit
  have hrealE : D.realizes E fE (k d) := by
    have hiff := hD.map_strong E M fE e [k d] hE hM hfE he
    have hright : D.productCopies M (e.comp fE) [e (k d)] := by
      have hxreal := realizes_of_point D hD M incl hM hxpair.1
      have hb' : e (k d) = x := by rw [hd]; exact hb
      simpa [hface, hb', D.singleton] using hxreal
    have hleft : D.productCopies E fE [k d] := hiff.mpr hright
    simpa [D.singleton] using hleft
  have hrealD : D.realizes D0 fD d := by
    have hiff := hD.map_strong D0 E fD k [d] hD0 hE hfD hk
    have hright : D.productCopies E (k.comp fD) [k d] := by
      simpa [D.singleton] using hrealE
    have hleft : D.productCopies D0 fD [d] := hiff.mpr hright
    simpa [D.singleton] using hleft
  refine ⟨iA d, ?_, ?_⟩
  · exact ⟨D0, fD, iA, d, hD0, hfD, hiA, hcardD0, hfDcomp, rfl, hrealD⟩
  · have hgx : g (iA d) = e (k d) := by
      rw [show g (iA d) = (g.comp iA) d from rfl, show e (k d) = (e.comp k) d from rfl]
      exact (congrFun (congrArg DFunLike.coe hkcomp) d).symm
    rw [hgx, hd]
    simpa using hb

end
end AEC
