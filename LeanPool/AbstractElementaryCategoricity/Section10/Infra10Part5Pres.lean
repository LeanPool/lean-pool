/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7Image
public import LeanPool.AbstractElementaryCategoricity.Section2.FiniteHull
public import LeanPool.AbstractElementaryCategoricity.Section4.StableDiagramConstruction

/-!
Strong embeddings over `M₀` preserve and reflect finite closure, because they preserve and
reflect finite independence.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private noncomputable def pullList {α β : Type u} (g : α → β) :
    (l : List β) → (∀ a ∈ l, ∃ c, g c = a) → List α
  | [], _ => []
  | a :: as, h =>
    Classical.choose (h a (List.mem_cons.mpr (Or.inl rfl))) ::
      pullList g as (fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem pullList_map {α β : Type u} (g : α → β) (l : List β)
    (h : ∀ a ∈ l, ∃ c, g c = a) : (pullList g l h).map g = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [pullList, ih, Classical.choose_spec (h a (List.mem_cons.mpr (Or.inl rfl)))]

private theorem realizes_of_point {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) : D.realizes M incl x := by
  obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, _, hcomp0, hb0, hr0⟩ := hx
  have hiff := hD.map_strong N0 M f0 g0 [b0] hN0 hM hf0 hg0
  have hleft : D.productCopies N0 f0 [b0] := (D.singleton N0 f0 b0).mpr hr0
  have hright : D.productCopies M (g0.comp f0) [g0 b0] := hiff.mp hleft
  simpa [hcomp0, hb0, D.singleton] using hright

theorem point_of_image (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M M' : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier)
    (hM : K.Mem M) (hM' : K.Mem M') (hstrong : K.Strong incl) (hf : K.Strong f)
    (hcomp : f.comp incl = incl') (hcard : D.lam0 ≤ Model.card M) (hls0 : ls K ≤ D.lam0)
    {a : M.carrier} (ha : InPointSet D M' incl' (f a)) : InPointSet D M incl a := by
  classical
  have hreal : D.realizes M' incl' (f a) := realizes_of_point D hD M' incl' hM' ha
  have hinf : ℵ₀ ≤ D.lam0 := (isLSBound_ls K).1.trans hls0
  let covered : Set M.carrier := Set.range (⇑incl) ∪ {a}
  have hrange : #(Set.range (⇑incl)) ≤ D.lam0 := by
    calc
      #(Set.range (⇑incl)) ≤ #(D.M0.carrier) := Cardinal.mk_range_le
      _ = Model.card D.M0 := by simp [Model.card]
      _ = D.lam0 := D.card_eq
  have hcovle : #covered ≤ D.lam0 := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    refine Cardinal.add_le_of_le hinf hrange ?_
    exact (le_of_lt (Set.Finite.mk_lt_aleph0 (Set.finite_singleton a))).trans hinf
  obtain ⟨H, i, hH, hi, hcardH, hcover⟩ :=
    exists_strong_hull_exact_card K D.lam0 hls0 hinf M hM hcard covered hcovle
  have himg : ∀ d, ∃ b, i b = incl d := fun d => hcover (incl d) (Or.inl ⟨d, rfl⟩)
  let fH := factorEmbedding (L := K.τ) incl i himg
  have hfHcomp : i.comp fH = incl := factorEmbedding_comp (L := K.τ) incl i himg
  have hfH : K.Strong fH := K.coherence fH incl i hstrong hi hfHcomp
  obtain ⟨b, hb⟩ := hcover a (Or.inr rfl)
  have hiffH := hD.map_strong H M fH i [b] hH hM hfH hi
  have hiffM := hD.map_strong M M' incl f [a] hM hM' hstrong hf
  have hprodM : D.productCopies M incl [a] := by
    have hprod' : D.productCopies M' (f.comp incl) [f a] := by
      simpa [hcomp, D.singleton] using hreal
    exact hiffM.mpr hprod'
  have hprodH : D.productCopies H fH [b] :=
    hiffH.mpr (by simpa [hfHcomp, hb, D.singleton] using hprodM)
  exact ⟨H, fH, i, b, hH, hfH, hi, hcardH, hfHcomp, hb,
    (D.singleton H fH b).mp (by simpa [D.singleton] using hprodH)⟩

private theorem indep_reflect (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (_hD : D.ProductAxioms)
    (M M' : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier)
    (_hM : K.Mem M) (_hM' : K.Mem M') (hf : K.Strong f) (hcomp : f.comp incl = incl')
    (F : List M.carrier) (hpts : ∀ a ∈ F, InPointSet D M incl a)
    (hI : FiniteIndependent D M' incl' (F.map f)) : FiniteIndependent D M incl F := by
  refine ⟨(List.nodup_map_iff f.injective).mp hI.nodup, hpts, ?_⟩
  intro N f0 g ys hN hf0 hg hcardN hface hmap
  have hg' : K.Strong (f.comp g) := K.strong_trans g f hg hf
  have hface' : (f.comp g).comp f0 = incl' := by
    rw [show (f.comp g).comp f0 = f.comp (g.comp f0) from rfl, hface, hcomp]
  have hmap' : ys.map (f.comp g) = F.map f := by
    calc
      ys.map (f.comp g) = (ys.map g).map f := by simp [List.map_map, Function.comp]
      _ = F.map f := by simp [hmap]
  exact hI.product N f0 (f.comp g) ys hN hf0 hg' hcardN hface' hmap'

theorem point_image (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (_hD : D.ProductAxioms)
    (M M' : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier)
    (_hM : K.Mem M) (_hM' : K.Mem M') (_hstrong : K.Strong incl) (hf : K.Strong f)
    (hcomp : f.comp incl = incl')
    {a : M.carrier} (ha : InPointSet D M incl a) : InPointSet D M' incl' (f a) := by
  obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, hcard0, hcomp0, hb0, hr0⟩ := ha
  refine ⟨N0, f0, f.comp g0, b0, hN0, hf0, K.strong_trans g0 f hg0 hf, hcard0, ?_, ?_, hr0⟩
  · rw [show (f.comp g0).comp f0 = f.comp (g0.comp f0) from rfl, hcomp0, hcomp]
  · simp [hb0]

theorem pointIndep_map_iff (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M M' : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier)
    (hM : K.Mem M) (hM' : K.Mem M') (hstrong : K.Strong incl) (hf : K.Strong f)
    (hcomp : f.comp incl = incl') (hcard : D.lam0 ≤ Model.card M) (hls0 : ls K ≤ D.lam0)
    (S : Set M.carrier) :
    pointIndep D M incl S ↔ pointIndep D M' incl' (f '' S) := by
  classical
  constructor
  · intro hS
    obtain ⟨ys, hI, hys⟩ := hS
    refine ⟨ys.map f, ?_, ?_⟩
    · simpa [hcomp] using
        infra_10_7_image K D hD M M' incl f hM hM' hstrong hf hcard hls0 ys hI
    · intro z
      constructor
      · intro hz
        obtain ⟨a, ha, rfl⟩ := hz
        exact List.mem_map.mpr ⟨a, (hys a).mp ha, rfl⟩
      · intro hz
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
        exact ⟨a, (hys a).mpr ha, rfl⟩
  · intro hImg
    obtain ⟨zs, hI, hzs⟩ := hImg
    have hpre : ∀ z ∈ zs, ∃ a, f a = z := by
      intro z hz
      have hzS : z ∈ f '' S := (hzs z).mpr hz
      obtain ⟨a, _, rfl⟩ := hzS
      exact ⟨a, rfl⟩
    let ys := pullList (⇑f) zs hpre
    have hys : ys.map f = zs := pullList_map (⇑f) zs hpre
    have hpts : ∀ a ∈ ys, InPointSet D M incl a := by
      intro a ha
      have hfa : f a ∈ zs := by
        have : f a ∈ ys.map f := List.mem_map.mpr ⟨a, ha, rfl⟩
        simpa [hys] using this
      exact point_of_image K D hD M M' incl incl' f hM hM' hstrong hf hcomp hcard hls0
        (hI.inP (f a) hfa)
    have hIy : FiniteIndependent D M incl ys :=
      indep_reflect K D hD M M' incl incl' f hM hM' hf hcomp ys hpts (by simpa [hys] using hI)
    have hset : ∀ z, z ∈ S ↔ z ∈ ys := by
      intro z
      constructor
      · intro hz
        have hfz : f z ∈ zs := (hzs (f z)).mp ⟨z, hz, rfl⟩
        have hfz' : f z ∈ ys.map f := by simpa [hys] using hfz
        obtain ⟨a, ha, hfa⟩ := List.mem_map.mp hfz'
        exact f.injective hfa ▸ ha
      · intro hz
        have hfz : f z ∈ zs := by
          have : f z ∈ ys.map f := List.mem_map.mpr ⟨z, hz, rfl⟩
          simpa [hys] using this
        obtain ⟨a, ha, hfa⟩ := (hzs (f z)).mpr hfz
        exact f.injective hfa ▸ ha
    refine ⟨ys, hIy, ?_⟩
    intro z
    exact hset z

private theorem inclosure_reflect {α β : Type u} (f : α → β) (hf : Function.Injective f)
    {indepA : Set α → Prop} {indepB : Set β → Prop}
    (hpres : ∀ S : Set α, indepA S ↔ indepB (f '' S)) {F : Set α} {x : α}
    (hx : InClosure indepB (f '' F) (f x)) : InClosure indepA F x := by
  obtain ⟨G, hGF, hGfin, hG⟩ := hx
  let F0 : Set α := {a | a ∈ F ∧ f a ∈ G}
  have hGF0 : G = f '' F0 := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, haF, rfl⟩ := hGF hz
      exact ⟨a, ⟨haF, hz⟩, rfl⟩
    · intro hz
      obtain ⟨a, ha, rfl⟩ := hz
      exact ha.2
  have hF0fin : F0.Finite :=
    Set.Finite.of_finite_image (by simpa [hGF0] using hGfin)
      (Set.injOn_of_injective hf)
  obtain ⟨T, hT, hnot⟩ := hG
  let S0 : Set α := {a | a ∈ F0 ∧ f a ∈ T}
  have hTS : T = f '' S0 := by
    ext z
    constructor
    · intro hz
      have hzG : z ∈ G := hT.1 hz
      obtain ⟨a, ha, rfl⟩ := ((Set.ext_iff.mp hGF0) z).mp hzG
      exact ⟨a, ⟨ha, hz⟩, rfl⟩
    · intro hz
      obtain ⟨a, ha, rfl⟩ := hz
      exact ha.2
  have hmax : MaximallyIndependent indepA F0 S0 := by
    have hmax' : MaximallyIndependent indepB (f '' F0) (f '' S0) := by
      simpa [hGF0, hTS] using hT
    exact (MaximallyIndependent.image f hf hpres).mpr hmax'
  have hnot' : ¬ IndependentlyExtends indepA x S0 := by
    have hnotImg : ¬ IndependentlyExtends indepB (f x) (f '' S0) := by
      simpa [hTS] using hnot
    exact (IndependentlyExtends.image f hf hpres).not.mpr hnotImg
  exact ⟨F0, fun a ha => ha.1, hF0fin, ⟨S0, hmax, hnot'⟩⟩

theorem infra_10_5_pres (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    ∀ (M' : Model K.τ) (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
        (f : Language.Embedding K.τ M.carrier M'.carrier),
        K.Mem M' → K.Strong incl' → K.Strong f → f.comp incl = incl' →
        ∀ F : Set M.carrier, F.Finite → F ⊆ {x | InPointSet D M incl x} →
          ∀ x, x ∈ {x | InPointSet D M incl x} →
            (x ∈ pointClosure D M incl F ↔ f x ∈ pointClosure D M' incl' (f '' F)) := by
  intro M' incl' f hM' hstrong' hf hcomp F hFin hFP x hx
  have hpres : ∀ S : Set M.carrier,
      pointIndep D M incl S ↔ pointIndep D M' incl' (f '' S) :=
    fun S => pointIndep_map_iff K D hD M M' incl incl' f hM hM' hstrong hf hcomp hcard hls0 S
  constructor
  · intro hxcl
    have hxpair : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) F x := by
      simpa [pointClosure] using hxcl
    refine ?_
    have hx' : InPointSet D M' incl' (f x) :=
      point_image K D hD M M' incl incl' f hM hM' hstrong hf hcomp hxpair.1
    have hcl' : InClosure (pointIndep D M' incl') (f '' F) (f x) :=
      InClosure.image (⇑f) f.injective hpres hxpair.2
    simpa [pointClosure] using And.intro hx' hcl'
  · intro hxcl
    have hxpair : InPointSet D M' incl' (f x) ∧
        InClosure (pointIndep D M' incl') (f '' F) (f x) := by
      simpa [pointClosure] using hxcl
    have hxP : InPointSet D M incl x := by simpa using hx
    have hcl : InClosure (pointIndep D M incl) F x :=
      inclosure_reflect (⇑f) f.injective hpres hxpair.2
    simpa [pointClosure] using And.intro hxP hcl

end
end AEC
