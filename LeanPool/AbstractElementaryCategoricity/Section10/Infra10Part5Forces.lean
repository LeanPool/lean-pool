/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part4OmitToIndep
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5MaximalExtend

/-!
# Hole tip `infra_10_5_forces`

Theorem 10.5(1): finite closure is the set of points forced by `F`.
The nonempty maximal-extension case is `infra_10_5_maximal_extend`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private theorem forces_mono {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {F G : Set M.carrier} {x : M.carrier} (hFG : F ⊆ G)
    (h : Forces D M incl F x) : Forces D M incl G x := by
  intro N g f0 b hN hg hf0 hcard hcomp hb hcov W f Dmod d0 dW hW hDm hf hdW hcardW hcardD hface hhit
  exact h N g f0 b hN hg hf0 hcard hcomp hb (fun a ha => hcov a (hFG ha))
    W f Dmod d0 dW hW hDm hf hdW hcardW hcardD hface
    (fun a ha c hc => hhit a (hFG ha) c hc)

private theorem finiteIndependent_nil {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier) :
    FiniteIndependent D M incl [] := by
  refine ⟨List.nodup_nil, fun _ h => by simp at h, ?_⟩
  intro N f _ ys _ _ _ _ _ hys
  have hnil : ys = [] := List.map_eq_nil_iff.mp hys
  simpa [hnil] using D.empty N f

theorem finiteIndependent_singleton {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) : FiniteIndependent D M incl [x] := by
  refine ⟨List.nodup_singleton x, fun a ha => by simp at ha; simpa [ha] using hx, ?_⟩
  intro N f g ys hN hf hg _ hcomp hys
  have hlen : ys.length = 1 := by simpa using congrArg List.length hys
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hb : g b = x := by simpa using hys
  obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, _, hcomp0, hb0, hr0⟩ := hx
  have hreal : D.realizes M incl x := by
    have hiff := hD.map_strong N0 M f0 g0 [b0] hN0 hM hf0 hg0
    have hleft : D.productCopies N0 f0 [b0] := (D.singleton N0 f0 b0).mpr hr0
    have hright : D.productCopies M (g0.comp f0) [g0 b0] := hiff.mp hleft
    simpa [hcomp0, hb0, D.singleton] using hright
  have hiff := hD.map_strong N M f g [b] hN hM hf hg
  have hright : D.productCopies M (g.comp f) [g b] := by
    simpa [hcomp, hb, D.singleton] using hreal
  exact hiff.mpr hright

/-- A point of `P(M)` lies outside the image of `M₀`, so the empty set does not force it. -/
private theorem not_forces_empty {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (_hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) : ¬ Forces D M incl ∅ x := by
  intro hFor
  obtain ⟨N, f0, g, b, hN, hf0, hg, hcard, hcomp, hb, hr⟩ := hx
  have hb_out : ∀ d, f0 d ≠ b := by
    intro d hd
    have hiff := hD.map_strong D.M0 N (Language.Embedding.refl K.τ D.M0.carrier) f0 [d]
      D.inM0 hN (K.strong_refl _ D.inM0) hf0
    have hright : D.productCopies N (f0.comp (Language.Embedding.refl K.τ D.M0.carrier))
      [f0 d] := by
      simpa [hd, D.singleton] using hr
    have hleft : D.productCopies D.M0 (Language.Embedding.refl K.τ D.M0.carrier) [d] :=
      hiff.mpr (by simpa using hright)
    exact D.nonalgebraic d ((D.singleton _ _ d).mp (by simpa using hleft))
  have hcov : ∀ a ∈ (∅ : Set M.carrier), ∃ c, g c = a := fun _ h => by simp at h
  have hhit : ∀ a ∈ (∅ : Set M.carrier), ∀ c, g c = a →
      ∃ d, f0 d = (Language.Embedding.refl K.τ N.carrier) c := fun _ h => by simp at h
  have hface : (Language.Embedding.refl K.τ N.carrier).comp f0 =
      f0.comp (Language.Embedding.refl K.τ D.M0.carrier) := by
    ext a
    simp
  obtain ⟨d, hd⟩ := hFor N g f0 b hN hg hf0 hcard hcomp hb hcov N
    (Language.Embedding.refl K.τ N.carrier) D.M0 (Language.Embedding.refl K.τ D.M0.carrier) f0
    hN D.inM0 (K.strong_refl _ hN) hf0 hcard D.card_eq hface hhit
  exact hb_out d hd

private theorem pointIndep_empty {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier) :
    pointIndep D M incl (∅ : Set M.carrier) := by
  refine ⟨[], finiteIndependent_nil D M incl, ?_⟩
  intro z
  simp

/-- A finite set has an inclusion-maximal `pointIndep` subset. -/
theorem exists_maximal_independent {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (F : Set M.carrier) (hF : F.Finite) :
    ∃ S : Set M.carrier, MaximallyIndependent (pointIndep D M incl) F S := by
  classical
  let s := hF.toFinset
  have hs : (s : Set M.carrier) = F := hF.coe_toFinset
  have grow : ∀ n, ∀ t : Finset M.carrier, (s \ t).card = n → ↑t ⊆ (s : Set M.carrier) →
      pointIndep D M incl (↑t) →
      ∃ u : Finset M.carrier, t ⊆ u ∧ ↑u ⊆ (s : Set M.carrier) ∧
        pointIndep D M incl (↑u) ∧
        ∀ a ∈ s, ¬ IndependentlyExtends (pointIndep D M incl) a (↑u) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t hn hsub hI
      by_cases h : ∃ a ∈ s, IndependentlyExtends (pointIndep D M incl) a (↑t)
      · obtain ⟨a, ha, hext⟩ := h
        have hnotin : a ∉ t := by
          intro hat
          exact hext.1 (Finset.mem_coe.mpr hat)
        have hI' : pointIndep D M incl (↑(insert a t)) := by
          simpa [Finset.coe_insert] using hext.2
        have hsub' : ↑(insert a t) ⊆ (s : Set M.carrier) := by
          intro z hz
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
          rcases hz with rfl | hz
          · exact Finset.mem_coe.mpr ha
          · exact hsub hz
        have hlt : (s \ insert a t).card < n := by
          rw [← hn]
          refine Finset.card_lt_card ⟨?_, ?_⟩
          · intro z hz
            simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hz ⊢
            exact ⟨hz.1, hz.2.2⟩
          · intro hle
            have hmem : a ∈ s \ t := by simp [Finset.mem_sdiff, ha, hnotin]
            have hmem' := hle hmem
            simp [Finset.mem_sdiff, Finset.mem_insert] at hmem'
        have htin : ↑(insert a t) ⊆ (s : Set M.carrier) := hsub'
        obtain ⟨u, htu, hus, hIu, hmax⟩ := ih _ hlt (insert a t) rfl htin hI'
        exact ⟨u, (Finset.subset_insert a t).trans htu, hus, hIu, hmax⟩
      · exact ⟨t, fun _ ha => ha, hsub, hI, fun a ha hext => h ⟨a, ha, hext⟩⟩
  have h0 : pointIndep D M incl (↑(∅ : Finset M.carrier)) := by
    simpa using pointIndep_empty D M incl
  obtain ⟨u, -, hus, hIu, hmax⟩ := grow s.card ∅ (by simp) (by simp) h0
  refine ⟨↑u, ?_, hIu, ?_⟩
  · intro z hz
    exact hs ▸ hus hz
  · intro y hy
    have hy' : y ∈ s := Finset.mem_coe.mp (show y ∈ (s : Set M.carrier) from hs ▸ hy)
    exact hmax y hy'

theorem infra_10_5_forces (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    let P := {x | InPointSet D M incl x}
    let cl := pointClosure D M incl
    ∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P → (x ∈ cl F ↔ Forces D M incl F x) := by
  intro P cl F hFin hFP x hx
  constructor
  · intro hxcl
    have hcl : InClosure (pointIndep D M incl) F x := by
      have hxcl' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) F x := by
        simpa [cl, pointClosure] using hxcl
      exact hxcl'.2
    obtain ⟨F', hF'sub, _, hInf⟩ := hcl
    obtain ⟨S, hmax, hnot⟩ := hInf
    obtain ⟨ys, hI, hys⟩ := hmax.2.1
    have hSeq : S = {y | y ∈ ys} := by
      ext z
      change z ∈ S ↔ z ∈ ys
      exact hys z
    have hnot' : ¬ IndependentlyExtends (pointIndep D M incl) x {y | y ∈ ys} := by
      simpa [hSeq] using hnot
    have hxP : InPointSet D M incl x := by simpa [P] using hx
    have hForS : Forces D M incl {y | y ∈ ys} x :=
      Classical.not_not.mp
        ((infra_10_4_omit_to_indep K D hD M incl hM hstrong hcard ys x hI hxP).mt hnot')
    have hsub : {y | y ∈ ys} ⊆ F := by
      intro z hz
      exact hF'sub (hmax.1 ((hys z).mpr hz))
    exact forces_mono D M incl hsub hForS
  · intro hFor
    obtain ⟨S, hmax⟩ := exists_maximal_independent D M incl F hFin
    have hxP : InPointSet D M incl x := by simpa [P] using hx
    have hnot : ¬ IndependentlyExtends (pointIndep D M incl) x S := by
      intro hext
      by_cases hxF : x ∈ F
      · exact (hmax.2.2 x hxF) hext
      · by_cases hS0 : S = ∅
        · by_cases hFe : F.Nonempty
          · obtain ⟨y, hy⟩ := hFe
            have hyP : InPointSet D M incl y := hFP hy
            have hIy := finiteIndependent_singleton D hD M incl hM hyP
            have hyext : IndependentlyExtends (pointIndep D M incl) y ∅ := by
              refine ⟨by simp, [y], hIy, ?_⟩
              intro z
              simp [Set.mem_singleton_iff]
            exact (hmax.2.2 y hy) (by simpa [hS0] using hyext)
          · have hF0 : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hFe
            exact not_forces_empty D hD M incl hM hxP (by simpa [hF0] using hFor)
        · exact infra_10_5_maximal_extend K D hD M incl hM hstrong hcard hls0 F hFin hFP x hxP
            hFor S hmax hxF hS0 hext
    have hmem : x ∈ pointClosure D M incl F :=
      ⟨hxP, ⟨F, subset_rfl, hFin, ⟨S, hmax, hnot⟩⟩⟩
    simpa [cl] using hmem

end
end AEC
