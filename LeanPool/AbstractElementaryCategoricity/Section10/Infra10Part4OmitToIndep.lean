/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
# Hole tip `infra_10_4_omit_to_indep`

Lemma 10.4, left to right: a coupling that omits `x` yields an independent extension.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private noncomputable def preimageList {α β : Type u} (g : α → β) :
    (l : List β) → (∀ a ∈ l, ∃ c, g c = a) → List α
  | [], _ => []
  | a :: as, h =>
    Classical.choose (h a (List.mem_cons.mpr (Or.inl rfl))) ::
      preimageList g as (fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem preimageList_map {α β : Type u} (g : α → β) (l : List β)
    (h : ∀ a ∈ l, ∃ c, g c = a) : (preimageList g l h).map g = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [preimageList, ih, Classical.choose_spec (h a (List.mem_cons.mpr (Or.inl rfl)))]

/-- If `S` does not force `x`, the type of `x` over a model containing `S` is the free lift of
`p₀` (Proposition 10.2), hence `x` has product type with `S` over `M₀` (Proposition 6.12). -/
theorem infra_10_4_omit_to_indep (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (_hincl : K.Strong incl) (_hcard : D.lam0 ≤ Model.card M)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x)
    (hnot : ¬ Forces D M incl {y | y ∈ xs} x) :
    IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs} := by
  classical
  unfold Forces at hnot
  push Not at hnot
  obtain ⟨N, g, f0, b, hN, hg, hf0, hcardN, hcomp, hb, hcov, rest⟩ := hnot
  obtain ⟨W, f, Dmod, d0, dW, hW, hDm, hf, hdW, hcardW, hcardD, hface, hF, homit⟩ := rest
  have hxS : x ∉ {y | y ∈ xs} := by
    intro hxmem
    obtain ⟨d, hd⟩ := hF x hxmem b hb
    exact homit d hd
  have hrealM : D.realizes M incl x := by
    obtain ⟨N1, f1, g1, b1, hN1, hf1, hg1, _, hcomp1, hb1, hr1⟩ := hx
    have hiff := hD.map_strong N1 M f1 g1 [b1] hN1 hM hf1 hg1
    have hleft : D.productCopies N1 f1 [b1] := (D.singleton N1 f1 b1).mpr hr1
    have hright : D.productCopies M (g1.comp f1) [g1 b1] := hiff.mp hleft
    simpa [hcomp1, hb1, D.singleton] using hright
  have hrealb : D.realizes N f0 b := by
    have hiff := hD.map_strong N M f0 g [b] hN hM hf0 hg
    have hright : D.productCopies M (g.comp f0) [g b] := by
      simpa [hcomp, hb, D.singleton] using hrealM
    exact (D.singleton N f0 b).mp (hiff.mpr hright)
  -- Preimages of `xs` under `g`, then of their images under `dW`.
  have hcovxs : ∀ a ∈ xs, ∃ c, g c = a := fun a ha => hcov a ha
  let cs : List N.carrier := preimageList (⇑g) xs hcovxs
  have hcs : cs.map g = xs := preimageList_map (⇑g) xs hcovxs
  have hprodcs : D.productCopies N f0 cs :=
    hI.product N f0 g cs hN hf0 hg hcardN hcomp hcs
  have hd0 : K.Strong d0 := by
    have hcompS : K.Strong (f.comp f0) := K.strong_trans f0 f hf0 hf
    exact K.coherence d0 (f.comp f0) dW hcompS hdW hface.symm
  have hpreW : ∀ c ∈ cs, ∃ d, dW d = f c := by
    intro c hc
    have hga : g c ∈ xs := by
      have hcmap : g c ∈ cs.map g := List.mem_map.mpr ⟨c, hc, rfl⟩
      simpa [hcs] using hcmap
    exact hF (g c) hga c rfl
  have himg : ∀ b ∈ cs.map f, ∃ d, dW d = b := by
    intro b hb
    simp only [List.mem_map] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    exact hpreW c hc
  let ds : List Dmod.carrier := preimageList (⇑dW) (cs.map f) himg
  have hds : ds.map dW = cs.map f := preimageList_map (⇑dW) (cs.map f) himg
  have hprodds : D.productCopies Dmod d0 ds := by
    have hImg : D.productCopies W (f.comp f0) (cs.map f) :=
      (hD.map_strong N W f0 f cs hN hW hf0 hf).mp hprodcs
    have hiff := hD.map_strong Dmod W d0 dW ds hDm hW hd0 hdW
    have hright : D.productCopies W (dW.comp d0) (ds.map dW) := by
      simpa [hface, hds] using hImg
    exact hiff.mpr hright
  have hrealfb : D.realizes W (dW.comp d0) (f b) := by
    have hiff := hD.map_strong N W f0 f [b] hN hW hf0 hf
    have hleft : D.productCopies N f0 [b] := (D.singleton N f0 b).mpr hrealb
    simpa [hface, D.singleton] using hiff.mp hleft
  have hstep := hD.step Dmod W d0 dW ds (f b) hDm hW hd0 hdW hcardD hprodds hrealfb homit
  have hprodN : D.productCopies N f0 (cs ++ [b]) := by
    have hlist : ds.map dW ++ [f b] = (cs ++ [b]).map f := by
      simp [hds, List.map_append]
    have hWprod : D.productCopies W (f.comp f0) ((cs ++ [b]).map f) := by
      simpa [hface, hlist] using hstep
    exact (hD.map_strong N W f0 f (cs ++ [b]) hN hW hf0 hf).mpr hWprod
  have hprodM : D.productCopies M incl (xs ++ [x]) := by
    have hlist : (cs ++ [b]).map g = xs ++ [x] := by
      simp [List.map_append, hcs, hb]
    have hiff := hD.map_strong N M f0 g (cs ++ [b]) hN hM hf0 hg
    have h := hiff.mp hprodN
    rw [hcomp, hlist] at h
    exact h
  refine ⟨hxS, xs ++ [x], ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · exact List.Nodup.append hI.nodup (List.nodup_singleton x) (by
        intro a ha hmem
        simp only [List.mem_singleton] at hmem
        exact hxS (hmem ▸ ha))
    · intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hI.inP a ha
      · exact hx
    · intro N2 f2 g2 ys hN2 hf2 hg2 hcard2 hcomp2 hys
      have hiff := hD.map_strong N2 M f2 g2 ys hN2 hM hf2 hg2
      exact hiff.mpr (by simpa [hcomp2, hys] using hprodM)
  · intro z
    simp only [Set.mem_insert_iff, List.mem_append, List.mem_singleton]
    tauto

end
end AEC
