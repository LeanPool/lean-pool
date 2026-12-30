/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the actual homogeneous sample with an order copy of H.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A well-order embeds into any well-order of strictly larger cardinality.
interpretation (aec.tex 3377 "a horizontal index set containing an order copy of H"): the sample
index from `Hulls83G.hcW` is a well-order, taken larger than `#H`. -/
theorem infra_83_bm_ordinal_embed {I J : Type u} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder J] [WellFoundedLT J] (h : #I < #J) : Nonempty (I ↪o J) := by
  have hty : @Ordinal.type I (· < ·) _ < @Ordinal.type J (· < ·) _ := by
    refine lt_of_not_ge fun hle => ?_
    have hc := Ordinal.card_le_card hle
    simp only [Ordinal.card_type] at hc
    exact lt_irrefl _ (h.trans_le hc)
  obtain ⟨f⟩ := (Ordinal.type_le_iff' (r := (· < ·)) (s := (· < ·))).mp hty.le
  exact ⟨OrderEmbedding.ofStrictMono f fun a b hab => f.map_rel_iff.mpr hab⟩

/-- English (Lemma 8.3 proof, aec.tex 3377-3379): "Take an actual sample homogeneous at these
  arities,
with a horizontal index set containing an order copy of H. ... Choose the sample with order
saturation above λ." For every finite arity `N` and demand `κ` an admissible sample homogeneous
through `N` with saturation at least `κ` and an order embedding of `H` into its index order, so
that formulas over at most `N` indices of `H` transfer (`EvalCol83G.evaluates`, `Hulls83G.hcW`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): first piece of
`infra_83_ba_match_general`.
interpretation: aec.tex 3379 "Choose the sample with order saturation above λ" is the sample's
chart saturation `SL.sat`, already part of `Hulls83G.hcW`. -/
theorem infra_83_bm_sample_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (A : EvalCol83G SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) (N : ℕ)
    (κ : Cardinal.{u}) : Nonempty (BMSample83 A I hI N κ) := by
  let κ' : Cardinal.{u} := max κ (Order.succ #I)
  obtain ⟨Sm, hD, hbig, hwf, hhom⟩ := Hc.hcW N κ'
  have : WellFoundedLT Sm.α := hwf
  obtain ⟨M, inst, ⟨hAdm, hsz⟩, base, hinj, hcol⟩ := hD
  have hIα : #I < #Sm.α := (Order.lt_succ #I).trans_le ((le_max_right κ _).trans hbig)
  obtain ⟨φe⟩ := infra_83_bm_ordinal_embed hIα
  have transfer : ∀ (s : Finset I), s.Nonempty → s.card ≤ N →
      ∀ ψ : SL.L.Formula ({a // a ∈ s} × Fin SL.r),
        @Language.Formula.Realize SL.L _ (A.lstr I hI) _ ψ (fun p => A.seq I hI p.1.val p.2) ↔
          @Language.Formula.Realize SL.L _ inst _ ψ (fun p => base (φe p.1.val) p.2) := by
    intro s hs hcard ψ
    let : SL.L.Structure (A.EH I hI) := A.lstr I hI
    let : SL.L.Structure M := inst
    have hm0 : 0 < s.card := Finset.card_pos.mpr hs
    have hs' : (s.map φe.toEmbedding).card = s.card := Finset.card_map _
    have hpos (a : I) (ha : a ∈ s) :
        s.orderEmbOfFin rfl ((s.orderIsoOfFin rfl).symm ⟨a, ha⟩) = a := by
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨a, ha⟩)
    let g : ({a // a ∈ s} × Fin SL.r) → Fin s.card × Fin SL.r :=
      Prod.map (⇑(s.orderIsoOfFin rfl).symm) id
    let φψ : SL.L.Formula (Fin s.card × Fin SL.r) := ψ.relabel g
    have hcompL : (fun p : {a // a ∈ s} × Fin SL.r => A.seq I hI p.1.val p.2) =
        Hull83.bundleOf (A.seq I hI) s rfl ∘ g := by
      funext p
      rcases p with ⟨⟨a, ha⟩, j⟩
      change A.seq I hI a j =
        Hull83.bundleOf (A.seq I hI) s rfl ((s.orderIsoOfFin rfl).symm ⟨a, ha⟩, j)
      unfold Hull83.bundleOf
      rw [hpos a ha]
    have hcompR : (fun p : {a // a ∈ s} × Fin SL.r => base (φe p.1.val) p.2) =
        Hull83.bundleOf base (s.map φe.toEmbedding) hs' ∘ g := by
      funext p
      rcases p with ⟨⟨a, ha⟩, j⟩
      have hmap := Hull83.orderEmbOfFin_map φe s rfl hs'
      change base (φe a) j = Hull83.bundleOf base (s.map φe.toEmbedding) hs'
        ((s.orderIsoOfFin rfl).symm ⟨a, ha⟩, j)
      unfold Hull83.bundleOf
      rw [hmap, RelEmbedding.trans_apply, hpos a ha]
    have hL :=
      (@Language.Formula.realize_relabel SL.L _ (A.lstr I hI) _ _ ψ g
        (Hull83.bundleOf (A.seq I hI) s rfl)).symm
    have hR :=
      (@Language.Formula.realize_relabel SL.L _ inst _ _ ψ g
        (Hull83.bundleOf base (s.map φe.toEmbedding) hs')).symm
    have htpR : Hull83.tpCode (L := SL.L)
        (Hull83.bundleOf base (s.map φe.toEmbedding) hs') = Hc.c s.card hm0 := by
      rw [← hcol s.card (s.map φe.toEmbedding) hs', hhom s.card hm0 hcard _ hs']
    have hφ : φψ.Realize (Hull83.bundleOf (A.seq I hI) s rfl) ↔
        φψ.Realize (Hull83.bundleOf base (s.map φe.toEmbedding) hs') := by
      have heq := (A.evaluates I hI s.card hm0 s rfl).trans htpR.symm
      have hmem := Set.ext_iff.mp heq φψ
      unfold Hull83.tpCode at hmem
      rwa [Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hmem
    rw [hcompL, hcompR, hL, hR, hφ]
  exact ⟨{
    M := M
    str := inst
    α := Sm.α
    lo := inferInstance
    base := base
    φ := φe
    adm := hAdm
    hsat := (le_max_left κ (Order.succ #I)).trans (hbig.trans hsz)
    hinj := hinj
    transfer := transfer
  }⟩

end
end AEC
