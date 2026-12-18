/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112Bounded

/-!
- result: Claim 11.12, second assertion, in `G_L`: the successor step
- source: source/openai-tex/build/sections/11-geometric-systems.tex:802-804
- step: "include its entries successively by this finite construction, with the preceding
  subextension as base"
- The finite assertion (`FiniteRankCost`) applied to the arrow `U → Y` of the current stage and the
  next entry; the two subextensions compose.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The successor step of the bounded construction, from the finite assertion. -/
theorem infra_11_12_bd_succ (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfin : FiniteRankCost K S W Gd T hT) : BoundedSuccStep K S W Gd T hT := by
  intro μ hμ X Y sf hsf f hfa a t y
  obtain ⟨U', sg', hsg', sh', hsh', g', h', extra', hsub', hcov, hfinp⟩ :=
    hfin μ hμ a.U Y a.sh a.hsh a.h a.sub.2.2.1 (ι := PUnit.{u + 1})
      (fun _ => (⟨t, y⟩ : Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier))
      (Cardinal.lt_aleph0_of_finite _)
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hsub'
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := a.sub
  have hsub : GLSubextension K S W Gd sf (SystemArrow.comp a.sg sg') sh' f (a.g.compArrow g') h'
      (fun s hs => g'.onVertex s '' a.extra s hs ∪ extra' s hs) := by
    refine ⟨?_, ?_, hc3, ?_, ?_, ?_⟩
    · calc SystemArrow.comp (SystemArrow.comp a.sg sg') sh'
          = SystemArrow.comp a.sg (SystemArrow.comp sg' sh') := SystemArrow.ext (fun v => rfl)
        _ = SystemArrow.comp a.sg a.sh := by rw [hc1]
        _ = sf := ha1
    · intro v
      obtain ⟨e1, h1⟩ := ha2 v
      obtain ⟨e2, h2⟩ := hc2 v
      refine ⟨e1.trans e2, fun x => ?_⟩
      change (Gd.F U').carrier v (sg'.onVertex v (a.sg.onVertex v x)) = _
      rw [h2, h1, GeometricArrow.onVertex_castCarrier, castCarrier_trans,
        GeometricArrow.compArrow_onVertex]
      rfl
    · intro t
      rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_assoc, ha4 t, hc4 t]
    · intro t
      rw [GeometricArrow.compArrow_onVertex, ← Language.Embedding.comp_assoc, hc5 t, ha5 t]
    · intro s hs
      obtain ⟨d1, u1⟩ := ha6 s hs
      obtain ⟨d2, u2⟩ := hc6 s hs
      have himg : (a.g.compArrow g').onVertex s '' (Gd.G X).piece s hs =
          g'.onVertex s '' (a.g.onVertex s '' (Gd.G X).piece s hs) := by
        rw [GeometricArrow.compArrow_onVertex, ← Set.image_comp]
        rfl
      rw [himg]
      refine ⟨Disjoint.union_right ?_ ?_, ?_⟩
      · exact (Set.disjoint_image_iff (g'.onVertex s).injective).mpr d1
      · exact d2.mono_left (Set.image_mono (u1 ▸ Set.subset_union_left))
      · rw [← Set.union_assoc, ← Set.image_union, u1, u2]
  refine ⟨⟨U', SystemArrow.comp a.sg sg', W.comp _ _ a.hsg hsg', sh', hsh', a.g.compArrow g', h',
    fun s hs => g'.onVertex s '' a.extra s hs ∪ extra' s hs, hsub⟩, g', hc5,
    fun s hs => Set.subset_union_left, fun s hs => ?_, ?_⟩
  · refine ((Cardinal.lt_aleph0_iff_set_finite.mp (hfinp s hs))).subset ?_
    intro z hz
    rcases hz.1 with h | h
    · exact (hz.2 h).elim
    · exact h
  · exact hcov PUnit.unit

end
end AEC
