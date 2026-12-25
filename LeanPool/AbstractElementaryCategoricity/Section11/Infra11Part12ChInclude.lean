/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112Chosen

/-!
- result: Claim 11.12, final assertion, in `G_L`: including the requested coordinates
- source: source/openai-tex/build/sections/11-geometric-systems.tex:818-822
- step: "Request all the latter supporting coordinates in their own vertices, and include them in
  the next subextension using the bounded construction just proved. At every step at most κ
  coordinates are requested and the total new rank remains at most κ."
- The bounded assertion (`BoundedRankCost`) applied to `U → Y` and the requested coordinates; the
  two subextensions compose.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- One round: a later stage containing the requested coordinates, of total rank at most `κ`. -/
theorem infra_11_12_ch_include (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T) (hbd : BoundedRankCost K S W Gd T hT)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (f : PointedSystemMap (Gd.P X) (Gd.P Y))
    (a : GLSubext Gd sf f) (R : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ) (ha : complementTotal a.extra ≤ κ)
    (hR : ∀ s hs, #(R s hs) ≤ κ) :
    ∃ b : GLSubext Gd sf f, a.Le b ∧ complementTotal b.extra ≤ κ ∧
      ∀ s hs y, y ∈ R s hs → ∃ x, b.h.onVertex s x = y := by
  have hι : #(Σ s : {s : Finset (Fin n) // s ∈ L}, ↥(R s.val s.property)) ≤ κ := by
    have := complementTotal_le_of_forall R hκ hR
    unfold complementTotal at this
    rwa [Cardinal.lift_id] at this
  obtain ⟨U', sg', hsg', sh', hsh', g', h', extra', hsub', hcov, htot'⟩ :=
    hbd μ hμ a.U Y a.sh a.hsh a.h a.sub.2.2.1
      (fun c : Σ s : {s : Finset (Fin n) // s ∈ L}, ↥(R s.val s.property) =>
        (⟨c.1.val, c.2.val⟩ : Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier))
      (hι.trans_lt hκμ)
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
    fun s hs => g'.onVertex s '' a.extra s hs ∪ extra' s hs, hsub⟩, ⟨g', hc5,
    fun s hs => Set.subset_union_left⟩, complementTotal_le_of_forall _ hκ (fun s hs => ?_), ?_⟩
  · calc #(↥(g'.onVertex s '' a.extra s hs ∪ extra' s hs))
        ≤ #(g'.onVertex s '' a.extra s hs) + #(extra' s hs) := Cardinal.mk_union_le _ _
      _ ≤ κ := Cardinal.add_le_of_le hκ
          (Cardinal.mk_image_le.trans ((mk_le_complementTotal _ s hs).trans ha))
          ((mk_le_complementTotal _ s hs).trans (htot'.trans (max_le (hι) hκ)))
  · intro s hs y hy
    exact hcov ⟨⟨s, hs⟩, ⟨y, hy⟩⟩

end
end AEC
