/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlIsoClosure
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlPointMap
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5GlueSystem

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:723-724
- step: a pointed system map bijective at every vertex reflects relative closure.
- excerpt: aec.tex 4456 "It carries every lower vertex onto its counterpart and preserves the
  pointed closure, so F_i[D_s(Y)] = D_s(V)."
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A vertexwise bijective pointed system map reflects membership in `cl(A ∪ D_s)`
(aec.tex 4456: it carries lower vertices onto their counterparts, so `F[D_s(Y)] = D_s(V)`). -/
theorem infra_11_11_fl_closure_reflect (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {Y V : GeometricSystem K n L} (PY : Y.IsPointed D)
    (PV : V.IsPointed D) (E : PointedSystemMap PY PV) (hbij : ∀ t,
      Function.Bijective (E.onVertex t))
    (s : Finset (Fin n)) (A : Set (Y.vertex s).carrier) (x : (Y.vertex s).carrier)
    (hx : InClosure (V.indep s) (E.onVertex s '' A ∪ RelativeSpan K V s) (E.onVertex s x)) :
    InClosure (Y.indep s) (A ∪ RelativeSpan K Y s) x := by
  classical
  have hY : Y.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PY.copy t).injective
  let e : ∀ t, (Y.vertex t).carrier ≃ (V.vertex t).carrier :=
    fun t => Equiv.ofBijective _ (hbij t)
  have hpres : ∀ t (S : Set (Y.vertex t).carrier), Y.indep t S ↔ V.indep t (e t '' S) :=
    fun t S => by
      rw [PY.indep_eq, PV.indep_eq]
      exact pointIndep_map_iff K D hD _ _ (PY.copy t) (PV.copy t) (E.onVertex t) (Y.inK t)
        (V.inK t) (PY.copy_strong t) (E.onVertex_strong t) (E.pointed t) (hY t) hls0 S
  have hinP : ∀ r (z : (Y.vertex r).carrier), z ∈ Y.inP r ↔ e r z ∈ V.inP r := by
    intro r z
    refine ⟨fun h => infra_11_11_fl_point_map K hD hls0 PY PV E r z h, fun h => ?_⟩
    have h1 : V.indep r {e r z} := by rw [V.span r] at h; exact h.1
    have h2 : Y.indep r {z} := (hpres r {z}).2 (by simpa [Set.image_singleton] using h1)
    rw [← PY.mat_E hD hls0 hY r]
    exact ((PY.indep_iff hD hls0 hY r {z}).1 h2).2.subset_ground (Set.mem_singleton z)
  have hlow : {y | ∃ r, ∃ hrt : r ⊂ s, ∃ z, z ∈ V.inP r ∧ V.le (le_of_lt hrt) z = y} =
      e s '' {y | ∃ r, ∃ hrt : r ⊂ s, ∃ z, z ∈ Y.inP r ∧ Y.le (le_of_lt hrt) z = y} := by
    ext y
    constructor
    · rintro ⟨r, hrt, z, hz, rfl⟩
      obtain ⟨z', rfl⟩ := (hbij r).2 z
      refine ⟨Y.le (le_of_lt hrt) z', ⟨r, hrt, z', (hinP r z').2 hz, rfl⟩, ?_⟩
      exact DFunLike.congr_fun (E.comm (le_of_lt hrt)) z'
    · intro hy
      obtain ⟨w, ⟨r, hrt, z, hz, hw⟩, rfl⟩ := hy
      subst hw
      exact ⟨r, hrt, E.onVertex r z, (hinP r z).1 hz,
        (DFunLike.congr_fun (E.comm (le_of_lt hrt)) z).symm⟩
  have hRS : RelativeSpan K V s = e s '' RelativeSpan K Y s := by
    unfold RelativeSpan
    rw [hlow]
    exact Glue115.PointClosureOf.image_equiv (e s) (hpres s) _
  have hx' : InClosure (V.indep s) (e s '' (A ∪ RelativeSpan K Y s)) (e s x) := by
    rw [Set.image_union, ← hRS]
    exact hx
  have hpres' : ∀ S : Set (V.vertex s).carrier, V.indep s S ↔ Y.indep s ((e s).symm '' S) := by
    intro S
    have h := hpres s ((e s).symm '' S)
    rw [Equiv.image_symm_image] at h
    exact h.symm
  have h := InClosure.image (e s).symm (e s).symm.injective hpres' hx'
  rwa [Equiv.symm_image_image, Equiv.symm_apply_apply] at h

end
end AEC
