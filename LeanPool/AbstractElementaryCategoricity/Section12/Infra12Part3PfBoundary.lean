/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.SplitLastAxis
public import LeanPool.AbstractElementaryCategoricity.Section12.FaceTransport
public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:155-164
- step: (d1.iii) the boundary prescription on the glued (k+1)-axis systems: on the lower faces
  castUp t it is a₂ ∘ α_t ∘ a₁⁻¹ (α the restriction of b), on the proper upper faces withLast t it
  is b₂ ∘ β_t ∘ b₁⁻¹ (β the upper maps already built); these commute with all inclusions and
  preserve the copies.
- excerpt: aec.tex 4714 "Process all proper subsets s ⊊ a in increasing cardinality. Consider the
  restriction of the plus step to the axes s ∪ {k} and the corresponding restriction of R_i →
  R_{i+1}. On the base vertex, the prescribed map is (b_η)_s. On every other proper vertex it is
  either a restriction of that map or one of the upper maps already constructed at a proper subset
  of s. These maps commute on all indicated subfaces by construction. The restriction has at most n
  - 1 axes, so the induction hypothesis lifts this boundary prescription onto its upper vertex.";
  4364 (Lemma 11.5) "Restriction to any subset of axes preserves systems and arrows, and splitting
  off the last axis identifies a system of shape L' with an arrow X → Y in G_L such that the
  complementary piece at s has size µ for s ∈ Q and is empty for s ∉ Q."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_plus_face` (restriction,
  gluing, boundary prescription, read-off, and the assembly); no hypothesis beyond
  `infra_12_3_plus_face`'s own.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem castUp_toOld_eq {k : ℕ} {u : Finset (Fin (k + 1))} (h : Fin.last k ∉ u) :
    castUp k (toOld k u) = u := by
  ext x
  induction x using Fin.lastCases with
  | last => exact iff_of_false (last_not_mem_castUp _ _) h
  | cast i =>
    rw [castUp, show i.castSucc = Fin.castSuccEmb i from rfl, Finset.mem_map', mem_toOld]
    rfl

theorem withLast_toOld_eq {k : ℕ} {u : Finset (Fin (k + 1))} (h : Fin.last k ∈ u) :
    withLast k (toOld k u) = u := by
  ext x
  induction x using Fin.lastCases with
  | last => exact iff_of_true (last_mem_withLast _ _) h
  | cast i =>
    rw [withLast, Finset.mem_insert, show i.castSucc = Fin.castSuccEmb i from rfl,
      Finset.mem_map', mem_toOld]
    exact ⟨fun h' => h'.resolve_left (Fin.castSucc_ne_last i), Or.inr⟩

theorem withLast_univ_eq (k : ℕ) : withLast k (Finset.univ : Finset (Fin k)) = Finset.univ :=
  Finset.eq_univ_of_forall fun x => by
    induction x using Fin.lastCases with
    | last => exact last_mem_withLast _ _
    | cast i => exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.mem_univ i))

theorem toOld_ne_univ_of_last {k : ℕ} {u : Finset (Fin (k + 1))} (hl : Fin.last k ∈ u)
    (hu : u ≠ Finset.univ) : toOld k u ≠ Finset.univ := fun h =>
  hu (by rw [← withLast_toOld_eq hl, h, withLast_univ_eq])

theorem infra_12_3_pf_boundary (K : AbstractElementaryClass.{u})
    (D : MinimalData K) {k : ℕ} {L Q : Set (Finset (Fin k))}
    {X1 Y1 X2 Y2 : GeometricSystem K k L} (PX1 : X1.IsPointed D) (PY1 : Y1.IsPointed D)
    (PX2 : X2.IsPointed D) (PY2 : Y2.IsPointed D)
    (f1 : GeometricArrow K X1 Y1) (f2 : GeometricArrow K X2 Y2)
    {Z1 Z2 : GeometricSystem K (k + 1) (extendFamily k L Q)} (PZ1 : Z1.IsPointed D)
    (PZ2 : Z2.IsPointed D)
    (a1 : ∀ s, (X1.vertex s).carrier ≃[K.τ] (Z1.vertex (castUp k s)).carrier)
    (b1 : ∀ s, (Y1.vertex s).carrier ≃[K.τ] (Z1.vertex (withLast k s)).carrier)
    (a2 : ∀ s, (X2.vertex s).carrier ≃[K.τ] (Z2.vertex (castUp k s)).carrier)
    (b2 : ∀ s, (Y2.vertex s).carrier ≃[K.τ] (Z2.vertex (withLast k s)).carrier)
    (ha1 : ∀ {s t} (h : s ⊆ t) x, a1 t (X1.le h x) = Z1.le (castUp_mono h) (a1 s x))
    (hb1 : ∀ {s t} (h : s ⊆ t) y, b1 t (Y1.le h y) = Z1.le (withLast_mono h) (b1 s y))
    (hab1 : ∀ s x, b1 s (f1.onVertex s x) = Z1.le (castUp_subset_withLast s) (a1 s x))
    (hpa1 : ∀ s c, a1 s (PX1.copy s c) = PZ1.copy (castUp k s) c)
    (hpb1 : ∀ s c, b1 s (PY1.copy s c) = PZ1.copy (withLast k s) c)
    (ha2 : ∀ {s t} (h : s ⊆ t) x, a2 t (X2.le h x) = Z2.le (castUp_mono h) (a2 s x))
    (hb2 : ∀ {s t} (h : s ⊆ t) y, b2 t (Y2.le h y) = Z2.le (withLast_mono h) (b2 s y))
    (hab2 : ∀ s x, b2 s (f2.onVertex s x) = Z2.le (castUp_subset_withLast s) (a2 s x))
    (hpa2 : ∀ s c, a2 s (PX2.copy s c) = PZ2.copy (castUp k s) c)
    (hpb2 : ∀ s c, b2 s (PY2.copy s c) = PZ2.copy (withLast k s) c)
    (α : ∀ s, (X1.vertex s).carrier ≃[K.τ] (X2.vertex s).carrier)
    (hαp : ∀ s c, α s (PX1.copy s c) = PX2.copy s c)
    (hαc : ∀ {s t} (h : s ⊆ t) x, α t (X1.le h x) = X2.le h (α s x))
    (β : ∀ s, s ≠ Finset.univ → (Y1.vertex s).carrier ≃[K.τ] (Y2.vertex s).carrier)
    (hβp : ∀ s hs c, β s hs (PY1.copy s c) = PY2.copy s c)
    (hβc : ∀ s t (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ) (h : s ⊆ t) y,
      β t ht (Y1.le h y) = Y2.le h (β s hs y))
    (hβα : ∀ s hs x, β s hs (f1.onVertex s x) = f2.onVertex s (α s x)) :
    ∃ h : PrescribedBoundaryIso K Z1 Z2, h.IsPointed PZ1 PZ2 ∧
      (∀ s x, h.onFace (castUp k s) (castUp_ne_univ s) (a1 s x) = a2 s (α s x)) ∧
      ∀ s (hs : s ≠ Finset.univ) y,
        h.onFace (withLast k s) (withLast_ne_univ hs) (b1 s y) = b2 s (β s hs y) := by
  let F : ∀ u : Finset (Fin (k + 1)), u ≠ Finset.univ →
      (Z1.vertex u).carrier ≃[K.τ] (Z2.vertex u).carrier := fun u hu =>
    if hl : Fin.last k ∈ u then
      (Z2.leEquiv (withLast_toOld_eq hl)).comp ((b2 _).comp ((β _ (toOld_ne_univ_of_last hl
        hu)).comp
        ((b1 _).symm.comp (Z1.leEquiv (withLast_toOld_eq hl)).symm)))
    else
      (Z2.leEquiv (castUp_toOld_eq hl)).comp ((a2 _).comp ((α _).comp
        ((a1 _).symm.comp (Z1.leEquiv (castUp_toOld_eq hl)).symm)))
  have P1 : ∀ t x, F (castUp k t) (castUp_ne_univ t) (a1 t x) = a2 t (α t x) := by
    intro t x
    dsimp only [F]
    rw [dite_eq_right_of_eq_false (eq_false (last_not_mem_castUp k t))]
    have ht' : t ⊆ toOld k (castUp k t) := (toOld_castUp t).ge
    change Z2.le _ (a2 _ (α _ ((a1 _).symm (Z1.le _ (a1 t x))))) = _
    rw [show Z1.le _ (a1 t x) = a1 _ (X1.le ht' x) from (ha1 ht' x).symm,
      Language.Equiv.symm_apply_apply, hαc ht' x, ha2 ht' (α t x),
      infra_11_5_le_le Z2 _ _ (Finset.Subset.refl _), Z2.le_refl]
    rfl
  have P2 : ∀ t (ht : t ≠ Finset.univ) y,
      F (withLast k t) (withLast_ne_univ ht) (b1 t y) = b2 t (β t ht y) := by
    intro t ht y
    dsimp only [F]
    rw [dite_eq_left_of_eq_true (eq_true (last_mem_withLast k t))]
    have ht' : t ⊆ toOld k (withLast k t) := (toOld_withLast t).ge
    change Z2.le _ (b2 _ (β _ _ ((b1 _).symm (Z1.le _ (b1 t y))))) = _
    rw [show Z1.le _ (b1 t y) = b1 _ (Y1.le ht' y) from (hb1 ht' y).symm,
      Language.Equiv.symm_apply_apply, hβc _ _ ht _ ht' y, hb2 ht' (β t ht y),
      infra_11_5_le_le Z2 _ _ (Finset.Subset.refl _), Z2.le_refl]
    rfl
  have hwne : ∀ t, withLast k t ≠ Finset.univ → t ≠ Finset.univ := fun t hu h =>
    hu (by rw [h, withLast_univ_eq])
  have hcases : ∀ u : Finset (Fin (k + 1)), (∃ t, u = castUp k t) ∨ ∃ t, u = withLast k t := by
    intro u
    by_cases hl : Fin.last k ∈ u
    · exact Or.inr ⟨_, (withLast_toOld_eq hl).symm⟩
    · exact Or.inl ⟨_, (castUp_toOld_eq hl).symm⟩
  refine ⟨{ onFace := F
            onFace_strong := fun u hu => strong_of_equiv K _ (Z1.inK u)
            comm := ?_ }, ?_, P1, P2⟩
  · intro u v hu hv huv
    ext z
    change F v hv (Z1.le huv z) = Z2.le huv (F u hu z)
    rcases hcases u with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> rcases hcases v with ⟨t', rfl⟩ | ⟨t', rfl⟩
    · have h' : t ⊆ t' := castUp_subset_castUp_iff.mp huv
      rw [← (a1 t).apply_symm_apply z]
      generalize (a1 t).symm z = x
      rw [show Z1.le huv (a1 t x) = a1 t' (X1.le h' x) from (ha1 h' x).symm, P1, P1, hαc h' x]
      exact ha2 h' (α t x)
    · have h' : t ⊆ t' := castUp_subset_withLast_iff.mp huv
      have ht' := hwne t' hv
      rw [← (a1 t).apply_symm_apply z]
      generalize (a1 t).symm z = x
      rw [P1, show Z1.le huv (a1 t x) = b1 t' (f1.onVertex t' (X1.le h' x)) by
          rw [hab1, ha1 h' x]
          exact (infra_11_5_le_le Z1 _ _ _ _).symm]
      rw [P2 t' ht', hβα, hab2, hαc h' x, ha2 h' (α t x)]
      exact infra_11_5_le_le Z2 _ _ _ _
    · exact absurd huv (withLast_not_subset_castUp t t')
    · have h' : t ⊆ t' := withLast_subset_withLast_iff.mp huv
      have ht := hwne t hu
      have ht' := hwne t' hv
      rw [← (b1 t).apply_symm_apply z]
      generalize (b1 t).symm z = y
      rw [show Z1.le huv (b1 t y) = b1 t' (Y1.le h' y) from (hb1 h' y).symm, P2 t' ht', P2 t ht,
        hβc _ _ ht ht' h' y]
      exact hb2 h' (β t ht y)
  · intro u hu c
    change F u hu (PZ1.copy u c) = PZ2.copy u c
    rcases hcases u with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [← hpa1, P1, hαp, hpa2]
    · have ht := hwne t hu
      rw [← hpb1, P2 t ht, hβp, hpb2]

end
end AEC
