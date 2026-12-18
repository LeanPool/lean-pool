/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), last-axis description
  on maps
- excerpt: aec.tex 4480 "This produces the desired isomorphism of the two-layer systems by Lemma
  11.5."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal Finset

theorem infra_11_5_label_cases {n : ℕ} (t : Finset (Fin (n + 1))) :
    (Fin.last n ∉ t ∧ castUp n (toOld n t) = t) ∨ (Fin.last n ∈ t ∧
      withLast n (toOld n t) = t) := by
  by_cases hl : Fin.last n ∈ t
  · refine Or.inr ⟨hl, ?_⟩
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [last_mem_withLast, hl]
    · simp [withLast, mem_toOld, Fin.castSucc_ne_last]
  · refine Or.inl ⟨hl, ?_⟩
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [last_not_mem_castUp, hl]
    · simp [castUp, mem_toOld]

theorem infra_11_5_label_rep {n : ℕ} (t : Finset (Fin (n + 1))) :
    (∃ a, t = castUp n a) ∨ ∃ a, t = withLast n a := by
  rcases infra_11_5_label_cases t with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl ⟨_, h.symm⟩
  · exact Or.inr ⟨_, h.symm⟩

section maps

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L Q : Set (Finset (Fin n))}
  {hL : Admissible n L} {hQ : Q ⊆ L} {Z Z' : GeometricSystem K (n + 1) (extendFamily n L Q)}

/-- The glued vertex map. -/
def infra115GlueMap (φ : GeometricArrow K (Z.lowerLayer hL) (Z'.lowerLayer hL))
    (g : GeometricArrow K (Z.upperLayer hL hQ) (Z'.upperLayer hL hQ)) (t : Finset (Fin (n + 1))) :
    Language.Embedding K.τ (Z.vertex t).carrier (Z'.vertex t).carrier :=
  if hl : Fin.last n ∈ t then
    have h : withLast n (toOld n t) = t := by
      rcases infra_11_5_label_cases t with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd hl h1
      · exact h2
    (Z'.le h.subset).comp ((g.onVertex (toOld n t)).comp (Z.le h.symm.subset))
  else
    have h : castUp n (toOld n t) = t := by
      rcases infra_11_5_label_cases t with ⟨-, h1⟩ | ⟨h2, -⟩
      · exact h1
      · exact absurd h2 hl
    (Z'.le h.subset).comp ((φ.onVertex (toOld n t)).comp (Z.le h.symm.subset))

theorem infra_11_5_glueMap_castUp (φ : GeometricArrow K (Z.lowerLayer hL) (Z'.lowerLayer hL))
    (g : GeometricArrow K (Z.upperLayer hL hQ) (Z'.upperLayer hL hQ)) (s : Finset (Fin n)) :
    infra115GlueMap φ g (castUp n s) = φ.onVertex s := by
  unfold infra115GlueMap
  split_ifs with hl
  · exact absurd hl (last_not_mem_castUp n s)
  have key : ∀ s' (e : s' = s) (h1 : castUp n s ⊆ castUp n s') (h2 : castUp n s' ⊆ castUp n s),
      (Z'.le h2).comp ((φ.onVertex s').comp (Z.le h1)) = φ.onVertex s := by
    intro s' e h1 h2
    subst e
    have a : Z.le h1 = Language.Embedding.refl K.τ _ := Z.le_refl _
    have b : Z'.le h2 = Language.Embedding.refl K.τ _ := Z'.le_refl _
    rw [a, b]; ext x; rfl
  exact key _ (toOld_castUp s) _ _

theorem infra_11_5_glueMap_withLast (φ : GeometricArrow K (Z.lowerLayer hL) (Z'.lowerLayer hL))
    (g : GeometricArrow K (Z.upperLayer hL hQ) (Z'.upperLayer hL hQ)) (s : Finset (Fin n)) :
    infra115GlueMap φ g (withLast n s) = g.onVertex s := by
  unfold infra115GlueMap
  split_ifs with hl
  swap
  · exact absurd (last_mem_withLast n s) hl
  have key : ∀ s' (e : s' = s) (h1 : withLast n s ⊆ withLast n s')
      (h2 : withLast n s' ⊆ withLast n s),
      (Z'.le h2).comp ((g.onVertex s').comp (Z.le h1)) = g.onVertex s := by
    intro s' e h1 h2
    subst e
    have a : Z.le h1 = Language.Embedding.refl K.τ _ := Z.le_refl _
    have b : Z'.le h2 = Language.Embedding.refl K.τ _ := Z'.le_refl _
    rw [a, b]; ext x; rfl
  exact key _ (toOld_withLast s) _ _

end maps

theorem infra_11_5_maps (K : AbstractElementaryClass.{u}) {n : ℕ} {L Q : Set (Finset (Fin n))}
    (hL : Admissible n L) (hQ : Q ⊆ L) : Lemma115Maps (K := K) hL hQ := by
  intro Z Z' φ g hcomm hC
  have hc := infra_11_5_glueMap_castUp (hL := hL) (hQ := hQ) φ g
  have hw := infra_11_5_glueMap_withLast (hL := hL) (hQ := hQ) φ g
  refine ⟨{
    onVertex := infra115GlueMap φ g
    onVertex_strong := ?_
    comm := ?_
    extends_piece := ?_
    indep_image := ?_ }, hc, hw⟩
  · intro t
    rcases infra_11_5_label_rep t with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [hc]; exact φ.onVertex_strong a
    · rw [hw]; exact g.onVertex_strong a
  · intro u v huv
    rcases infra_11_5_label_rep u with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases infra_11_5_label_rep v with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [hc, hc]
      exact φ.comm (castUp_subset_castUp_iff.mp huv)
    · have hab := castUp_subset_withLast_iff.mp huv
      rw [hc, hw]
      ext x
      have c := castUp_subset_withLast (n := n) a
      have w := withLast_mono (n := n) hab
      have e1 : Z.le huv x = Z.le w (Z.le c x) :=
        DFunLike.congr_fun (Z.le_trans c w) x
      have e2 : Z'.le huv (φ.onVertex a x) = Z'.le w (Z'.le c (φ.onVertex a x)) :=
        DFunLike.congr_fun (Z'.le_trans c w) _
      have gc : g.onVertex b (Z.le w (Z.le c x)) = Z'.le w (g.onVertex a (Z.le c x)) :=
        DFunLike.congr_fun (g.comm hab) _
      have hca : g.onVertex a (Z.le c x) = Z'.le c (φ.onVertex a x) :=
        DFunLike.congr_fun (hcomm a) x
      change g.onVertex b (Z.le huv x) = Z'.le huv (φ.onVertex a x)
      rw [e1, e2, gc, hca]
    · exact absurd huv (withLast_not_subset_castUp a b)
    · rw [hw, hw]
      exact g.comm (withLast_subset_withLast_iff.mp huv)
  · intro t ht
    rcases infra_11_5_label_rep t with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [hc]
      have ha : a ∈ L := by
        rcases mem_extendFamily.mp ht with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
        · rw [← toOld_castUp a, e, toOld_castUp]; exact hb
        · exact absurd (e ▸ last_mem_withLast n b) (last_not_mem_castUp n a)
      exact φ.extends_piece a ha
    · rw [hw]
      have hq : a ∈ Q := by
        rcases mem_extendFamily.mp ht with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
        · exact absurd (e ▸ last_mem_withLast n a) (last_not_mem_castUp n b)
        · rw [← toOld_withLast a, e, toOld_withLast]; exact hb
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hq', hz'⟩ := hC a (hQ hq) ⟨z, ⟨hq, hz⟩, rfl⟩
      exact hz'
  · intro t S
    rcases infra_11_5_label_rep t with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [hc]; exact φ.indep_image a S
    · rw [hw]; exact g.indep_image a S

end
end AEC
