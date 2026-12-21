/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9Defs
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part10InPointDown
public import LeanPool.AbstractElementaryCategoricity.Section2.DirectedLimit
public import Mathlib.Data.Finset.Sort

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:525-534
- step: Take I of cardinality µ > λ. The ordinary directed colimit in the AEC exists. There are µ
  finite subsets of I, each contributing at most λ elements, and there are µ distinct marks. Thus
  the colimit N has size exactly µ. Preservation and reflection of P give P (N) $ = P (J_{0}), $
  |P (N)| ≤ λ.
- excerpt: The marks corresponding to different indices of I are distinct in this directed system.
  It suffices to inspect a two-axis object. ... Face isomorphisms preserve the marks, so the
  distinction persists under all transition maps. Take I of cardinality µ > λ, where µ is a
  sufficiently closed single-model pointed level. The ordinary directed colimit in the AEC exists:
  a coherent diagram of injective maps is realized as a diagram of inclusions in its direct limit,
  and the directed-union axioms apply. There are µ finite subsets of I, each contributing at most λ
  elements, and there are µ distinct marks. Thus the colimit N has size exactly µ. Every element of
  N comes from one finite vertex. Preservation and reflection of P give P (N) $ = P (J_{0}), $
  |P (N)| ≤ λ. The enumeration of its distinguished $ M_{0} $ retains the fixed stabilized diagram
  ∆ under the strong colimit embeddings.
- note: the colimit step of Theorem 10.9, from the coherent finite systems (`PointedFaceSystem`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

namespace PointedFaceSystem

/-- The face of `Fin m` with the single axis `k`. -/
def pointEmb {m : ℕ} (k : Fin m) : Fin 1 ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun _ => k) (fun p q h => by
    exact absurd h (by rw [Subsingleton.elim p q]; exact lt_irrefl q))

theorem pointEmb_apply {m : ℕ} (k : Fin m) (p : Fin 1) : pointEmb k p = k := rfl

theorem pointEmb_injective {m : ℕ} : Function.Injective (pointEmb (m := m)) := by
  intro k l h
  have := congrArg (fun u : Fin 1 ↪o Fin m => u 0) h
  simpa [pointEmb_apply] using this

/-- The two-axis face with axes `a < b`. -/
def pairEmb {n : ℕ} (a b : Fin n) (hab : a < b) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![a, b] (by
    refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro i
    rw [Subsingleton.elim i 0]
    simpa using hab)

/-- The marks of the distinct one-axis faces of every `J_n` are distinct ("face isomorphisms
preserve the marks, so the distinction persists"): factor both faces through a two-axis face. -/
theorem marks_ne {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (F : PointedFaceSystem K D) {x : (F.obj 1).M.carrier}
    (hx : ∀ u v : Fin 1 ↪o Fin 2, u ≠ v → F.map u x ≠ F.map v x)
    {n : ℕ} {u v : Fin 1 ↪o Fin n} (huv : u ≠ v) : F.map u x ≠ F.map v x := by
  have hu : u = pointEmb (u 0) := by
    ext p; rw [Subsingleton.elim p 0]; rfl
  have hv : v = pointEmb (v 0) := by
    ext p; rw [Subsingleton.elim p 0]; rfl
  have h0 : u 0 ≠ v 0 := by
    intro h; exact huv (by rw [hu, hv, h])
  have key : ∀ a b : Fin n, a < b →
      F.map (pointEmb a) x ≠ F.map (pointEmb b) x := by
    intro a b hab
    have ha : pointEmb a = (pointEmb (0 : Fin 2)).trans (pairEmb a b hab) := by
      ext p; rfl
    have hb : pointEmb b = (pointEmb (1 : Fin 2)).trans (pairEmb a b hab) := by
      ext p; rfl
    rw [ha, hb, F.map_trans, F.map_trans]
    intro h
    exact hx _ _ (fun h' => by
      have := congrArg (fun w : Fin 1 ↪o Fin 2 => w 0) h'
      simp [pointEmb_apply] at this) ((F.map _).injective h)
  rw [hu, hv]
  rcases lt_or_gt_of_ne h0 with h | h
  · exact key _ _ h
  · exact fun e => key _ _ h e.symm

end PointedFaceSystem

namespace FaceColimit

variable {I : Type u} [LinearOrder I]

/-- The positions of `s` in the increasing list of `t ⊇ s`. -/
noncomputable def pos (s t : Finset I) (h : s ⊆ t) : Fin s.card ↪o Fin t.card :=
  OrderEmbedding.ofStrictMono
    (fun i => (t.orderIsoOfFin rfl).symm ⟨s.orderEmbOfFin rfl i, h (s.orderEmbOfFin_mem rfl i)⟩)
    (fun i j hij => (t.orderIsoOfFin rfl).symm.strictMono (by
      change s.orderEmbOfFin rfl i < s.orderEmbOfFin rfl j
      exact (s.orderEmbOfFin rfl).strictMono hij))

theorem orderEmbOfFin_pos (s t : Finset I) (h : s ⊆ t) (i : Fin s.card) :
    t.orderEmbOfFin rfl (pos s t h i) = s.orderEmbOfFin rfl i := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  change ((t.orderIsoOfFin rfl ((t.orderIsoOfFin rfl).symm _) : t) : I) = _
  rw [OrderIso.apply_symm_apply]

theorem pos_trans (s t w : Finset I) (h : s ⊆ t) (h' : t ⊆ w) :
    (pos s t h).trans (pos t w h') = pos s w (h.trans h') := by
  ext i
  refine congrArg Fin.val ((w.orderEmbOfFin rfl).injective ?_)
  rw [RelEmbedding.coe_trans, Function.comp_apply, orderEmbOfFin_pos, orderEmbOfFin_pos,
    orderEmbOfFin_pos]

/-- The position of `i ∈ s` in the increasing list of `s`. -/
noncomputable def posOf (s : Finset I) (i : I) (hi : i ∈ s) : Fin s.card :=
  (s.orderIsoOfFin rfl).symm ⟨i, hi⟩

theorem orderEmbOfFin_posOf (s : Finset I) (i : I) (hi : i ∈ s) :
    s.orderEmbOfFin rfl (posOf s i hi) = i := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  change ((s.orderIsoOfFin rfl ((s.orderIsoOfFin rfl).symm _) : s) : I) = _
  rw [OrderIso.apply_symm_apply]

theorem pos_posOf (s t : Finset I) (h : s ⊆ t) (i : I) (hi : i ∈ s) :
    pos s t h (posOf s i hi) = posOf t i (h hi) :=
  (t.orderEmbOfFin rfl).injective (by
    rw [orderEmbOfFin_pos, orderEmbOfFin_posOf, orderEmbOfFin_posOf])

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}

/-- The directed system of Theorem 10.9 over the finite subsets of `I`. -/
noncomputable def system (F : PointedFaceSystem K D) (I : Type u) [LinearOrder I] :
    DirectedSystem K.τ where
  ι := Finset I
  nonempty := ⟨∅⟩
  rel := fun s t => s ⊆ t
  refl := fun s => Finset.Subset.refl s
  trans := fun h h' => Finset.Subset.trans h h'
  directed := fun s t => ⟨s ∪ t, Finset.subset_union_left, Finset.subset_union_right⟩
  obj := fun s => (F.obj s.card).M
  map := fun {s t} h => F.map (pos s t h)
  map_refl := fun s => Language.Embedding.ext (fun x => F.map_refl _ _ x)
  map_trans := fun {s t w} h h' => Language.Embedding.ext (fun x => by
    change F.map (pos s w _) x = F.map (pos t w h') (F.map (pos s t h) x)
    rw [← F.map_trans, pos_trans])

end FaceColimit

open FaceColimit in
/-- **The colimit (Theorem 10.9).** The directed system of tagged top vertices over the finite
subsets of `I` has an AEC direct limit `N`. Its distinguished copy of `M₀` is that of the root
`J_0`; `P(N)` lies in the image of the root, so it has at most `λ` elements; the marks of the
indices of `I` are distinct, and every element comes from one finite vertex, so `|N| = |I|`. -/
theorem infra_10_9_direct_limit {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (F : PointedFaceSystem K D)
    {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) (hcard : ∀ n, Model.card (F.obj n).M ≤ lam)
    (I : Type u) [LinearOrder I] (hI : lam < #I) :
    ∃ N : PointedModel K D, Model.card N.M = #I ∧
      #{x | InPointSet D N.M N.copy x} ≤ lam := by
  classical
  let S := system F I
  have hmem : ∀ s : Finset I, K.Mem (S.obj s) :=
    fun s => K.strong_mem_cod _ (F.obj s.card).copy_strong
  obtain ⟨L, hLmem, hLstrong, -⟩ :=
    directLimit_in_class K S hmem (fun {s t} h => F.strong (pos s t h))
  let N : PointedModel K D :=
    { M := L.obj
      copy := (L.canon (∅ : Finset I)).comp (F.obj 0).copy
      copy_strong := K.strong_trans _ _ (F.obj 0).copy_strong (hLstrong (∅ : Finset I))
      hasDiagram := D.Delta_strong _ _ _ _ (hmem (∅ : Finset I)) hLmem (hLstrong (∅ : Finset I))
        (F.obj 0).hasDiagram }
  have hcopy : ∀ s : Finset I,
      (L.canon s).comp (F.obj s.card).copy = N.copy := by
    intro s
    have hc := L.compat (i := (∅ : Finset I)) (j := s) (Finset.empty_subset s)
    change (L.canon s).comp (F.obj s.card).copy = (L.canon (∅ : Finset I)).comp (F.obj 0).copy
    rw [← hc, ← F.map_copy (pos ∅ s (Finset.empty_subset s))]
    rfl
  refine ⟨N, le_antisymm ?_ ?_, ?_⟩
  · -- every element comes from one finite vertex
    have hinf : ℵ₀ ≤ #I := hlam.trans hI.le
    have : Infinite I := Cardinal.infinite_iff.mpr hinf
    have hsurj : Function.Surjective
        (fun p : Σ s : Finset I, (S.obj s).carrier => L.canon p.1 p.2) := by
      intro y
      obtain ⟨s, z, hz⟩ := L.joint y
      exact ⟨⟨s, z⟩, hz⟩
    calc Model.card N.M = #L.obj.carrier := rfl
      _ ≤ #(Σ s : Finset I, (S.obj s).carrier) := Cardinal.mk_le_of_surjective hsurj
      _ = Cardinal.sum (fun s : Finset I => #(S.obj s).carrier) := Cardinal.mk_sigma _
      _ ≤ #(Finset I) * ⨆ s : Finset I, #(S.obj s).carrier := Cardinal.sum_le_mk_mul_iSup _
      _ ≤ #I * #I := by
          rw [Cardinal.mk_finset_of_infinite]
          exact mul_le_mul' le_rfl (ciSup_le' fun s => (hcard _).trans hI.le)
      _ = #I := Cardinal.mul_eq_self hinf
  · -- the marks of distinct indices are distinct
    obtain ⟨x, hx⟩ := F.marks
    let mk : I → L.obj.carrier := fun i =>
      L.canon ({i} : Finset I)
        (F.map (PointedFaceSystem.pointEmb (posOf {i} i (Finset.mem_singleton_self i))) x)
    have hmk : ∀ (i : I) (w : Finset I) (hi : i ∈ w),
        mk i = L.canon w (F.map (PointedFaceSystem.pointEmb (posOf w i hi)) x) := by
      intro i w hi
      have hsub : ({i} : Finset I) ⊆ w := Finset.singleton_subset_iff.mpr hi
      have hc := L.compat (i := ({i} : Finset I)) (j := w) hsub
      change L.canon ({i} : Finset I) _ = _
      rw [← hc]
      change L.canon w (F.map (pos {i} w hsub) (F.map _ x)) = _
      rw [← F.map_trans]
      congr 3
      ext p
      exact congrArg Fin.val (pos_posOf ({i} : Finset I) w hsub i (Finset.mem_singleton_self i))
    have hinj : Function.Injective mk := by
      intro i j hij
      by_contra hne
      let w : Finset I := {i, j}
      have hi : i ∈ w := Finset.mem_insert_self i {j}
      have hj : j ∈ w := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      rw [hmk i w hi, hmk j w hj] at hij
      have hpos : posOf w i hi ≠ posOf w j hj := by
        intro h
        apply hne
        have := congrArg (w.orderEmbOfFin rfl) h
        rwa [orderEmbOfFin_posOf, orderEmbOfFin_posOf] at this
      exact PointedFaceSystem.marks_ne F hx
        (fun h => hpos (PointedFaceSystem.pointEmb_injective h)) ((L.canon w).injective hij)
    exact Cardinal.mk_le_of_injective hinj
  · -- `P(N)` lies in the image of the root
    have hsub : {x | InPointSet D N.M N.copy x} ⊆ Set.range (L.canon (∅ : Finset I)) := by
      intro y hy
      obtain ⟨s, z, rfl⟩ := L.joint y
      obtain ⟨z', hz', hzP⟩ := infra_10_10_inPoint_down (A := F.obj s.card) (B := N) hD hls0
        (L.canon s) (hLstrong s) (hcopy s) hy ⟨z, rfl⟩
      obtain ⟨x, hx⟩ := F.points s.card (pos ∅ s (Finset.empty_subset s)) z' hzP
      refine ⟨x, ?_⟩
      rw [← hz', ← hx]
      exact (congrArg (fun g => g x) (L.compat (Finset.empty_subset s))).symm
    calc #{x | InPointSet D N.M N.copy x}
        ≤ #(Set.range (L.canon (∅ : Finset I))) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ #(S.obj (∅ : Finset I)).carrier := Cardinal.mk_range_le
      _ ≤ lam := hcard 0

end
end AEC
