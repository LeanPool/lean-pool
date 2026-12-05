/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.AlgebraicTopology.SimplexHomotopy.Horns

/-!
# Singular sphere-block classes and their horn rules
-/

namespace ExoticFourSphere

open AlgebraicTopology.SimplexGeometry

@[expose] public section

namespace AlgebraicTopology.SimplexHomotopy
open Function Set Filter Topology TopologicalSpace SingularChains SingularChains.Chains Faces
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X]
variable (x : X) {n : ℕ}
/-- Data for based simplex consisting of `act`, `front`. -/
@[ext] structure BasedSimplex (n : ℕ) where
 /-- Act of `BasedSimplex`, of type `SingularSimplex X n`. -/
 act : SingularSimplex X n
 front (y) : y ∈ boundary n → act y = x
namespace BasedSimplex
/-- Const value defined by `⟨ContinuousMap.const _ x, fun _ _ => rfl⟩`. -/
def constValue (n) : BasedSimplex x n := ⟨ContinuousMap.const _ x, fun _ _ => rfl⟩
instance (n) : Nonempty (BasedSimplex x n) := ⟨constValue ..⟩
instance homotopySetoid (n) : Setoid (BasedSimplex x n) :=
    ⟨fun a b => a.act.HomotopicRel b.act (boundary n), {
 refl := fun _ => ContinuousMap.HomotopicRel.refl ..
 symm := fun x => ContinuousMap.HomotopicRel.symm x
 trans := fun t u => ContinuousMap.HomotopicRel.trans t u }⟩
/-- Abbreviation for `Quotient (homotopySetoid x n)`. -/
abbrev HomotopyClass (x : X) (n : ℕ) := Quotient (homotopySetoid x n)
variable {x}
/-- The to class used in `BasedSimplex`, with type `HomotopyClass x n`. -/
def toClass (u : BasedSimplex x n) : HomotopyClass x n:= Quotient.mk' u -- careful
lemma class_eq_iff {u v : BasedSimplex x n} : toClass u = toClass v ↔ u.act.HomotopicRel v.act
    (boundary n) := Quotient.eq
-- existence of filler for exact representatives.For array n+1.H
local notation "N" => Fin (n+2)
/-- The condition `∃ a : SingularSimplex X (n + 1),∀ i, a.comp (facet i) = (v i).act`. -/
def ExtendsToSimplex (v : N → BasedSimplex x n) :=
    ∃ a : SingularSimplex X (n + 1),∀ i, a.comp (facet i) = (v i).act
lemma panel_motion {v w : N → BasedSimplex x n} (p : ExtendsToSimplex v)
    (h : ∀ i, (v i).toClass = (w i).toClass) : ExtendsToSimplex w := by
 let Q (i : N) := (class_eq_iff.1 (h i)).some; obtain ⟨g, a⟩ := p; let H (i : N) :=
   (Q i).toHomotopy.toContinuousMap; obtain ⟨u, f⟩ := BoundaryGluing.extend_family (Y :=↥I) univ
   H (by
   intro i _ j _ t a b u
   by_cases v' : i = j
   · subst j
     rw [(Faces.isClosedEmbedding_facet i).injective u]
   exact (((Q i).eq_fst t (mem_boundary_of_face_intersection v' u)).trans ((v i).front _
     (mem_boundary_of_face_intersection v' u))).trans (((Q j).eq_fst t
     (mem_boundary_of_face_intersection (Ne.symm v') u.symm)).trans ((v j).front _
     (mem_boundary_of_face_intersection (Ne.symm v') u.symm))).symm)
 let L : RadialExpansion (faceUnion (univ : Set (Fin (n + 2)))) :=
   faceUnion_univ.symm ▸ RadialExpansion.Simplex.radialExpansion (n + 1); obtain ⟨D, G, F⟩ :=
   L.extend_homotopy g u (by
   rintro ⟨x, i, t, h⟩; obtain ⟨y, rfl⟩ := (Faces.mem_range_facet x i).2 h; exact
     (DFunLike.congr_fun (a i) y).trans (((f 0 i (mem_univ _) y).trans ((Q i).map_zero_left
     y)).symm))
 refine ⟨D.comp (ContinuousMap.prodMk (.const _ 1) (.id _)), fun i =>
   ContinuousMap.ext ?_⟩; intro s; exact ((F (1, ⟨facet i s, facet_mem_union i (mem_univ _)
   s⟩)).trans (f 1 i (mem_univ _) s)).trans ((Q i).map_one_left s)
variable (x)
/--
The fillable classes condition
`∃ v : N → BasedSimplex x n, (∀ i, (v i).toClass = f i) ∧ ExtendsToSimplex v`.
-/
def FillableClasses (f : N → HomotopyClass x n) : Prop :=
    ∃ v : N → BasedSimplex x n, (∀ i, (v i).toClass = f i) ∧ ExtendsToSimplex v
variable {x}
lemma fillable_iff_extends (v : N → BasedSimplex x n) {f} (k : ∀ i, (v i).toClass = f i) :
    FillableClasses x f ↔ ExtendsToSimplex v :=
    ⟨fun ⟨_w, T, D⟩ => panel_motion D (fun i => (T i).trans (k i).symm), fun h => ⟨v, k, h⟩⟩
-- missing value of script exists/unique. choose witnesses for univ functions.
lemma exists_representatives (k : N → HomotopyClass x n) : ∃ (v : N → BasedSimplex x n),∀ i,
    (v i).toClass = k i := by choose g h using fun i => Quotient.exists_rep (k i); exact ⟨g, h⟩
lemma exists_unique_filler (x : X) (k : N → HomotopyClass x n) (i : N) : ∃! y :
    HomotopyClass x n, FillableClasses x (update k i y) := by
 obtain ⟨v, p⟩ := exists_representatives k; let u (j : N) := (v j).act; obtain ⟨H, F⟩ :=
   Faces.exists_horn_filler i u (by
   intro j q h t a b e
   by_cases w : j = q
   · subst q
     rw [(Faces.isClosedEmbedding_facet j).injective e]
   · exact ((v j).front a (mem_boundary_of_face_intersection w e)).trans
       ((v q).front b (mem_boundary_of_face_intersection (Ne.symm w) e.symm)).symm)
 have l : ∀ y ∈ boundary n, (H.comp (facet i)) y = x := by
   rintro y ⟨j, t⟩; let s := i.succAbove j; obtain ⟨y', v₁⟩ := (Faces.mem_range_facet (facet i
     y) s).2 ((SingularChains.SimplexCone.facet_succAbove i y j).trans t);
   -- shadow v
   exact (congrArg H v₁.symm).trans ((DFunLike.congr_fun (F s (Fin.succAbove_ne _ _)) y').trans
     ((v s).front y' (mem_boundary_of_face_intersection (Fin.succAbove_ne _ _) v₁)))
 let g : BasedSimplex x n := ⟨_, l⟩
 have a (x' : BasedSimplex x n) := fillable_iff_extends (update v i x') (f :=
   update k i x'.toClass) (fun j => by
     by_cases t : j = i
     · subst j
       simp
     · rw [update_of_ne t, update_of_ne t, p])
 have h : ExtendsToSimplex (update v i g) := by
   refine ⟨H, fun j => ?_⟩
   by_cases t : j = i
   · subst j
     rw [update_self]
   · rw [update_of_ne t]
     exact F j t
 refine ⟨toClass g, (a g).2 h,?_⟩; intro y t; obtain ⟨z, rfl⟩ :=
   Quotient.exists_rep y; obtain ⟨D, v'⟩ := (a z).mp t; refine class_eq_iff.2 ?_; have w :=
   Faces.homotopic_missing_face i D H (fun j t => by rw [v', update_of_ne t, F j t]); erw [v' i,
   update_self] at w; exact w
-- degenerate prescription at any two adjacent vertices actual. use predAbove
namespace Degeneracy
variable (i : Fin (n + 1))
/-- The degeneracy map continuous map of type `C(DomainSimplex (n + 1), DomainSimplex n)`. -/
def degeneracyMap : C(DomainSimplex (n + 1), DomainSimplex n) :=
    ⟨_, simplexSet.continuous_map i.predAbove⟩
lemma rev (j : Fin (n + 1)) : i.predAbove (i.succ.succAbove j) = j := by
 -- check name
 apply Fin.succAbove_right_injective (p:=i.succ); rw [Fin.succ_succAbove_predAbove
   (Fin.succAbove_ne _ _)]
lemma comp_face_castSucc : (degeneracyMap i).comp (facet i.castSucc) = .id _ := by
  apply ContinuousMap.ext
  intro x
  change simplexSet.map _ (simplexSet.map _ x) = x
  rw [simplexSet.map_comp_apply, show i.predAbove ∘ i.castSucc.succAbove = id from
    funext (Fin.predAbove_succAbove i), simplexSet.map_id_apply]

lemma comp_face_succ : (degeneracyMap i).comp (facet i.succ) = .id _ := by
  apply ContinuousMap.ext
  intro x
  change simplexSet.map _ (simplexSet.map _ x) = x
  rw [simplexSet.map_comp_apply, show i.predAbove ∘ i.succ.succAbove = id from
    funext (rev i), simplexSet.map_id_apply]
lemma other_face_mem_boundary (j : N) (t : j ≠ i.castSucc) (h : j ≠ i.succ) (x) :
    degeneracyMap i (facet j x) ∈ boundary n := by
 -- since predAbove j sees only omitted j. if predAbove w = ... all => compare lifts via casts.
 have k (a : Fin (n + 1)) : i.predAbove (j.succAbove a) ≠ i.predAbove j := by
   -- rw mess
   intro p
   apply Fin.succAbove_ne j a
   by_cases w : j.succAbove a = i.castSucc
   · calc
       _ = i.succ.succAbove (i.predAbove (j.succAbove a)) :=
         (Fin.succ_succAbove_predAbove (p := i) (w ▸
           (show i.castSucc ≠ i.succ from ne_of_lt (Fin.castSucc_lt_succ_iff.mpr le_rfl)))).symm
       _ = _ := p ▸ Fin.succ_succAbove_predAbove h
   · rw [← Fin.succAbove_predAbove (p := i) w, p, Fin.succAbove_predAbove t]
 refine ⟨i.predAbove j,?_⟩; change simplexSet.map _ (simplexSet.map _ _) _
   = 0; rw [simplexSet.map_comp_apply]; simp [FunOnFinite.linearMap_apply_apply, k]
-- exact panel from folding
lemma extends_adjacent_pair (f : BasedSimplex x n) : ExtendsToSimplex
    (fun j : N => if j = i.castSucc ∨ j = i.succ then f else constValue x n) := by
  refine ⟨f.act.comp (degeneracyMap i), fun j => ?_⟩
  dsimp only
  by_cases t : j = i.castSucc ∨ j = i.succ
  · rw [ite_eq_left t, ContinuousMap.comp_assoc]
    rcases t with t | t
    · subst j
      rw [comp_face_castSucc i]
      exact ContinuousMap.comp_id ..
    · subst j
      rw [comp_face_succ i]
      exact ContinuousMap.comp_id ..
  · rw [ite_eq_right t]
    exact ContinuousMap.ext fun x => f.front _
      (other_face_mem_boundary i j (fun v => t (.inl v)) (fun v => t (.inr v)) x)
end Degeneracy
end BasedSimplex
end
end AlgebraicTopology.SimplexHomotopy

end

end ExoticFourSphere
