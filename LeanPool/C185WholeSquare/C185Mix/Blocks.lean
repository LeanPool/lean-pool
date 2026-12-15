/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Mix.Seams

/-!
# Blocks in mix
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Multi C185Square C185Collar
namespace C185Mix
variable {N : ℕ}
/-- A block index records the seam columns to its left and the site antidiagonal. -/
abbrev BlockID (N : ℕ) := Finset (Column N) × Fin (2*N+1)
/-- Assign a site to the slab cut out by the seams and to its antidiagonal within that slab. -/
def blockID (C : Finset (Column N)) (v : Site N) : BlockID N :=
  (C.filter (fun c => c.val.val<v.1.val),⟨v.1.val+v.2.val,
    by have := v.1.isLt; have := v.2.isLt; omega⟩)
/-- The endpoint of the edge with the smaller first coordinate. -/
def vLeft (e : Edge N) : Site N := (e.1.castSucc,e.2.succ)
/-- The endpoint of the edge with the larger first coordinate. -/
def vRight (e : Edge N) : Site N := (e.1.succ,e.2.castSucc)
/-- An edge is deleted when its first coordinate is one of the seam columns. -/
def deleted (C : Finset (Column N)) (e : Edge N) := ∃ c ∈ C, c.val=e.1
theorem same_block_iff (C : Finset (Column N)) (e : Edge N) :
    blockID C (vLeft e)=blockID C (vRight e) ↔ ¬ deleted C e := by
  constructor
  · intro h; rintro ⟨c,hc,equ⟩
    have eq := congrArg Prod.fst h
    have R : c ∈ (blockID C (vRight e)).1 := Finset.mem_filter.mpr ⟨hc,by simp [vRight,equ]⟩
    rw [←eq] at R
    have T := (Finset.mem_filter.mp R).2
    change c.val.val < e.1.val at T; rw [equ] at T; omega
  · intro h; apply Prod.ext
    · ext c
      change (c ∈ C.filter _) ↔ (c ∈ C.filter _)
      simp only [Finset.mem_filter]
      change (c ∈ C ∧ c.val.val<e.1.val) ↔ (c ∈ C ∧ c.val.val<e.1.val+1)
      refine ⟨fun u => ⟨u.1,by omega⟩,fun u => ⟨u.1,?_⟩⟩
      have neq : c.val.val≠e.1.val := fun z => h ⟨c,u.1,Fin.ext z⟩
      omega
    · apply Fin.ext; simp [blockID,vLeft,vRight]; omega
/-- The sites belonging to a given antidiagonal slab block. -/
abbrev Vert (C : Finset (Column N)) (j : BlockID N) := {v : Site N // blockID C v=j}
/-- Edges whose two endpoints lie in the same specified block. -/
abbrev EdgesIn (C : Finset (Column N)) (j : BlockID N) :=
  {e : Edge N // blockID C (vLeft e)=j ∧ blockID C (vRight e)=j}
/-- Regroup the square heights by their antidiagonal slab block. -/
def sampleGroups (C : Finset (Column N)) (x : Site N → ℝ) (j : BlockID N) (v : Vert C j) := x v.val
/-- Regroup the actual heights by antidiagonal and the slab cut out by the given
columns. This is a product of variable-dimensional, not padded, height laws. -/
theorem sampled_groups (C : Finset (Column N)) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (sampleGroups C) (grid N μ)
      (Measure.pi fun j => Measure.pi fun _ : Vert C j => μ) := by
  let emb := fun p : (j : BlockID N) × Vert C j => p.2.val
  have hinj : Function.Injective emb := by
    rintro ⟨j,⟨v,hv⟩⟩ ⟨k,⟨w,hw⟩⟩ eq
    change v=w at eq; subst w; subst j; subst k; rfl
  let E := MeasurableEquiv.piCurry (fun (j : BlockID N) (_ : Vert C j) => ℝ)
  have p : MeasurePreserving E (Measure.pi (fun _ : (j : BlockID N) × Vert C j => μ))
      (Measure.pi fun j => Measure.pi fun _ : Vert C j => μ) := by
    refine ⟨E.measurable,?_⟩
    simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_piCurry (fun (j :
      BlockID N) (_ : Vert C j) => μ)
  exact p.comp (sampled_pi μ emb hinj)
/-- Ternary word on the internal edges of a block, computed from its own heights. -/
def groupWord (C : Finset (Column N)) (s : ℝ) (j : BlockID N) (x : Vert C j → ℝ)
    (e : EdgesIn C j) := C185Square.code s (x ⟨vLeft e.val,e.property.1⟩) (x ⟨vRight e.val,
      e.property.2⟩)
/-- Probability mass of an internal block word for iid heights on its sites. -/
def groupMass (C : Finset (Column N)) (μ : Measure ℝ) (s : ℝ) (j : BlockID N)
    (v : EdgesIn C j → Fin 3) := (Measure.pi fun _ : Vert C j => μ).real ((groupWord C s j) ⁻¹' {v})
theorem seam_product (C : Finset (Column N)) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ)
    (w : Field N) (zeroed : ∀ e, deleted C e → w e = 0) :
    masked ((seams C).map atEdge) μ s w = ∏ j, groupMass C μ s j (fun e => w e.val) := by
  classical
  let T (j : BlockID N) := (groupWord C s j) ⁻¹' {fun e => w e.val}
  have hm (j) : MeasurableSet (T j) := by
    have m : Measurable (groupWord C s j) := by
      apply Measurable.of_eval; intro e; unfold groupWord C185Square.code
      exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
        (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
          measurable_const)
    exact m (measurableSet_singleton _)
  have eq : (blank ((seams C).map atEdge) ∘ squareField N s) ⁻¹' {w} =
      (sampleGroups C) ⁻¹' (univ.pi T) := by
    ext x; constructor
    · intro hx; change blank _ (squareField N s x)=w at hx
      intro j _; apply funext; intro e
      have hnx : e.val ∉ (seams C).map atEdge := by
        rw [seam_membership]; exact (same_block_iff C e.val).mp (e.property.1.trans
          e.property.2.symm)
      have hh := congrFun hx e.val
      change squareField N s x e.val=w e.val
      simpa only [blank,hnx,↓reduceIte] using hh
    · intro hx; apply funext; intro e
      by_cases h : deleted C e
      · have mem := (seam_membership C e).mpr h
        simp only [Function.comp_apply,blank,mem,↓reduceIte,zeroed e h]
      · let j := blockID C (vLeft e)
        have er := (same_block_iff C e).mpr h
        have y := hx j (Set.mem_univ _)
        have fy := congrFun y (⟨e,rfl,er.symm⟩ : EdgesIn C j)
        change squareField N s x e = w e at fy
        have hn := mt (seam_membership C e).mp h
        simpa only [Function.comp_apply,blank,hn,↓reduceIte] using fy
  change (grid N μ).real (_ ⁻¹' {w}) = _
  rw [eq,(sampled_groups C μ).measureReal_preimage (MeasurableSet.univ_pi hm).nullMeasurableSet]
  simp only [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,groupMass,T]
theorem seam_off_support (C : Finset (Column N)) (μ : Measure ℝ) (s : ℝ) (w : Field N)
    (bad : ∃ e, deleted C e ∧ w e ≠ 0) : masked ((seams C).map atEdge) μ s w=0 := by
  obtain ⟨e,he,hw⟩ := bad
  have mem := (seam_membership C e).mpr he
  have eq : (blank ((seams C).map atEdge) ∘ squareField N s) ⁻¹' {w}=∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro x hx; change blank _ _=w at hx
    exact hw (by rw [←hx]; simp [blank,mem])
  simp [masked,law,eq]
end C185Mix
