/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCharacterRelations
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic

/-! # Real lines approximating character families -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCharacterLine
open MeasureTheory UnitAddTorus FourierCharacterRelations
open scoped BigOperators

variable {G Γ d : Type*} [AddCommGroup G] [TopologicalSpace G] [CompactSpace G]
    [AddCommGroup Γ] [Fintype d]

/-- The real-line character of an additive real-frequency embedding. -/
def lineChar (i : Γ →+ ℝ) (t : ℝ) : Γ→+UnitAddCircle where
  toFun γ := (t*i γ:ℝ)
  map_zero' := by simp
  map_add' := by intro a b; simp only [map_add,mul_add,AddCircle.coe_add]

theorem lineChar_add (i : Γ →+ ℝ) (t s : ℝ) (γ : Γ) :
    lineChar i (t+s) γ = lineChar i t γ+lineChar i s γ := by
  simp [lineChar,add_mul]

/-- The one-parameter subgroup of the torus whose `j`-th coordinate is `lineChar i t (a j)`. -/
def finiteLine (i : Γ →+ ℝ) (a : d → Γ) : ℝ→+UnitAddTorus d where
  toFun t j := lineChar i t (a j)
  map_zero' := by funext j;simp [lineChar]
  map_add' := by intro t s;funext j;exact lineChar_add i t s (a j)

theorem eval_line_realized (χ : Γ →+ (G →+ UnitAddCircle)) (hi : Function.Injective χ)
    (hc : ∀ γ, Continuous (χ γ)) (i : Γ →+ ℝ) (t : ℝ) :
    ∃ g:G,∀ γ,χ γ g=lineChar i t γ :=
  character_realization χ hi hc (lineChar i t)

omit [Fintype d] in
/-- An injective real frequency map ensures the real line is dense in
every finite-coordinate projection of the dual's character tuples. -/
theorem finite_line_approximates [Finite d] (i : Γ →+ ℝ) (hi : Function.Injective i)
    (a : d → Γ) (v : Γ →+ UnitAddCircle) :
    (fun j=>v (a j))∈closure (Set.range (finiteLine i a)) := by
  cases nonempty_fintype d
  classical
  let E := finiteLine i a
  let H := E.range
  apply mem_closure_of_relations H
  intro n hn
  rw [mFourier_eq_one_iff_sum]
  have h0 : (∑ j,n j • a j)=0 := by
    apply hi
    by_contra hne
    have hν : i (∑ j,n j • a j) ≠0 := by simpa using hne
    let t := (1/2)/i (∑ j,n j • a j)
    have h:=hn (E t) ⟨t,rfl⟩
    rw [mFourier_eq_one_iff_sum] at h
    change ∑ j,n j • lineChar i t (a j)=0 at h
    rw [←Finset.sum_congr rfl (fun j _=>(lineChar i t).map_zsmul (n j) (a j)),←map_sum] at h
    change ((t*i (∑ j,n j • a j):ℝ):UnitAddCircle)=0 at h
    have he : t*i (∑ j,n j • a j)=1/2 := by dsimp [t];field_simp
    rw [he] at h
    have ht := congrArg (fun z:UnitAddCircle => (AddCircle.fourier 1 z:ℂ)) h
    rw [AddCircle.fourier_coe_apply,AddCircle.fourier_eval_zero] at ht
    norm_num at ht
    have he2 : (2:ℂ)*Real.pi*Complex.I*(1/2)=Real.pi*Complex.I := by ring
    rw [he2,Complex.exp_pi_mul_I] at ht
    norm_num at ht
  change ∑ j,n j • v (a j)=0
  rw [←Finset.sum_congr rfl (fun j _=>v.map_zsmul (n j) (a j)),←map_sum,h0,map_zero]

/-- Density in the full product topology (not claiming surjectivity of the line).
No countability is needed after an injective real frequency map is supplied. -/
theorem line_approximates (i : Γ →+ ℝ) (hi : Function.Injective i)
    (v : Γ →+ UnitAddCircle) :
    (v:Γ→UnitAddCircle)∈closure (Set.range (fun t:ℝ=> (lineChar i t:Γ→UnitAddCircle))) := by
  classical
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi,Filter.mem_pi] at hU
  obtain ⟨I, hI, t, ht, hsub⟩:=hU
  let := hI.fintype
  let V : Set (UnitAddTorus I) := Set.pi Set.univ (fun j=>t j.val)
  have hV : V∈nhds (fun j:I=>v j.val) := by
    rw [nhds_pi,Filter.mem_pi]
    exact ⟨Set.univ,Set.finite_univ,fun j=>t j.val,fun j=>ht j.val,Set.Subset.rfl⟩
  have h:=mem_closure_iff_nhds.mp (finite_line_approximates i hi (fun j:I=>j.val) v) V hV
  obtain ⟨_,hmem,r,hr⟩:=h
  refine ⟨(lineChar i r:Γ→UnitAddCircle),hsub ?_,⟨r,rfl⟩⟩
  intro γ hγ
  have hh := hmem (⟨γ,hγ⟩:I) (Set.mem_univ _)
  rw [←hr] at hh
  exact hh

end FourierCharacterLine

end
end FourierBank
