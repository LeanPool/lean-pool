/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Grade.Rails
public import LeanPool.C185WholeSquare.C185Mix.Replacement

/-!
# Fibers in grade
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Square C185End C185Multi C185Mix C185Collar
namespace C185Grade
variable {N : ℕ}
/-- The first coordinates of a block's vertices lie in an interval of width `m`. -/
def fits (C : Finset (Column N)) (j : BlockID N) (m : ℕ) :=
  ∃ a : ℕ, ∀ v : Vert C j, a≤v.val.1.val ∧ v.val.1.val≤a+m

/-- A fiber in a horizontal span of m is an observed-coordinate projection
of an actual m-edge path. The projection uses no latent heights. -/
theorem fiber_contract (C : Finset (Column N)) (j : BlockID N) (m : ℕ) (h : fits C j m)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : ℝ) :
    C185Poisson.tv (groupMass C μ s j) (groupMass C ν s j) ≤
      C185Poisson.tv (cellMass m μ s) (cellMass m ν s) := by
  obtain ⟨a,h⟩ := h
  let g : Vert C j → Fin (m+1) := fun v => ⟨v.val.1.val-a,by have := h v; omega⟩
  have inj : Function.Injective g := by
    intro v w eq
    have e := congrArg Fin.val eq; change v.val.1.val-a=w.val.1.val-a at e
    have h1 := h v; have h2 := h w
    have x : v.val.1.val=w.val.1.val := by omega
    have key := congrArg (fun z : BlockID N => z.2.val) (v.property.trans w.property.symm)
    change v.val.1.val+v.val.2.val=w.val.1.val+w.val.2.val at key
    exact Subtype.ext (Prod.ext (Fin.ext x) (Fin.ext (by omega)))
  let idx : EdgesIn C j → Fin m := fun e => ⟨e.val.1.val-a,by
    have lo := h ⟨vLeft e.val,e.property.1⟩
    have up := h ⟨vRight e.val,e.property.2⟩
    change a≤e.val.1.val ∧ e.val.1.val≤_ at lo
    change a≤e.val.1.val+1 ∧ e.val.1.val+1≤_ at up
    omega⟩
  let obs := fun (y : Cell m) (e : EdgesIn C j) => y (idx e)
  have eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      groupMass C ρ s j = push obs (cellMass m ρ s) := by
    change groupMass C ρ s j = push obs (law (oneBlock m ρ) (cell m s))
    rw [push_observe _ _ (fun y => measurable_cell _ _ (measurableSet_singleton y))]
    have hm : Measurable (groupWord C s j) := by
      apply Measurable.of_eval; intro e; unfold groupWord C185Square.code
      exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
        (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
          measurable_const)
    have act (x : Fin (m+1) → ℝ) : groupWord C s j (x ∘ g) = obs (cell m s x) := by
      funext e
      change C185Square.code s (x _) (x _) = C185Square.code s (x _) (x _)
      congr 2
      apply Fin.ext
      have lo := (h ⟨vLeft e.val,e.property.1⟩).1
      change a≤e.val.1.val at lo
      change e.val.1.val+1-a = e.val.1.val-a+1; omega
    funext y
    have he := (sampled_pi ρ g inj).measureReal_preimage (hm (measurableSet_singleton
      y)).nullMeasurableSet
    refine he.symm.trans ?_
    apply congrArg ((oneBlock m ρ).real)
    ext x
    exact Iff.of_eq (congrArg (· ∈ ({y} : Set _)) (act x))
  rw [eq,eq]; apply push_contract

theorem rail_fits (N q : ℕ) (hq : 21 ≤ q) (j : BlockID N) : fits (columns N q hq) j (4*q+80) := by
  classical
  let C := columns N q hq
  have sep (v w : Vert C j) : w.val.1.val≤v.val.1.val+2*q+40 := by
    by_contra! big
    let x := v.val.1.val
    let k := x/q+1
    have qpos : 0<q := by omega
    have below : x/q*q≤x := Nat.div_mul_le_self ..
    have above : x < (x/q+1)*q := by simpa only [Nat.mul_comm q] using Nat.lt_mul_div_succ x qpos
    have up := w.val.1.isLt
    have fit : k<(N-40)/q := by
      apply Nat.le_div_iff_mul_le qpos |>.mpr
      dsimp [k]; rw [Nat.succ_mul,Nat.add_mul]; dsimp [x] at *; omega
    let col := rail N q hq ⟨k,fit⟩
    have cm : col∈C := Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
    have loc : col.val.val = k*q+20 := rfl
    have L : v.val.1.val ≤ col.val.val := by rw [loc]; dsimp [k,x] at *; omega
    have R : col.val.val < w.val.1.val := by rw [loc]; dsimp [k,x] at *; rw [Nat.add_mul] ; omega
    have same := congrArg Prod.fst (v.property.trans w.property.symm)
    have mem : col ∈ (blockID C w.val).1 := Finset.mem_filter.mpr ⟨cm,R⟩
    rw [←same] at mem
    exact (not_lt.mpr L) (Finset.mem_filter.mp mem).2
  by_cases ne : Nonempty (Vert C j)
  · obtain ⟨v⟩ := ne
    refine ⟨v.val.1.val-(2*q+40),fun w => ?_⟩
    have f := sep v w; have g := sep w v; omega
  · exact ⟨0,fun v => False.elim (ne ⟨v⟩)⟩
end C185Grade
