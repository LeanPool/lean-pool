/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzuBlockTransfer

/-! All measurable events of each complete, consecutive physical-duration
vector, integrated against the CP10 transition product and its very
idealVisit conditional rows. Includes either color at the selected crossing. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasureTheory A62U12.Family A62U12.Bridge Set
open scoped ENNReal NNReal
theorem slot_injective (b : Bool) : Function.Injective (slot b) := by
  intro i j e;have c := congrArg Prod.fst e;have d := congrArg Prod.snd e
  cases b <;> simp [slot] at c d <;> omega
theorem product_face {I J X : Type*} [Fintype J] [MeasurableSpace X] (f : J ↪ I) (m : I → Measure X)
    [∀ i, IsProbabilityMeasure (m i)] :
    (Measure.infinitePi m).map (fun v j => v (f j))=Measure.pi (fun j => m (f j)) := by
  classical
  rw [←Measure.infinitePi_eq_pi];apply Measure.eq_infinitePi;intro s t ht
  let E (i : I) := if hi : i∈Set.range f then t hi.choose else univ
  have e j : E (f j)=t j := by
    dsimp [E]
    rw [dite_eq_left (Set.mem_range_self j)]
    congr 1
    apply f.injective
    exact (Set.mem_range_self j).choose_spec
  have eq : (fun (v : I→X) j => v (f j)) ⁻¹' ((s:Set J).pi t)=((s.map f:Set I).pi E) := by
    ext v;constructor
    · intro h i hi;obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi;rw [e];exact h j hj
    · intro h j hj;rw [←e j];exact h (f j) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
  have mE : ∀ i ∈ s.map f, MeasurableSet (E i) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    rw [e]
    exact ht j hj
  rw [Measure.map_apply (Measurable.of_eval (fun j : J => measurable_pi_apply
    (f j))) (.pi s.countable_toSet ht), eq, Measure.infinitePi_pi _ mE, Finset.prod_map]
  exact Finset.prod_congr rfl (fun j _ => congrArg (m (f j)) (e j))
/-- Embed the indices of a finite visit block into the phase-and-cycle coordinates. -/
def slotEmb (b : Bool) (n : ℕ) : Fin (n+1)↪Ix :=
  ⟨fun i => slot b i.val,fun i j h => Fin.ext
    (by exact_mod_cast ((slot_injective b h) : (i.val:ℤ)=j.val))⟩
/-- Read holding times at the coordinates of the first `n+1` visits. -/
def visitBlock (b : Bool) (n : ℕ) (v : Holds) := fun i : Fin (n+1) => v (slotEmb b n i)
/-- Independent product of ideal visit-duration laws conditional on a finite buffer block. -/
def oldRows (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (b : Bool) (n : ℕ) (x : Fin
    (n + 1) → Buffer k) :=
  Measure.pi (fun i : Fin (n+1) =>
    clockVol.withDensity (fun t => idealVisit k (s2 k c hc) ((((slotEmb b n i).1,x i):Reg k),t)))
theorem original_visit_block (k c hc b n) (E : Set (Fin (n + 1) → ℝ≥0))
    (mE : MeasurableSet E) :
    ((indexed k c hc).map (visitBlock b n)) E =
      ∑ x : Fin (n + 1) → Buffer k, blockMass k b (pad x) n * oldRows k c hc b n x E := by
  let F (x : Fin (n + 1) → Buffer k) := oldRows k c hc b n x E
  have mV : Measurable (visitBlock b n) := Measurable.of_eval (fun i => measurable_pi_apply _)
  have eq (w : Env k) :
    (conditional k c hc w).map (visitBlock b n) = oldRows k c hc b n (visitWords k b n w) :=
    product_face (slotEmb b n) (siteLaw k c hc w)
  rw [Measure.map_apply mV mE, indexed,
    Measure.bind_apply (mV mE) (conditional_meas ..).aemeasurable]
  have val (w : Env k) :
    conditional k c hc w (visitBlock b n ⁻¹' E) = F (visitWords k b n w) := by
    rw [← Measure.map_apply mV mE, eq]
  simp_rw [val];
  rw [← lintegral_map (measurable_of_countable F) (visitWords_meas k b n), lintegral_fintype]
  apply Finset.sum_congr rfl; intro x _; rw [visitWords_atom]; exact mul_comm _ _
end A62U12.Ideal
