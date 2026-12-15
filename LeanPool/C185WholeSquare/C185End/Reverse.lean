/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185End.Geometry

/-!
# Reverse in end
-/

@[expose] public section
open MeasureTheory Set C185Screen
noncomputable section
namespace C185End
variable {k : ℕ} {I : Type*} [Fintype I] (p : Fin (k + 22) ↪ I)
omit [Fintype I] in
theorem meas_loc (s : ℝ) (e : E k) : Measurable (fun x => loc p s x e) := by
  unfold loc C185Square.code
  apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
    measurable_const
omit [Fintype I] in
private theorem event_meas (s : ℝ) (t : Fin 10) : MeasurableSet (event p s t) := by
  classical
  let F (z : Pair I) (j : Fin 10) := decide (safe (bank p) s z j)
  have hm (j : Fin 10) : MeasurableSet {z | safe (bank p) s z j} := by
    simp only [safe,ofPred_forall,ofPred_and]
    apply MeasurableSet.iInter; intro _
    exact (measurableSet_le measurable_const (by fun_prop)).inter (measurableSet_le
      measurable_const (by fun_prop))
  have hf : Measurable F := by
    apply Measurable.of_eval; intro j
    have eq : (fun z => F z j) = (fun z => if safe (bank p) s z j then true else false) := by
      funext z; by_cases h : safe (bank p) s z j <;> simp [F,h]
    rw [eq]; exact Measurable.ite (hm j) measurable_const measurable_const
  let D := {y : Fin 10 → Bool | chosen {j | y j=true}=some t}
  have eq : event p s t = F ⁻¹' D := by ext z; simp [event,pick,D,F]
  rw [eq]; exact hf (Set.to_countable _).measurableSet
/-- Fifth-order bound on failure to find a shared safe cut on the long side. -/
def errOne (c s : ℝ) := 2 * (Fintype.card (Fin 5 ↪ Fin 20) : ℝ) * (c*s)^5
theorem terminal_screen {V : Type*} [Finite V]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r s : ℝ}
    (H : C185Physical.LinearTail μ c r) (hs : 0 ≤ s) (h1 : s ≤ 1) (hr : s ≤ r)
    (v : (I → ℝ) → V) (hv : ∀ b, MeasurableSet (fiber v b)) (he : freeExt p v) :
    let P := C185Collar.iid μ I
    let f := dataW p s
    let g := fun x => loc p s x (central k)
    C185Poisson.tv (C185Collar.law P (fun x => (keep f v x,g x)))
      (fun y => C185Collar.law P (keep f v) y.1 * kernel P f g 0 y.1.1 y.2) ≤ errOne c s := by
  classical
  let _ := Fintype.ofFinite V
  intro P f g
  let M := joint P f
  have hf (w) : MeasurableSet (fiber f w) := (Measurable.of_eval fun (e : Buf k) => meas_loc p
    s e.val) (measurableSet_singleton w)
  have hg (a) : MeasurableSet (fiber g a) := meas_loc p s (central k) (measurableSet_singleton a)
  have hobs (y) : MeasurableSet (fiber (obs f v g) y) := by
    rcases y with ⟨⟨w,b⟩,a⟩
    have : fiber (obs f v g) ((w,b),a) = ((fiber f w ∩ fiber v b) ∩ fiber g a) ×ˢ univ := by
      ext z; simp [fiber,obs,keep]
    rw [this]; exact (((hf w).inter (hv b)).inter (hg a)).prod MeasurableSet.univ
  have hfresh (y) : MeasurableSet (fiber (fresh f v g) y) := by
    rcases y with ⟨⟨w,b⟩,a⟩
    have : fiber (fresh f v g) ((w,b),a) = (fiber f w ∩ fiber v b) ×ˢ fiber g a := by
      ext z; simp [fiber,fresh,keep]
    rw [this]; exact ((hf w).inter (hv b)).prod (hg a)
  have da : C185Collar.law M (obs f v g) = _ := funext (obs_law P f v g hf hv hg)
  have db : C185Collar.law M (fresh f v g) = _ := funext (fresh_law P f v g hf hv hg 0)
  rw [← da,← db]
  have dis : Pairwise (fun i j => Disjoint (event p s i) (event p s j)) := by
    intro i j hij; exact Set.disjoint_left.mpr fun _ hi hj => hij (Option.some.inj
      (hi.symm.trans hj))
  have same (t y) : M.real (fiber (obs f v g) y ∩ event p s t) = M.real (fiber (fresh f v g) y
    ∩ event p s t) := by
    rw [joint_event P f _ ((hobs y).inter (event_meas p s t)),
      joint_event P f _ ((hfresh y).inter (event_meas p s t))]
    apply Finset.sum_congr rfl; intro w _
    apply congrArg (fun u : ℝ => (P.real (fiber f w))⁻¹ * u)
    apply piece_exchange P f w (hf w) _ (event_meas p s t) (swap p t)
      (splice_prior μ _) (splice_invol _) (event_stays p s t)
    · intro z hz hA hB
      have eq := buffer_preserved p hs h1 t z hz (hA.trans hB.symm)
      exact ⟨eq.1.trans hA,eq.2.trans hB⟩
    · exact hobs
    · intro z hz hA hB
      have eq := buffer_preserved p hs h1 t z hz (hA.trans hB.symm)
      exact Prod.ext (Prod.ext eq.1 (exterior_fixed p v he t z)) (center_swaps p s t z)
  apply (exchange_bound M _ _ hobs hfresh _ (event_meas p s) dis same).trans
  let : IsFiniteMeasure M := joint_finite P f
  have sub : (⋃ t, event p s t)ᶜ ⊆ {z | ¬∃ j, safe (bank p) s z j} := by
    intro z hz ex
    have hh : {j | safe (bank p) s z j}.Nonempty := ex
    exact hz (mem_iUnion.mpr ⟨hh.choose,by simp [event,pick,chosen,hh]⟩)
  exact (measureReal_mono (μ := M) sub (measure_ne_top M _)).trans (barrier_bound H hs hr f hf
    (bank p))
end C185End
