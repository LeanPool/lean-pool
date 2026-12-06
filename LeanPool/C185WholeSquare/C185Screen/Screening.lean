/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Screen.Geometry
public import LeanPool.C185WholeSquare.C185Screen.Reverse
public import LeanPool.C185WholeSquare.C185Screen.Exchange

/-!
# Local screening

Bound the cost of replacing an omitted letter using its buffer.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace C185Screen
/-- Two buffers of twenty ternary letters each. -/
abbrev Wrd := Bool → Fin 20 → Fin 3
/-- Fifth-order bound for failure to find a safe cut on each side of the omitted letter. -/
def err (c s : ℝ) := 4 * (Fintype.card (Fin 5 ↪ Fin 20) : ℝ) * (c*s)^5
theorem local_screening {I V : Type*} [Fintype I] [Finite V] (p : Fin 42 ↪ I)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r s : ℝ}
    (H : C185Physical.LinearTail μ c r) (hs : 0 ≤ s) (h1 : s ≤ 1) (hr : s ≤ r)
    (v : (I → ℝ) → V) (hv : ∀ b, MeasurableSet (fiber v b)) (he : Exterior p v) :
    let P := C185Collar.iid μ I
    let f := buf p s
    let g := fun x => letter p s x 20
    C185Poisson.tv (C185Collar.law P (fun x => (keep f v x,g x)))
      (fun y => C185Collar.law P (keep f v) y.1 * kernel P f g 0 y.1.1 y.2) ≤ err c s := by
  classical
  let _ := Fintype.ofFinite V
  intro P f g
  let M := joint P f
  have hf (w) : MeasurableSet (fiber f w) := measurable_buf p s (measurableSet_singleton w)
  have hg (a) : MeasurableSet (fiber g a) := measurable_letter p s 20 (measurableSet_singleton a)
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
  have dis : Pairwise (fun i j => Disjoint (piece p s i) (piece p s j)) := by
    intro i j hij; apply Set.disjoint_left.mpr
    intro z hi hj
    exact hij (Prod.ext (Option.some.inj (hi.1.symm.trans hj.1))
      (Option.some.inj (hi.2.symm.trans hj.2)))
  have same (t y) : M.real (fiber (obs f v g) y ∩ piece p s t) =
      M.real (fiber (fresh f v g) y ∩ piece p s t) := by
    rw [joint_event P f _ ((hobs y).inter (measurable_piece p s t)),
      joint_event P f _ ((hfresh y).inter (measurable_piece p s t))]
    apply Finset.sum_congr rfl; intro w _
    apply congrArg (fun u : ℝ => (P.real (fiber f w))⁻¹ * u)
    apply piece_exchange P f w (hf w) _ (measurable_piece p s t) (changePair p t)
      (splice_prior μ _) (splice_invol _) (piece_stays p s t)
    · intro z hz hA hB
      have eq := unchanged_buffer p hs h1 t z hz (hA.trans hB.symm)
      exact ⟨eq.1.trans hA,eq.2.trans hB⟩
    · exact hobs
    · intro z hz hA hB
      have eq := unchanged_buffer p hs h1 t z hz (hA.trans hB.symm)
      exact Prod.ext (Prod.ext eq.1 (splice_exterior p v he t z)) (splice_center p s t z)
  apply (exchange_bound M _ _ hobs hfresh _ (measurable_piece p s) dis same).trans
  let : IsFiniteMeasure M := joint_finite P f
  have hmono := measureReal_mono (μ := M) (no_piece p s) (measure_ne_top M _)
  have hun := measureReal_union_le (μ := M)
    {z | ¬∃ j, safe (side p false) s z j} {z | ¬∃ j, safe (side p true) s z j}
  apply hmono.trans (hun.trans ?_)
  have L := barrier_bound H hs hr f hf (side p false)
  have R := barrier_bound H hs hr f hf (side p true)
  unfold err; dsimp only [M,P] at *; linarith
end C185Screen
