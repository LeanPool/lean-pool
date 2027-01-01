/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Launch.Stock

/-! # Silent queues -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
open HX.Obj Tally

namespace Stock

open Classical in
/-- The internal finite set of `Dot` elements whose first coordinate has value less than `j`. -/
@[internal] def queue (j : ℕˢ) : HFinset Dot :=
  ★[f:=(inferInstance : HFinite Dot)](
    letI := f
    (Set.finite_univ.subset (Set.subset_univ {w | w.1.val < j})).toFinset)

@[simp] theorem queue_zero : queue 0 = ∅ := by standardize; simp

private theorem mem_moved {n : ℕ} {T : Type} (o j : Fin n) (s : Finset T)
    (full : ∀ x, x ∈ s) (i : Fin n) (x : T)
    {inj : Function.Injective fun u : T => (o,u)} :
    (i,x) ∈ Finset.map (Equiv.prodCongr (Equiv.swap o j) (Equiv.refl T)).toEmbedding
      (Finset.map ⟨fun u => (o,u),inj⟩ s) ↔ i = j := by
  constructor
  · intro h
    obtain ⟨_,hb,he⟩ := Finset.mem_map.mp h
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hb
    exact (congrArg Prod.fst he).symm.trans (Equiv.swap_apply_left _ j)
  · rintro rfl
    exact Finset.mem_map.mpr ⟨(o,x),Finset.mem_map.mpr ⟨x,full x,rfl⟩,
      Prod.ext (Equiv.swap_apply_left _ _) rfl⟩

theorem append (j : Block) :
    ∃ p, Rect (queue (hval j)) (queue (hval j+1))
      (himage p (ink full)) ∅ := by
  unfold Rect
  let k := first
  let p : HPerm Dot := ★(Equiv.prodCongr (Equiv.swap k j) (Equiv.refl _))
  refine ⟨p,?_⟩
  standardize; rintro ⟨i,x⟩
  by_cases e : i = j
  · refine Or.inr ⟨?_, (mem_moved _ j _ (fun u => ?_) i x).trans ?_⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, e, Finset.notMem_empty, lt_irrefl]
    · exact (Set.Finite.mem_toFinset _).mpr (by simp)
    · refine iff_of_true e ((Set.Finite.mem_toFinset _).mpr ?_)
      subst e; exact Nat.lt_succ_self i.val
  · refine Or.inl ⟨?_, (mem_moved _ j _ (fun u => ?_) i x).trans ?_⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      omega
    · exact (Set.Finite.mem_toFinset _).mpr (by simp)
    · simp only [e, Finset.notMem_empty]

theorem card_bound (s : HFinset Dot) :
    (HFinset.card s : ℝˢ) ≤ repeats * (2 * (N : ℝˢ)) := by
  standardize; simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ s)

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C} {V : C.Obj}
variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

local instance : G.Small Block := Scale.small_hFin (by trop)

variable (Z : (room T pos).Ray) (fixed : ∀ p, Z.pull p = Z) (m : Z.Mild (nGoal G))
include fixed m

theorem silent_step (i : Block) :
    Z.pair (z.X full) ≤ₐ[rich G] Z.pair (z.pool (queue (hval i+1))) -
      Z.pair (z.pool (queue (hval i))) := by
  obtain ⟨p,r⟩ := append i
  have a := (z.skew r).near
  rw [z.none, Ray.plus_zero] at a
  have h : Z.Mild (rich G) := by rtrop
  obtain ⟨g,b⟩ := z.perm p (ink full)
  have c := b.pair_r h
  have d := Z.pull_pair g (z.pool (himage p (ink full)))
  rw [fixed] at d; rw [d] at c
  unfold X
  trop only [a.pair_r h,c,Z.super (z.pool (queue (hval i))) (z.pool (himage p (ink full)))]

theorem silent : Z.pair (z.X full) ≤ₐ[ruby G] 0 := by
  have h : G.res (hcard Block) * Z.pair (z.X full)
      ≤ₐ[rich G] Z.pair (z.pool (queue repeats)) - Z.pair (z.pool (queue 0)) := by
    rw [← Scale.sum_const, ← (show Legal (fun j => Z.pair (z.pool (queue j))) by legal).sum_step]
    have sm : G.res (hcard Block) ≼ₐ[rich G] 1 := by rtrop
    focus_sum; exact z.silent_step Z fixed m
  rw [queue_zero,z.none,Ray.pair_zero,sub_zero,hcard_hFin] at h
  xrtrop only [h,Z.cs (z.pool (queue repeats)),z.rise (queue repeats),card_bound (queue repeats),m]

end Stock
end OAI.NumberTheory.RankCircuits.XTR.Player
