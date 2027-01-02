/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Play.First
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Lab.Chord

/-! # Marks of weight vectors -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain

/-- 0-1 page. -/
def Binary (v : Weights) := ∀ i, v i = 0 ∨ v i = 1

theorem binary_ones : Binary ones := by intro; simp

/-- The internal set of reads of those pairs `p` with `p.1 = b`, `v p.2 = 1` and `p.2.val < n`. -/
@[internal] def marks (b : Bit) (v : Weights) (n : ℕˢ) : Reads :=
  ★(Finset.univ.filter fun p => p.1 = b ∧ v p.2 = 1 ∧ p.2.val < n)

theorem marks_zero (b v) : marks b v 0 = ∅ := by standardize; simp

theorem marks_mem (b v n) (u) : u ∈ marks b v n ↔
    ifst u = b ∧ v (isnd u) = 1 ∧ hval (isnd u) < n := by standardize; simp

open Classical in
theorem marks_step (b v i) : marks b v (hval i+1) =
    if v i = 1 then markMore (marks b v (hval i)) (ipair b i)
    else marks b v (hval i) := by
  split_ifs with h <;> standardize with h <;>
    ext ⟨u,j⟩ <;> simp only [Order.lt_add_one_iff, Fin.val_fin_le, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.val_fin_lt, Finset.mem_insert, Prod.mk.injEq,
        and_congr_right_iff] <;> by_cases k : j=i
  all_goals first | subst j; simp [h] | try simp [k]
  all_goals omega

namespace Deck
variable {d : Deck E}

/-- Subset and computed run agree. -/
def Melt (d : Deck E) :=
  ∀ b v, Binary v →
    d.run b v plus N ≈ᵣ[nGoal G] d.Y (marks b v N) plus

theorem First.melt (h : d.First) (p : d.Plays) : d.Melt := by
  intro b v binary
  have fold := cool.fold (p.fold b (linear v) plus)
  refine Ray.near_end (f:=d.run b v plus) (g:=fun j => d.Y (marks b v j) plus)
    (by rtrop) (by legal) (by legal) ?_ ?_
  · rw [marks_zero]
    refine Ray.Near.trans ?_ h.zero.symm
    unfold run; rtrop only [fold.zero]
  · intro i
    refine ⟨_,(fold.step i).mono (by rtrop),?_⟩
    rw [marks_step]
    rcases binary i with k|k
    · simp [atom,k,a_zero]; rfl
    · simp only [atom,linear_apply,k,a_one,ite_true]
      exact h.add _ _ (by simp [marks_mem])

omit [Deep G] in
theorem opposite_distance {F : Bay E (peak G)} {X Y X' Y'}
    (x : F.Beam X X') (y : F.Beam Y Y') :
    X'.d2 Y' =ₐ[peak G] X.d2 Y := by
  rw [Ray.d2_formula,Ray.d2_formula]
  trop only [x.opp.energy,y.opp.energy,x.splits y.fst,y.splits x.snd,Y.pair_comm X,Y.pair_comm X']

theorem Melt.eq (m : d.Melt) (b v s) (k : Binary v) :
    d.run b v s N ≈ᵣ[nGoal G] d.Y (marks b v N) s := by
  rcases signs s with rfl|rfl
  · exact m b v k
  · have e := opposite_distance (d.run_beam b v plus N)
      (d.Y_beam (marks b v N) plus)
    rw [rev_plus] at e; rtrop only [m b v k,e]

theorem First.mean (h : d.First) (p : d.Plays) (b s) :
    d.M b s ≈ᵣ[jGoal G] 0 := by
  have plusM : d.M b plus ≈ᵣ[jGoal G] 0 := by
    refine Ray.Near.trans ?_ (h.short (marks b ones N))
    rw [M,mul_on]; change pool.on (d.run b ones plus N) ≈ᵣ[_] _
    rw [Ray.Near, Gain.d2]
    xrtrop only [h.melt p b ones binary_ones]
  have e := (d.M_beam b plus).opp.energy
  rw [rev_plus] at e
  rcases signs s with rfl|rfl
  · exact plusM
  · rw [Ray.near_zero] at plusM ⊢
    rtrop only [e,plusM]

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
