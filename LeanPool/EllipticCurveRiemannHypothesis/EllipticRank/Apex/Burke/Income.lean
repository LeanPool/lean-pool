/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Burke.Sky
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Burke.Single
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Shape
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Burke.Survey

/-! # Patches of a fleet and wet surveys -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Burke Die

open scoped Classical in
/-- The patch of the fleet `F` at the index `k` with coordinate functions `F.x k` and `F.y k` on the
slots. -/
def Fleet.patch (F : Fleet) (k : F.I) :
    Patch F.Slot (F.c k).l (F.c k).m (F.c k).n where
  x := F.x k
  y i r := F.y k r i
  ix := by simp [Fleet.x,Chunk.x]
  iy := by simp +contextual [Fleet.y,Chunk.y]
  ne := by simp [Fleet.x,Chunk.x,Fleet.y,Chunk.y]

variable {I : Type} [Fintype I] {l m n : ℕ}

open scoped Classical in
/-- Integrability (bounded by total X capacity). -/
theorem Burke.Patch.win_mean (P : Patch I l m n)
    {A : I → ℝ} (nn : ∀ i, 0 ≤ A i) :
    (iid A).Mean (fun z => (P.win z : ℝ)) ((iid A).avg (fun z => (P.win z : ℝ))) := by
  refine (Mean.sum (fun i => iid_first nn (P.x i))).of_le (fun z => Nat.cast_nonneg _) ?_
  intro z
  have h := (Burke.win (fun i j => z (P.x i j)) (fun i k => z (P.y i k))).le
  unfold win
  exact_mod_cast h

open scoped Classical in
/-- Expected marks at least scaled payoff in Wet chunk:
matrix `storm` or scalar `single`. -/
theorem Burke.Patch.win_est (P : Patch I l m n)
    (R : (Chunk.mk l m n).Slot → ℝ) {q : ℝ} (wet : Chunk.Wet R q)
    (t : ℝ) (tp : 0 < t)
    {A : I → ℝ} (high : ∀ i, 1 / q ≤ A i)
    (ax : ∀ i j, A (P.x i j) = t * R ((Chunk.mk l m n).x i j))
    (ay : ∀ i k, A (P.y i k) = t * R ((Chunk.mk l m n).y k i)) :
    t * Chunk.payoff R q ≤ (iid A).avg (fun z => (P.win z : ℝ)) := by
  have qp := wet.q_pos
  have ql := wet.q_le
  have nn i := le_trans (by positivity : 0 ≤ 1/q) (high i)
  have cost : t * Chunk.payoff R q = (1-20*q) * ∑ i, ∑ j, A (P.x i j) := by
    unfold Chunk.payoff
    simp_rw [ax, ←Finset.mul_sum]
    exact mul_left_comm ..
  rw [cost]
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero,mul_zero]
    exact (mean_const _ 0).le (P.win_mean nn) fun z => Nat.cast_nonneg _
  rcases wet.service pos with ⟨hl,hm,reach⟩|⟨a,b,ha,hb,hx,hy,ll,rr⟩
  · change l = 1 at hl
    change m = 1 at hm
    subst l m
    rw [Fin.sum_univ_one]
    refine le_trans ?_ (single nn
      (x := P.x 0) (y := P.y 0 0)
      (fun _ _ e => (P.ix e).2) (fun j => P.ne _ j _ _)
      (f := fun z => (P.win z : ℝ))
      (fun z h => by
        unfold win
        exact_mod_cast bonus_unit (fun i j => z (P.x i j)) (fun i k => z (P.y i k)) h)
      (fun z => Nat.cast_nonneg _) (P.win_mean nn))
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => nn _)
    have reach' : (∑ j, A (P.x 0 j)) ≤ 4*q*A (P.y 0 0) := by
      simp_rw [ax,ay, ←Finset.mul_sum]
      rw [mul_left_comm (4*q)]
      exact mul_le_mul_of_nonneg_left (reach _ _) tp.le
    cash [high (P.y 0 0)]
  · dsimp only at hx hy ll rr
    simp_rw [hx] at ax
    simp_rw [hy] at ay
    have lp : 0 < l := by cash
    let s : Sky l m n := {
      a := t*a
      b := t*b
      q := q
      wet := {
        q_pos := qp
        q_le := by cash
        n_pos := pos
        plenty := ll
        high := by rw [←ax ⟨0,lp⟩ ⟨0,pos⟩]; apply high
        b_pos := by positivity
        reach := by
          rw [←mul_add,mul_left_comm (l:ℝ),mul_left_comm (m:ℝ)]
          exact mul_le_mul_of_nonneg_left rr tp.le
      }
    }
    refine le_trans ?_ (P.storm nn s ax ay (P.win_mean nn))
    simp [s,ax,mul_assoc]

namespace Fleet

variable (F : Fleet)

open scoped Classical in
/-- Total packed bonus. -/
def income (h : F.I → ℝ) (z : State F.Slot) : ℝ :=
  ∑ k, h k * (F.patch k).win z

variable {F}

open scoped Classical in
/-- Classical decidability of equality of slots of `F`. -/
local instance (priority := high) (a b : F.Slot) : Decidable (a=b) := Classical.propDecidable _

open scoped Classical in
/-- Uniform register average of single-copy bonus covers any
strict lower bound on scaled payoff, if totals have enough margin. -/
theorem Wet.survey {R : F.Slot → ℝ} {q : ℝ} (w : F.Wet R q)
    {t : ℝ} (tp : 0 < t) (high : ∀ s, 1 / q ≤ t * R s)
    {h : F.I → ℝ} (hn : ∀ k, 0 ≤ h k)
    {b : ℝ} (hb : b < t * F.payoff R q h) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J] (i : J) (D : F.Slot → ℕ),
      (∀ s, Fintype.card J * (t*R s) + N ≤ D s) →
      b ≤ (∑ m : Reg J D, F.income h (m.copy i)) / Fintype.card (Reg J D) := by
  let A s := t * R s
  have nn : ∀ s, 0 ≤ A s := by
    rintro ⟨k,s⟩; exact mul_nonneg tp.le ((w k).rate s).le
  have mean := Mean.sum fun k => ((F.patch k).win_mean nn).scale (h k)
  unfold income
  refine Apex.survey nn _ ?_ ?_ mean (hb.trans_le ?_)
  · exact fun _ _ le => Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((F.patch k).win_mono le)) (hn k)
  · exact fun z => Finset.sum_nonneg fun _ _ => mul_nonneg (hn _) (Nat.cast_nonneg _)
  · rw [payoff,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((F.patch k).win_est (A := A) (fun s => R ⟨k,s⟩) (w k) _ tp high
        (fun _ _ => rfl) (fun _ _ => rfl)) (hn k)

end Fleet
end OAI.NumberTheory.EllipticRank.Apex
