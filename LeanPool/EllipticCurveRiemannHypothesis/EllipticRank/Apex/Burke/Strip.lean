/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Burke.Run

/-! # Strips with rain and drain steps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke

open scoped Classical in
/-- The two directions of flow, `rain` and `drain`. -/
inductive Side | rain | drain

open scoped Classical in
/-- Locations in a state `I → ℕ` for vertical, horizontal, and bulk variables. -/
structure Strip (I : Type) (l m : ℕ) where
  /-- The state location of each vertical variable. -/
  v : Fin l → I
  /-- The state location of each horizontal variable. -/
  h : Fin m → I
  /-- The state location of each bulk variable. -/
  bulk : Fin l → Fin m → I
  iv : Function.Injective v
  ih : Function.Injective h
  ib {i k j f} : bulk i k = bulk j f → i=j ∧ k=f
  vh (i k) : v i ≠ h k
  bv (i k j) : bulk i k ≠ v j
  bh (i k j) : bulk i k ≠ h j

namespace Strip

variable {I : Type} {l m : ℕ}
variable (s : Strip I l m) (d : Side)

open scoped Classical in
/-- Cell update. -/
def step (k : Fin m) (i : Fin l) : State I → State I :=
  match d with
  | .rain => turn (s.v i) (s.bulk i k) (s.h k)
  | .drain => turn (s.v i) (s.h k) (s.bulk i k)

open scoped Classical in
/-- The state obtained from `z` by running the steps of column `k` through the last row. -/
def col (k : Fin m) (z) := run (s.step d k) z (Fin.last l)

open scoped Classical in
/-- Final state. -/
def flow (z) := run (s.col d) z (Fin.last m)

variable (k : Fin m) (i : Fin l)

open scoped Classical in
theorem stable [Fintype I] {A : I → ℝ}
    (cond : ∀ i k, match d with
      | .rain => ratio (A (s.h k)) = ratio (A (s.v i)) * ratio (A (s.bulk i k))
      | .drain => ratio (A (s.bulk i k)) = ratio (A (s.v i)) * ratio (A (s.h k))) :
    Stable A (s.flow d) := by
  refine stable_run (f := s.col d) (fun k => stable_run ?_ _) _
  intro i
  cases d
  · exact stable_turn (cond i k) (s.bv _ _ _).symm (s.vh _ _) (s.bh _ _ _)
  · exact stable_turn (cond i k) (s.vh _ _) (s.bv _ _ _).symm (s.bh _ _ _).symm

open scoped Classical in
theorem fixed (z : State I) {a : I} (v : a ≠ s.v i) (h : a ≠ s.h k)
    (b : a ≠ s.bulk i k) : s.step d k i z a = z a := by
  cases d <;> simp [step,turn,v,h,b]

open scoped Classical in
theorem outside (z) {a : I} (v : ∀ i, a ≠ s.v i) (h : ∀ k, a ≠ s.h k)
    (b : ∀ i k, a ≠ s.bulk i k) : s.flow d z a = z a :=
  run_fixed _ (fun _ _ => run_fixed _ (fun _ _ => s.fixed d _ _ _ (v _) (h _) (b _ _)) _) _

open scoped Classical in
/-- The state obtained from `z` by running the column maps up to the column `k`. -/
def grid (z) (k) := run (s.col d) z k
open scoped Classical in
/-- The state obtained from the grid at the previous column by running the steps of `k`. -/
def scan (z) (k : Fin m) := run (s.step d k) (s.grid d z k.castSucc)

open scoped Classical in
theorem top (z) : s.scan d z k 0 (s.h k) = z (s.h k) :=
  run_before _ _ (fun _ e _ => run_fixed _ (fun _ _ =>
    s.fixed d _ _ _ (s.vh _ _).symm (s.ih.ne e) (s.bh _ _ _).symm) _)

open scoped Classical in
theorem cell (z) : s.scan d z k i.castSucc (s.bulk i k) = z (s.bulk i k) := by
  rw [scan,run_before]
  · exact run_before _ _ (fun _ e _ => run_fixed _ (fun _ _ =>
      s.fixed d _ _ _ (s.bv _ _ _) (s.bh _ _ _) (fun p => e (s.ib p).2)) _)
  · exact fun _ e _ => s.fixed d _ _ _ (s.bv _ _ _) (s.bh _ _ _) (fun p => e (s.ib p).1)

open scoped Classical in
theorem left (z) : s.scan d z k i.castSucc (s.v i) = s.grid d z k.castSucc (s.v i) :=
  run_before _ _ (fun _ e _ => s.fixed d _ _ _ (s.iv.ne e) (s.vh _ _) (s.bv _ _ _).symm)

open scoped Classical in
theorem right (z) : s.scan d z k i.succ (s.v i) = s.grid d z k.succ (s.v i) := by
  rw [grid,run_succ]
  symm
  exact run_after _ _ (fun _ e _ => s.fixed d _ _ _ (s.iv.ne e) (s.vh _ _) (s.bv _ _ _).symm)

open scoped Classical in
/-- The integer increment `x` for rain and `-x` for drain. -/
def δ (x : ℕ) : ℤ := match d with
  | .rain => x
  | .drain => -(x:ℤ)

open scoped Classical in
/-- Consistency of increments around a cell. -/
theorem flux (z) :
    δ d (s.scan d z k i.succ (s.h k)) =
      δ d (s.scan d z k i.castSucc (s.h k)) +
      s.grid d z k.castSucc (s.v i) - s.grid d z k.succ (s.v i) := by
  rw [←left, ←right]
  unfold scan
  rw [run_succ]
  cases d
  · simp [step,turn,δ,(s.vh i k).symm,(s.bh i k k).symm]
    omega
  · simp [step,turn,δ]
    omega

variable (p : ℤ) (z : State I)

open scoped Classical in
/-- Height: integrate on top then down. -/
def level (k : Fin (m + 1)) (i : Fin (l + 1)) : ℤ :=
  run (fun r a => a - s.grid d z k (s.v r))
    (run (fun j a => a + δ d (z (s.h j))) p k) i

open scoped Classical in
theorem level_succ (j) :
    s.level d p z j i.succ = s.level d p z j i.castSucc - s.grid d z j (s.v i) :=
  run_succ ..

open scoped Classical in
theorem level_top (j : Fin m) :
    s.level d p z j.succ 0 = s.level d p z j.castSucc 0 + δ d (z (s.h j)) :=
  run_succ (fun j a => a + δ d (z (s.h j))) p j

open scoped Classical in
theorem level_next (r) :
    s.level d p z k.succ r = s.level d p z k.castSucc r +
      δ d (s.scan d z k r (s.h k)) := by
  induction r using Fin.induction with
  | zero => rw [level_top,top]
  | succ i ih => rw [level_succ,level_succ,ih,flux]; omega

open scoped Classical in
theorem rain :
    s.level .rain p z k.succ i.succ =
      min (s.level .rain p z k.castSucc i.castSucc)
        (s.level .rain p z k.castSucc i.succ + z (s.bulk i k)) := by
  rw [level_next,level_succ,←left]
  have hit : s.scan .rain z k i.succ (s.h k) =
      min (s.scan .rain z k i.castSucc (s.v i)) (z (s.bulk i k)) := by
    rw [←cell s .rain k i z]
    unfold scan
    rw [run_succ]
    simp [step,turn,(s.vh i k).symm,(s.bh i k k).symm]
  rw [hit]
  simp only [δ]; omega

open scoped Classical in
theorem drain :
    s.level .drain p z k.succ i.succ =
      min (s.level .drain p z k.succ i.castSucc)
        (s.level .drain p z k.castSucc i.succ) - z (s.bulk i k) := by
  have hit : s.scan .drain z k i.succ (s.h k) =
      s.scan .drain z k i.castSucc (s.h k) -
        min (s.scan .drain z k i.castSucc (s.v i))
          (s.scan .drain z k i.castSucc (s.h k)) + z (s.bulk i k) := by
    rw [←cell s .drain k i z]
    unfold scan
    rw [run_succ]; simp [step,turn]
  rw [level_next,level_next,level_succ,←left,hit]
  simp only [δ]; omega

open scoped Classical in
theorem last_top :
    s.level d p z (Fin.last m) 0 = p + ∑ k, δ d (z (s.h k)) :=
  tel (fun k => s.level d p z k 0) _ (s.level_top d p z)

open scoped Classical in
theorem last_base :
    s.level d p z (Fin.last m) (Fin.last l) =
      s.level d p z (Fin.last m) 0 - ∑ i, (s.flow d z (s.v i):ℤ) := by
  rw [sub_eq_add_neg, ←Finset.sum_neg_distrib]
  exact tel _ _ (fun i => (s.level_succ d i p z _).trans (sub_eq_add_neg ..))

end Strip
end Burke
end OAI.NumberTheory.EllipticRank.Apex
