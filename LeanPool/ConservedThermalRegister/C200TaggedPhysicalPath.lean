/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200RoutedPhysical

/-! # Original signed physical marks are the observer used by the capacity theorem -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open U3 Finset Jump

/-- Execute one unbounded raw proposal, allowing signed multiplicity 0
(rejection), 1 or −1. For a fixed trace, the columns are exactly those of
the native CTMC, including anchors and cross-block triples. -/
def markedStep {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (x : Fin (d + 2) → ℤ)
    (j : PhysicalLabels d m) (q : ℤ) : Fin (d + 2) → ℤ :=
  let len := (design_size hm hd).2.2.2.1
  fun i => x i + q * physicalCol d m j (Fin.cast len.symm i)

/-- Only individually tagged dry contacts produce a signed counter update.
The original two anchors have weight zero and the original triples have no tag. -/
def markedValue {d m : ℕ} (j : PhysicalLabels d m) (q : ℤ) : G d :=
  match j with
  | .inl _ => 0
  | .inr c => ((physicalW d (site (design d m) c) * q : ℤ) : G d)

theorem marked_charge {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (x : Fin (d + 2) → ℤ)
    (j : PhysicalLabels d m) (q : ℤ) :
    specimenCharge (markedStep hm hd x j q) = specimenCharge x + markedValue j q :=
  by
  let dry := fun i : Fin d => x i.succ.succ
  let len := (design_size hm hd).2.2.2.1
  cases j with
  | inl j =>
    let t : Move d := .triple j.val (by omega) q
    have e :
      (fun i : Fin d => markedStep hm hd x (.inl j) q i.succ.succ) = dry + displacement t :=
      by
      funext i
      change
        x i.succ.succ +
            q *
              (2 * (if j.val = i.val + 2 then 1 else 0) -
                  (if j.val + 1 = i.val + 2 then 1 else 0) +
                2 * (if j.val + 2 = i.val + 2 then 1 else 0)) =
          x i.succ.succ +
            (((if i.val + 2 = j.val then 2 * q else 0) +
                (if i.val + 2 = j.val + 1 then -q else 0)) +
              (if i.val + 2 = j.val + 2 then 2 * q else 0))
      split_ifs <;> omega
    unfold specimenCharge; rw [e, accepted_increment]; rfl
  | inr c =>
    let s := site (design d m) c
    have hs : s < d + 2 := (site_bound (design d m) c).trans_eq len
    have e :
      (fun i : Fin d => markedStep hm hd x (.inr c) q i.succ.succ) = dry + pulse d s q :=
      by
      funext i
      change
        x i.succ.succ + q * (if s = i.val + 2 then 1 else 0) =
          x i.succ.succ + (if i.val + 2 = s then q else 0)
      split_ifs <;> omega
    unfold specimenCharge; rw [e, Q_add, Q_pulse d s hs]; rfl

/-- Endpoint and non-resetting current after the accepted/rejected labeled
attempts. The *same* history is used at every requested report date. -/
def markRun {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) :
    (Fin (d + 2) → ℤ) → List (PhysicalLabels d m × ℤ) → (Fin (d + 2) → ℤ) × G d
  | x, [] => (x, 0)
  | x, (j, q) :: es =>
    let st := markRun hm hd (markedStep hm hd x j q) es
    (st.1, markedValue j q + st.2)

theorem markRun_balance {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (x : Fin (d + 2) → ℤ)
    (es : List (PhysicalLabels d m × ℤ)) :
    specimenCharge (markRun hm hd x es).1 = specimenCharge x + (markRun hm hd x es).2 := by
  induction es generalizing x with
  | nil => simp [markRun]
  | cons e es ih => obtain ⟨j, q⟩ := e; simp only [markRun]; rw [ih, marked_charge, add_assoc]

/-- The actual exported negative tagged sums at arbitrary read prefixes
are identically the charge-report vector consumed by the mapped physical
decoder. A closed hold may be any charge-conserving raw trajectory. -/
theorem marked_exports {d m K : ℕ} (hm : 0 < m) (hd : m ≤ d) (word : G d)
    (blank held : Fin (d + 2) → ℤ)
    (closed : specimenCharge held = specimenCharge (writePoint word blank))
    (es : List (PhysicalLabels d m × ℤ)) (ticks : Fin K → ℕ) :
    (fun i => -(markRun hm hd held (es.take (ticks i))).2) =
      specimenReports word blank (fun i => (markRun hm hd held (es.take (ticks i))).1) :=
  by
  funext i; unfold specimenReports
  rw [markRun_balance, closed, writePoint_charge]; abel
end C200.Physical.Patch.Array
