/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Growth
public import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.WidthDropTwentyFinal

/-!
# Branching the trace of a marked fixed point

A polynomial of a scaled star can be inserted in the trace. When the marked point
is fixed, branching replaces the polynomial by its value on the added box.
-/

public section

namespace Lieb.Tableau

open Equiv Finset MonoidAlgebra Polynomial

variable {n : ℕ}

theorem trSpecht_single (p : Nat.Partition n) (σ : Perm (Fin n)) (z : ℂ) :
    trSpecht p (single σ z) = z * spechtChar p σ := by
  rw [trSpecht, trace_spechtAct]
  simp [coeff_single, Finsupp.single_apply]

theorem trSpecht_add (p : Nat.Partition n) (a b : MonoidAlgebra ℂ (Perm (Fin n))) :
    trSpecht p (a + b) = trSpecht p a + trSpecht p b := by
  simp only [trSpecht, trace_spechtAct, MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul,
    sum_add_distrib]

theorem trSpecht_sum {ι : Type*} (p : Nat.Partition n) (s : Finset ι)
    (a : ι → MonoidAlgebra ℂ (Perm (Fin n))) :
    trSpecht p (∑ i ∈ s, a i) = ∑ i ∈ s, trSpecht p (a i) := by
  simpa only [one_smul, one_mul] using trSpecht_sum_smul p s (fun _ => 1) a

theorem trSpecht_mul_idem (p : Nat.Partition n) (a : MonoidAlgebra ℂ (Perm (Fin n))) :
    trSpecht p (a * centralIdempotent p) = trSpecht p a := by
  rw [trSpecht_mul_comm, trSpecht_centralIdempotent_mul]

open Classical in
/-- Immediate predecessors in the Young graph. -/
@[expose] noncomputable def parents (p : Nat.Partition (n + 1)) : Finset (Nat.Partition n) :=
  univ.filter fun q => YoungDiagram.ofPartition q ∈ removableSubdiagrams
    (YoungDiagram.ofPartition p)

theorem trSpecht_branch (p : Nat.Partition (n + 1)) (a : MonoidAlgebra ℂ (Perm (Fin n))) :
    trSpecht p (blockLeftAlg (Nat.le_succ n) a) = ∑ q ∈ parents p, trSpecht q a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [trSpecht, trace_spechtAct]
  | add a b ha hb => rw [map_add, trSpecht_add, ha, hb, ← sum_add_distrib]; simp_rw [trSpecht_add]
  | single σ z =>
    rw [blockLeftAlg_single, blockPerm_one_right, trSpecht_single,
      spechtChar_embedPerm_eq_sum_cover,
      mul_sum]
    exact sum_congr rfl fun q _ => (trSpecht_single q σ z).symm

theorem trSpecht_project_branch (p : Nat.Partition (n + 1)) (q : Nat.Partition n)
    (a : MonoidAlgebra ℂ (Perm (Fin n))) :
    trSpecht p (proj (Nat.le_succ n) q * blockLeftAlg (Nat.le_succ n) a) =
      if q ∈ parents p then trSpecht q a else 0 := by
  rw [proj, ← map_mul, trSpecht_branch]
  have h : ∀ r, trSpecht r (centralIdempotent q * a) =
      if q = r then trSpecht r a else 0 := by
    intro r
    by_cases he : q = r
    · subst q
      rw [trSpecht_centralIdempotent_mul, ite_eq_left rfl]
    rw [ite_eq_right he, ← trSpecht_centralIdempotent_mul, ← mul_assoc,
      centralIdempotent_mul_of_ne (Ne.symm he), zero_mul]
    simp [trSpecht, trace_spechtAct]
  simp_rw [h]
  exact sum_ite_eq _ _ _

theorem aeval_action (Q : ℂ[X]) {a v : MonoidAlgebra ℂ (Perm (Fin n))} {t : ℂ}
    (h : a * v = t • v) : aeval a Q * v = Q.eval t • v := by
  induction Q using Polynomial.induction_on with
  | C c => rw [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, eval_C]
  | add b c hb hc => rw [map_add, add_mul, hb, hc, eval_add, add_smul]
  | monomial m c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_assoc, h, mul_smul_comm, ih, smul_smul,
      eval_mul (p := C c * X ^ m), eval_X, mul_comm t]

theorem trSpecht_branch_poly (p : Nat.Partition (n + 1)) (Q : ℂ[X]) (z : ℂ)
    (a : MonoidAlgebra ℂ (Perm (Fin n))) :
    trSpecht p (aeval (z • jucysMurphy (n + 1) (Fin.last n)) Q *
      blockLeftAlg (Nat.le_succ n) a) =
      ∑ q ∈ parents p, Q.eval (z * ((contentSum p : ℂ) - contentSum q)) * trSpecht q a := by
  set b := blockLeftAlg (Nat.le_succ n) a
  set P := aeval (z • jucysMurphy (n + 1) (Fin.last n)) Q
  have hsum : P * b = ∑ q : Nat.Partition n, P * (proj (Nat.le_succ n) q * b) := by
    rw [← mul_sum, ← sum_mul, sum_proj, one_mul]
  have hr : univ.filter (fun q => q ∈ parents p) = parents p := by ext; simp
  rw [hsum, trSpecht_sum, ← hr, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  have hJ := jucysMurphy_mul_eq_smul (Nat.lt_succ_self n) q p
    (v := proj (Nat.le_succ n) q * centralIdempotent p)
    (show proj (Nat.le_succ n) q * _ = _ by rw [← mul_assoc, proj_self])
    (by rw [blockLeftAlg_refl, ← mul_assoc, ← centralIdempotent_mul_comm, mul_assoc,
      centralIdempotent_mul_self])
  have hQ : P * (proj (Nat.le_succ n) q * centralIdempotent p) =
      Q.eval (z * ((contentSum p : ℂ) - contentSum q)) •
        (proj (Nat.le_succ n) q * centralIdempotent p) := by
    apply aeval_action
    rw [smul_mul_assoc]
    exact (congrArg (z • ·) hJ).trans (smul_smul _ _ _)
  rw [← trSpecht_mul_idem, mul_assoc, mul_assoc, centralIdempotent_mul_comm p b,
    ← mul_assoc (proj _ _), ← mul_assoc, hQ, smul_mul_assoc, trSpecht_smul,
    centralIdempotent_mul_comm, mul_assoc, trSpecht_centralIdempotent_mul,
    trSpecht_project_branch, mul_ite, mul_zero]

/-- Star operator at the marked label, with an arbitrary scaling. -/
@[expose] noncomputable def markedStar (z : ℂ) (i : Fin n) :
    MonoidAlgebra ℂ (Perm (Fin n)) := z • starSum (univ.erase i) i

/-- The normalized trace with a polynomial in the marked star inserted. -/
@[expose] noncomputable def markedTrace (p : Nat.Partition n) (z : ℂ) (i : Fin n)
    (Q : ℂ[X]) (σ : Perm (Fin n)) : ℂ :=
  trSpecht p (aeval (markedStar z i) Q * single σ 1) / spechtChar p 1

theorem markedStar_last (z : ℂ) :
    markedStar z (Fin.last n) = z • jucysMurphy (n + 1) (Fin.last n) := by
  have h : univ.erase (Fin.last n) = univ.filter (· < Fin.last n) := by
    ext i
    simp only [mem_erase, mem_filter, mem_univ, and_true, true_and, ne_eq, Fin.ext_iff,
      Fin.lt_def, Fin.val_last]
    omega
  rw [markedStar, starSum, h, jucysMurphy]

theorem markedTrace_last (p : Nat.Partition (n + 1)) (z : ℂ) (Q : ℂ[X]) (σ : Perm (Fin n)) :
    markedTrace p z (Fin.last n) Q (embedPerm (Nat.le_succ n) σ) =
      ∑ q ∈ parents p, Q.eval (z * ((contentSum p : ℂ) - contentSum q)) *
        spechtChar q σ / spechtChar p 1 := by
  have h := trSpecht_branch_poly p Q z (single σ 1)
  rw [blockLeftAlg_single, blockPerm_one_right] at h
  rw [markedTrace, markedStar_last, h, sum_div]
  simp only [trSpecht_single, one_mul]

end Lieb.Tableau
