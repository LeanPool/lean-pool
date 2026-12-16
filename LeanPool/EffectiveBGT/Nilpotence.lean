/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.HallWitt
public import LeanPool.EffectiveBGT.Tails

/-! # Nilpotence in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local
variable {G : Type} {L : Local G} {r : ℕ}

open Classical in
/-- A local commutator tree indexed by the number of leaves and its value. -/
inductive Term (L : Local G) (g : Fin r → G) : ℕ → G → Prop
  | unit : Term L g 1 L.e
  | gen (a : Letter r) : Term L g 1 (L.readLetter g a)
  | node {i j : ℕ} {x y : G} : Term L g i x → Term L g j y →
      Term L g (i + j) (L.comm x y)

open Classical in
theorem Term.pos {g : Fin r → G} {i x} (p : Term L g i x) : 0 < i := by
  induction p <;> omega

open Classical in
theorem Tree.bound {w : Word r} {n : ℕ} (p : Tree n w) : 0 < n ∧ w.length ≤ 4 ^ n := by
  induction p with
  | leaf => exact ⟨by decide, by simp⟩
  | @node i j v w a b ih kh =>
    refine ⟨by omega,?_⟩
    simp only [Local.bracket, reverseSigns, List.length_append, List.length_map,
        List.length_reverse, pow_add]
    have x : 4 ≤ 4 ^ i := le_self_pow₀ (by decide) ih.1.ne'
    have y : 4 ≤ 4 ^ j := le_self_pow₀ (by decide) kh.1.ne'
    nlinarith [ih.2, kh.2]

namespace Chart
variable {C : Chart L} {δ : ℝ} {g : Fin r → G}

open Classical in
theorem eval_term (C : Chart L) {w : Word r} {n : ℕ}
    (p : Tree n w) (le : weightSum C.d (w.map (L.readLetter g)) ≤ 1 / 10) :
    Term L g n (L.val (w.map (L.readLetter g))) := by
  induction p with
  | leaf a =>
    rw [List.map_singleton, show L.val [L.readLetter g a] = L.readLetter g a from
      L.total_eq (L.right _)]
    exact .gen a
  | @node i j v w a b ih kh =>
    simp only [Local.bracket, List.map_append, weightSum_append, C.reverse_cost] at le
    have u := weightSum_nn C.nn (v.map (L.readLetter g))
    have z := weightSum_nn C.nn (w.map (L.readLetter g))
    rw [C.bracket_eval g v w (by linarith)]
    exact .node (ih (by linarith)) (kh (by linarith))

open Classical in
theorem term_small (C : Chart L) (small : ∀ i, C.d (g i) ≤ 1 / 1000000)
    {i : ℕ} {x : G} (t : Term L g i x) : C.d x ≤ 1 / 1000000 := by
  induction t with
  | unit => rw [C.unit]; norm_num
  | gen a => rw [C.read_cost]; exact small _
  | @node i j x y _ _ p q =>
    exact (C.comm_spec (x := x) (y := y) (by linarith)).2.trans
      ((mul_le_mul p q (C.nn _) (by norm_num)).trans (by norm_num))

open Classical in
theorem term_inv (C : Chart L) (small : ∀ i, C.d (g i) ≤ 1 / 1000000)
    {i : ℕ} {x : G} (p : Term L g i x) : Term L g i (L.inv x) := by
  cases p with
  | unit =>
    rw [inverse_of_left (L.left L.e)]
    exact .unit
  | gen a =>
    have e : L.inv (L.readLetter g a) = L.readLetter g (a.1,!a.2) := by
      cases a with
      | mk i b => cases b <;> simp [readLetter, inv_inv]
    rw [e]
    exact .gen _
  | node a b =>
    rw [C.comm_inv (by linarith [C.term_small small a, C.term_small small b]), add_comm]
    exact .node b a

namespace Direction
variable (U : C.Direction)

open Classical in
theorem term_pi {f : Fin r → U.Q} (small : ∀ i, C.d (U.liftGen f i) ≤ 1 / 1000000)
    (small' : ∀ i, U.nextChart.d (f i) ≤ 1 / 1000000)
    {i : ℕ} {x : G} (p : Term L (U.liftGen f) i x) : Term U.quotient f i (U.pi x) := by
  induction p with
  | unit => exact .unit
  | gen a =>
    obtain ⟨i, s⟩ := a
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [U.pi_read_last]; exact .unit
    rw [U.pi_read_cast]
    exact .gen _
  | @node i j x y a b ih kh =>
    have sx := C.term_small small a
    have sy := C.term_small small b
    have sz := C.term_small small (Term.node a b)
    have m := U.quotient_comm sx sy sz (C.comm_spec (by linarith)).1
    have n := (U.nextChart.comm_spec (x := U.pi x) (y := U.pi y)
      (by linarith [U.nextChart.term_small small' ih, U.nextChart.term_small small' kh])).1
    rw [U.cancel.1 _ trivial _ trivial _ trivial _ trivial m n]
    exact .node ih kh

open Classical in
theorem kernel_central {x y : G} (hx : C.d x ≤ 1 / 1000000) (hy : C.d y ≤ 1 / 1000000)
    (e : U.pi y = U.quotient.e) : L.Commutes x y := by
  obtain ⟨k, b, p⟩ := U.kernel_lift (x := L.e) (y := y) (by rw [C.unit]; norm_num)
    (by linarith) e.symm
  rw [L.total_eq (L.left _)] at p
  rw [C.unit] at b
  rw [← p]
  exact (U.power_central (by linarith) (by linarith)).symm

end Direction

open Classical in
/-- The inner Hall–Witt induction. At a composite left input the
other two factors reduce to its two proper subtrees. -/
theorem commute_induction (C : Chart L) (small : ∀ i, C.d (g i) ≤ 1 / 1000000)
    {n : ℕ} (base : ∀ {x y}, Term L g 1 x → Term L g n y → L.Commutes x y)
    {i : ℕ} {x : G} (p : Term L g i x) {j : ℕ} {y : G} (q : Term L g j y)
    (e : i + j = n + 1) : L.Commutes x y := by
  induction p generalizing j y with
  | unit =>
    rw [show j = n by omega] at q
    exact base .unit q
  | gen a =>
    rw [show j = n by omega] at q
    exact base (.gen a) q
  | @node i k a b u v ih kh =>
    have ia := C.term_inv small u
    have ib := C.term_inv small v
    have iy := C.term_inv small q
    have l := ih (Term.node ib iy) (by omega)
    have r := kh (Term.node q ia) (by omega)
    have right : L.Commutes (L.comm y (L.inv a)) (L.inv b) := by
      let z := L.comm y (L.inv a)
      have sb := C.term_small small v
      have sz : C.d z ≤ 1 / 1000000 := C.term_small small (Term.node q ia)
      change L.total b z = L.total z b at r
      change L.total z (L.inv b) = L.total (L.inv b) z
      have t : L.total (L.inv b) (L.total z b) = z := by
        rw [← r, C.left_undo (by linarith)]
      calc
        _ = L.total (L.total (L.inv b) (L.total z b)) (L.inv b) := by rw [t]
        _ = _ := by
          have d := C.total_le (x := z) (y := b) (by linarith)
          rw [C.assoc (by rw [C.inv]; linarith), C.assoc (by rw [C.inv]; linarith),
            L.total_eq (L.rightInv _), L.total_eq (L.right _)]
    have d := C.hall_witt (C.term_small small u) (C.term_small small ib) (C.term_small small q)
      (Eq.symm l) right
    rwa [inv_inv] at d

namespace Tower
variable {m : Fin r → ℝ} {S : ℕ → G → Prop}

open Classical in
theorem nil_term (T : Tower δ C g m S) (cut : δ ≤ 1 / 1000000)
    {x : G} {i : ℕ} (p : Term L g i x) (e : i = r + 1) : x = L.e := by
  induction T generalizing i with
  | stop =>
    cases p with
    | unit => rfl
    | gen a => exact Fin.elim0 a.1
    | node a b => have := a.pos; have := b.pos; omega
  | @step G L C U small r f m S prev ih =>
    have sg := Tower.step U small prev
    have sz (a) := (sg.gen a).trans ((sg.le a).trans cut)
    have sz' (a) := (prev.gen a).trans ((prev.le a).trans cut)
    have base {x y} (a : Term L (U.liftGen f) 1 x) (b : Term L (U.liftGen f) (r + 1) y) :
        L.Commutes x y :=
      U.kernel_central (C.term_small sz a) (C.term_small sz b) (ih (U.term_pi sz sz' b) rfl)
    cases p with
    | unit => rfl
    | gen => omega
    | node a b =>
      exact (C.comm_one (by linarith [C.term_small sz a, C.term_small sz b])).mpr
        (C.commute_induction sz base a b e)

open Classical in
theorem nilpotent (T : Tower δ C g m S) (hd : 0 ≤ δ) (cut : δ ≤ 1 / 1000000)
    (budget : (4 : ℝ) ^ (r + 1) * δ ≤ 1 / 10) (w : Word r) (tree : Tree (r + 1) w) :
    L.Product (w.map (L.readLetter g)) L.e := by
  have small (i) := (T.gen i).trans (T.le i)
  have le := (C.word_length_bound g small w).trans
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast tree.bound.2 :
      (w.length : ℝ) ≤ 4 ^ (r + 1)) hd).trans budget)
  have e := T.nil_term cut (C.eval_term tree le) rfl
  exact e ▸ C.product _ (le.trans (by norm_num))

end Tower
end Chart
end BGT.Local
