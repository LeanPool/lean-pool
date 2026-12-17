/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Affine
public import LeanPool.OrdinaryChowla.Transport.Controlled
public import LeanPool.OrdinaryChowla.Transport.Quality
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform costs for the bounded number of quotient steps -/

@[expose] public section
noncomputable section

/-! ## Transport down the full filtered trajectory group

The chain uses s(s+1) homogeneous quotients, including trivial ones.
Their number is independent of dimension. The exceptional budget is the
number of internal nodes times the single-step loss.
-/

section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport

variable {G : Type*} [Group G] {L : Action G} {B U V : Subgroup G}
    {loc loc' out : Bound G} {P T c c' m m' : ℕ}

theorem Step.mono (h : Step L B U V loc loc' out P T c m)
    (hc : c ≤ c') (hm : m ≤ m') : Step L B U V loc loc' out P T c' m' := by
  intro g hg
  obtain ⟨E, he, ht, S, hs, hS, hh⟩ := h g hg
  exact ⟨E, he, ht.trans (Nat.mul_le_mul_right _ hc), S, hs.trans hm, hS, hh⟩

/-- Number of nodes in the full branching tree with the indicated depth. -/
def nodes (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + m * nodes m n

lemma nodes_le (m n : ℕ) : nodes m n ≤ (m + 1) ^ n := by
  induction n with
  | zero => simp [nodes]
  | succ n ih =>
    rw [nodes, pow_succ]
    have h1 : 0 < (m + 1) ^ n := by positivity
    nlinarith only [Nat.mul_le_mul_left m ih, show 1 ≤ (m + 1) ^ n from h1]

variable {M : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    {F : NilpotentLieFiltration M s}

/-- Number of steps remaining in the traversal of the filtration flag. -/
def remaining (s t k : ℕ) := (s - t) * (s + 1) + k
/-- Full length of the flag traversal. -/
def length (s : ℕ) := s * (s + 1)

namespace Target

variable (A : Target F)

lemma flag_pad {t : ℕ} (ht : t ≤ s) : A.flag t (t + 1) = A.flag t (s + 1) := by
  ext g
  rw [A.mem_flag, A.mem_flag]
  have h (j : ℕ) : index t (t + 1) j = index t (s + 1) j := by
    unfold index
    split_ifs <;> omega
  simp only [cut, h]

variable {locs piece outer : ℕ → Bound (Orbit F)}

theorem chain (hs : 1 ≤ s)
    (hstep : ∀ t k, 1 ≤ t → t ≤ s → k ≤ s →
      Step (progression F) A.group (A.flag t (k + 1)) (A.flag t k)
        (locs (remaining s t k + 1)) (locs (remaining s t k))
        (piece (remaining s t k)) P T c m)
    (hbase : outer 0 1 1)
    (hprod : ∀ n, n < length s → ∀ a r a' r', piece n a r → outer n a' r' →
      outer (n + 1) (a * a') (r' * r)) :
    Factor (progression F) A.group ⊤ (locs (length s)) (outer (length s))
      P T (c * nodes m (length s)) (m ^ (length s)) := by
  let goal (n : ℕ) (W : Subgroup (Orbit F)) := Factor (progression F) A.group W
    (locs n) (outer n) P T (c * nodes m n) (m ^ n)
  have aux (n t k : ℕ) (ht : 1 ≤ t) (ht' : t ≤ s) (hk : k ≤ s + 1)
      (hn : n = remaining s t k) : goal n (A.flag t k) := by
    induction n generalizing t k with
    | zero =>
      have hz : k = 0 := by unfold remaining at hn; omega
      have ht0 : t = s := by
        by_contra hne
        have : 0 < (s - t) * (s + 1) := Nat.mul_pos (by omega) (by omega)
        unfold remaining at hn
        omega
      subst t
      subst k
      unfold goal
      rw [nodes, mul_zero, pow_zero]
      exact Factor.terminal _ _ _ _ _ hbase
    | succ n ih =>
      have inner (t k : ℕ) (ht : 1 ≤ t) (ht' : t ≤ s) (hk : k ≤ s)
          (hn : n = remaining s t k) : goal (n + 1) (A.flag t (k + 1)) := by
        have hsmall : n < length s := by
          have h : (s - t) * (s + 1) + (s + 1) ≤ s * (s + 1) := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ (by omega)
          unfold remaining at hn
          unfold length
          omega
        have htail := ih t k ht ht' (by omega) hn
        have h := hstep t k ht ht' hk
        rw [← hn] at h
        unfold goal at htail ⊢
        rw [nodes, pow_succ', show c * (1 + m * nodes m n) =
            c + m * (c * nodes m n) by ring]
        exact h.compose htail (hprod n hsmall)
      cases k with
      | succ k => exact inner t k ht ht' (by omega) (Nat.succ.inj hn)
      | zero =>
        have hlt : t < s := by
          by_contra! he
          rw [remaining, Nat.sub_eq_zero_of_le he, zero_mul] at hn
          omega
        rw [A.flag_transition, A.flag_pad hlt]
        apply inner (t + 1) s (by omega) hlt le_rfl
        unfold remaining at hn ⊢
        rw [show s - t = (s - (t + 1)) + 1 by omega, Nat.succ_mul] at hn
        omega
  have hz : length s = remaining s 1 (s + 1) := by
    unfold length remaining
    rw [← Nat.succ_mul, ← Nat.add_one, Nat.sub_add_cancel hs]
  have hf := aux (length s) 1 (s + 1) le_rfl hs le_rfl hz
  rw [← A.flag_pad hs, A.flag_start] at hf
  exact hf

end Target
end Chowla.Transport

end

/-! ## A dimension-uniform factorization step -/

section

open Module OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law Chowla.Sieve

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {H M D D' P T W : ℕ} {N : ℝ}

/-- Maximum number of choices at one stage. -/
def stepCost (d M : ℕ) := choicesCost d M M

variable [Fintype ι]

theorem Target.step (A : Target F) (hs : 1 ≤ s) (t k : ℕ) (hk : k ≤ s)
    (hH : 1 ≤ H) (hF : ∀ j, Spanned e H (F.layer j))
    (hA : ∀ j, Spanned e H (A.space j))
    (hr : ∀ j : ℕ, 0 < j → j ≤ s → Recurs j P T W)
    (hN : 1 ≤ N) (hw : W < P) (hsmall : ((2 : ℝ) ^ s + 1) * W * (M : ℝ) ^ 2 < N)
    (hM : projectionCap (Fintype.card ι) H D ≤ M)
    (hres : ∀ p ∈ primes P, ∀ b : Fin p, ∀ a r x y : Orbit F.realification,
      Quality F e N D a r → Quality F e (P * N) (coordCap (Fintype.card ι) H M) x y →
      Quality F e N D' ((progression F.realification p b x)⁻¹ * a)
        (r * (progression F.realification p b y)⁻¹)) :
    Step (progression F.realification) A.real.group (A.real.flag t (k + 1)) (A.real.flag t k)
      (Quality F e N D) (Quality F e N D') (Quality F e (P * N) (coordCap (Fintype.card ι) H M))
      P T (Fintype.card ι * M) (stepCost (Fintype.card ι) M) := by
  obtain ⟨B⟩ := frame_exists A t k hH hF hA
  have hN' : 0 ≤ N := zero_le_one.trans hN
  have hn : 0 ≤ (P : ℝ) * N := mul_nonneg (Nat.cast_nonneg _) hN'
  refine Step.mono ((B.chart.layer hs).step (d := fun _ => k)
    (A.real.group_le t k) (fun _ => hk) (l := 1) Nat.zero_lt_one (K := 0) le_rfl
    (E := M) (Nat.cast_nonneg _) hr hN (sq_nonneg (M : ℝ)) hw hsmall (D := M) ?_
    (fun p _ => A.real.progression_mem t (k + 1) p)
    (fun p _ => B.chart.grade_action hs p) ?_ ?_ hres) ?_ ?_
  · simp only [expanded, one_pow, mul_one, mul_zero, add_zero, sq, le_refl]
  · intro a _ r _ h
    obtain ⟨hx, q, hq, hqm, hy⟩ := B.project hH hN' h
    exact ⟨fun i => (hx i).trans (Nat.cast_le.mpr hM), q, hq, hqm.trans hM, hy⟩
  · intro x y hx q hq hqm hy
    simp only [expanded, one_pow, mul_one, mul_zero, add_zero] at hx hqm
    exact B.embed hH hn hx hq hqm hy
  · rw [one_pow, mul_one]
    exact Nat.mul_le_mul_right _ B.card
  · simp only [expanded, one_pow, mul_one, mul_zero, add_zero, stepCost, choicesCost]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) B.card)

end Chowla.Transport

end

open Module OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport

variable {d H s D E : ℕ}

lemma coordCap_mono (d H : ℕ) (h : D ≤ E) : coordCap d H D ≤ coordCap d H E :=
  max_le_max (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ h)

lemma projectionCap_mono (d H : ℕ) (h : D ≤ E) :
    projectionCap d H D ≤ projectionCap d H E :=
  coordCap_mono _ _ h

lemma pieceCap_mono (d H : ℕ) (h : D ≤ E) : pieceCap d H D ≤ pieceCap d H E :=
  coordCap_mono _ _ (projectionCap_mono _ _ h)

lemma stepCost_mono (d : ℕ) (h : D ≤ E) : stepCost d D ≤ stepCost d E := by
  have h' : width D D ≤ width E E := by
    apply Nat.ceil_mono
    exact add_le_add (mul_self_le_mul_self (Nat.cast_nonneg _) (Nat.cast_le.mpr h)) le_rfl
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h') 1) d)

/-- Bound on coefficient growth under an affine change of variable. -/
def affineCost (s D : ℕ) := (s + 1) * 2 ^ s * D * 4 ^ s

lemma affineCost_ge (s D : ℕ) : D ≤ affineCost s D :=
  (Nat.le_mul_of_pos_left D (show 0 < (s + 1) * 2 ^ s by positivity)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

/-- Update of the coefficient bound after extracting and multiplying a piece. -/
def advance (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  mul (max D (affineCost s (pieceCap d H D)))

/-- Local allowance obtained by iterating the update from the initial bound. -/
def localCost (s d H : ℕ) (mul : ℕ → ℕ) (D n : ℕ) :=
  (advance s d H mul)^[length s - n] D

/-- Uniform projection bound for the largest local allowance. -/
def commonCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  projectionCap d H (localCost s d H mul D 0)

/-- Cost of combining the accumulated factor with a new coordinate piece. -/
def combine (d H M : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  mul (max (coordCap d H M) D)

/-- Bound for the full product of extracted pieces. -/
def globalCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  (combine d H (commonCost s d H mul D) mul)^[length s] 1

/-- Allowance for the residual after affine substitution of the global product. -/
def residualCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  mul (max D (affineCost s (globalCost s d H mul D)))

/-- Upper bound on the number of tests required throughout the branching tree. -/
def testCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  let M := commonCost s d H mul D
  d * M * nodes (stepCost d M) (length s)

/-- Upper bound on the number of complete lists of choices. -/
def listCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  (stepCost d (commonCost s d H mul D)) ^ (length s)

variable {mul : ℕ → ℕ}

lemma localCost_mono (hm : ∀ X, X ≤ mul X) (n : ℕ) :
    localCost s d H mul D n ≤ localCost s d H mul D 0 := by
  have h : Monotone (fun i => (advance s d H mul)^[i] D) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [Function.iterate_succ_apply']
    exact (le_max_left _ _).trans (hm _)
  exact h (Nat.sub_le_sub_left (Nat.zero_le n) _)

lemma localCost_succ (mul : ℕ → ℕ) {n : ℕ} (hn : n < length s) :
    localCost s d H mul D n =
      advance s d H mul (localCost s d H mul D (n + 1)) := by
  unfold localCost
  nth_rw 1 [show length s - n = (length s - (n + 1)) + 1 by omega]
  rw [Function.iterate_succ_apply']

lemma remaining_lt {t k : ℕ} (ht : 1 ≤ t) (hk : k ≤ s) :
    remaining s t k < length s ∨ s = 0 := by
  by_cases hs : s = 0
  · exact Or.inr hs
  have h : (s - t) * (s + 1) + (s + 1) ≤ s * (s + 1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  left
  unfold remaining length
  omega

end Chowla.Transport
