/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Vector

/-! # Telescope in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]
variable (h : L.Covered K A)

open Classical in
omit [Fintype (Window L A)] in
include h in
theorem power_right {g : G} (hg : g ∈ L.power A 4) {i : ℕ}
    (prev : ∀ k ≤ i, L.val (List.replicate k g) ∈ L.power A 4) :
    L.mul (L.val (List.replicate i g)) g (L.val (List.replicate (i + 1) g)) := by
  induction i with
  | zero =>
    change L.mul L.e g (L.total g L.e)
    rw [L.total_eq (L.right _)]
    exact L.left _
  | succ i ih =>
    have p := ih (fun k hk => prev k (by omega))
    have m := total_mul h hg (prev i (by omega)) (by decide)
    have r := total_mul h (prev _ le_rfl) hg (by decide)
    have q := total_mul h hg (prev _ le_rfl) (by decide)
    rw [List.replicate_succ (n := i + 1), List.replicate_succ (n := i)]
    rw [List.replicate_succ] at r q p
    have e := L.assoc m p r q
    rw [e] at r
    exact r

open Classical in
/-- The coefficient in the linear bound for the normalized displacement. -/
def slope (K : Budget) : ℝ := 32 * testLength K / (scale K) ^ 2

open Classical in
theorem slope_pos (K : Budget) : 0 < slope K := by
  have := scale_pos K
  have := testLength_pos K
  unfold slope
  positivity

namespace Model
variable (M : Model L A K)
variable {g y z : G}

open Classical in
theorem square_step (hg : g ∈ L.power A 4) (hy : y ∈ M.toTests.ball 1)
    (m : L.mul y g z) (x : Window L A → ℝ) :
    let v := M.P *ᵥ x
    normSq (delta (action h z) v) ≤ normSq (delta (action h y) v) +
      2 * M.length h g * normSq x := by
  let v := M.P *ᵥ x
  have gy := pad h hg (n := 12) (by decide) (by decide)
  have yy := pad h hy.1 (n := 12) (by decide) (by decide)
  have zy := pad h (joined h hy.1 hg (by decide) m) (n := 12) (by decide) (by decide)
  have eq : delta (action h z) v = delta (action h y) v +
      shift (action h y) *ᵥ delta (action h g) v := by
    simp only [← delta_apply, sub_mulVec, one_mulVec, mulVec_sub,
      action_mul h yy gy zy m (M.support x), sub_add_sub_cancel, v]
  have est : (v ⬝ᵥ (shift (action h y) *ᵥ delta (action h g) v)) ≤ M.length h g * normSq x := by
    rcases (normSq_nonneg x).eq_or_lt with e|p
    · have b := M.contract x
      rw [← e, mul_zero] at b
      have zero : v = 0 := by
        funext i
        have a := (single_le_sum (f := fun j => v j ^ 2) (by intros; positivity)
          (mem_univ i)).trans b
        exact (sq_eq_zero_iff.mp (le_antisymm a (sq_nonneg _)))
      rw [zero, zero_dotProduct, ← e, mul_zero]
    exact (div_le_iff₀ p).mp ((le_abs_self _).trans (M.coeff_le h gy (⟨y, hy⟩, x)))
  dsimp only
  rw [delta_dot, delta_dot, eq, dotProduct_add]
  unfold v at est
  linarith only [est]

open Classical in
theorem square_bound (hz : z ∈ L.power A 12) {b : ℝ} (hb : 0 ≤ b)
    (bd : ∀ x, normSq (delta (action h z) (M.P *ᵥ x)) ≤ b * normSq x) :
    (M.q z * scale K) ^ 2 ≤ b := by
  have op : OpSq ((1 - shift (action h z)) * M.P) ((Real.sqrt b) ^ 2) := by
    rw [Real.sq_sqrt hb, op_delta]
    exact bd
  have q := gauge_of_op h M.support (action_ext h hz) (Real.sqrt_nonneg b) op
  rw [M.formula] at q
  exact (pow_le_pow_left₀ (mul_nonneg (M.nonneg z) (scale_pos K).le) q _).trans_eq
    (Real.sq_sqrt hb)

open Classical in
/-- Telescope the compressed coefficients at successive prefixes.
The bootstrap closes on the unit ball using the squared displacement. -/
theorem length_run (hg : g ∈ L.power A 4) {j : ℕ}
    (small : 2 * (j : ℝ) * M.length h g ≤ (scale K) ^ 2) :
    Run L (M.toTests.ball 1) g j := by
  let p := fun i => L.val (List.replicate i g)
  have hp := scale_pos K
  have nn := M.length_nn h (pad h hg (by decide) (by decide))
  have aux (i : ℕ) (le : i ≤ j) :
      p i ∈ M.toTests.ball 1 ∧ ∀ x, normSq (delta (action h (p i)) (M.P *ᵥ x)) ≤
        2 * (i : ℝ) * M.length h g * normSq x := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero =>
        refine ⟨M.toTests.unit h zero_le_one,?_⟩
        intro x
        change normSq (delta (action h L.e) _) ≤ _
        rw [← delta_apply, sub_mulVec, one_mulVec, action_zero h (M.support x)]
        simp [normSq]
      | succ i =>
        have prev (k : ℕ) (hk : k ≤ i) := (ih k (by omega) (by omega)).1
        have m : L.mul (p i) g (p (i + 1)) :=
          power_right h hg (fun k hk => (prev k hk).1)
        have bound (x) : normSq (delta (action h (p (i + 1))) (M.P *ᵥ x)) ≤
            2 * (↑(i + 1 : ℕ) : ℝ) * M.length h g * normSq x := by
          refine (M.square_step h hg (prev i le_rfl) m x).trans ?_
          rw [Nat.cast_succ]
          linarith only [(ih i (by omega) (by omega)).2 x]
        have hz := pad h (joined h (prev i le_rfl).1 hg (by decide) m) (n := 12)
          (by decide) (by decide)
        have b := M.square_bound h hz (by positivity) bound
        have e : (M.q (p (i + 1)) * scale K) ^ 2 ≤ (scale K) ^ 2 :=
          b.trans (le_trans (by gcongr : 2 * (↑(i + 1 : ℕ) : ℝ) * M.length h g ≤ 2 * (j : ℝ) *
              M.length h g) small)
        have q : M.q (p (i + 1)) ≤ 1 := by
          apply le_of_mul_le_mul_right _ hp
          rw [one_mul]
          exact le_of_sq_le_sq e hp.le
        exact ⟨⟨M.detect hz (q.trans (by norm_num)), q⟩, bound⟩
  exact run_of_values h (fun _ hz => hz.1) (fun i _ le => (aux i le).1)

open Classical in
theorem slope_bound (hg : g ∈ L.power A 4) {a : ℝ} (ha : a ≤ 12)
    (test : ∀ j : ℕ, 0 < j → Run L (M.toTests.ball 1) g j → a ≤ (testLength K : ℝ) / j) :
    a ≤ slope K * M.length h g := by
  have ht := M.length_nn h (pad h hg (by decide) (by decide))
  have hp := scale_pos K
  have tp := testLength_pos K
  have one : (1 : ℝ) ≤ testLength K := by exact_mod_cast tp
  by_contra! fail
  have pos : 0 < a := (mul_nonneg (slope_pos K).le ht).trans_lt fail
  let j := ⌊(testLength K : ℝ) / a⌋₊+1
  have hj : 0 < j := Nat.succ_pos _
  have lt : (testLength K : ℝ) / a < j := by
    simpa [j] using Nat.lt_floor_add_one ((testLength K : ℝ) / a)
  have ub : (j : ℝ) * a ≤ 13 * testLength K := by
    have b := (le_div_iff₀ pos).mp (Nat.floor_le (by positivity : 0 ≤ (testLength K : ℝ) / a))
    unfold j
    rw [Nat.cast_succ]
    linarith
  have small : 2 * (j : ℝ) * M.length h g ≤ (scale K) ^ 2 := by
    unfold slope at fail
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at fail
    apply le_of_mul_le_mul_right _ pos
    linarith only [fail, mul_le_mul_of_nonneg_right ub ht,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (testLength K)) ht]
  have b := (le_div_iff₀ (Nat.cast_pos.mpr hj)).mp (test j hj (M.length_run h hg small))
  linarith only [b, (div_lt_iff₀ pos).mp lt]

open Classical in
theorem linear_bound (hg : g ∈ M.toTests.ball 4) : M.q g ≤ slope K * M.length h g := by
  apply M.slope_bound h hg.1 (hg.2.trans (by norm_num))
  intro j hj r
  apply M.sharp hj
  intro i hi le
  obtain ⟨z, hz, p⟩ := r i hi le
  exact ⟨z, ⟨hz.1, hz.2.trans (by norm_num)⟩, p⟩

open Classical in
theorem conjugate_bound (hg : g ∈ M.toTests.ball 4) (hy : y ∈ M.toTests.ball 4) :
    M.q (conjugate L y g) ≤ slope K * M.length h g := by
  apply M.slope_bound h hg.1 (M.toTests.conj_bound h hy hg).2
  intro j hj r
  apply (M.toTests.conjugate_test h hy hj _).2
  intro i hi le
  obtain ⟨z, hz, p⟩ := r i hi le
  exact ⟨z, M.toTests.ball_mono (by norm_num : (1 : ℝ) ≤ 4) hz, p⟩

end Model
end BGT.Local.Paths
