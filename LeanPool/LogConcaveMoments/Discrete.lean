/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-! Extremal log-concave sequences under one linear constraint are geometric on an interval. -/

/- Adapted from https://github.com/YK-math/log-concave-moments/tree/bc9436889b1ed426db43155a9f9b91dbd92532ab.
   Adjusted imports and code for Lean Pool. -/

@[expose] public section

namespace LogConcaveMoments
open Finset

/-- log-concave sequences on `{0,…,n-1}` without internal zeros, of total mass one and with
`∑ x k * w k = 0`. -/
def SeqClass (n : ℕ) (x : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {w | (∀ k, 0 ≤ w k) ∧ (∀ k, w k ≤ 1) ∧ (∀ k, n ≤ k → w k = 0) ∧
    (∀ i j, i ≤ j → w i * w (j + 2) ≤ w (i + 1) * w (j + 1)) ∧
    ∑ k ∈ range n, w k = 1 ∧ ∑ k ∈ range n, x k * w k = 0}

lemma isCompact_seqClass (n : ℕ) (x : ℕ → ℝ) : IsCompact (SeqClass n x) := by
  have hK : IsCompact (Set.univ.pi fun _ : ℕ => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · unfold SeqClass
    have c : ∀ k : ℕ, Continuous fun w : ℕ → ℝ => w k := fun k => continuous_apply k
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun k => isClosed_le continuous_const (c k)) ?_
    refine IsClosed.inter (isClosed_iInter fun k => isClosed_le (c k) continuous_const) ?_
    refine IsClosed.inter (isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (c k) continuous_const) ?_
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _
        =>
      isClosed_le ((c _).mul (c _)) ((c _).mul (c _))) ?_
    refine IsClosed.inter (isClosed_eq (continuous_finsetSum _ fun k _ => c k) continuous_const) ?_
    exact isClosed_eq (continuous_finsetSum _ fun k _ => continuous_const.mul (c k))
        continuous_const
  · rintro w ⟨h0, h1, -⟩ k -
    exact ⟨h0 k, h1 k⟩

/-- No internal zeros. -/
lemma pos_between {w : ℕ → ℝ} (h0 : ∀ k, 0 ≤ w k)
    (hw : ∀ i j, i ≤ j → w i * w (j + 2) ≤ w (i + 1) * w (j + 1)) :
    ∀ d i j, j - i ≤ d → i ≤ j → 0 < w i → 0 < w j → ∀ k, i ≤ k → k ≤ j → 0 < w k := by
  intro d
  induction d with
  | zero =>
    intro i j h1 h2 h3 h4 k h5 h6
    have : k = i := by omega
    subst this; exact h3
  | succ d ih =>
    intro i j h1 h2 h3 h4 k h5 h6
    rcases eq_or_lt_of_le h5 with rfl | h5
    · exact h3
    rcases eq_or_lt_of_le h6 with rfl | h6
    · exact h4
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    have := hw i m (by omega)
    have h7 : 0 < w (i + 1) * w (m + 1) := lt_of_lt_of_le (mul_pos h3 h4) this
    have h8 : 0 < w (i + 1) := lt_of_le_of_ne (h0 _) fun h => by rw [← h] at h7; simp at h7
    have h9 : 0 < w (m + 1) := lt_of_le_of_ne (h0 _) fun h => by rw [← h] at h7; simp at h7
    exact ih (i + 1) (m + 1) (by omega) (by omega) h8 h9 k (by omega) (by omega)

/-- Adjacent log-concavity plus no internal zeros gives the strong form. -/
lemma strong_of_adjacent {w : ℕ → ℝ} (h0 : ∀ k, 0 ≤ w k)
    (hi : ∀ i j, i ≤ j → 0 < w i → 0 < w j → ∀ k, i ≤ k → k ≤ j → 0 < w k)
    (ha : ∀ k, w k * w (k + 2) ≤ w (k + 1) ^ 2) :
    ∀ i j, i ≤ j → w i * w (j + 2) ≤ w (i + 1) * w (j + 1) := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => simpa [sq] using ha i
  | succ j hij ih =>
    rcases (h0 i).eq_or_lt with h | h
    · rw [← h]; simpa using mul_nonneg (h0 _) (h0 _)
    rcases (h0 (j + 1 + 2)).eq_or_lt with h' | h'
    · rw [← h']; simpa using mul_nonneg (h0 _) (h0 _)
    have p1 := hi i (j + 3) (by omega) h h' (j + 1) (by omega) (by omega)
    have p2 := hi i (j + 3) (by omega) h h' (j + 2) (by omega) (by omega)
    have a1 := ha (j + 1)
    have e : j + 1 + 2 = j + 3 := rfl
    have e2 : j + 1 + 1 = j + 2 := rfl
    rw [e, e2] at *
    have h3 := h0 (i + 1)
    have m1 : (w i * w (j + 2)) * (w (j + 1) * w (j + 3)) ≤ (w (i + 1) * w (j + 1)) * (w (j
        + 2)) ^ 2 :=
      mul_le_mul ih a1 (mul_nonneg p1.le h'.le) (mul_nonneg h3 p1.le)
    have m2 : (w (j + 1) * w (j + 2)) * (w i * w (j + 3)) ≤ (w (j + 1) * w (j + 2)) * (w (i + 1)
        * w (j + 2))
        := by
      nlinarith [m1]
    exact le_of_mul_le_mul_left m2 (mul_pos p1 p2)

/-- A nonzero perturbation with a kink at `j` that keeps both linear constraints. -/
lemma exists_kink (n j : ℕ) (x w : ℕ → ℝ) :
    ∃ v : ℕ → ℝ, (∀ k, k ≠ j → v k + v (k + 2) = 2 * v (k + 1)) ∧
      (v j ≠ 0 ∨ v (j + 1) ≠ 0 ∨ v (j + 2) ≠ 0) ∧
      ∑ k ∈ range n, w k * v k = 0 ∧ ∑ k ∈ range n, x k * w k * v k = 0 := by
  let u : Fin 3 → ℕ → ℝ := ![fun k => max ((k : ℝ) - (j + 1)) 0, fun _ => 1, fun k => (k : ℝ)]
  let V : (Fin 3 → ℝ) → ℕ → ℝ := fun c k => c 0 * u 0 k + c 1 * u 1 k + c 2 * u 2 k
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun c => ![∑ k ∈ range n, w k * V c k, ∑ k ∈ range n, x k * w k * V c k]
      map_add' := by
        intro a b
        ext i
        fin_cases i
        · change (∑ k ∈ range n, w k * V (a + b) k) =
            (∑ k ∈ range n, w k * V a k) + ∑ k ∈ range n, w k * V b k
          rw [← sum_add_distrib]
          refine sum_congr rfl fun k _ => ?_
          simp only [V, Pi.add_apply]
          ring
        · change (∑ k ∈ range n, x k * w k * V (a + b) k) =
            (∑ k ∈ range n, x k * w k * V a k) + ∑ k ∈ range n, x k * w k * V b k
          rw [← sum_add_distrib]
          refine sum_congr rfl fun k _ => ?_
          simp only [V, Pi.add_apply]
          ring
      map_smul' := by
        intro a b
        ext i
        fin_cases i
        · change (∑ k ∈ range n, w k * V (a • b) k) = a * ∑ k ∈ range n, w k * V b k
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          simp only [V, Pi.smul_apply, smul_eq_mul]
          ring
        · change (∑ k ∈ range n, x k * w k * V (a • b) k) =
            a * ∑ k ∈ range n, x k * w k * V b k
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          simp only [V, Pi.smul_apply, smul_eq_mul]
          ring }
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hk
  have hc' : L c = 0 := hc
  refine ⟨V c, ?_, ?_, ?_, ?_⟩
  · intro k hkj
    simp only [V, u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases lt_or_gt_of_ne hkj with h | h
    · have h1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [max_eq_right (by linarith), max_eq_right (by push_cast; linarith),
        max_eq_right (by push_cast; linarith)]
      push_cast; ring
    · have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [max_eq_left (by linarith), max_eq_left (by push_cast; linarith),
        max_eq_left (by push_cast; linarith)]
      push_cast; ring
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    simp only [V, u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
    rw [max_eq_right (by linarith)] at h1
    rw [max_eq_right (by push_cast; linarith)] at h2
    rw [max_eq_left (by push_cast; linarith)] at h3
    push_cast at h1 h2 h3
    have e2 : c 2 = 0 := by linarith
    have e1 : c 1 = 0 := by rw [e2] at h1; linarith
    have e0 : c 0 = 0 := by rw [e2, e1] at h3; linarith
    exact hc0 (by ext i; fin_cases i <;> simpa)
  · simpa [L] using congrFun hc' 0
  · simpa [L] using congrFun hc' 1

/-- Perturbation step: at a strict node the sequence is the midpoint of two others. -/
lemma perturb {n : ℕ} {x w : ℕ → ℝ} (hw : w ∈ SeqClass n x) {j : ℕ}
    (hj0 : 0 < w j) (hj2 : 0 < w (j + 2)) (hs : w j * w (j + 2) < w (j + 1) ^ 2) :
    ∃ v : ℕ → ℝ, (∃ k ∈ range n, w k * v k ≠ 0) ∧
      (fun k => w k * (1 + v k)) ∈ SeqClass n x ∧ (fun k => w k * (1 - v k)) ∈ SeqClass n x := by
  obtain ⟨h0, h1, hn, hlc, hsum, hx⟩ := hw
  obtain ⟨v, hv, hvn, hv1, hv2⟩ := exists_kink n j x w
  have hint := fun i j hij hi hj => pos_between h0 hlc _ i j le_rfl hij hi hj
  have hj1 := hint j (j + 2) (by omega) hj0 hj2 (j + 1) (by omega) (by omega)
  -- for small `ε`
  have key : ∀ᶠ e : ℝ in nhds 0, (∀ k ∈ range (n + 2), 0 < 1 + e * v k) ∧
      w j * (1 + e * v j) * (w (j + 2) * (1 + e * v (j + 2))) < (w (j + 1) * (1 + e * v (j
          + 1))) ^ 2 := by
    refine Filter.Eventually.and ?_ ?_
    · rw [Filter.eventually_all_finset]
      intro k _
      have : Continuous fun e : ℝ => 1 + e * v k := by fun_prop
      exact this.continuousAt.eventually (lt_mem_nhds (by simp))
    · have c1 : Continuous fun e : ℝ => w j * (1 + e * v j) * (w (j + 2) * (1 + e * v (j + 2)))
        := by fun_prop
      have c2 : Continuous fun e : ℝ => (w (j + 1) * (1 + e * v (j + 1))) ^ 2 := by fun_prop
      exact c1.continuousAt.eventually_lt c2.continuousAt (by simpa using hs)
  have key' : ∀ᶠ e : ℝ in nhds 0, (∀ k ∈ range (n + 2), 0 < 1 + (-e) * v k) ∧
      w j * (1 + (-e) * v j) * (w (j + 2) * (1 + (-e) * v (j + 2))) < (w (j + 1) * (1 + (-e)
          * v (j+1)))^2 := by
    have : Filter.Tendsto (fun e : ℝ => -e) (nhds 0) (nhds 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    exact this.eventually key
  obtain ⟨e, ⟨he1, he2⟩, he0⟩ :=
    (((key.and key').filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
      (f := nhdsWithin (0 : ℝ) (Set.Ioi 0))
  have he0 : 0 < e := he0
  have hlt : ∀ k, 0 < w k → k < n := fun k hk => by
    by_contra h; rw [hn k (not_lt.1 h)] at hk; exact lt_irrefl _ hk
  have mem : ∀ s : ℝ, ((∀ k ∈ range (n + 2), 0 < 1 + s * v k) ∧
      w j * (1 + s * v j) * (w (j + 2) * (1 + s * v (j + 2))) < (w (j + 1) * (1 + s * v (j
          + 1))) ^ 2) →
      (fun k => w k * (1 + s * v k)) ∈ SeqClass n x := by
    rintro s ⟨p1, p2⟩
    have n0 : ∀ k, 0 ≤ w k * (1 + s * v k) := by
      intro k
      rcases (h0 k).eq_or_lt with h | h
      · rw [← h]; simp
      · exact (mul_pos h (p1 k (mem_range.2 (by have := hlt k h; omega)))).le
    have pp : ∀ k, 0 < w k * (1 + s * v k) ↔ 0 < w k := by
      intro k
      constructor
      · intro h
        refine lt_of_le_of_ne (h0 k) fun h' => ?_
        rw [← h'] at h; simp at h
      · intro h
        exact mul_pos h (p1 k (mem_range.2 (by have := hlt k h; omega)))
    have nn : ∀ k, n ≤ k → w k * (1 + s * v k) = 0 := fun k hk => by rw [hn k hk, zero_mul]
    have ss : ∑ k ∈ range n, w k * (1 + s * v k) = 1 := by
      have : ∑ k ∈ range n, w k * (1 + s * v k) = ∑ k ∈ range n, w k + s * ∑ k ∈ range n, w k
          * v k := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
      rw [this, hsum, hv1]; ring
    refine ⟨n0, ?_, nn, ?_, ss, ?_⟩
    · intro k
      by_cases hk : k < n
      · exact (single_le_sum (f := fun k => w k * (1 + s * v k)) (fun i _ => n0 i)
          (mem_range.2 hk)).trans_eq ss
      · change w k * (1 + s * v k) ≤ 1
        rw [nn k (not_lt.1 hk)]; norm_num
    · refine strong_of_adjacent (w := fun k => w k * (1 + s * v k)) n0 ?_ ?_
      · intro i m him hi hm k hk1 hk2
        exact (pp k).2 (hint i m him ((pp i).1 hi) ((pp m).1 hm) k hk1 hk2)
      · intro k
        show w k * (1 + s * v k) * (w (k + 2) * (1 + s * v (k + 2))) ≤ (w (k + 1) * (1 + s * v (k
            + 1))) ^ 2
        by_cases hkj : k = j
        · subst hkj; exact p2.le
        rcases (n0 (k + 2)).eq_or_lt with h | h
        · rw [← h]; simpa using sq_nonneg _
        rcases (n0 k).eq_or_lt with h' | h'
        · rw [← h']; simpa using sq_nonneg _
        have a := hlc k k le_rfl
        have hk2 := hlt _ ((pp _).1 h)
        have q0 := p1 k (mem_range.2 (by omega))
        have q2 := p1 (k + 2) (mem_range.2 (by omega))
        have hvk := hv k hkj
        have b : (1 + s * v k) * (1 + s * v (k + 2)) ≤ (1 + s * v (k + 1)) ^ 2 := by
          have : 1 + s * v (k + 1) = ((1 + s * v k) + (1 + s * v (k + 2))) / 2 := by
            linear_combination (-s / 2) * hvk
          rw [this]; nlinarith [sq_nonneg ((1 + s * v k) - (1 + s * v (k + 2)))]
        calc _ = (w k * w (k + 2)) * ((1 + s * v k) * (1 + s * v (k + 2))) := by ring
          _ ≤ (w (k + 1) * w (k + 1)) * (1 + s * v (k + 1)) ^ 2 :=
              mul_le_mul a b (mul_pos q0 q2).le (mul_nonneg (h0 _) (h0 _))
          _ = _ := by ring
    · have : ∑ k ∈ range n, x k * (w k * (1 + s * v k)) =
          ∑ k ∈ range n, x k * w k + s * ∑ k ∈ range n, x k * w k * v k := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
      change ∑ k ∈ range n, x k * (w k * (1 + s * v k)) = 0
      rw [this, hx, hv2]; ring
  refine ⟨fun k => e * v k, ?_, mem e he1, ?_⟩
  · rcases hvn with h | h | h
    · exact ⟨j, mem_range.2 (hlt _ hj0), mul_ne_zero hj0.ne' (mul_ne_zero he0.ne' h)⟩
    · exact ⟨j + 1, mem_range.2 (hlt _ hj1), mul_ne_zero hj1.ne' (mul_ne_zero he0.ne' h)⟩
    · exact ⟨j + 2, mem_range.2 (hlt _ hj2), mul_ne_zero hj2.ne' (mul_ne_zero he0.ne' h)⟩
  · have := mem (-e) he2
    convert this using 2 with k
    ring

/-- Finite localization: some geometric sequence on an interval does at least as well. -/
theorem exists_geometric {n : ℕ} {x h w0 : ℕ → ℝ} (hw0 : w0 ∈ SeqClass n x) :
    ∃ w ∈ SeqClass n x, ∑ k ∈ range n, h k * w0 k ≤ ∑ k ∈ range n, h k * w k ∧
      ∃ p q : ℕ, ∃ C ρ : ℝ, p ≤ q ∧ q < n ∧ 0 < C ∧ 0 < ρ ∧
        ∀ k, w k = if p ≤ k ∧ k ≤ q then C * ρ ^ k else 0 := by
  have cK := isCompact_seqClass n x
  have cJ : Continuous fun w : ℕ → ℝ => ∑ k ∈ range n, h k * w k :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)
  have cS : Continuous fun w : ℕ → ℝ => ∑ k ∈ range n, w k ^ 2 :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2
  obtain ⟨w1, hw1, hm1⟩ := cK.exists_isMaxOn ⟨w0, hw0⟩ cJ.continuousOn
  have cK2 : IsCompact (SeqClass n x ∩
      {w | ∑ k ∈ range n, h k * w k = ∑ k ∈ range n, h k * w1 k}) :=
    cK.inter_right (isClosed_eq cJ continuous_const)
  obtain ⟨w, ⟨hw, hwe⟩, hm2⟩ := cK2.exists_isMaxOn ⟨w1, hw1, rfl⟩ cS.continuousOn
  have hwe : ∑ k ∈ range n, h k * w k = ∑ k ∈ range n, h k * w1 k := hwe
  refine ⟨w, hw, by rw [hwe]; exact hm1 hw0, ?_⟩
  have geo : ∀ j, 0 < w j → 0 < w (j + 2) → w j * w (j + 2) = w (j + 1) ^ 2 := by
    intro j hj0 hj2
    by_contra hne
    have hlt : w j * w (j + 2) < w (j + 1) ^ 2 :=
      lt_of_le_of_ne (by simpa [sq] using hw.2.2.2.1 j j le_rfl) hne
    obtain ⟨v, ⟨k0, hk0, hv0⟩, hp, hm⟩ := perturb hw hj0 hj2 hlt
    have a1 : ∑ k ∈ range n, h k * (w k * (1 + v k)) ≤ ∑ k ∈ range n, h k * w1 k := hm1 hp
    have a2 : ∑ k ∈ range n, h k * (w k * (1 - v k)) ≤ ∑ k ∈ range n, h k * w1 k := hm1 hm
    have a3 : ∑ k ∈ range n, h k * (w k * (1 + v k)) + ∑ k ∈ range n, h k * (w k * (1 - v k)) =
        2 * ∑ k ∈ range n, h k * w k := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
    have b1 : ∑ k ∈ range n, (w k * (1 + v k)) ^ 2 ≤ ∑ k ∈ range n, w k ^ 2 :=
      hm2 ⟨hp, by change _ = _; linarith⟩
    have b2 : ∑ k ∈ range n, (w k * (1 - v k)) ^ 2 ≤ ∑ k ∈ range n, w k ^ 2 :=
      hm2 ⟨hm, by change _ = _; linarith⟩
    have b3 : ∑ k ∈ range n, (w k * (1 + v k)) ^ 2 + ∑ k ∈ range n, (w k * (1 - v k)) ^ 2 =
        2 * ∑ k ∈ range n, w k ^ 2 + 2 * ∑ k ∈ range n, (w k * v k) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    have b4 : 0 < ∑ k ∈ range n, (w k * v k) ^ 2 :=
      sum_pos' (fun _ _ => sq_nonneg _) ⟨k0, hk0, by positivity⟩
    linarith
  obtain ⟨h0, h1, hn, hlc, hsum, hx⟩ := hw
  have hint := fun i j hij hi hj => pos_between h0 hlc _ i j le_rfl hij hi hj
  have hlt : ∀ k, 0 < w k → k < n := fun k hk => by
    by_contra h; rw [hn k (not_lt.1 h)] at hk; exact lt_irrefl _ hk
  classical
  let T := (range n).filter fun k => 0 < w k
  have hT : T.Nonempty := by
    by_contra hT
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hT
    have : ∑ k ∈ range n, w k = 0 := sum_eq_zero fun k hk => le_antisymm (not_lt.1 (hT hk)) (h0 k)
    rw [hsum] at this; norm_num at this
  have hp := (mem_filter.1 (T.min'_mem hT))
  have hq := (mem_filter.1 (T.max'_mem hT))
  set p := T.min' hT with hpd
  set q := T.max' hT with hqd
  have hpq : p ≤ q := T.min'_le_max' hT
  have out : ∀ k, ¬ (p ≤ k ∧ k ≤ q) → w k = 0 := by
    intro k hk
    by_contra hne
    have hk0 : 0 < w k := lt_of_le_of_ne (h0 k) (Ne.symm hne)
    have : k ∈ T := mem_filter.2 ⟨mem_range.2 (hlt k hk0), hk0⟩
    exact hk ⟨T.min'_le k this, T.le_max' k this⟩
  have pos : ∀ k, p ≤ k → k ≤ q → 0 < w k := hint p q hpq hp.2 hq.2
  rcases hpq.eq_or_lt with hpq' | hpq'
  · refine ⟨p, q, w p, 1, hpq, mem_range.1 hq.1, hp.2, one_pos, fun k => ?_⟩
    split_ifs with hk
    · have : k = p := by omega
      rw [this]; simp
    · exact out k hk
  · have hp1 := pos (p + 1) (by omega) (by omega)
    have hr : 0 < w (p + 1) / w p := div_pos hp1 hp.2
    refine ⟨p, q, w p / (w (p + 1) / w p) ^ p, w (p + 1) / w p, hpq, mem_range.1 hq.1,
      div_pos hp.2 (pow_pos hr _), hr, fun k => ?_⟩
    split_ifs with hk
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk.1
      have main : ∀ m, p + m + 1 ≤ q → w (p + m + 1) = w (p + m) * (w (p + 1) / w p) := by
        intro m
        induction m with
        | zero => intro _; field_simp [hp.2.ne']; simp
        | succ m ih =>
          intro hm
          have i1 := ih (by omega)
          have g := geo (p + m) (pos _ (by omega) (by omega)) (pos _ (by omega) (by omega))
          have pm := pos (p + m) (by omega) (by omega)
          have e1 : p + (m + 1) = p + m + 1 := by omega
          have e2 : p + (m + 1) + 1 = p + m + 2 := by omega
          rw [e2, e1]
          have : w (p + m) * w (p + m + 2) = w (p + m) * (w (p + m + 1) * (w (p + 1) / w p)) := by
            rw [g, sq]; nth_rewrite 1 [i1]; ring
          exact mul_left_cancel₀ pm.ne' this
      have main2 : ∀ m, p + m ≤ q → w (p + m) = w p * (w (p + 1) / w p) ^ m := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [← add_assoc, main m (by omega), ih (by omega), pow_succ]; ring
      rw [main2 m hk.2, pow_add]
      field_simp
    · exact out k hk

end LogConcaveMoments
