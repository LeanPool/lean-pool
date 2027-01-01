/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-! A generating-function estimate for ordered integer height lists. -/

public section

namespace FPPCurvature

open scoped BigOperators

private theorem crowd_exp_lt_one {r : ℝ} (hr : 0 < r) : Real.exp (-r) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr)

private theorem crowd_geometric_bound {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ∑ i : Fin n, Real.exp (-u * ((i : ℕ) + 1)) ≤ 1 / u := by
  let r := Real.exp (-u)
  have hr : r < 1 := crowd_exp_lt_one hu
  have hpos : 0 < r := Real.exp_pos _
  have hs : Summable (fun j : ℕ => r ^ j) := summable_geometric_of_lt_one hpos.le hr
  have he : ∀ i : Fin n, Real.exp (-u * ((i : ℕ) + 1)) = r ^ ((i : ℕ) + 1) := by
    intro i
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  simp_rw [he, pow_succ']
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ r * (∑' j : ℕ, r ^ j) :=
      mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun j _ => pow_nonneg hpos.le j)) hpos.le
    _ = 1 / (Real.exp u - 1) := by
      rw [tsum_geometric_of_lt_one hpos.le hr]
      dsimp [r]
      rw [Real.exp_neg]
      have hp := Real.exp_pos u
      have hgt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
      field_simp
    _ ≤ 1 / u := one_div_le_one_div_of_le hu (by linarith [Real.add_one_le_exp u])

private theorem crowd_log_partition :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u → ∀ n : ℕ,
      ∑ i : Fin n, -Real.log (1 - Real.exp (-u * ((i : ℕ) + 1))) ≤ C / u := by
  let w (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)^2
  have hw : Summable w := by
    have hh := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)
    exact (hh.comp_injective (i := Nat.succ) Nat.succ_injective).congr
      (by intro j; simp [w, Nat.cast_succ])
  refine ⟨1 + ∑' j, w j, by
    have h : 0 ≤ ∑' j, w j := tsum_nonneg fun j => by dsimp [w]; positivity
    linarith, ?_⟩
  intro u hu n
  let x (i : Fin n) : ℝ := Real.exp (-u * ((i : ℕ) + 1))
  have hs (i : Fin n) := Real.hasSum_pow_div_log_of_abs_lt_one (x := x i)
    (by rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_lt_one_iff.mpr; exact
      mul_neg_of_neg_of_pos (neg_neg_of_pos hu) (by positivity))
  change ∑ i, -Real.log (1 - x i) ≤ _
  simp_rw [← (hs _).tsum_eq]
  rw [← Summable.tsum_finsetSum (fun i _ => (hs i).summable), add_div]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [show (∑' j, w j) / u = ∑' j, w j / u from (tsum_div_const (f := w) (a := u)).symm]
  apply Summable.tsum_le_tsum
  · intro j
    rw [← Finset.sum_div]
    have hpos : 0 < (j : ℝ) + 1 := by positivity
    have he (i : Fin n) : x i ^ (j + 1) =
        Real.exp (-(u * ((j : ℝ) + 1)) * ((i : ℕ) + 1)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    simp_rw [he]
    calc
      _ ≤ (1 / (u * ((j : ℝ) + 1))) / ((j : ℝ) + 1) :=
        div_le_div_of_nonneg_right (crowd_geometric_bound (mul_pos hu hpos) n) hpos.le
      _ = w j / u := by dsimp [w]; rw [pow_two]; field_simp
  · exact summable_sum (fun i _ => (hs i).summable)
  · exact hw.div_const u

private def crowdSignedPart (N : ℕ) : Option (Bool × Fin N) → ℤ
  | none => 0
  | some (false, i) => (i.val : ℤ) + 1
  | some (true, i) => -((i.val : ℤ) + 1)

private theorem crowdSignedPart_injective (N : ℕ) : Function.Injective (crowdSignedPart N) := by
  rintro (_ | ⟨b, i⟩) (_ | ⟨c, j⟩) h
  · rfl
  · cases c <;> simp only [crowdSignedPart] at h <;> omega
  · cases b <;> simp only [crowdSignedPart] at h <;> omega
  · cases b <;> cases c <;> simp only [crowdSignedPart] at h
    · congr 2
      exact Fin.ext (by omega)
    · omega
    · omega
    · congr 2
      exact Fin.ext (by omega)

private theorem crowdSignedPart_covers {N : ℕ} {a : ℤ} (ha : a.natAbs ≤ N) :
    ∃ i, crowdSignedPart N i = a := by
  cases a with
  | ofNat a =>
    cases a with
    | zero => exact ⟨none, rfl⟩
    | succ a =>
      refine ⟨some (false, ⟨a, by change a + 1 ≤ N at ha; omega⟩), ?_⟩
      simp [crowdSignedPart]
  | negSucc a =>
    refine ⟨some (true, ⟨a, by change a + 1 ≤ N at ha; omega⟩), ?_⟩
    simp [crowdSignedPart, Int.negSucc_eq]

private theorem crowd_count_ofFn {n : ℕ} (f : Fin n → ℤ) (a : ℤ) :
    (List.ofFn f).count a = ∑ i, if f i = a then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih, add_comm]
    simp only [beq_iff_eq]

private theorem crowd_count_energy {n N : ℕ} (f : Fin n → ℤ)
    (hf : ∀ j, (f j).natAbs ≤ N) :
    ∑ a : Option (Bool × Fin N), |(crowdSignedPart N a : ℝ)| *
        (List.ofFn f).count (crowdSignedPart N a) = ∑ j, |(f j : ℝ)| := by
  simp only [crowd_count_ofFn, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨a, ha⟩ := crowdSignedPart_covers (hf j)
  rw [Finset.sum_eq_single a]
  · simp [ha]
  · intro b _ hb
    have hne : f j ≠ crowdSignedPart N b := fun h =>
      hb ((crowdSignedPart_injective N) (h.symm.trans ha.symm))
    simp [hne]
  · simp

private theorem crowd_count_injective {n N : ℕ} (f g : Fin n → ℤ)
    (hf : Monotone f) (hg : Monotone g)
    (hNf : ∀ i, (f i).natAbs ≤ N) (hNg : ∀ i, (g i).natAbs ≤ N)
    (h : ∀ a, (List.ofFn f).count (crowdSignedPart N a) =
      (List.ofFn g).count (crowdSignedPart N a)) : f = g := by
  apply List.ofFn_injective
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) hf.sortedLE_ofFn.pairwise
    hg.sortedLE_ofFn.pairwise ?_
  apply List.perm_iff_count.mpr
  intro a
  by_cases ha : a.natAbs ≤ N
  · obtain ⟨i, rfl⟩ := crowdSignedPart_covers ha
    exact h i
  · have hnot (v : Fin n → ℤ) (hv : ∀ i, (v i).natAbs ≤ N) : a ∉ List.ofFn v := by
      intro hm
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      exact ha (hv i)
    simp [List.count_eq_zero_of_not_mem (hnot f hNf), List.count_eq_zero_of_not_mem (hnot g hNg)]

/-- The exponentially weighted sum over any finite set of ordered lists. The estimate
counts the two nonzero signs separately and allows at most `k + 1` zero multiplicities. -/
theorem crowd_weighted_columns :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (u : ℝ), 0 < u →
      ∀ S : Finset (Fin k → ℤ), (∀ f ∈ S, Monotone f) →
        ∑ f ∈ S, Real.exp (-u * ∑ j, |(f j : ℝ)|) ≤ (k + 1) * Real.exp (C / u) := by
  classical
  obtain ⟨C, hC, hlog⟩ := crowd_log_partition
  refine ⟨2 * C, by positivity, ?_⟩
  intro k u hu S hS
  let N := S.sup fun f => Finset.univ.sup fun j => (f j).natAbs
  have hN (f) (hf : f ∈ S) (j : Fin k) : (f j).natAbs ≤ N :=
    (Finset.le_sup (f := fun i : Fin k => (f i).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun f : Fin k → ℤ => Finset.univ.sup fun j => (f j).natAbs) hf)
  let A := Option (Bool × Fin N)
  let g (f : Fin k → ℤ) (a : A) : Fin (k + 1) :=
    ⟨(List.ofFn f).count (crowdSignedPart N a), by
      have h := List.count_le_length (a := crowdSignedPart N a) (l := List.ofFn f)
      rw [List.length_ofFn] at h
      omega⟩
  let e (a : A) (v : Fin (k + 1)) : ℝ :=
    Real.exp (-u * |(crowdSignedPart N a : ℝ)| * (v : ℕ))
  have hinj : Set.InjOn g S := by
    intro f hf f' hf' he
    exact crowd_count_injective f f' (hS _ hf) (hS _ hf') (hN _ hf) (hN _ hf')
      (fun a => congrArg (fun q : A → Fin (k + 1) => (q a).val) he)
  have he (f) (hf : f ∈ S) : Real.exp (-u * ∑ j, |(f j : ℝ)|) = ∏ a, e a (g f a) := by
    rw [← crowd_count_energy f (hN f hf), Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro a _
    simp only [g, e, mul_assoc]
  calc
    _ = ∑ f ∈ S.image g, ∏ a, e a (f a) := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl he
    _ ≤ ∑ f : A → Fin (k + 1), ∏ a, e a (f a) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
        Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
    _ = ∏ a, ∑ v, e a v := (Fintype.prod_sum _).symm
    _ ≤ (k + 1) * Real.exp (2 * C / u) := by
      rw [Fintype.prod_option, Fintype.prod_prod_type, Fintype.prod_bool]
      have hweight (b : Bool) (i : Fin N) :
          |(crowdSignedPart N (some (b, i)) : ℝ)| = (i : ℕ) + 1 := by
        cases b
        · simp only [crowdSignedPart, Int.cast_add, Int.cast_natCast, Int.cast_one]
          exact abs_of_nonneg (by positivity)
        · simp only [crowdSignedPart, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        abs_neg]
          exact abs_of_nonneg (by positivity)
      have hb (b : Bool) : (∏ i : Fin N, ∑ v, e (some (b, i)) v) ≤ Real.exp (C / u) := by
        calc
          _ ≤ ∏ i : Fin N, Real.exp (-Real.log (1 - Real.exp (-u * ((i : ℕ) + 1)))) := by
            apply Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
            intro i _
            let r := Real.exp (-u * ((i : ℕ) + 1))
            have hr : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hu)
            (by positivity))
            have hr' : 0 ≤ r := (Real.exp_pos _).le
            simp only [hweight]
            rw [Real.exp_neg, Real.exp_log (sub_pos.mpr hr), ← tsum_geometric_of_lt_one hr' hr]
            have H (v : Fin (k + 1)) : Real.exp (-u * ((i : ℕ) + 1) * (v : ℕ)) = r ^ (v : ℕ) := by
              rw [← Real.exp_natCast_mul]
              exact congrArg Real.exp (mul_comm _ _)
            simp_rw [H]
            rw [Fin.sum_univ_eq_sum_range]
            exact (summable_geometric_of_lt_one hr' hr).sum_le_tsum _
              (fun _ _ => pow_nonneg hr' _)
          _ = Real.exp (∑ i : Fin N, -Real.log (1 - Real.exp (-u * ((i : ℕ) + 1)))) :=
            (Real.exp_sum _ _).symm
          _ ≤ Real.exp (C / u) := Real.exp_le_exp.mpr (hlog u hu N)
      have hzero : (∑ v, e none v) = (k : ℝ) + 1 := by simp [e, crowdSignedPart]
      rw [hzero, show 2 * C / u = C / u + C / u by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hb true) (hb false)
        (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (Real.exp_pos _).le) (by positivity)

end FPPCurvature
