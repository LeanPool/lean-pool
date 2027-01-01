/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Data.List.GetD
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Glue
public import LeanPool.LonelyRunnerTen.LonelyRunner.ForcedDivisors
public import LeanPool.LonelyRunnerTen.LonelyRunner.Criterion
public import LeanPool.LonelyRunnerTen.LonelyRunner.Level1Cover
public import LeanPool.LonelyRunnerTen.LonelyRunner.CertCheckers
public import LeanPool.LonelyRunnerTen.LonelyRunner.ProductionRoutes
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Checker

/-!
# Soundness of the finite lonely runner sieve

The coordinate bound, finite covering checks, and modular lifting arguments apply to
arbitrary dimensions. This module contains the arithmetic soundness proofs for the
certificate checker.
-/

@[expose] public section

namespace LonelyRunner

namespace LRC567

/-! ## Dirichlet pigeonhole step -/

theorem dirichlet_step {n : ℕ} (v : Fin n → ℕ) (i0 : Fin n) (Q N : ℕ) (hQ : 0 < Q)
    (hN : Q ^ (n - 1) ≤ N) (hV : 0 < v i0) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ ∃ z : Fin n → ℤ, z i0 = j ∧
      ∀ m, |(j : ℤ) * v m - (v i0 : ℤ) * z m| * Q < v i0 := by
  set V := v i0 with hVdef
  let box : ℕ → Fin n → ℕ := fun j m => (j * v m % V) * Q / V
  have hbox_lt : ∀ j m, box j m < Q := by
    intro j m
    have h1 : j * v m % V < V := Nat.mod_lt _ hV
    exact Nat.div_lt_of_lt_mul (by nlinarith)
  let f : Fin (N + 1) → ({m : Fin n // m ≠ i0} → Fin Q) :=
    fun j m => ⟨box j.val m.val, hbox_lt _ _⟩
  have hcard : Fintype.card ({m : Fin n // m ≠ i0} → Fin Q) < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : Fintype.card {m : Fin n // m ≠ i0} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [h1]
    omega
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  -- same boxes for `a` and `b`
  have hsame : ∀ m, box a.val m = box b.val m := by
    intro m
    by_cases hm : m = i0
    · have h0 : ∀ j : ℕ, box j m = 0 := by
        intro j
        simp only [box]
        rw [hm, ← hVdef, Nat.mul_mod_left, Nat.zero_mul, Nat.zero_div]
      rw [h0, h0]
    · have := congrFun hfab ⟨m, hm⟩
      simpa [f] using congrArg Fin.val this
  have hdiv_close : ∀ A B : ℕ, A / V = B / V → |(A : ℤ) - B| < V := by
    intro A B hAB
    have hA : (A : ℤ) = V * ((A / V : ℕ) : ℤ) + ((A % V : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod A V).symm
    have hB : (B : ℤ) = V * ((B / V : ℕ) : ℤ) + ((B % V : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod B V).symm
    have hAm : ((A % V : ℕ) : ℤ) < V := by exact_mod_cast Nat.mod_lt A hV
    have hBm : ((B % V : ℕ) : ℤ) < V := by exact_mod_cast Nat.mod_lt B hV
    have hA0 : (0 : ℤ) ≤ ((A % V : ℕ) : ℤ) := by positivity
    have hB0 : (0 : ℤ) ≤ ((B % V : ℕ) : ℤ) := by positivity
    rw [hA, hB, hAB, abs_lt]
    constructor <;> linarith
  have key : ∀ (x y : ℕ), (∀ m, box x m = box y m) → x < y → y ≤ N →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ ∃ z : Fin n → ℤ, z i0 = j ∧
        ∀ m, |(j : ℤ) * v m - (V : ℤ) * z m| * Q < V := by
    intro x y hxy hlt hyN
    refine ⟨y - x, by omega, by omega, fun m => ((y * v m / V : ℕ) : ℤ) - ((x * v m / V : ℕ) : ℤ),
      ?_, fun m => ?_⟩
    · simp only
      rw [← hVdef, Nat.mul_div_cancel _ hV, Nat.mul_div_cancel _ hV]
      push_cast [Nat.cast_sub hlt.le]; ring
    · have e1 := Nat.div_add_mod (y * v m) V
      have e2 := Nat.div_add_mod (x * v m) V
      have heq : ((y - x : ℕ) : ℤ) * v m - (V : ℤ) * (((y * v m / V : ℕ) : ℤ) - ((x * v m / V : ℕ)
        : ℤ))
          = ((y * v m % V : ℕ) : ℤ) - ((x * v m % V : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hlt.le]
        zify at e1 e2
        linear_combination e2 - e1
      rw [heq]
      have hb := hxy m
      have hc := hdiv_close _ _ hb.symm
      have hQZ : (0 : ℤ) < Q := by exact_mod_cast hQ
      calc |((y * v m % V : ℕ) : ℤ) - ((x * v m % V : ℕ) : ℤ)| * Q
          = |(((y * v m % V) * Q : ℕ) : ℤ) - (((x * v m % V) * Q : ℕ) : ℤ)| := by
            push_cast
            rw [← sub_mul, abs_mul, abs_of_pos hQZ]
        _ < V := hc
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact key a.val b.val hsame h (by omega)
  · exact key b.val a.val (fun m => (hsame m).symm) h (by omega)


/-! ## Mediant combination -/

private theorem rat_lt_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (x y : ℤ) :
    (x : ℚ) / a < (y : ℚ) / b ↔ x * b < y * a := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [div_lt_div_iff₀ ha' hb']
  constructor <;> intro h <;> exact_mod_cast h

private theorem rat_eq_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (x y : ℤ) :
    (x : ℚ) / a = (y : ℚ) / b ↔ x * b = y * a := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [div_eq_div_iff ha' hb']
  constructor <;> intro h <;> exact_mod_cast h

theorem exists_comb_nonzero {n : ℕ} (v : Fin n → ℕ) (hpos : ∀ m, 0 < v m) (z : Fin n → ℤ)
    (hnp : ∃ a b, z a * v b ≠ z b * v a) :
    ∃ (i k : Fin n), i ≠ k ∧ (∀ m, (z i + z k) * v m - (v i + v k) * z m ≠ 0) ∧
      (z i + z k) * v k - (v i + v k) * z k = -((z i + z k) * v i - (v i + v k) * z i) := by
  classical
  let r : Fin n → ℚ := fun m => (z m : ℚ) / (v m : ℚ)
  obtain ⟨a0, b0, hab0⟩ := hnp
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := ⟨a0, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ r hn
  have hne : (Finset.univ.filter (fun m => r i < r m)).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    have ha : r a0 = r i :=
      le_antisymm (not_lt.mp (hcon (Finset.mem_univ a0))) (hi a0 (Finset.mem_univ a0))
    have hb : r b0 = r i :=
      le_antisymm (not_lt.mp (hcon (Finset.mem_univ b0))) (hi b0 (Finset.mem_univ b0))
    exact hab0 ((rat_eq_iff (hpos a0) (hpos b0) _ _).mp (ha.trans hb.symm))
  obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image _ r hne
  have hik : r i < r k := (Finset.mem_filter.mp hk).2
  have hdich : ∀ m, r m = r i ∨ r k ≤ r m := by
    intro m
    rcases eq_or_lt_of_le (hi m (Finset.mem_univ m)) with h | h
    · exact Or.inl h.symm
    · exact Or.inr (hkmin m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩))
  have hik' : z i * v k < z k * v i := (rat_lt_iff (hpos i) (hpos k) _ _).mp hik
  refine ⟨i, k, ?_, ?_, by ring⟩
  · intro h
    rw [h] at hik
    exact lt_irrefl _ hik
  · intro m hm
    have hm' : (z i + z k) * v m = (v i + v k) * z m := by linarith
    have hc : (0 : ℤ) < v m := by exact_mod_cast hpos m
    have hai : (0 : ℤ) < v i := by exact_mod_cast hpos i
    have hbk : (0 : ℤ) < v k := by exact_mod_cast hpos k
    rcases hdich m with h | h
    · have h' : z m * v i = z i * v m := (rat_eq_iff (hpos m) (hpos i) _ _).mp h
      -- multiply hm' by v i
      have e1 : (z i + z k) * v m * v i = (v i + v k) * (z i * v m) := by
        rw [← h']; rw [hm']; ring
      have e2 : z k * v i * v m = z i * v k * v m := by linarith
      have e3 : z k * v i = z i * v k := by
        have := mul_right_cancel₀ hc.ne' e2
        exact this
      linarith
    · have h' : z k * v m ≤ z m * v k := by
        have := (rat_lt_iff (hpos k) (hpos m) (z k) (z m))
        rcases eq_or_lt_of_le h with h2 | h2
        · exact le_of_eq ((rat_eq_iff (hpos k) (hpos m) _ _).mp h2)
        · exact le_of_lt (this.mp h2)
      -- multiply hm' by v k
      have e1 : (z i + z k) * v m * v k = (v i + v k) * (z m * v k) := by rw [hm']; ring
      have e2 : (v i + v k) * (z k * v m) ≤ (v i + v k) * (z m * v k) :=
        mul_le_mul_of_nonneg_left h' (by positivity)
      have e3 : z i * v k * v m ≥ z k * v i * v m := by nlinarith
      have e4 : z i * v k ≥ z k * v i := le_of_mul_le_mul_right e3 hc
      linarith

/-! ## A two-dimensional torus point from `LRC (n - 1)` -/

theorem two_dim_point {n : ℕ} (H : HypH n) (v : Fin n → ℕ) (hpos : ∀ m, 0 < v m)
    (z : Fin n → ℤ) (hnp : ∃ a b, z a * v b ≠ z b * v a) :
    ∃ α β : ℝ, ∀ m, 1 / (n : ℝ) ≤ dist1 (α * v m + β * z m) := by
  classical
  obtain ⟨i, k, hik, hnz, hcol⟩ := exists_comb_nonzero v hpos z hnp
  set w : Fin n → ℤ := fun m => (z i + z k) * v m - (v i + v k) * z m with hw
  let S : Finset ℕ := Finset.univ.image (fun m => (w m).natAbs)
  have hn1 : 1 ≤ n := by have := k.isLt; omega
  have hScard : S.card < n := by
    have hsub : S ⊆ (Finset.univ.erase k).image (fun m => (w m).natAbs) := by
      intro s hs
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hs
      by_cases hm : m = k
      · subst hm
        refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩, ?_⟩
        show (w i).natAbs = (w m).natAbs
        have : w m = -(w i) := hcol
        rw [this, Int.natAbs_neg]
      · exact Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩, rfl⟩
    calc S.card ≤ ((Finset.univ.erase k).image (fun m => (w m).natAbs)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.erase k).card := Finset.card_image_le
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ k)]; simp
      _ < n := by omega
  have hSpos : ∀ s ∈ S, 0 < s := by
    intro s hs
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hs
    exact Int.natAbs_pos.mpr (hnz m)
  obtain ⟨t, ht⟩ := H S.card hScard S rfl hSpos
  refine ⟨t * ((z i + z k : ℤ) : ℝ), -(t * ((v i + v k : ℕ) : ℝ)), fun m => ?_⟩
  have h1 : 1 / (n : ℝ) ≤ 1 / ((S.card : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (S.card : ℝ) + 1 ≤ n := by exact_mod_cast hScard
    exact this
  have h2 := ht ((w m).natAbs) (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  have h3 : dist1 (t * (((w m).natAbs : ℕ) : ℝ)) = dist1 (t * (w m : ℝ)) := by
    have e : (((w m).natAbs : ℕ) : ℝ) = |((w m : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e]
    rcases abs_choice ((w m : ℤ) : ℝ) with h | h <;> rw [h]
    rw [show t * -((w m : ℤ) : ℝ) = -(t * ((w m : ℤ) : ℝ)) by ring, dist1_neg]
  have h4 : t * ((z i + z k : ℤ) : ℝ) * (v m : ℝ) + -(t * ((v i + v k : ℕ) : ℝ)) * (z m : ℝ)
      = t * (w m : ℝ) := by
    simp only [hw]; push_cast; ring
  rw [h4, ← h3]
  exact h1.trans h2

/-! ## The coordinate bound -/

private theorem dist1_le_add_abs_sub' (a b : ℝ) : dist1 a ≤ dist1 b + |a - b| := by
  calc dist1 a ≤ |a - (round b : ℝ)| := dist1_le_abs_sub_int a (round b)
    _ = |(a - b) + (b - round b)| := by ring_nf
    _ ≤ |a - b| + |b - round b| := abs_add_le _ _
    _ = dist1 b + |a - b| := by unfold dist1; ring

private theorem dvd_of_forall_dvd_mul {n : ℕ} {v : Fin n → ℕ} (hprim : IsPrimitive v)
    {V j : ℕ} (hV : 0 < V) (h : ∀ m, V ∣ j * v m) : V ∣ j := by
  set g := Nat.gcd V j with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hV
  have hcop : Nat.Coprime (V / g) (j / g) := Nat.coprime_div_gcd_div_gcd hgpos
  have hdiv : ∀ m, V / g ∣ v m := by
    intro m
    have h1 : V / g * g ∣ j / g * g * v m := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left V j), Nat.div_mul_cancel (Nat.gcd_dvd_right V j)]
      exact h m
    have h2 : V / g ∣ j / g * v m := by
      rw [show j / g * g * v m = j / g * v m * g by ring] at h1
      exact Nat.dvd_of_mul_dvd_mul_right hgpos h1
    exact hcop.dvd_of_dvd_mul_left h2
  have h1 : V / g = 1 := hprim _ hdiv
  have hVg : V = g := by
    have := Nat.div_mul_cancel (Nat.gcd_dvd_left V j)
    rw [← hg, h1, one_mul] at this
    exact this.symm
  rw [hVg]
  exact Nat.gcd_dvd_right V j

/-- **Coordinate bound.** Under `HypH n`, every coordinate of a primitive counterexample
`v : Fin n → ℕ` is at most `(n (n + 1) / 2) ^ (n - 1)`. -/
theorem coord_le_of_counterexample {n : ℕ} (H : HypH n) {v : Fin n → ℕ}
    (hv : IsCounterexample v) (hprim : IsPrimitive v) (i0 : Fin n) :
    v i0 ≤ (n * (n + 1) / 2) ^ (n - 1) := by
  by_contra hgt
  push Not at hgt
  set Q := n * (n + 1) / 2 with hQ
  have hn1 : 1 ≤ n := by have := i0.isLt; omega
  have h2Q : Q * 2 = n * (n + 1) := Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
  have hQpos : 0 < Q := by nlinarith
  set V := v i0 with hVdef
  have hV : 0 < V := hv.1 i0
  obtain ⟨j, hj1, hjN, z, hz0, hz⟩ := dirichlet_step v i0 Q (Q ^ (n - 1)) hQpos le_rfl hV
  -- not parallel
  have hnp : ∃ a b, z a * v b ≠ z b * v a := by
    by_contra hcon
    push Not at hcon
    have hdvd : ∀ m, V ∣ j * v m := by
      intro m
      have e := hcon m i0
      rw [hz0] at e
      have : ((V : ℕ) : ℤ) ∣ ((j * v m : ℕ) : ℤ) := ⟨z m, by push_cast; rw [← hVdef] at e; linarith⟩
      exact Int.natCast_dvd_natCast.mp this
    have := Nat.le_of_dvd (by omega) (dvd_of_forall_dvd_mul hprim hV hdvd)
    omega
  obtain ⟨α, β, hαβ⟩ := two_dim_point H v hv.1 z hnp
  set β' : ℝ := β - round β with hβ'
  have hβ'abs : |β'| ≤ 1 / 2 := abs_sub_round β
  apply hv.2
  refine ⟨α + β' * ((j : ℝ) / (V : ℝ)), fun m => ?_⟩
  have hVR : (0 : ℝ) < V := by exact_mod_cast hV
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hQR2 : (Q : ℝ) * 2 = (n : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast h2Q
  -- θ'
  have hθ : dist1 (α * v m + β' * z m) = dist1 (α * v m + β * z m) := by
    have : α * v m + β * z m = (α * v m + β' * z m) + ((round β * z m : ℤ) : ℝ) := by
      rw [hβ']; push_cast; ring
    rw [this, dist1_add_int]
  have hdiff : |(α + β' * ((j : ℝ) / (V : ℝ))) * (v m : ℝ) - (α * v m + β' * z m)|
      ≤ 1 / 2 * (1 / (Q : ℝ)) := by
    have e : (α + β' * ((j : ℝ) / (V : ℝ))) * (v m : ℝ) - (α * v m + β' * z m)
        = β' * ((((j : ℤ) * v m - (V : ℤ) * z m : ℤ) : ℝ) / (V : ℝ)) := by
      push_cast; field_simp; ring
    rw [e, abs_mul, abs_div, abs_of_pos hVR]
    have hz' := hz m
    have hb : |((((j : ℤ) * v m - (V : ℤ) * z m : ℤ)) : ℝ)| * Q < V := by
      rw [← hVdef] at hz'
      have : ((|(j : ℤ) * v m - (V : ℤ) * z m| * Q : ℤ) : ℝ) < ((V : ℤ) : ℝ) := by
        exact_mod_cast hz'
      push_cast at this ⊢
      exact this
    have hb' : |((((j : ℤ) * v m - (V : ℤ) * z m : ℤ)) : ℝ)| / (V : ℝ) ≤ 1 / (Q : ℝ) := by
      rw [div_le_div_iff₀ hVR hQR]
      linarith
    exact mul_le_mul hβ'abs hb' (by positivity) (by norm_num)
  have hmain := dist1_le_add_abs_sub' (α * v m + β' * z m) ((α + β' * ((j : ℝ) / (V : ℝ))) * (v m
    : ℝ))
  rw [abs_sub_comm] at hmain
  have hfin : 1 / ((n : ℝ) + 1) = 1 / (n : ℝ) - 1 / 2 * (1 / (Q : ℝ)) := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have hQe : (Q : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by linarith
    rw [hQe]; field_simp; ring
  rw [hfin]
  have := hαβ m
  rw [← hθ] at this
  linarith

end LRC567

namespace Sieve567

/-! ## Executable definitions -/

theorem testBit_one_shiftLeft (k T : ℕ) : Nat.testBit (1 <<< k) T = decide (T = k) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : T = k
  · simp [h]
  · simp [h, Ne.symm h]

theorem testBit_badMaskAux (K q x : ℕ) :
    ∀ n acc T, Nat.testBit (badMaskAux K q x n acc) T = true ↔
      (Nat.testBit acc T = true ∨ (1 ≤ T ∧ T ≤ n ∧ isBad K q x T = true)) := by
  intro n
  induction n with
  | zero => intro acc T; simp [badMaskAux]; omega
  | succ n ih =>
    intro acc T
    simp only [badMaskAux]
    rw [ih]
    by_cases hb : isBad K q x (n + 1) = true
    · simp only [hb, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ((h | h) | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · subst h; exact Or.inr ⟨by omega, le_rfl, hb⟩
        · exact Or.inr ⟨h1, by omega, h3⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hT : T = n + 1
          · exact Or.inl (Or.inr hT)
          · exact Or.inr ⟨h1, by omega, h3⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega, h3⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · by_cases hT : T = n + 1
          · subst hT; exact absurd h3 hb
          · exact Or.inr ⟨h1, by omega, h3⟩

theorem testBit_badMask (K q x T : ℕ) :
    Nat.testBit (badMask K q x) T = true ↔
      (1 ≤ T ∧ T ≤ (q - 1) / 2 ∧ isBad K q x T = true) := by
  unfold badMask
  rw [testBit_badMaskAux]
  simp

theorem badMask_lt (K q x : ℕ) : badMask K q x < 2 ^ ((q - 1) / 2 + 2) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra h
  have := (testBit_badMask K q x i).mp (Bool.not_eq_false _ ▸ h)
  omega

theorem look_packList (M : ℕ) (hM : 0 < M) :
    ∀ (l : List ℕ), (∀ a ∈ l, a < M) → ∀ i, look (packList M l) M i = l.getD i 0 := by
  intro l
  induction l with
  | nil => intro _ i; simp [look, packList]
  | cons a l ih =>
    intro hl i
    have ha : a < M := hl a (List.mem_cons_self ..)
    cases i with
    | zero =>
      simp only [look, packList, pow_zero, Nat.div_one, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    | succ i =>
      simp only [look, packList, List.getD_cons_succ]
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have : (a + M * packList M l) / M = packList M l := by
        rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt ha, zero_add]
      rw [this]
      exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) i

theorem testBit_maskOf (l : List ℕ) (x : ℕ) : Nat.testBit (maskOf l) x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons a l ih =>
    simp only [maskOf, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, ih,
      decide_eq_true_eq, List.mem_cons]
    tauto


/-- The natural number represented by a Boolean bit. -/
def bv (b : Bool) : ℕ := if b then 1 else 0

/-- per-bit value of the 4 counter planes -/
def cval (st : ℕ × ℕ × ℕ × ℕ × ℕ) (x : ℕ) : ℕ :=
  bv (Nat.testBit st.1 x) + 2 * bv (Nat.testBit st.2.1 x) + 4 * bv (Nat.testBit st.2.2.1 x) +
    8 * bv (Nat.testBit st.2.2.2.1 x)

/-- Relates a packed Boolean counter to its exact or saturated value. -/
def cInv (st : ℕ × ℕ × ℕ × ℕ × ℕ) (x n : ℕ) : Prop :=
 (Nat.testBit st.2.2.2.2 x = true ∧ 16 ≤ n) ∨ (Nat.testBit st.2.2.2.2 x = false ∧ cval st x = n)

private theorem inc_bool : ∀ b0 b1 b2 b3 c : Bool,
    bv (b0 ^^ c) + 2 * bv (b1 ^^ (b0 && c)) + 4 * bv (b2 ^^ (b1 && (b0 && c))) +
      8 * bv (b3 ^^ (b2 && (b1 && (b0 && c)))) + 16 * bv (b3 && (b2 && (b1 && (b0 && c)))) =
    bv b0 + 2 * bv b1 + 4 * bv b2 + 8 * bv b3 + bv c := by decide

theorem cInv_cstep (C : ℕ) (st : ℕ × ℕ × ℕ × ℕ × ℕ) (x n : ℕ) (h : cInv st x n) :
    cInv (cstep C st) x (n + bv (Nat.testBit C x)) := by
  obtain ⟨b0, b1, b2, b3, ov⟩ := st
  unfold cInv cval at h ⊢
  simp only [cstep, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or] at h ⊢
  have key := inc_bool (Nat.testBit b0 x) (Nat.testBit b1 x) (Nat.testBit b2 x)
    (Nat.testBit b3 x) (Nat.testBit C x)
  rcases h with ⟨hov, hn⟩ | ⟨hov, hv⟩
  · left
    simp only [hov, Bool.true_or, true_and]
    omega
  · simp only [hov, Bool.false_or]
    cases hc3 : (Nat.testBit b3 x && (Nat.testBit b2 x && (Nat.testBit b1 x &&
        (Nat.testBit b0 x && Nat.testBit C x))))
    · right
      refine ⟨rfl, ?_⟩
      rw [hc3] at key
      simp only [bv, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at key
      simp only [bv] at hv ⊢
      omega
    · left
      refine ⟨rfl, ?_⟩
      rw [hc3] at key
      simp only [bv] at key hv ⊢
      split_ifs at key hv ⊢ <;> omega

theorem cInv_cinit (k allX x : ℕ) (hk : k ≤ 15) (hx : Nat.testBit allX x = true) :
    cInv (cinit k allX) x (15 - k) := by
  right
  refine ⟨by simp [cinit], ?_⟩
  have h16 : 15 - k < 16 := by omega
  unfold cval cinit
  simp only
  generalize 15 - k = m at h16 ⊢
  interval_cases m <;> simp +decide [bv, hx]

/-- Number of times in `W` at which bit `x` of `look pk M T` is set. -/
def cntW (pk M x : ℕ) (W : List ℕ) : ℕ := (W.filter (fun T => Nat.testBit (look pk M T) x)).length

theorem pruneW_spec (pk M unc : ℕ) :
    ∀ (W : List ℕ) (wm : ℕ) (st st' : ℕ × ℕ × ℕ × ℕ × ℕ),
      pruneW pk M unc W wm st = some st' →
      (∀ T ∈ W, Nat.testBit unc T = true) ∧ (∀ T ∈ W, Nat.testBit wm T = false) ∧ W.Nodup ∧
      ∀ x n, cInv st x n → cInv st' x (n + cntW pk M x W) := by
  intro W
  induction W with
  | nil =>
    intro wm st st' h
    simp only [pruneW, Option.some.injEq] at h
    subst h
    simp [cntW]
  | cons T Ts ih =>
    intro wm st st' h
    simp only [pruneW] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro T' hT'
      rcases List.mem_cons.mp hT' with rfl | hT'
      · exact hc.1
      · exact h1 T' hT'
    · intro T' hT'
      rcases List.mem_cons.mp hT' with rfl | hT'
      · exact hc.2
      · have := h2 T' hT'
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1
    · refine List.nodup_cons.mpr ⟨fun hmem => ?_, h3⟩
      have := h2 T hmem
      simp [Nat.testBit_or] at this
    · intro x n hinv
      have := h4 x _ (cInv_cstep (look pk M T) st x n hinv)
      unfold cntW at this ⊢
      rw [List.filter_cons]
      by_cases hb : Nat.testBit (look pk M T) x = true
      · simp only [hb, ↓reduceIte, List.length_cons, bv] at this ⊢
        rwa [add_assoc, add_comm 1] at this
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, bv, add_zero] at this ⊢
        exact this


theorem testBit_orXs : ∀ (kids : List (ℕ × Cert)) (om x : ℕ),
    Nat.testBit (orXs kids om) x = true ↔ (Nat.testBit om x = true ∨ x ∈ kids.map Prod.fst) := by
  intro kids
  induction kids with
  | nil => intro om x; simp [orXs]
  | cons a kids ih =>
    intro om x
    obtain ⟨y, c⟩ := a
    simp only [orXs, ih, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true,
      decide_eq_true_eq, List.map_cons, List.mem_cons]
    tauto

theorem loopX_sound (step : ℕ → ℕ → Cert → Bool) (S : Finset ℕ) (P : List ℕ) :
    ∀ (kids : List (ℕ × Cert)) (forb : ℕ), loopX step kids forb = true →
      (∀ x ∈ S, x ∉ P → Nat.testBit forb x = false) →
      ∀ x0 ∈ S, x0 ∉ P → x0 ∈ kids.map Prod.fst →
      ∃ x c f, x ∈ S ∧ x ∉ P ∧ step x f c = true ∧
        (∀ x' ∈ S, x' ∉ P → x' ≠ x → Nat.testBit f x' = false) := by
  intro kids
  induction kids with
  | nil => intro forb _ _ x0 _ _ hx0; simp at hx0
  | cons a kids ih =>
    intro forb hl hforb x0 hx0S hx0P hx0k
    obtain ⟨x1, c1⟩ := a
    simp only [loopX, Bool.and_eq_true] at hl
    by_cases h1 : x1 ∈ S ∧ x1 ∉ P
    · exact ⟨x1, c1, forb, h1.1, h1.2, hl.1, fun x' hx' hx'P _ => hforb x' hx' hx'P⟩
    · have hforb' : ∀ x ∈ S, x ∉ P → Nat.testBit (forb ||| (1 <<< x1)) x = false := by
        intro x hx hxP
        simp only [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_false_iff,
          decide_eq_false_iff_not]
        exact ⟨hforb x hx hxP, fun h => h1 (h ▸ ⟨hx, hxP⟩)⟩
      have hx0' : x0 ∈ kids.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hx0k
        rcases hx0k with h | h
        · exact absurd (h ▸ ⟨hx0S, hx0P⟩) h1
        · exact h
      exact ih _ hl.2 hforb' x0 hx0S hx0P hx0'

theorem not_full_exists {mask full : ℕ} (h : ¬ (mask &&& full == full) = true) :
    ∃ T, Nat.testBit full T = true ∧ Nat.testBit mask T = false := by
  by_contra hcon
  push Not at hcon
  apply h
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro T
  rw [Nat.testBit_and]
  by_cases hf : Nat.testBit full T = true
  · have := hcon T hf
    simp [hf, this]
  · simp at hf; simp [hf]

theorem testBit_unc (mask full T : ℕ) :
    Nat.testBit (full ^^^ (mask &&& full)) T = (Nat.testBit full T && !Nat.testBit mask T) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases Nat.testBit full T <;> cases Nat.testBit mask T <;> rfl

theorem cval_le (st : ℕ × ℕ × ℕ × ℕ × ℕ) (x : ℕ) : cval st x ≤ 15 := by
  unfold cval bv
  split_ifs <;> omega

theorem dfs_sound (leafOk : List ℕ → Cert → Bool) (pk M full : ℕ)
    (hsym : ∀ x T, Nat.testBit full x = true → Nat.testBit full T = true →
      Nat.testBit (look pk M x) T = Nat.testBit (look pk M T) x) :
    ∀ rem P mask forb ct (S : Finset ℕ),
      dfs leafOk pk M full rem P mask forb ct = true →
      (∀ T, Nat.testBit mask T = true ↔ ∃ x ∈ P, Nat.testBit (look pk M x) T = true) →
      (∀ x ∈ P, x ∈ S) →
      (∀ x ∈ S, x ∉ P → Nat.testBit forb x = false) →
      (∀ x ∈ S, Nat.testBit full x = true) →
      (∀ T, Nat.testBit full T = true → ∃ x ∈ S, Nat.testBit (look pk M x) T = true) →
      (S.filter (· ∉ P)).card ≤ rem →
      ∃ P' ct', (∀ x ∈ P', x ∈ S) ∧ leafOk P' ct' = true := by
  intro rem
  induction rem with
  | zero =>
    intro P mask forb ct S hd hmask hPS hforb hSf hcov hcard
    unfold dfs at hd
    split_ifs at hd with hfull
    · exact ⟨P, ct, hPS, hd⟩
    · exfalso
      obtain ⟨T, hT, hmT⟩ := not_full_exists hfull
      obtain ⟨x, hxS, hxT⟩ := hcov T hT
      have hxP : x ∈ P := by
        by_contra hxP
        have : x ∈ S.filter (· ∉ P) := Finset.mem_filter.mpr ⟨hxS, hxP⟩
        have := Finset.card_pos.mpr ⟨x, this⟩
        omega
      have := (hmask T).mpr ⟨x, hxP, hxT⟩
      rw [hmT] at this
      exact Bool.false_ne_true this
  | succ r ih =>
    intro P mask forb ct S hd hmask hPS hforb hSf hcov hcard
    unfold dfs at hd
    split_ifs at hd with hfull
    · exact ⟨P, ct, hPS, hd⟩
    · cases ct with
      | z => simp at hd
      | g o u => simp at hd
      | d t => simp at hd
      | s ts => simp at hd
      | p k W =>
        exfalso
        simp only at hd
        cases hpw : pruneW pk M (full ^^^ (mask &&& full)) W 0 (cinit k full) with
        | none => rw [hpw] at hd; simp [pruneOk] at hd
        | some st' =>
          rw [hpw] at hd
          obtain ⟨b0, b1, b2, b3, ov⟩ := st'
          simp only [pruneOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
          obtain ⟨⟨hk, hlen⟩, hov⟩ := hd
          obtain ⟨hWunc, -, hWnd, hWinv⟩ := pruneW_spec pk M _ W 0 _ _ hpw
          set D := S.filter (· ∉ P) with hD
          -- each allowed class is bad at most `k` times of `W`
          have hcnt : ∀ x ∈ D, cntW pk M x W ≤ k := by
            intro x hx
            obtain ⟨hxS, hxP⟩ := Finset.mem_filter.mp hx
            have hfx := hSf x hxS
            have hinv := hWinv x _ (cInv_cinit k full x hk hfx)
            have hovx : Nat.testBit ov x = false := by
              have h0 := congrArg (fun n => Nat.testBit n x) hov
              simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, hfx,
                hforb x hxS hxP, Bool.and_false, Bool.xor_false] at h0
              simpa using h0
            rcases hinv with ⟨h1, _⟩ | ⟨_, h2⟩
            · simp only at h1; rw [hovx] at h1; exact absurd h1 Bool.false_ne_true
            · have := cval_le (b0, b1, b2, b3, ov) x
              omega
          -- double counting
          have hsub : W.toFinset ⊆ D.biUnion
              (fun x => (W.filter (fun T => Nat.testBit (look pk M T) x)).toFinset) := by
            intro T hT
            have hTW := List.mem_toFinset.mp hT
            have hu := hWunc T hTW
            rw [testBit_unc, Bool.and_eq_true, Bool.not_eq_true'] at hu
            obtain ⟨x, hxS, hxT⟩ := hcov T hu.1
            have hxP : x ∉ P := by
              intro hxP
              have := (hmask T).mpr ⟨x, hxP, hxT⟩
              rw [hu.2] at this
              exact Bool.false_ne_true this
            refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hxP⟩, ?_⟩
            rw [List.mem_toFinset, List.mem_filter]
            refine ⟨hTW, ?_⟩
            rw [← hsym x T (hSf x hxS) hu.1]
            exact hxT
          have h1 : W.length ≤ ∑ x ∈ D, cntW pk M x W := by
            calc W.length = W.toFinset.card := (List.toFinset_card_of_nodup hWnd).symm
              _ ≤ (D.biUnion _).card := Finset.card_le_card hsub
              _ ≤ ∑ x ∈ D, ((W.filter (fun T => Nat.testBit (look pk M T) x)).toFinset).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ x ∈ D, cntW pk M x W := by
                  apply Finset.sum_le_sum
                  intro x _
                  exact List.toFinset_card_le _
          have h2 : ∑ x ∈ D, cntW pk M x W ≤ D.card * k := by
            have := Finset.sum_le_card_nsmul D (fun x => cntW pk M x W) k hcnt
            simpa using this
          have h3 : D.card * k ≤ (r + 1) * k := Nat.mul_le_mul_right k hcard
          omega
      | b t kids =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hd
        obtain ⟨⟨ht, hcovk⟩, hloop⟩ := hd
        rw [testBit_unc, Bool.and_eq_true, Bool.not_eq_true'] at ht
        obtain ⟨x0, hx0S, hx0t⟩ := hcov t ht.1
        have hx0P : x0 ∉ P := by
          intro hxP
          have := (hmask t).mpr ⟨x0, hxP, hx0t⟩
          rw [ht.2] at this
          exact Bool.false_ne_true this
        have hx0k : x0 ∈ kids.map Prod.fst := by
          have hy : Nat.testBit (look pk M t ^^^ (look pk M t &&& forb)) x0 = true := by
            rw [Nat.testBit_xor, Nat.testBit_and, hforb x0 hx0S hx0P,
              ← hsym x0 t (hSf x0 hx0S) ht.1, hx0t]
            rfl
          have := congrArg (fun n => Nat.testBit n x0) hcovk
          simp only [Nat.testBit_and] at this
          rw [hy, Bool.and_eq_true] at this
          have h2 := (testBit_orXs kids 0 x0).mp (by simpa using this)
          simpa using h2
        obtain ⟨x, c, f, hxS, hxP, hstep, hf⟩ :=
          loopX_sound _ S P kids forb hloop hforb x0 hx0S hx0P hx0k
        refine ih (x :: P) (mask ||| look pk M x) f c S hstep ?_ ?_ ?_ hSf hcov ?_
        · intro T
          simp only [Nat.testBit_or, Bool.or_eq_true, hmask, List.mem_cons]
          constructor
          · rintro (⟨y, hy, hyT⟩ | h)
            · exact ⟨y, Or.inr hy, hyT⟩
            · exact ⟨x, Or.inl rfl, h⟩
          · rintro ⟨y, rfl | hy, hyT⟩
            · exact Or.inr hyT
            · exact Or.inl ⟨y, hy, hyT⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hxS
          · exact hPS y hy
        · intro y hyS hyP
          simp only [List.mem_cons, not_or] at hyP
          exact hf y hyS hyP.2 hyP.1
        · have hmem : x ∈ S.filter (· ∉ P) := Finset.mem_filter.mpr ⟨hxS, hxP⟩
          have heq : S.filter (· ∉ x :: P) = (S.filter (· ∉ P)).erase x := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]
            tauto
          rw [heq, Finset.card_erase_of_mem hmem]
          omega

theorem clsN_eq_classOf (q n : ℕ) : clsN q n = classOf q (n : ℤ) := by
  unfold clsN classOf
  rw [← Int.natCast_emod, Int.toNat_natCast]

theorem testBit_patO_aux (j δ : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    Nat.testBit (l.foldl (fun acc δ => if Nat.testBit δ j then acc ||| (1 <<< δ) else acc) acc) δ
      = true ↔ (Nat.testBit acc δ = true ∨ (δ ∈ l ∧ Nat.testBit δ j = true)) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    by_cases ha : Nat.testBit a j = true
    · simp only [ha, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true,
        decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((h | rfl) | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl rfl, ha⟩
        · exact Or.inr ⟨Or.inr h1, h2⟩
      · rintro (h | ⟨rfl | h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨h1, h2⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h1, h2⟩
      · rintro (h | ⟨rfl | h1, h2⟩)
        · exact Or.inl h
        · exact absurd h2 ha
        · exact Or.inr ⟨h1, h2⟩

theorem testBit_patO (K j δ : ℕ) :
    Nat.testBit (patO K j) δ = true ↔ (δ < 2 ^ K ∧ Nat.testBit δ j = true) := by
  unfold patO
  rw [testBit_patO_aux]
  simp

theorem testBit_allD (K δ : ℕ) : Nat.testBit (2 ^ (2 ^ K) - 1) δ = true ↔ δ < 2 ^ K := by
  rw [Nat.testBit_two_pow_sub_one]; simp

theorem testBit_maskT (K N T δ : ℕ) (hδ : δ < 2 ^ K) :
    ∀ (w : List ℕ) (j0 acc : ℕ),
      Nat.testBit (maskT K N T (2 ^ (2 ^ K) - 1) w j0 acc) δ = true ↔
        (Nat.testBit acc δ = true ∧ ∀ m (hm : m < w.length),
          isBad K (2 * N) (w[m] + N * (if Nat.testBit δ (j0 + m) then 1 else 0)) T = false) := by
  intro w
  induction w with
  | nil => intro j0 acc; simp [maskT]
  | cons a ws ih =>
    intro j0 acc
    simp only [maskT]
    rw [ih]
    have hsel : Nat.testBit ((if isBad K (2 * N) a T then 0 else (2 ^ (2 ^ K) - 1) ^^^ patO K j0)
      |||
        (if isBad K (2 * N) (a + N) T then 0 else patO K j0)) δ = true ↔
        isBad K (2 * N) (a + N * (if Nat.testBit δ j0 then 1 else 0)) T = false := by
      have h1 : Nat.testBit ((2 ^ (2 ^ K) - 1) ^^^ patO K j0) δ = !Nat.testBit δ j0 := by
        rw [Nat.testBit_xor]
        have e1 : Nat.testBit (2 ^ (2 ^ K) - 1) δ = true := (testBit_allD K δ).mpr hδ
        have e2 : Nat.testBit (patO K j0) δ = Nat.testBit δ j0 := by
          apply Bool.eq_iff_iff.mpr
          rw [testBit_patO]; tauto
        rw [e1, e2]; cases Nat.testBit δ j0 <;> rfl
      have h2 : Nat.testBit (patO K j0) δ = Nat.testBit δ j0 := by
        apply Bool.eq_iff_iff.mpr
        rw [testBit_patO]; tauto
      rw [Nat.testBit_or]
      rcases Bool.eq_false_or_eq_true (isBad K (2 * N) a T) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (isBad K (2 * N) (a + N) T) with hb2 | hb2 <;>
      rcases Bool.eq_false_or_eq_true (Nat.testBit δ j0) with hb | hb <;>
      simp [ha, hb2, hb, h1, h2]
    rw [Nat.testBit_and, Bool.and_eq_true, hsel]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun m hm => ?_⟩
      cases m with
      | zero => simpa using h2
      | succ m =>
        have := h3 m (by simpa using hm)
        simpa [show j0 + 1 + m = j0 + (m + 1) by omega] using this
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, fun m hm => ?_⟩
      · have := h3 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at this
        simpa using this
      · have := h3 (m + 1) (by simpa using hm)
        simpa [show j0 + 1 + m = j0 + (m + 1) by omega] using this

theorem testBit_fold_maskT (K N δ : ℕ) (w : List ℕ) : ∀ (Ts : List ℕ) (acc : ℕ),
    Nat.testBit (Ts.foldl (fun acc T => acc ||| maskT K N T (2 ^ (2 ^ K) - 1) w 0
      (2 ^ (2 ^ K) - 1)) acc) δ = true ↔
      (Nat.testBit acc δ = true ∨ ∃ T ∈ Ts,
        Nat.testBit (maskT K N T (2 ^ (2 ^ K) - 1) w 0 (2 ^ (2 ^ K) - 1)) δ = true) := by
  intro Ts
  induction Ts with
  | nil => intro acc; simp
  | cons T Ts ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, Nat.testBit_or, Bool.or_eq_true]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem testBit_orKids : ∀ (kids : List (ℕ × DT)) (om δ : ℕ),
    Nat.testBit (orKids kids om) δ = true ↔ (Nat.testBit om δ = true ∨ δ ∈ kids.map Prod.fst) := by
  intro kids
  induction kids with
  | nil => intro om δ; simp [orKids]
  | cons a kids ih =>
    intro om δ
    obtain ⟨y, c⟩ := a
    simp only [orKids, ih, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true,
      decide_eq_true_eq, List.map_cons, List.mem_cons]
    tauto

theorem childOf_length : ∀ (w : List ℕ) (N δ : ℕ), (childOf w N δ).length = w.length := by
  intro w
  induction w with
  | nil => intro N δ; rfl
  | cons a ws ih => intro N δ; simp [childOf, ih]

theorem childOf_getElem : ∀ (w : List ℕ) (N δ m : ℕ) (hm : m < w.length),
    (childOf w N δ)[m]'(by rw [childOf_length]; exact hm) =
      w[m] + N * (if Nat.testBit δ m then 1 else 0) := by
  intro w
  induction w with
  | nil => intro N δ m hm; simp at hm
  | cons a ws ih =>
    intro N δ m hm
    cases m with
    | zero =>
      simp only [childOf, List.getElem_cons_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one δ with h | h <;> simp [h]
    | succ m =>
      simp only [childOf, List.getElem_cons_succ]
      rw [ih N (δ / 2) m (by simpa using hm), Nat.testBit_succ]

/-- natural number with prescribed low bits -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

theorem bitsToNat_lt : ∀ bs : List Bool, bitsToNat bs < 2 ^ bs.length := by
  intro bs
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih => simp only [bitsToNat, List.length_cons, pow_succ]; split_ifs <;> omega

theorem testBit_bitsToNat : ∀ (bs : List Bool) (m : ℕ),
    Nat.testBit (bitsToNat bs) m = bs.getD m false := by
  intro bs
  induction bs with
  | nil => intro m; simp [bitsToNat]
  | cons b bs ih =>
    intro m
    cases m with
    | zero =>
      simp only [bitsToNat, Nat.testBit_zero, List.getD_cons_zero]
      cases b <;> simp [Nat.add_mul_mod_self_left]
    | succ m =>
      simp only [bitsToNat, Nat.testBit_succ, List.getD_cons_succ]
      rw [← ih m]
      congr 1
      cases b <;> simp
      omega


theorem isBad_eq_true_of_badAt {K M : ℕ} (hM : 0 < M) {x : Fin K → ℤ} {T : ℕ} {j : Fin K}
    {c : ℕ} (hc : x j ≡ (c : ℤ) [ZMOD (M : ℤ)]) (hbad : BadAt K M x (T : ℤ) j) :
    isBad K M c T = true := by
  rw [badAt_iff_classOf_lt hM] at hbad
  unfold isBad
  rw [decide_eq_true_eq, clsN_eq_classOf]
  have : classOf M ((T : ℤ) * x j) = classOf M ((T : ℤ) * (c : ℤ)) :=
    classOf_congr (hc.mul_left _)
  rw [this] at hbad
  push_cast
  exact hbad

/-- **Soundness of the dyadic lifting check.** -/
theorem dchk_sound (K q : ℕ) (hq : 0 < q) :
    ∀ (fuel e : ℕ) (w : List ℕ) (t : DT), dchk K q fuel e w t = true → w.length = K →
      (∀ m (hm : m < w.length), w[m] < 2 ^ e * q) →
      ∀ x : Fin K → ℤ, (∀ j : Fin K, x j ≡ (w.getD j 0 : ℤ) [ZMOD ((2 ^ e * q : ℕ) : ℤ)]) →
      (∀ N, 0 < N → WitnessFree K N x) → ¬ (∀ j, (2 : ℤ) ∣ x j) →
      (∀ j0 : Fin K, ¬ ∀ j, j ≠ j0 → (2 : ℤ) ∣ x j) → False := by
  intro fuel
  induction fuel with
  | zero => intro e w t h; simp [dchk] at h
  | succ f ih =>
    intro e w t hd hlen hlt x hx hWF hodd hodd1
    cases t with
    | odd1 j0 =>
      simp only [dchk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, beq_iff_eq] at hd
      obtain ⟨he, hev⟩ := hd
      have h2 : (2 : ℤ) ∣ ((2 ^ e * q : ℕ) : ℤ) := by
        push_cast
        exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
      have hxev : ∀ j : Fin K, j.val ≠ j0 → (2 : ℤ) ∣ x j := by
        intro j hj
        have hjl : j.val < w.length := by rw [hlen]; exact j.isLt
        have hx2 : x j ≡ (w.getD j 0 : ℤ) [ZMOD 2] := Int.ModEq.of_dvd h2 (hx j)
        have hw2 : (2 : ℤ) ∣ (w.getD j 0 : ℤ) := by
          rcases hev j.val hjl with h | h
          · exact absurd h hj
          · exact Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h)
        have := dvd_sub hw2 hx2.dvd
        simpa using this
      by_cases hj0 : j0 < K
      · exact hodd1 ⟨j0, hj0⟩ (fun j hj => hxev j (fun h => hj (Fin.ext h)))
      · exact hodd (fun j => hxev j (by have := j.isLt; omega))
    | even =>
      simp only [dchk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hd
      obtain ⟨he, hev⟩ := hd
      apply hodd
      intro j
      have hjl : j.val < w.length := by rw [hlen]; exact j.isLt
      have h2 : (2 : ℤ) ∣ ((2 ^ e * q : ℕ) : ℤ) := by
        push_cast
        exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
      have hx2 : x j ≡ (w.getD j 0 : ℤ) [ZMOD 2] := Int.ModEq.of_dvd h2 (hx j)
      have hw2 : (2 : ℤ) ∣ (w.getD j 0 : ℤ) := by
        rw [List.getD_eq_getElem _ _ hjl]
        have := hev _ (List.getElem_mem hjl)
        exact Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero this)
      have := dvd_sub hw2 hx2.dvd
      simpa using this
    | br Ts kids =>
      simp only [dchk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hd
      obtain ⟨hcov, hkids⟩ := hd
      set N := 2 ^ e * q with hNdef
      have hN : 0 < N := Nat.mul_pos (by positivity) hq
      have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
      have h2N : 2 ^ (e + 1) * q = 2 * N := by rw [hNdef, pow_succ]; ring
      have h2NZ : (0 : ℤ) < ((2 * N : ℕ) : ℤ) := by push_cast; linarith
      -- the lift index of `x`
      let b : Fin K → Bool := fun j => decide ((N : ℤ) ≤ x j % ((2 * N : ℕ) : ℤ))
      let δ := bitsToNat (List.ofFn b)
      have hδlt : δ < 2 ^ K := by
        have := bitsToNat_lt (List.ofFn b); simpa using this
      have hδbit : ∀ j : Fin K, Nat.testBit δ j = b j := by
        intro j
        rw [testBit_bitsToNat]
        rw [List.getD_eq_getElem _ _ (by simp)]
        simp
      -- `x ≡ child` modulo `2N`
      have hchild : ∀ j : Fin K, ∀ (hj : j.val < w.length),
          x j ≡ ((w[j.val] + N * (if Nat.testBit δ j then 1 else 0) : ℕ) : ℤ)
            [ZMOD ((2 * N : ℕ) : ℤ)] := by
        intro j hj
        set r₁ : ℤ := x j % ((2 * N : ℕ) : ℤ) with hr₁
        have hr₁_lo : 0 ≤ r₁ := Int.emod_nonneg _ h2NZ.ne'
        have hr₁_hi : r₁ < 2 * (N : ℤ) := by
          have := Int.emod_lt_of_pos (x j) h2NZ; push_cast at this; exact this
        have hwlt : w[j.val] < N := hlt j.val hj
        have hr₁N : r₁ ≡ (w[j.val] : ℤ) [ZMOD (N : ℤ)] := by
          have h1 : r₁ ≡ x j [ZMOD ((2 * N : ℕ) : ℤ)] := Int.emod_emod (x j) _
          have h2 : r₁ ≡ x j [ZMOD (N : ℤ)] :=
            Int.ModEq.of_dvd ⟨2, by push_cast; ring⟩ h1
          have h3 := hx j
          rw [List.getD_eq_getElem _ _ hj] at h3
          exact h2.trans h3
        have hval : r₁ = ((w[j.val] + N * (if Nat.testBit δ j then 1 else 0) : ℕ) : ℤ) := by
          rw [hδbit j]
          by_cases hge : (N : ℤ) ≤ r₁
          · have hbj : b j = true := decide_eq_true hge
            rw [hbj]
            simp only [↓reduceIte, mul_one]
            push_cast
            have h4 : (r₁ - N) % (N : ℤ) = (w[j.val] : ℤ) % (N : ℤ) := by
              rw [Int.sub_emod_right]; exact hr₁N
            rw [Int.emod_eq_of_lt (by linarith) (by linarith),
              Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hwlt)] at h4
            linarith
          · have hbj : b j = false := decide_eq_false hge
            rw [hbj]
            simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
            have h4 := hr₁N
            unfold Int.ModEq at h4
            rw [Int.emod_eq_of_lt hr₁_lo (by push Not at hge; exact hge),
              Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hwlt)] at h4
            exact h4
        change x j % _ = _ % _
        rw [← hr₁, hval, Int.emod_eq_of_lt (by positivity)]
        rw [← hval]; exact hr₁_hi.trans_le (by push_cast; linarith)
      -- the check covers `δ`
      have hδcov := congrArg (fun n => Nat.testBit n δ) hcov
      simp only [Nat.testBit_and] at hδcov
      rw [(testBit_allD K δ).mpr hδlt, Bool.and_true] at hδcov
      rw [Nat.testBit_or, Bool.or_eq_true, testBit_fold_maskT, testBit_orKids] at hδcov
      rcases hδcov with (h0 | ⟨T, -, hT⟩) | (h0 | hδk)
      · simp at h0
      · -- a witness time
        rw [testBit_maskT K N T δ hδlt] at hT
        obtain ⟨-, hgood⟩ := hT
        obtain ⟨j, hj⟩ := hWF (2 * N) (by omega) (T : ℤ)
        have hjl : j.val < w.length := by rw [hlen]; exact j.isLt
        have hb := isBad_eq_true_of_badAt (by omega) (hchild j hjl) hj
        have := hgood j.val hjl
        simp only [Nat.zero_add] at this
        rw [this] at hb
        exact Bool.false_ne_true hb
      · simp at h0
      · -- a recursive child
        obtain ⟨⟨δ', t'⟩, hmem, hδeq⟩ := List.mem_map.mp hδk
        simp only at hδeq
        have hk := hkids (δ', t') hmem
        rw [hδeq] at hk
        apply ih (e + 1) (childOf w N δ) t' hk.2 (by rw [childOf_length, hlen])
        · intro m hm
          rw [childOf_length] at hm
          rw [childOf_getElem w N δ m hm, h2N]
          have := hlt m hm
          split_ifs <;> omega
        · intro j
          have hjl : j.val < w.length := by rw [hlen]; exact j.isLt
          rw [List.getD_eq_getElem _ _ (by rw [childOf_length]; exact hjl),
            childOf_getElem w N δ j.val hjl, h2N]
          exact hchild j hjl
        · exact hWF
        · exact hodd
        · exact hodd1

theorem isBad_iff (K q x T : ℕ) :
    isBad K q x T = true ↔ (K + 1) * classOf q ((T : ℤ) * (x : ℤ)) < q := by
  unfold isBad
  rw [decide_eq_true_eq, clsN_eq_classOf]
  push_cast
  rfl

theorem isBad_comm (K q x T : ℕ) : isBad K q x T = isBad K q T x := by
  unfold isBad; rw [Nat.mul_comm T x]

theorem testBit_full (h T : ℕ) :
    Nat.testBit ((1 <<< (h + 1)) - 2) T = true ↔ (1 ≤ T ∧ T ≤ h) := by
  have e : (1 <<< (h + 1)) - 2 = (2 ^ h - 1) * 2 := by
    rw [Nat.one_shiftLeft, pow_succ, Nat.sub_mul, one_mul]
  rw [e]
  cases T with
  | zero =>
    simp [Nat.testBit_zero, Nat.mul_mod_left]
  | succ T =>
    rw [show (2 ^ h - 1) * 2 = 2 * (2 ^ h - 1) by ring, Nat.testBit_succ, Nat.mul_div_cancel_left
      _ (by norm_num),
      Nat.testBit_two_pow_sub_one]
    simp


/-- `look` on the verified packed table. -/
theorem look_eq (K q : ℕ) (x : ℕ) :
    look (packList (2 ^ ((q - 1) / 2 + 2)) ((List.range ((q - 1) / 2 + 1)).map (badMask K q)))
      (2 ^ ((q - 1) / 2 + 2)) x = if x ≤ (q - 1) / 2 then badMask K q x else 0 := by
  rw [look_packList _ (by positivity)]
  · split_ifs with hx
    · rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    · rw [List.getD_eq_default _ _ (by simp; omega)]
  · intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    exact badMask_lt K q i

theorem testBit_look (K q x T : ℕ) :
    Nat.testBit (look (packList (2 ^ ((q - 1) / 2 + 2))
      ((List.range ((q - 1) / 2 + 1)).map (badMask K q))) (2 ^ ((q - 1) / 2 + 2)) x) T = true ↔
      (x ≤ (q - 1) / 2 ∧ 1 ≤ T ∧ T ≤ (q - 1) / 2 ∧ isBad K q x T = true) := by
  rw [look_eq]
  split_ifs with hx
  · rw [testBit_badMask]; tauto
  · simp [hx]

/-- Signs: equal folded classes give congruence up to sign. -/
theorem modEq_sign_of_classOf_eq {q : ℕ} (hq : 0 < q) {x y : ℤ} (h : classOf q x = classOf q y) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ x ≡ ε * y [ZMOD (q : ℤ)] := by
  obtain ⟨e1, he1, h1⟩ := exists_sign_classOf_modEq hq x
  obtain ⟨e2, he2, h2⟩ := exists_sign_classOf_modEq hq y
  refine ⟨e1 * e2, by rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> simp, ?_⟩
  have hsq : e1 * e1 = 1 := by rcases he1 with rfl | rfl <;> norm_num
  rw [h] at h1
  -- h1 : classOf y ≡ e1 * x ; h2 : classOf y ≡ e2 * y
  have h3 : e1 * x ≡ e2 * y [ZMOD (q : ℤ)] := h1.symm.trans h2
  have h4 : e1 * (e1 * x) ≡ e1 * (e2 * y) [ZMOD (q : ℤ)] := h3.mul_left e1
  rwa [← mul_assoc, hsq, one_mul, ← mul_assoc] at h4


theorem checkS_sound (K q : ℕ) (P : List ℕ) : ∀ (x0 : ℕ) (ts : List DT), checkS K q P x0 ts = true →
    ∀ x, x0 ≤ x → x < x0 + ts.length → ∃ t, dchk K q 16 0 (P ++ [x]) t = true := by
  intro x0 ts
  induction ts generalizing x0 with
  | nil => intro _ x h1 h2; simp at h2; omega
  | cons t ts ih =>
    intro hc x h1 h2
    simp only [checkS, Bool.and_eq_true] at hc
    by_cases hx : x = x0
    · subst hx; exact ⟨t, hc.1⟩
    · exact ih (x0 + 1) hc.2 x (by omega) (by simp at h2; omega)

/-- Folded classes of the vector read off a list of small classes. -/
theorem foldClasses_ofList {q : ℕ} (r : List ℕ) (hr : ∀ y ∈ r, 1 ≤ y ∧ y ≤ (q - 1) / 2) :
    foldClasses q (fun j : Fin r.length => ((r.getD j 0 : ℕ) : ℤ)) = (r : Multiset ℕ) := by
  unfold foldClasses
  rw [Fin.univ_val_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ h2, ← clsN_eq_classOf]
  have := hr _ (List.getElem_mem h2)
  unfold clsN
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Dyadic contradiction**: a primitive counterexample whose folded classes (after a unit) are
the list `r` cannot pass a dyadic lifting tree. -/
theorem dyadic_contra {K q : ℕ} (H : HypH K) (hq : q.Prime) (hK : 3 ≤ K)
    {v : Fin K → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v) {a : ℕ}
    {r : List ℕ} (hrlen : r.length = K) (hr : ∀ y ∈ r, 1 ≤ y ∧ y ≤ (q - 1) / 2)
    (hfold : foldClasses q (fun i => (a : ℤ) * (v i : ℤ)) = (r : Multiset ℕ))
    {t : DT} (hdc : dchk K q 16 0 r t = true) : False := by
  subst hrlen
  have hq0 : 0 < q := hq.pos
  have hqodd : q % 2 = 1 := by
    rcases Nat.even_or_odd q with he | ho
    · have := hq.eq_one_or_self_of_dvd 2 he.two_dvd
      have h3 := hr  -- q > 2 because the classes are ≥ 1 and ≤ (q-1)/2
      rcases this with h | h
      · omega
      · subst h
        exfalso
        obtain ⟨y, hy⟩ : ∃ y, y ∈ r := ⟨r.getD 0 0, by
          have : 0 < r.length := by omega
          rw [List.getD_eq_getElem _ _ this]; exact List.getElem_mem this⟩
        have := hr y hy
        omega
    · exact Nat.odd_iff.mp ho
  obtain ⟨ε, σ, hε, hcong⟩ := exists_signs_perm_of_foldClasses_eq hq0
    (hfold.trans (foldClasses_ofList r hr).symm)
  obtain ⟨b0, hb0q, hb0odd⟩ : ∃ b0 : ℤ, b0 ≡ (a : ℤ) [ZMOD (q : ℤ)] ∧ ¬ (2 : ℤ) ∣ b0 := by
    rcases Int.emod_two_eq_zero_or_one (a : ℤ) with h | h
    · refine ⟨(a : ℤ) + q, by simp [Int.ModEq], ?_⟩
      have hq2 : (q : ℤ) % 2 = 1 := by exact_mod_cast hqodd
      omega
    · exact ⟨a, rfl, by omega⟩
  let x : Fin r.length → ℤ := fun j => ε j * (b0 * (v (σ j) : ℤ))
  have hx : ∀ j : Fin r.length, x j ≡ ((r.getD j 0 : ℕ) : ℤ) [ZMOD ((2 ^ 0 * q : ℕ) : ℤ)] := by
    intro j
    rw [pow_zero, one_mul]
    have h1 : x j ≡ ε j * ((a : ℤ) * (v (σ j) : ℤ)) [ZMOD (q : ℤ)] := by
      change ε j * (b0 * _) ≡ _ [ZMOD _]
      exact ((hb0q.mul_right _).mul_left _)
    exact h1.trans (hcong j)
  have hWFx : ∀ N, 0 < N → WitnessFree r.length N x := by
    intro N _
    have h0 := ((witnessFree_of_counterexample v hv.2 N).smul b0).perm σ
    exact h0.signs ε hε
  have hv2 : ∀ i, (2 : ℤ) ∣ x (σ.symm i) → 2 ∣ v i := by
    intro i h1
    have hεu : IsUnit (ε (σ.symm i)) := by
      rcases hε (σ.symm i) with h | h <;> rw [h] <;> simp
    have h2 : (2 : ℤ) ∣ b0 * (v (σ (σ.symm i)) : ℤ) := (hεu.dvd_mul_left).mp h1
    rw [Equiv.apply_symm_apply] at h2
    rcases Int.prime_two.dvd_or_dvd h2 with h3 | h3
    · exact absurd h3 hb0odd
    · exact Int.natCast_dvd_natCast.mp h3
  have hoddx : ¬ ∀ j, (2 : ℤ) ∣ x j := by
    intro hall
    have := hprim 2 (fun i => hv2 i (hall _))
    omega
  have hodd1x : ∀ j0 : Fin r.length, ¬ ∀ j, j ≠ j0 → (2 : ℤ) ∣ x j := by
    intro j0 hall
    have hcost := sum_cost_ge_of_counterexample H hv hprim (le_refl 2)
    have hc1 : ∀ i ∈ Finset.univ.filter (fun i : Fin r.length => ¬ 2 ∣ v i),
        cost r.length 2 (v i) = 1 := by
      intro i hi
      have hnd2 : ¬ 2 ∣ v i := (Finset.mem_filter.mp hi).2
      have hg : Nat.gcd (v i) 2 = 1 :=
        (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd2))
      unfold cost ceilDiv
      rw [hg]
      have : (2 * 2 + (r.length + 1) * 1 - 1) / ((r.length + 1) * 1) = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [this]
    rw [Finset.sum_congr rfl hc1, Finset.sum_const, smul_eq_mul, mul_one] at hcost
    have hsub : Finset.univ.filter (fun i : Fin r.length => ¬ 2 ∣ v i) ⊆ {σ j0} := by
      intro i hi
      rw [Finset.mem_singleton]
      by_contra hne
      have hj : σ.symm i ≠ j0 := fun h => hne (by rw [← h, Equiv.apply_symm_apply])
      exact (Finset.mem_filter.mp hi).2 (hv2 i (hall _ hj))
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  exact dchk_sound r.length q hq0 16 0 r t hdc rfl
    (by intro m hm; rw [pow_zero, one_mul]; have := hr _ (List.getElem_mem hm); omega)
    x hx hWFx hoddx hodd1x

/-- An accepted orbit leaf certifies a signed, permuted lift of that orbit. -/
private theorem tightOrbitLift_of_goodLeaf {K q a : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    {orbits : List (List ℕ)} {P' : List ℕ} {o u : ℕ} {v : Fin K → ℕ}
    (i0 : Fin K) (ha : v i0 * a % q = 1)
    (hc_pos : ∀ i, 1 ≤ clsN q (a * v i))
    (hP'S : ∀ x ∈ P', x ∈ Finset.univ.image (fun i => clsN q (a * v i)))
    (hleaf : goodChk K q orbits P' o u = true) :
    IsTightOrbitLift K q (fun j => (orbits.getD o []).getD j 0) (fun i => (v i : ℤ)) := by
  classical
  let c : Fin K → ℕ := fun i => clsN q (a * v i)
  let S := Finset.univ.image c
  change ∀ x ∈ P', x ∈ S at hP'S
  change ∀ i, 1 ≤ c i at hc_pos
  have hq0 := hq.pos
  have hScard : S.card ≤ K := by
    calc S.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
      _ = K := by simp
  unfold goodChk at hleaf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hleaf
  obtain ⟨⟨⟨hlen, hwlen⟩, hnodup⟩, hmaskeq⟩ := hleaf
  have hP'S' : P'.toFinset ⊆ S := fun x hx => hP'S x (List.mem_toFinset.mp hx)
  have hcardP' : P'.toFinset.card = K := by rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hSeq : P'.toFinset = S := Finset.eq_of_subset_of_card_le hP'S' (by omega)
  have hcinj : Function.Injective c := by
    have h1 : S.card = (Finset.univ : Finset (Fin K)).card := by
      rw [← hSeq, hcardP']; simp
    have h2 := Finset.card_image_iff.mp h1
    intro i j hij
    exact h2 (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  have hciP : ∀ i, c i ∈ P' := by
    intro i
    have : c i ∈ S := Finset.mem_image_of_mem c (Finset.mem_univ i)
    rw [← hSeq] at this
    exact List.mem_toFinset.mp this
  set wl := orbits.getD o [] with hwl
  have hmem : ∀ x, x ∈ P' ↔ x ∈ wl.map (fun j => clsN q (u * j)) := by
    intro x
    rw [← testBit_maskOf, ← testBit_maskOf, hmaskeq]
  have hf : ∀ i, ∃ j : Fin K, clsN q (u * wl.getD j 0) = c i := by
    intro i
    obtain ⟨y, hy, hyc⟩ := List.mem_map.mp ((hmem _).mp (hciP i))
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact ⟨⟨j, hwlen ▸ hj⟩, by rw [List.getD_eq_getElem _ _ hj]; exact hyc⟩
  choose f hf using hf
  have hfinj : Function.Injective f := by
    intro i j hij
    apply hcinj
    rw [← hf i, ← hf j, hij]
  let σ : Equiv.Perm (Fin K) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hσ : ∀ i, σ i = f i := fun i => rfl
  -- signs
  have hsign : ∀ i, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((a : ℤ) * (v i : ℤ)) ≡ ε * ((u : ℤ) * (wl.getD (f i) 0 : ℤ)) [ZMOD (q : ℤ)] := by
    intro i
    apply modEq_sign_of_classOf_eq hq0
    have := hf i
    rw [clsN_eq_classOf] at this
    change classOf q _ = classOf q _
    have e2 : c i = classOf q ((a : ℤ) * (v i : ℤ)) := by
      change clsN q (a * v i) = _; rw [clsN_eq_classOf]; push_cast; rfl
    rw [← e2, ← this]; push_cast; rfl
  choose ε hε hεmod using hsign
  -- `u` is a unit
  have hqu : ¬ q ∣ u := by
    intro hd
    have h1 := hf i0
    have : clsN q (u * wl.getD (f i0) 0) = 0 := by
      unfold clsN
      rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)]
      simp
    rw [this] at h1
    have := hc_pos i0
    omega
  obtain ⟨u', -, hu'⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqu).symm (by omega : 1 < q)
  have hav : ((v i0 : ℤ) * (a : ℤ)) ≡ 1 [ZMOD (q : ℤ)] := by
    have : ((v i0 * a : ℕ) : ℤ) % (q : ℤ) = 1 := by
      rw [← Int.natCast_emod, ha]; rfl
    change _ % _ = 1 % (q : ℤ)
    rw [Int.emod_eq_of_lt (by norm_num) (by omega : (1 : ℤ) < q)]
    exact_mod_cast this
  have huu : ((u : ℤ) * (u' : ℤ)) ≡ 1 [ZMOD (q : ℤ)] := by
    have : ((u * u' : ℕ) : ℤ) % (q : ℤ) = 1 := by
      rw [← Int.natCast_emod, hu']; rfl
    change _ % _ = 1 % (q : ℤ)
    rw [Int.emod_eq_of_lt (by norm_num) (by omega : (1 : ℤ) < q)]
    exact_mod_cast this
  refine ⟨(v i0 : ℤ) * u, (a : ℤ) * u', ε, σ, ?_, hε, fun i => ?_⟩
  · have : (v i0 : ℤ) * u * ((a : ℤ) * u') = ((v i0 : ℤ) * a) * ((u : ℤ) * u') := by ring
    rw [this]
    simpa using hav.mul huu
  · have h1 : (v i : ℤ) ≡ ((v i0 : ℤ) * a) * (v i : ℤ) [ZMOD (q : ℤ)] := by
      simpa using (hav.mul_right (v i : ℤ)).symm
    have h2 : ((v i0 : ℤ) * a) * (v i : ℤ) ≡
        (v i0 : ℤ) * (ε i * ((u : ℤ) * (wl.getD (f i) 0 : ℤ))) [ZMOD (q : ℤ)] := by
      rw [mul_assoc]; exact (hεmod i).mul_left _
    have h3 := h1.trans h2
    rw [hσ i]
    have e : (v i0 : ℤ) * (ε i * ((u : ℤ) * (wl.getD (f i) 0 : ℤ))) =
        (v i0 : ℤ) * u * (ε i * ((wl.getD (f i) 0 : ℕ) : ℤ)) := by ring
    rw [e] at h3
    exact h3

/-- **Per-prime soundness of `checkPrime`.** -/
theorem prime_dvd_of_checkPrime {K q : ℕ} (H : HypH K) (hq : q.Prime) (hq3 : 3 ≤ q) (hK : 3 ≤ K)
    {orbits : List (List ℕ)} {pk : ℕ} {cert : Cert}
    (hchk : checkPrime K q orbits pk cert = true)
    (horb : ∀ o : ℕ, ∀ v : Fin K → ℕ, IsPrimitive v →
      IsTightOrbitLift K q (fun j => (orbits.getD o []).getD j 0) (fun i => (v i : ℤ)) → HasLR v)
    {v : Fin K → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v) : q ∣ ∏ i, v i := by
  classical
  by_contra hnd
  have hq0 : 0 < q := hq.pos
  have hnd_i : ∀ i, ¬ q ∣ v i := fun i hi =>
    hnd (hi.trans (Finset.dvd_prod_of_mem v (Finset.mem_univ i)))
  set h := (q - 1) / 2 with hh
  have hqodd : q % 2 = 1 := by
    rcases Nat.even_or_odd q with he | ho
    · have := hq.eq_one_or_self_of_dvd 2 he.two_dvd; omega
    · exact Nat.odd_iff.mp ho
  let i0 : Fin K := ⟨0, by omega⟩
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hq).mpr (hnd_i i0)).symm (by omega : 1 < q)
  -- ha : v i0 * a % q = 1
  have hqa : ¬ q ∣ a := by
    intro hd
    have : q ∣ v i0 * a := dvd_mul_of_dvd_right hd _
    rw [Nat.dvd_iff_mod_eq_zero] at this
    omega
  let c : Fin K → ℕ := fun i => clsN q (a * v i)
  have hc_range : ∀ i, 1 ≤ c i ∧ c i ≤ h := by
    intro i
    have hnd' : ¬ q ∣ a * v i := by
      intro hd
      rcases (Nat.Prime.dvd_mul hq).mp hd with h1 | h1
      · exact hqa h1
      · exact hnd_i i h1
    have hr : 0 < a * v i % q := Nat.pos_of_ne_zero (fun h0 => hnd' (Nat.dvd_of_mod_eq_zero h0))
    have hr' : a * v i % q < q := Nat.mod_lt _ hq0
    change 1 ≤ min _ _ ∧ min _ _ ≤ h
    constructor
    · exact le_min hr (by omega)
    · rcases le_total (a * v i % q) (q - a * v i % q) with h1 | h1
      · rw [min_eq_left h1]; omega
      · rw [min_eq_right h1]; omega
  let S : Finset ℕ := Finset.univ.image c
  have hc0 : c i0 = 1 := by
    change min _ _ = 1
    rw [Nat.mul_comm, ha]
    omega
  -- unpack the check
  unfold checkPrime at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨hpk, hdfs⟩ := hchk
  set M := 2 ^ (h + 2) with hM
  set full := (1 <<< (h + 1)) - 2 with hfull
  have hlook : ∀ x T, Nat.testBit (look pk M x) T = true ↔
      (x ≤ h ∧ 1 ≤ T ∧ T ≤ h ∧ isBad K q x T = true) := by
    intro x T; rw [hpk]; exact testBit_look K q x T
  have hfb : ∀ T, Nat.testBit full T = true ↔ (1 ≤ T ∧ T ≤ h) := fun T => testBit_full h T
  have hsym : ∀ x T, Nat.testBit full x = true → Nat.testBit full T = true →
      Nat.testBit (look pk M x) T = Nat.testBit (look pk M T) x := by
    intro x T hx hT
    rw [hfb] at hx hT
    apply Bool.eq_iff_iff.mpr
    rw [hlook, hlook, isBad_comm]
    tauto
  -- coverage from witness-freeness
  have hcov : ∀ T, Nat.testBit full T = true → ∃ x ∈ S, Nat.testBit (look pk M x) T = true := by
    intro T hT
    rw [hfb] at hT
    have hWF := witnessFree_of_counterexample v hv.2 q
    obtain ⟨i, hi⟩ := hWF ((T : ℤ) * (a : ℤ))
    rw [badAt_iff_classOf_lt hq0] at hi
    refine ⟨c i, Finset.mem_image_of_mem c (Finset.mem_univ i), ?_⟩
    rw [hlook]
    refine ⟨(hc_range i).2, hT.1, hT.2, ?_⟩
    rw [isBad_iff]
    have e : classOf q ((T : ℤ) * ((c i : ℕ) : ℤ)) = classOf q ((T : ℤ) * (a : ℤ) * (v i : ℤ)) := by
      change classOf q ((T : ℤ) * ((clsN q (a * v i) : ℕ) : ℤ)) = _
      rw [clsN_eq_classOf, classOf_mul_classOf_right hq0]
      push_cast; ring_nf
    rw [e]; exact hi
  have hSfull : ∀ x ∈ S, Nat.testBit full x = true := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [hfb]; exact hc_range i
  have h1S : (1 : ℕ) ∈ S := hc0 ▸ Finset.mem_image_of_mem c (Finset.mem_univ i0)
  have hScard : S.card ≤ K := by
    calc S.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
      _ = K := by simp
  obtain ⟨P', ct, hP'S, hleaf⟩ := dfs_sound (leafChk K q orbits) pk M full hsym (K - 1) [1]
    (look pk M 1) 2 cert S hdfs
    (by intro T; simp)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact h1S)
    (by
      intro x _ hx
      simp only [List.mem_singleton] at hx
      rw [show (2 : ℕ) = 1 <<< 1 by rfl, testBit_one_shiftLeft]
      simpa using hx)
    hSfull hcov
    (by
      have : S.filter (· ∉ [1]) = S.erase 1 := by
        ext y; simp [Finset.mem_erase, and_comm]
      rw [this, Finset.card_erase_of_mem h1S]
      omega)
  -- the multiset of classes
  have hm_fold : foldClasses q (fun i => (a : ℤ) * (v i : ℤ)) = Finset.univ.val.map c := by
    unfold foldClasses
    congr 1
  have hm_card : Multiset.card (Finset.univ.val.map c) = K := by simp
  have hP'le : P'.Nodup → (P' : Multiset ℕ) ≤ Finset.univ.val.map c := by
    intro hnd
    rw [Multiset.le_iff_count]
    intro y
    by_cases hy : y ∈ P'
    · rw [Multiset.coe_count, List.count_eq_one_of_mem hnd hy]
      apply Multiset.one_le_count_iff_mem.mpr
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hP'S y hy)
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩
    · rw [Multiset.coe_count, List.count_eq_zero_of_not_mem hy]
      exact Nat.zero_le _
  have hP'range : ∀ y ∈ P', 1 ≤ y ∧ y ≤ h := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hP'S y hy)
    exact hc_range i
  cases ct with
  | g o u =>
    exact hv.2 (horb o v hprim (tightOrbitLift_of_goodLeaf hq hq3 i0 ha
      (fun i => (hc_range i).1) hP'S hleaf))
  | d t =>
    unfold leafChk at hleaf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hleaf
    obtain ⟨⟨hlen, hnodup⟩, hdc⟩ := hleaf
    have hmeq : Finset.univ.val.map c = (P' : Multiset ℕ) :=
      (Multiset.eq_of_le_of_card_le (hP'le hnodup) (by rw [hm_card]; simp [hlen])).symm
    exact dyadic_contra H hq hK hv hprim hlen hP'range (hm_fold.trans hmeq) hdc
  | s ts =>
    unfold leafChk at hleaf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hleaf
    obtain ⟨⟨⟨hlen, hnodup⟩, htslen⟩, hchkS⟩ := hleaf
    have hle := hP'le hnodup
    have hcard1 : Multiset.card (Finset.univ.val.map c - (P' : Multiset ℕ)) = 1 := by
      rw [Multiset.card_sub hle, hm_card]; simp; omega
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hcard1
    have hmeq : Finset.univ.val.map c = ((P' ++ [x] : List ℕ) : Multiset ℕ) := by
      rw [← Multiset.coe_add, Multiset.coe_singleton, ← hx, add_tsub_cancel_of_le hle]
    have hxmem : x ∈ Finset.univ.val.map c := by
      rw [hmeq]; simp
    obtain ⟨i, -, hix⟩ := Multiset.mem_map.mp hxmem
    have hxr : 1 ≤ x ∧ x ≤ h := hix ▸ hc_range i
    obtain ⟨t, ht⟩ := checkS_sound K q P' 1 ts hchkS x (by omega) (by rw [htslen]; omega)
    refine dyadic_contra H hq hK hv hprim (by simp [hlen]) ?_ (hm_fold.trans hmeq) ht
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hP'range y hy
    · simp only [List.mem_singleton] at hy; subst hy; exact hxr
  | _ => simp [leafChk] at hleaf

/-- Per-modulus check of the tight-orbit hypothesis at level `d`: every non-diagonal lift has a
witness time among `Ts`. -/
def checkHypOrbitQ (K Q d : ℕ) (w : Fin K → ℕ) (Ts : List ℕ) : Bool :=
  allVec K d fun m => isDiagOrbitMod K d w (fun i => (m i).val) ||
    Ts.any (fun T => isIntGridWitnessAt K (d * Q) (liftVecOrbit Q w (fun i => ((m i).val : ℤ))) T)

theorem diagOrbitLift_of_checkHypOrbitQ {K Q d : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    {w : Fin K → ℕ} {Ts : List ℕ} (hc : checkHypOrbitQ K Q d w Ts = true)
    {m : Fin K → ℤ} (hm : WitnessFreeOrbitLift K Q d w m) : DiagOrbitLift K d w m := by
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  let m₀ : Fin K → Fin d := fun i =>
    ⟨(m i % (d : ℤ)).toNat, by
      have h0 : 0 ≤ m i % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
      have h1 : m i % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hdZ
      omega⟩
  have hm₀_mod : ∀ i : Fin K, ((m₀ i).val : ℤ) ≡ m i [ZMOD (d : ℤ)] := by
    intro i
    have h0 : 0 ≤ m i % (d : ℤ) := Int.emod_nonneg _ hdZ.ne'
    change ((m₀ i).val : ℤ) % (d : ℤ) = m i % (d : ℤ)
    rw [Int.toNat_of_nonneg h0, Int.emod_emod]
  unfold checkHypOrbitQ at hc
  rw [allVec_eq_true] at hc
  have hm₀_ok := hc m₀
  rw [Bool.or_eq_true] at hm₀_ok
  rcases hm₀_ok with hdiag | hwit
  · unfold isDiagOrbitMod at hdiag
    simp only [anyFin_eq_true, allFin_eq_true, beq_iff_eq] at hdiag
    obtain ⟨j, hj⟩ := hdiag
    refine ⟨(j.val : ℤ), fun i => ?_⟩
    have hi : ((m₀ i).val : ℤ) = (((j.val * w i) % d : ℕ) : ℤ) := by exact_mod_cast hj i
    have hmod_j : (((j.val * w i) % d : ℕ) : ℤ) ≡ (j.val : ℤ) * (w i : ℤ) [ZMOD (d : ℤ)] := by
      change (((j.val * w i) % d : ℕ) : ℤ) % (d : ℤ) = ((j.val : ℤ) * (w i : ℤ)) % (d : ℤ)
      rw [Int.natCast_emod, Int.emod_emod]
      push_cast; rfl
    exact (hm₀_mod i).symm.trans (hi ▸ hmod_j)
  · exfalso
    obtain ⟨T, -, hT⟩ := List.any_eq_true.mp hwit
    have hm₀_wf : WitnessFreeOrbitLift K Q d w (fun i => ((m₀ i).val : ℤ)) :=
      (witnessFreeOrbitLift_congr hd hQ hm₀_mod).mpr hm
    exact not_witnessFree_of_isIntGridWitnessAt hT hm₀_wf

/-- `HypTightOrbit 5 Q w` from the two level checks `d = 2, 3`. -/
theorem hypTightOrbit5_of_checks {Q : ℕ} (hQ : 0 < Q) {w : Fin 5 → ℕ} {T2 T3 : List ℕ}
    (h2 : checkHypOrbitQ 5 Q 2 w T2 = true) (h3 : checkHypOrbitQ 5 Q 3 w T3 = true) :
    HypTightOrbit 5 Q w := by
  intro p hp hp6 m hm
  have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hp6
  have hp2 := hp.two_le
  have hf2 : (6 : ℕ).factorization 2 = 1 := by
    rw [show (6 : ℕ) = 2 ^ 1 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow Nat.prime_two]
    simp [Nat.Prime.factorization Nat.prime_three]
  have hf3 : (6 : ℕ).factorization 3 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 ^ 1 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow Nat.prime_three]
    simp [Nat.Prime.factorization Nat.prime_two]
  interval_cases p
  · rw [show (5 + 1 : ℕ) = 6 by rfl, hf2] at hm ⊢
    exact diagOrbitLift_of_checkHypOrbitQ (by norm_num) hQ h2 hm
  · rw [show (5 + 1 : ℕ) = 6 by rfl, hf3] at hm ⊢
    exact diagOrbitLift_of_checkHypOrbitQ (by norm_num) hQ h3 hm
  · exact absurd hp (by norm_num)
  · exact absurd hp6 (by norm_num)
  · exact absurd hp (by norm_num)

/-- **Assembly.** The coordinate bound, the forced divisor `lcm(2..K+1)` and a list of sieve primes
give `LRC K`. -/
theorem lrc_of_sieve {K : ℕ} (P : List ℕ) (V : ℕ)
    (hbound : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → ∀ i, v i ≤ V)
    (hPprime : ∀ q ∈ P, q.Prime) (hPD : ∀ q ∈ P, ¬ q ∣ (Finset.Icc 2 (K + 1)).lcm id)
    (hPnd : P.Nodup) (hnum : V ^ K < (Finset.Icc 2 (K + 1)).lcm id * P.prod)
    (hq : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P, q ∣ ∏ i, v i) :
    LRC K := by
  apply lrc_of_no_primitive_counterexample K
  intro v hv hprim
  set D := (Finset.Icc 2 (K + 1)).lcm id
  have hpos : 0 < ∏ i, v i := Finset.prod_pos fun i _ => hv.1 i
  have hD : D ∣ ∏ i, v i := lcm_dvd_prod_of_counterexample hv
  have hPprod : P.prod = ∏ q ∈ P.toFinset, q := by
    rw [List.prod_toFinset _ hPnd]; simp
  have hPdvd : P.prod ∣ ∏ i, v i := by
    rw [hPprod]
    exact Finset.prod_primes_dvd _ (fun q hq' => (hPprime q (List.mem_toFinset.mp hq')).prime)
      (fun q hq' => hq v hv hprim q (List.mem_toFinset.mp hq'))
  have hcop : Nat.Coprime D P.prod := by
    rw [hPprod]
    refine Nat.Coprime.prod_right fun q hq' => ?_
    have hq'' := List.mem_toFinset.mp hq'
    exact ((Nat.Prime.coprime_iff_not_dvd (hPprime q hq'')).mpr (hPD q hq'')).symm
  have hle : D * P.prod ≤ ∏ i, v i :=
    Nat.le_of_dvd hpos (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hD hPdvd)
  have hle2 : ∏ i, v i ≤ V ^ K := by
    have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin K)) v V
      (fun i _ => hbound v hv hprim i)
    simpa using this
  omega

end Sieve567

end LonelyRunner
