/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuR

/-! # `Re.Deliver`, II: the accesses

The accesses of the level `N` are the numbers `κ ∈ [1, n (N + 1)]`; the access `κ` is the ray
`2^(κ-1) t (N + 1)`. It lands at the base point of the petal `κ`.
* `ptl m κ` = the number in `[1, m]` that is congruent to `κ`;
* `Acc`: for each access `lam` of the level `N + 1` the access `pr N lam` of the level `N` next to
  which it comes, and real angles `a N κ` without extra turns. **Only angles and periods occur**,
  so the data are the same for all parameters with these levels;
* `exists_acc`: the data exist;
* `prs pr N l`: `l` steps. -/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Pt MLC.Rg MLC.Bus
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.StarRot hiding St
open MLC.Btt (Rb)
open MLC.Nc (Chain)

noncomputable section
namespace MLC.Rz

/-- the number in `[1, m]` that is congruent to `κ ≥ 1` -/
def ptl (m κ : ℕ) : ℕ := (κ - 1) % m + 1

lemma ptl_mem {m : ℕ} (hm : 0 < m) (κ : ℕ) : ptl m κ ∈ Icc 1 m :=
  ⟨Nat.le_add_left _ _, Nat.mod_lt _ hm⟩

lemma ptl_mod {m κ : ℕ} (hκ : 1 ≤ κ) : ptl m κ % m = κ % m := by
  rw [ptl, Nat.mod_add_mod, Nat.sub_add_cancel hκ]

/--
**the accesses**: `pr N lam` = the access of the level `N` next to which the access `lam` of the
level `N + 1` comes: it is `f^(k-1)` of a ray at the distance `x` of the boundary ray `τ` of the
sector, `k` = the petal; `a N κ` = the angle of the access as a real number
-/
structure Acc (n : ℕ → ℕ) (t t' : ℕ → ℝ) (pr : ℕ → ℕ → ℕ) (τ e x a : ℕ → ℕ → ℝ) : Prop where
  eq : ∀ N, ∀ κ ∈ Icc 1 (n (N + 1)), ∃ z : ℤ, a N κ = 2 ^ (κ - 1) * t (N + 1) + z
  mem :
    ∀ N,
      ∀ lam ∈ Icc 1 (n (N + 2)), pr N lam ∈ Icc 1 (n (N + 1)) ∧ pr N lam % n N = lam % n N
  dir : ∀ N, ∀ lam ∈ Icc 1 (n (N + 2)), Dir (t (N + 1)) (t' (N + 1)) (τ N lam) (e N lam)
  dist : ∀ N, ∀ lam ∈ Icc 1 (n (N + 2)), 0 < x N lam ∧ x N lam < w₁ n N t t'
  base :
    ∀ N,
      ∀ lam ∈ Icc 1 (n (N + 2)),
        ∃ z : ℤ, a N (pr N lam) = 2 ^ (ptl (n (N + 1)) lam - 1) * τ N lam + z
  next :
    ∀ N,
      ∀ lam ∈ Icc 1 (n (N + 2)),
        a (N + 1) lam = a N (pr N lam) + 2 ^ (ptl (n (N + 1)) lam - 1) * (e N lam * x N lam)

section step
variable {c : ℂ} {n : ℕ → ℕ} {N : ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- one access -/
theorem acc_one (C : Chain c (N + 3) n t t' ρ y) {lam : ℕ} (h : lam ∈ Icc 1 (n (N + 2)))
    : ∃ (p : ℕ) (τ e x : ℝ), (p ∈ Icc 1 (n (N + 1)) ∧ p % n N = lam % n N) ∧ Dir (t (N + 1))
    (t' (N + 1)) τ e ∧ (0 < x ∧ x < w₁ n N t t') ∧
    (∃ z : ℤ, 2 ^ (p - 1) * t (N + 1) = 2 ^ (ptl (n (N + 1)) lam - 1) * τ + z) ∧ ∃ z : ℤ,
        2 ^ (ptl (n (N + 1)) lam - 1) * (τ + e * x) = 2 ^ (lam - 1) * t (N + 2) + z := by
  have C2 : Chain c (N + 2) n t t' ρ y := pred' C (by omega)
  have C1 : Chain c (N + 1) n t t' ρ y := pred' C2 (by omega)
  obtain ⟨y', K, S⟩ := exists_nst C
  have L := S.lv (N + 1) (by omega) (by omega)
  have L₂ := S.lv (N + 2) (by omega) (by omega)
  have hm : 0 < n (N + 1) := L.hn
  obtain ⟨q₂, hq⟩ : ∃ q₂, n (N + 2) = n (N + 1) * q₂ := (C.lt (N + 1) (by omega)).2
  set k := ptl (n (N + 1)) lam with hk
  have k1 : 1 ≤ k := (ptl_mem hm lam).1
  have hl : (lam - 1) / n (N + 1) < q₂ := by
    rw [Nat.div_lt_iff_lt_mul hm, mul_comm, ← hq]; have := h.1; have := h.2; omega
  obtain ⟨τ, e, x, k', z, d, x0, x1, -, ha⟩ := acc_split C (q₂ := q₂) k1 (((lam - 1) / n (N + 1)
      : ℕ) : ZMod q₂)
  have ek : kap (n (N + 1)) k (((lam - 1) / n (N + 1) : ℕ) : ZMod q₂) = lam := by
    rw [kap, ZMod.val_natCast, Nat.mod_eq_of_lt hl, hk, ptl]
    have := Nat.mod_add_div (lam - 1) (n (N + 1)); have := h.1; omega
  obtain ⟨z₂, hz₂⟩ := pow_ang (t_per (N := N + 1) C) (a := lam + (n (N + 2) - 1)) (b := lam - 1) (by
    have := L₂.hn; have := h.1
    rw [show lam + (n (N + 2) - 1) = lam - 1 + n (N + 2) by omega]; exact Nat.add_modEq_right)
  rw [ang, ek, hz₂] at ha
  -- the ray `τ` of the petal `k`
  have ld : Ld (Rb c) (2 ^ (k - 1) * τ) ((f c)^[k - 1] (y (N + 1))) := L.dyn.ld_iter (d.land C2) _
  obtain ⟨j, j1, ⟨z₃, hz₃⟩, j3⟩ := L.rays (C.sat N (by omega)) ld
  have cc : ∀ i, (f c)^[i] (y (N + 1)) = cu c (n (N + 1)) (y (N + 1)) (1 + i) := fun i => by rw [←
      cu_iter, (cu_one C2).1]
  have hj : (1 + j) % n N = (1 + (k - 1)) % n N := by
    rw [cc, cc] at j3
    exact ((lvl_facts C1).2.2.2.2.2.2 _ _).1 j3
  refine ⟨j + 1, τ, e, x, ⟨⟨by omega, by omega⟩, ?_⟩, d, ⟨x0, x1⟩, ⟨-z₃, ?_⟩, z₂ - z, ?_⟩
  · rw [add_comm j, hj, Nat.add_sub_cancel' k1]
    have := ptl_mod (m := n (N + 1)) h.1
    have h2 := congrArg (· % n N) this
    simpa only [Nat.mod_mod_of_dvd _ (C.lt N (by omega)).2] using h2
  · rw [Nat.add_sub_cancel, hz₃]; push_cast; ring
  · push_cast; linarith

end step

/-- **the accesses exist** -/
theorem exists_acc {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
    (C : ∀ N, 1 ≤ N → Chain c N n t t' ρ y) : ∃ pr τ e x a, Acc n t t' pr τ e x a :=
  by
  have h :
    ∀ N lam,
      ∃ (p : ℕ) (τ e x : ℝ),
        lam ∈ Icc 1 (n (N + 2)) →
          (p ∈ Icc 1 (n (N + 1)) ∧ p % n N = lam % n N) ∧
            Dir (t (N + 1)) (t' (N + 1)) τ e ∧
              (0 < x ∧ x < w₁ n N t t') ∧
                (∃ z : ℤ, 2 ^ (p - 1) * t (N + 1) = 2 ^ (ptl (n (N + 1)) lam - 1) * τ + z) ∧
                  ∃ z : ℤ,
                    2 ^ (ptl (n (N + 1)) lam - 1) * (τ + e * x) =
                      2 ^ (lam - 1) * t (N + 2) + z :=
    fun N lam => by
    by_cases hl : lam ∈ Icc 1 (n (N + 2))
    · obtain ⟨p, τ, e, x, h⟩ := acc_one (C (N + 3) (by omega)) hl
      exact ⟨p, τ, e, x, fun _ => h⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hl⟩
  choose pr τ e x h using h
  let a : ℕ → ℕ → ℝ := fun N =>
    Nat.rec (fun κ => 2 ^ (κ - 1) * t 1)
      (fun N aN lam => aN (pr N lam) + 2 ^ (ptl (n (N + 1)) lam - 1) * (e N lam * x N lam))
      N
  have a0 : ∀ κ, a 0 κ = 2 ^ (κ - 1) * t 1 := fun _ => rfl
  have a1 :
    ∀ N lam,
      a (N + 1) lam =
        a N (pr N lam) + 2 ^ (ptl (n (N + 1)) lam - 1) * (e N lam * x N lam) :=
    fun _ _ => rfl
  clear_value a
  have key : ∀ N, ∀ κ ∈ Icc 1 (n (N + 1)), ∃ z : ℤ, a N κ = 2 ^ (κ - 1) * t (N + 1) + z :=
    fun N => by
    induction N with
    | zero => exact fun κ _ => ⟨0, by simp [a0]⟩
    | succ N ih =>
      intro lam hl
      obtain ⟨⟨h1, -⟩, -, -, ⟨z₁, h2⟩, z₂, h3⟩ := h N lam hl
      obtain ⟨z₀, h4⟩ := ih _ h1
      exact ⟨z₀ + z₁ + z₂, by rw [a1, h4, h2, show N + 1 + 1 = N + 2 from rfl]; push_cast; linarith⟩
  refine
    ⟨pr, τ, e, x, a, key, fun N lam hl => (h N lam hl).1, fun N lam hl => (h N lam hl).2.1,
      fun N lam hl => (h N lam hl).2.2.1, fun N lam hl => ?_, fun N lam _ => a1 N lam⟩
  obtain ⟨⟨h1, -⟩, -, -, ⟨z₁, h2⟩, -⟩ := h N lam hl
  obtain ⟨z₀, h4⟩ := key N _ h1
  exact ⟨z₀ + z₁, by rw [h4, h2]; push_cast; ring⟩

/-- `l` steps: from the level `N + l` to the level `N` -/
def prs (pr : ℕ → ℕ → ℕ) (N : ℕ) : ℕ → ℕ → ℕ
  | 0, κ => κ
  | l + 1, κ => prs pr N l (pr (N + l) κ)

namespace Acc
variable {n : ℕ → ℕ} {t t' : ℕ → ℝ} {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ}
  (A : Acc n t t' pr τ e x a)
include A

/-- the range, and the bush -/
lemma prs_mem (hd : ∀ k, n k ∣ n (k + 1)) (N : ℕ) :
    ∀ l,
      ∀ κ ∈ Icc 1 (n (N + l + 1)),
        prs pr N l κ ∈ Icc 1 (n (N + 1)) ∧ prs pr N l κ % n N = κ % n N :=
  fun l =>
  by
  have dv : ∀ l, n N ∣ n (N + l) := fun l => by
    induction l with
    | zero => exact dvd_rfl
    | succ l ih => exact ih.trans (hd _)
  induction l with
  | zero => exact fun κ hκ => ⟨hκ, rfl⟩
  | succ l ih =>
    intro κ hκ
    obtain ⟨h1, h2⟩ := A.mem (N + l) κ hκ
    obtain ⟨h3, h4⟩ := ih _ h1
    refine ⟨h3, h4.trans ?_⟩
    have := congrArg (· % n N) h2
    simpa only [Nat.mod_mod_of_dvd _ (dv l)] using this

end Acc
end MLC.Rz
