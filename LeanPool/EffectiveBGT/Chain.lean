/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Regular

/-! # Chain in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths.Regular
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable (h : L.Covered K A) (R : Regular L A K)
include h

open Classical in
theorem fold {a : ℝ} (ha : 0 ≤ a) (w : List G) (mem : ∀ x ∈ w, x ∈ R.inner a)
    (budget : (w.length : ℝ) * a ≤ 200) :
    L.val w ∈ R.inner (2 * (w.length * a)) := by
  induction w with
  | nil => simpa [val] using R.unit h (a := 0) le_rfl
  | cons x w ih =>
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul] at budget ⊢
    have hx := mem x (by simp)
    have le : (w.length : ℝ) * a ≤ 200 := by linarith
    have hy := ih (fun y hy => mem y (by simp [hy])) le
    exact R.combine h hx hy (total_mul h hx.1.1 hy.1.1 (by decide))
      (by linarith only [ha, mul_le_mul_of_nonneg_left le ha]) (by linarith)

open Classical in
theorem product {a : ℝ} (ha : 0 ≤ a) (w : List G) (mem : ∀ x ∈ w, x ∈ R.inner a)
    (budget : (w.length : ℝ) * a ≤ 200) :
    L.Product w (L.val w) ∧ L.val w ∈ R.inner (2 * (w.length * a)) := by
  refine ⟨controlled_product h (S := R.inner a) ?_ le_rfl mem, R.fold h ha w mem budget⟩
  intro u l m
  exact (R.fold h ha u m ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) ha).trans budget)).1.1

open Classical in
theorem domain {n : ℕ} (le : n ≤ 200) :
    L.Domain (R.inner 1) n ∧ L.power (R.inner 1) n ⊆ R.inner (2 * n) := by
  have b : (n : ℝ) ≤ 200 := by exact_mod_cast le
  constructor
  · rintro w ⟨l, m⟩
    exact ⟨_, (R.product h zero_le_one w m (by rwa [l, mul_one])).1⟩
  · rintro a ⟨w, ⟨l, m⟩, p⟩
    rw [← product_val p]
    simpa only [l, mul_one] using R.fold h zero_le_one w m (by rwa [l, mul_one])

open Classical in
theorem power_linear {a : ℝ} {g : G} {j : ℕ} (ha : 0 ≤ a) (hg : g ∈ R.inner a)
    (run : Run L (R.inner a) g j) (i : R.I) :
    |R.v (L.val (List.replicate j g)) i - j * R.v g i| ≤
      j * (R.t g * a / 1000000) := by
  induction j with
  | zero =>
    change |R.v L.e i - (↑(0 : ℕ) : ℝ) * R.v g i| ≤ _
    simp [R.zero_v h]
  | succ j ih =>
    let y := L.val (List.replicate j g)
    have hy : y ∈ R.inner a := by
      by_cases z : j = 0
      · subst j; exact R.unit h ha
      obtain ⟨v, hv, p⟩ := run j (by omega) (by omega)
      unfold y
      rwa [product_val p]
    have m := total_mul h hg.1.1 hy.1.1 (by decide)
    have p := R.error (R.four hg) (R.four hy) m i
    have q := ih (fun k hk lk => run k hk (by omega))
    have b := mul_le_mul_of_nonneg_left hy.2 (R.nn (R.near h hg))
    rw [List.replicate_succ, Nat.cast_succ]
    change |R.v (L.total g y) i - ((j : ℝ) + 1) * R.v g i| ≤ _
    change |R.v y i - (j : ℝ) * R.v g i| ≤ _ at q
    obtain ⟨u, v⟩ := abs_le.mp p
    obtain ⟨r, s⟩ := abs_le.mp q
    exact abs_le.mpr ⟨by linarith only [b, u, r], by linarith only [b, v, s]⟩

open Classical in
theorem sharpen {a : ℝ} {g : G} {j : ℕ} (ha : 0 ≤ a) (la : a ≤ 200) (hj : 0 < j)
    (run : Run L (R.inner a) g j) : g ∈ R.inner (2 * a / j) := by
  obtain ⟨x, hx, p⟩ := run 1 le_rfl hj
  have hg : g ∈ R.inner a := p.single L ▸ hx
  obtain ⟨z, hz, q⟩ := run j hj le_rfl
  have nj : 0 < (j : ℝ) := by positivity
  have nt := R.nn (R.near h hg)
  have bd : R.t g ≤ (a + j * (R.t g * a / 1000000)) / j := by
    apply R.sup (by positivity)
    intro i
    have e := R.power_linear h ha hg run i
    rw [product_val q] at e
    have f := (R.coord (R.near h hz) i).trans hz.2
    rw [le_div_iff₀ nj, mul_comm, ← abs_of_pos nj, ← abs_mul, abs_of_pos nj]
    rw [abs_le] at e f ⊢
    constructor <;> linarith only [e.1, e.2, f.1, f.2]
  rw [le_div_iff₀ nj] at bd
  refine ⟨hg.1, (le_div_iff₀ nj).mpr ?_⟩
  have np := mul_nonneg nj.le nt
  linarith only [bd, np, mul_le_mul_of_nonneg_left la np]

open Classical in
theorem first_test {g : G} (run : Run L (L.power (R.inner 1) 100) g 1000) :
    g ∈ R.inner 1 := by
  have p : Run L (R.inner 200) g 1000 := by
    intro i hi le
    obtain ⟨z, hz, q⟩ := run i hi le
    exact ⟨z, R.mono (by norm_num : (2 : ℝ) * (↑(100 : ℕ) : ℝ) ≤ 200)
      ((R.domain h (by decide : 100 ≤ 200)).2 hz), q⟩
  exact R.mono (by norm_num : (2 : ℝ) * 200 / (↑(1000 : ℕ) : ℝ) ≤ 1)
    (R.sharpen h (by norm_num) le_rfl (by decide) p)

open Classical in
theorem conjugate_run {u g : G} (hu : u ∈ L.power (R.inner 1) 4)
    {j : ℕ} (hj : 0 < j) (run : Run L (R.inner 1) g j) :
    Run L (R.inner 18) (conjugate L u g) j := by
  have su := (R.domain h (by decide : 4 ≤ 200)).2 hu
  have pu := R.four su
  have inv := R.inverse h su
  obtain ⟨a, ha, pa⟩ := run 1 le_rfl hj
  have hg : g ∈ R.inner 1 := pa.single L ▸ ha
  have powers (i : ℕ) (le : i ≤ j) : L.val (List.replicate i g) ∈ R.inner 1 := by
    by_cases e : i = 0
    · subst i; exact R.unit h zero_le_one
    obtain ⟨z, hz, q⟩ := run i (by omega) le
    rwa [product_val q]
  refine run_of_values h (fun _ hz => hz.1.1) ?_
  intro i _ le
  rw [R.toTests.conjugate_power h pu (R.four hg) (fun n hn => R.four (powers n (hn.trans le)))]
  have hx := powers i le
  have b := R.combine h su hx (total_mul h su.1.1 hx.1.1 (by decide))
    (by norm_num : (2 : ℝ) * (↑(4 : ℕ) : ℝ) + 1 + 2*↑(4 : ℕ) * 1 / 1000000 ≤ 9.1) (by norm_num)
  exact R.combine h b inv (total_mul h b.1.1 inv.1.1 (by decide)) (by norm_num) (by norm_num)

open Classical in
/-- Conjugates of elements admitting a bounded run inside the regular set. -/
def factors (M : ℕ) : Set G :=
  {z | ∃ u ∈ L.power (R.inner 1) 4, ∃ x, Run L (R.inner 1) x M ∧ conjugate L u x = z}

open Classical in
theorem conjugate_count {N M : ℕ} (hm : 0 < M) (count : 72 * N ≤ M) (w : List G)
    (len : w.length ≤ N) (mem : ∀ z ∈ w, z ∈ R.factors M) :
    L.Product w (L.val w) ∧ L.val w ∈ R.inner 1 := by
  have each (z : G) (hz : z ∈ w) : z ∈ R.inner (2 * 18 / M) := by
    obtain ⟨u, hu, x, run, rfl⟩ := mem z hz
    exact R.sharpen h (by norm_num) (by norm_num) hm (R.conjugate_run h hu hm run)
  have e : (72 : ℝ) * w.length ≤ M := by exact_mod_cast (Nat.mul_le_mul_left 72 len).trans count
  have small : 2 * ((w.length : ℝ) * (2 * 18 / (M : ℝ))) ≤ 1 := by field_simp; linarith
  obtain ⟨p, hp⟩ := R.product h (by positivity) w each (by linarith)
  exact ⟨p, R.mono small hp⟩

end BGT.Local.Paths.Regular
