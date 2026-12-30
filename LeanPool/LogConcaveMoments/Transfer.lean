/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/

module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LeanPool.LogConcaveMoments.Defs
public import LeanPool.LogConcaveMoments.Discrete

/-! From the discrete extremal principle to log-concave densities with compact support. -/

/- Adapted from https://github.com/YK-math/log-concave-moments/tree/bc9436889b1ed426db43155a9f9b91dbd92532ab.
   Adjusted imports and code for Lean Pool. -/

@[expose] public section

namespace LogConcaveMoments
open Real MeasureTheory Set intervalIntegral

/-- weighted average of a function of small oscillation -/
lemma cell_avg {g f : ℝ → ℝ} {c d ε : ℝ} (hcd : c ≤ d) (hg : Continuous g) (h0 : ∀ x, 0 ≤ f x)
    (hf : IntervalIntegrable f volume c d) (hε : ∀ y ∈ Icc c d, ∀ z ∈ Icc c d, |g y - g z| ≤ ε) :
    ∃ v : ℝ, (∫ x in c..d, g x * f x) = v * (∫ x in c..d, f x) ∧
      ∀ y ∈ Icc c d, |g y - v| ≤ ε := by
  have hgf : IntervalIntegrable (fun x => g x * f x) volume c d :=
    hf.continuousOn_mul hg.continuousOn
  have hW : 0 ≤ ∫ x in c..d, f x := integral_nonneg hcd fun x _ => h0 x
  have key : ∀ y ∈ Icc c d, |(∫ x in c..d, g x * f x) - g y * ∫ x in c..d, f x| ≤
      ε * ∫ x in c..d, f x := by
    intro y hy
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hgf (hf.const_mul _),
      ← intervalIntegral.integral_const_mul]
    refine (abs_integral_le_integral_abs hcd).trans ?_
    refine integral_mono_on hcd (hgf.sub (hf.const_mul _)).abs (hf.const_mul _) fun x hx => ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg (h0 x)]
    exact mul_le_mul_of_nonneg_right (hε x hx y hy) (h0 x)
  rcases hW.eq_or_lt with h | h
  · refine ⟨g c, ?_, fun y hy => hε y hy c (left_mem_Icc.2 hcd)⟩
    have := key c (left_mem_Icc.2 hcd)
    rw [← h] at this ⊢
    simpa using this
  · refine ⟨(∫ x in c..d, g x * f x) / ∫ x in c..d, f x, by field_simp, fun y hy => ?_⟩
    have := key y hy
    rw [abs_sub_comm, div_sub' h.ne', abs_div, abs_of_pos h, div_le_iff₀ h, mul_comm _ (g y)]
    exact this

/-- strong log-concavity of cell masses -/
lemma cell_mass {f : ℝ → ℝ} (hf : IsLogConcave f) (hi : Integrable f) (c : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {i j : ℕ} (hij : i ≤ j) :
    (∫ x in (c + i * δ)..(c + (i + 1 : ℕ) * δ), f x) * (∫ x in (c + (j + 2 : ℕ) * δ)..(c + (j + 2
        + 1 : ℕ) * δ), f x) ≤
    (∫ x in (c + (i + 1 : ℕ) * δ)..(c + (i + 1 + 1 : ℕ) * δ), f x) *
      (∫ x in (c + (j + 1 : ℕ) * δ)..(c + (j + 1 + 1 : ℕ) * δ), f x) := by
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have e1 : (∫ x in (c + (j + 1 : ℕ) * δ)..(c + (j + 1 + 1 : ℕ) * δ), f x) =
      ∫ x in (c + (j + 2 : ℕ) * δ)..(c + (j + 2 + 1 : ℕ) * δ), f (x - δ) := by
    rw [integral_comp_sub_right]; congr 1 <;> push_cast <;> ring
  have e2 : (∫ x in (c + (i + 1 : ℕ) * δ)..(c + (i + 1 + 1 : ℕ) * δ), f x) =
      ∫ x in (c + i * δ)..(c + (i + 1 : ℕ) * δ), f (x + δ) := by
    rw [integral_comp_add_right]; congr 1 <;> push_cast <;> ring
  have ii : ∀ a b, IntervalIntegrable f volume a b := fun a b => hi.intervalIntegrable
  have i3 : ∀ a b, IntervalIntegrable (fun x => f (x + δ)) volume a b := fun a b =>
    (hi.comp_add_right δ).intervalIntegrable
  have i4 : ∀ a b, IntervalIntegrable (fun x => f (x - δ)) volume a b := fun a b =>
    (hi.comp_sub_right δ).intervalIntegrable
  rw [e1, e2, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  refine integral_mono_on (by push_cast; nlinarith) ((ii _ _).mul_const _) ((i3 _ _).mul_const _)
    fun P hP => ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine integral_mono_on (by push_cast; nlinarith) ((ii _ _).const_mul _) ((i4 _ _).const_mul _)
    fun Q hQ => ?_
  have h1 := hP.2; have h2 := hQ.1
  push_cast at h1 h2
  have : (i : ℝ) * δ ≤ j * δ := mul_le_mul_of_nonneg_right hij' hδ.le
  exact hf.swap hδ.le (by linarith) (by linarith)

theorem transfer {h : ℝ → ℝ} (hc : Continuous h)
    (hN : ∀ α β l m : ℝ, α < β → ∫ y in α..β, (y - m) * exp (l * y) = 0 →
      ∫ y in α..β, h (y - m) * exp (l * y) ≤ 0)
    {f : ℝ → ℝ} (hf : IsLogConcave f) (hi : Integrable f) {N : ℝ} (hN0 : 0 < N)
    (hs : ∀ x, x ∉ Icc (-N) N → f x = 0) (h1 : ∫ x, f x = 1) (hm : ∫ x, x * f x = 0) :
    ∫ x, h x * f x ≤ 0 := by
  have ii : ∀ a b, IntervalIntegrable f volume a b := fun a b => hi.intervalIntegrable
  have whole : ∀ g : ℝ → ℝ, ∫ x, g x * f x = ∫ x in (-N)..N, g x * f x := by
    intro g
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hs x hx, mul_zero]
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε := η / 2 with hε
  have hε0 : 0 < ε := by positivity
  have uc := (isCompact_Icc (a := -(N + 1)) (b := N + 1)).uniformContinuousOn_of_continuous
    hc.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at uc
  obtain ⟨δ0, hδ0, uc⟩ := uc ε hε0
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * N / min δ0 1)
  have hmin : 0 < min δ0 1 := lt_min hδ0 one_pos
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  set δ := 2 * N / n with hδ
  have hδ1 : 0 < δ := by positivity
  have hδ2 : δ ≤ min δ0 1 := by
    rw [div_lt_iff₀ hmin] at hn
    rw [hδ, div_le_iff₀ hn0]; linarith
  have hδ3 : δ ≤ δ0 := hδ2.trans (min_le_left _ _)
  have hδ4 : δ ≤ 1 := hδ2.trans (min_le_right _ _)
  have hnδ : n * δ = 2 * N := by rw [hδ]; field_simp
  set c : ℕ → ℝ := fun k => -N + k * δ with hcdef
  have cs : ∀ k, c (k + 1) = c k + δ := by intro k; simp only [hcdef]; push_cast; ring
  have cl : ∀ k, c k ≤ c (k + 1) := by intro k; rw [cs]; linarith
  have c0 : c 0 = -N := by simp [hcdef]
  have cn : c n = N := by simp only [hcdef]; linarith
  have cmono : Monotone c := monotone_nat_of_le_succ cl
  have cge : ∀ k, -N ≤ c k := fun k => c0 ▸ cmono (Nat.zero_le k)
  have cle : ∀ k, k ≤ n → c k ≤ N := fun k hk => cn ▸ cmono hk
  have osc : ∀ y z, |y| ≤ N + 1 → |z| ≤ N + 1 → |y - z| ≤ δ → |h y - h z| ≤ ε := by
    intro y z hy hz hyz
    have := uc y (abs_le.1 hy) z (abs_le.1 hz) (by rw [Real.dist_eq]; exact hyz.trans hδ3)
    rwa [Real.dist_eq] at this
  have cellabs : ∀ k, k < n → ∀ y ∈ Icc (c k) (c (k + 1)), |y| ≤ N := fun k hk y hy =>
    abs_le.2 ⟨(cge k).trans hy.1, hy.2.trans (cle (k + 1) hk)⟩
  have cellosc : ∀ k, ∀ y ∈ Icc (c k) (c (k + 1)), ∀ z ∈ Icc (c k) (c (k + 1)), |y - z| ≤ δ := by
    intro k y hy z hz
    have := cs k
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]
  -- cell averages of `x` and `h`
  have avx : ∀ k, ∃ v : ℝ, (∫ x in (c k)..(c (k + 1)), x * f x) = v * (∫ x in (c k)..(c (k + 1)),
      f x) ∧
      ∀ y ∈ Icc (c k) (c (k + 1)), |y - v| ≤ δ := fun k =>
    cell_avg (g := fun x => x) (cl k) continuous_id hf.nonneg (ii _ _) (cellosc k)
  have avh : ∀ k, ∃ v : ℝ, k < n →
      (∫ x in (c k)..(c (k + 1)), h x * f x) = v * (∫ x in (c k)..(c (k + 1)), f x) ∧
      ∀ y ∈ Icc (c k) (c (k + 1)), |h y - v| ≤ ε := by
    intro k
    by_cases hk : k < n
    · obtain ⟨v, hv⟩ := cell_avg (cl k) hc hf.nonneg (ii _ _) (ε := ε) fun y hy z hz =>
        osc y z ((cellabs k hk y hy).trans (by linarith)) ((cellabs k hk z hz).trans (by linarith))
          (cellosc k y hy z hz)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose xb hx1 hx2 using avx
  choose hb hh using avh
  set W : ℕ → ℝ := fun k => ∫ x in (c k)..(c (k + 1)), f x with hW
  have W0 : ∀ k, 0 ≤ W k := fun k => integral_nonneg (cl k) fun x _ => hf.nonneg x
  have tele : ∀ g : ℝ → ℝ, Continuous g → ∑ k ∈ Finset.range n,
      ∫ x in (c k)..(c (k + 1)), g x * f x = ∫ x, g x * f x := by
    intro g hg
    rw [sum_integral_adjacent_intervals fun k _ => (ii _ _).continuousOn_mul hg.continuousOn,
      c0, cn, whole]
  have sW : ∑ k ∈ Finset.range n, W k = 1 := by
    have := tele (fun _ => 1) continuous_const
    simpa [h1] using this
  have hWn : ∀ k, n ≤ k → W k = 0 := by
    intro k hk
    have : N ≤ c k := cn ▸ cmono hk
    simp only [hW]
    rw [intervalIntegral.integral_of_le (cl k)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => hs x fun h => ?_
    linarith [hx.1, h.2]
  have hWs : W ∈ SeqClass n xb := by
    refine ⟨W0, fun k => ?_, hWn, fun i j hij => ?_, sW, ?_⟩
    · by_cases hk : k < n
      · rw [← sW]; exact Finset.single_le_sum (fun i _ => W0 i) (Finset.mem_range.2 hk)
      · rw [hWn k (by omega)]; exact zero_le_one
    · exact cell_mass hf hi (-N) hδ1 hij
    · rw [← hm, ← tele (fun x => x) continuous_id]
      exact Finset.sum_congr rfl fun k _ => (hx1 k).symm
  obtain ⟨w, hw, hle, p, q, C, ρ, hpq, hqn, hC, hρ, hgeo⟩ := exists_geometric (h := hb) hWs
  obtain ⟨w0, -, -, -, sw, swx⟩ := hw
  -- the matching exponential density
  set l := log ρ / δ with hl
  have hlδ : l * δ = log ρ := by rw [hl]; field_simp
  set κ := ∫ t in (0 : ℝ)..δ, exp (l * t) with hκ
  have ie : ∀ a b, IntervalIntegrable (fun y => exp (l * y)) volume a b := fun a b =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hκ0 : 0 < κ := intervalIntegral_pos_of_pos (ie _ _) (fun _ => exp_pos _) hδ1
  have emass : ∀ k, ∫ y in (c k)..(c (k + 1)), exp (l * y) = exp (-(l * N)) * ρ ^ k * κ := by
    intro k
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := δ) (fun y => exp (l * y)) (c k)
    rw [zero_add, add_comm δ, ← cs] at this
    rw [← this, hκ, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun t _ => ?_
    have e : ρ ^ k = exp (k * (l * δ)) := by rw [hlδ, exp_natCast_mul, exp_log hρ]
    simp only [hcdef, e, ← exp_add]; ring_nf
  set A := C * exp (l * N) / κ with hA
  have hA0 : 0 < A := by positivity
  have cmass : ∀ k ∈ Finset.Ico p (q + 1), A * ∫ y in (c k)..(c (k + 1)), exp (l * y) = w k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [hgeo k, ite_eq_left ⟨hk.1, by omega⟩, emass, hA, exp_neg]
    field_simp
  have cells : ∀ (g : ℝ → ℝ) (v : ℕ → ℝ) (e : ℝ), Continuous g →
      (∀ k < n, ∀ y ∈ Icc (c k) (c (k + 1)), |g y - v k| ≤ e) →
      |A * (∫ y in (c p)..(c (q + 1)), g y * exp (l * y)) - ∑ k ∈ Finset.range n, v k * w k| ≤ e
          := by
    intro g v e hg hv
    have ig : ∀ a b, IntervalIntegrable (fun y => g y * exp (l * y)) volume a b := fun a b =>
      Continuous.intervalIntegrable (by fun_prop) _ _
    have sub : Finset.Ico p (q + 1) ⊆ Finset.range n := fun k hk => by
      rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    have wz : ∀ k ∈ Finset.range n, k ∉ Finset.Ico p (q + 1) → w k = 0 := by
      intro k _ hk
      rw [Finset.mem_Ico] at hk
      rw [hgeo, ite_eq_right (by omega)]
    rw [← sum_integral_adjacent_intervals_Ico (by omega) fun k _ => ig _ _,
      ← Finset.sum_subset sub fun k a b => by rw [wz k a b, mul_zero], Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have sw' : ∑ k ∈ Finset.Ico p (q + 1), w k = 1 := by
      rw [← sw]; exact Finset.sum_subset sub wz
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [show e = ∑ k ∈ Finset.Ico p (q + 1), e * w k by rw [← Finset.mul_sum, sw', mul_one]]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← cmass k hk, mul_left_comm (v k), ← mul_sub, abs_mul, abs_of_pos hA0, mul_left_comm e]
    refine mul_le_mul_of_nonneg_left ?_ hA0.le
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (ig _ _) ((ie _ _).const_mul _)]
    refine (abs_integral_le_integral_abs (cl k)).trans ?_
    refine integral_mono_on (cl k) ((ig _ _).sub ((ie _ _).const_mul _)).abs
      ((ie _ _).const_mul _) fun y hy => ?_
    rw [← sub_mul, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hv k (Finset.mem_range.1 (sub hk)) y hy) (exp_pos _).le
  have hαβ : c p < c (q + 1) := lt_of_le_of_lt (cmono hpq) (by rw [cs]; linarith)
  have m0 : A * ∫ y in (c p)..(c (q + 1)), exp (l * y) = 1 := by
    have := cells (fun _ => 1) (fun _ => 1) 0 continuous_const (by simp)
    simp only [one_mul, sw] at this
    linarith [abs_nonpos_iff.1 this]
  set m := A * ∫ y in (c p)..(c (q + 1)), y * exp (l * y) with hmdef
  have hmδ : |m| ≤ δ := by
    have := cells (fun y => y) xb δ continuous_id (fun k _ => hx2 k)
    rwa [swx, sub_zero] at this
  have mean : ∫ y in (c p)..(c (q + 1)), (y - m) * exp (l * y) = 0 := by
    have : ∀ y, (y - m) * exp (l * y) = y * exp (l * y) - m * exp (l * y) := fun y => by ring
    simp only [this]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((ie _ _).const_mul _), intervalIntegral.integral_const_mul]
    refine mul_left_cancel₀ hA0.ne' ?_
    rw [mul_sub, ← hmdef, mul_left_comm, m0]; ring
  have b1 := hN _ _ l m hαβ mean
  have b2 := cells h hb ε hc fun k hk => (hh k hk).2
  have b3 : A * ∫ y in (c p)..(c (q + 1)), h y * exp (l * y) ≤ ε := by
    have : ∫ y in (c p)..(c (q + 1)), h y * exp (l * y) ≤
        ∫ y in (c p)..(c (q + 1)), (h (y - m) * exp (l * y) + ε * exp (l * y)) := by
      refine integral_mono_on hαβ.le (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy => ?_
      have hy' : |y| ≤ N := abs_le.2 ⟨(cge p).trans hy.1, hy.2.trans (cle (q + 1) hqn)⟩
      have := osc y (y - m) (by linarith) ((abs_sub _ _).trans (by linarith))
        (by rw [sub_sub_cancel]; exact hmδ)
      have := (abs_le.1 this).2
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((ie _ _).const_mul _), intervalIntegral.integral_const_mul] at this
    calc _ ≤ A * (0 + ε * ∫ y in (c p)..(c (q + 1)), exp (l * y)) :=
          mul_le_mul_of_nonneg_left (this.trans (by linarith)) hA0.le
      _ = ε := by rw [zero_add, mul_left_comm, m0, mul_one]
  have b4 : ∫ x, h x * f x = ∑ k ∈ Finset.range n, hb k * W k := by
    rw [← tele h hc]
    exact Finset.sum_congr rfl fun k hk => (hh k (Finset.mem_range.1 hk)).1
  have b5 := (abs_le.1 b2).1
  rw [b4]; linarith

end LogConcaveMoments
