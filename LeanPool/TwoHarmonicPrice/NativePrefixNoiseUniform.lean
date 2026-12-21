/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedEulerIntegralAtGrid

/-! # Uniform noise-integral approximation over actual prefix windows -/
@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped MeasureTheory Topology

namespace C201.AppendixB.Path

/-- A finite native noise sum on a prefix using the original filtration,
trajectory and driver, with the same physical left endpoint. -/
def nativePrefixUniformSum {Ω S m : Type*} [Fintype m] {a b : ℝ} (ab : a ≤ b)
    (X : Icc a b → Ω → S) (σ : S → m → ℝ) (W : Icc a b → Ω → m → ℝ) (r : Icc a b) (n : ℕ)
    (ω : Ω) : ℝ :=
  let l : Icc a b := ⟨a, left_mem_Icc.2 ab⟩
  nativeUniformWindowSum r.2.1 (nativeWindowRestriction X l r) σ
    (nativeWindowRestriction W l r) n ω

private theorem prefixClock_continuous {a b : ℝ} (ab : a ≤ b) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Continuous
      (fun r : Icc a b =>
        nativeWindowTimeInclusion ⟨a, left_mem_Icc.2 ab⟩ r
          (nativeUniformWindowTime r.2.1 n k)) := by
  apply (continuous_induced_rng (f := ((↑) : Icc a b → ℝ))).2
  change
    Continuous
      (fun r : Icc a b =>
        (nativeWindowTimeInclusion ⟨a, left_mem_Icc.2 ab⟩ r
            (nativeUniformWindowTime r.2.1 n k) :
          ℝ))
  have eq (r : Icc a b) :
    (nativeWindowTimeInclusion ⟨a, left_mem_Icc.2 ab⟩ r (nativeUniformWindowTime r.2.1 n k) :
        ℝ) =
      nativeUniformPhysicalDate a (r : ℝ) n (min k n) := by
    change (nativeUniformWindowTime r.2.1 n k : ℝ) = _
    rw [show nativeUniformWindowTime r.2.1 n k = nativeUniformWindowTime r.2.1 n (min k n) by
        simp only [nativeUniformWindowTime, min_assoc, min_self]]
    exact native_uniform_window_time_val r.2.1 hn (min_le_right _ _)
  simp only [eq, nativeUniformPhysicalDate]
  have h : Continuous ((↑) : Icc a b → ℝ) := continuous_subtype_val
  exact continuous_const.add (((h.sub continuous_const).mul continuous_const).div_const _)

/-- Fixed native prefix sums are continuous in the right endpoint on the
common continuous sample paths of the state and original driver. -/
theorem nativePrefixUniformSum_ae_continuous {Ω S m : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [Fintype m] (P : Measure Ω) {a b : ℝ} (ab : a ≤ b)
    (X : Icc a b → Ω → S) (σ : S → m → ℝ) (W : Icc a b → Ω → m → ℝ)
    (xc : ∀ᵐ ω ∂P, Continuous (X · ω)) (wc : ∀ᵐ ω ∂P, ∀ j, Continuous (fun r => W r ω j))
    (sc : ∀ j, Continuous (fun x => σ x j)) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, Continuous (fun r => nativePrefixUniformSum ab X σ W r (n + 1) ω) := by
  filter_upwards [xc, wc] with ω hc hw
  intro n
  unfold nativePrefixUniformSum nativeUniformWindowSum
  apply continuous_finsetSum
  intro k _
  apply continuous_finsetSum
  intro j _
  let h (u : ℕ) := prefixClock_continuous ab (Nat.succ_pos n) u
  exact ((sc j).comp (hc.comp (h k))).mul (((hw j).comp (h (k + 1))).sub ((hw j).comp (h k)))

/-- On every original prefix the native L² reading has the same uniform
square-approximation bound. The physical mesh is controlled by the full
window length, and all coefficients use the same continuous trajectory. -/
theorem nativePrefixUniformSum_uniform_square {Ω S m : Type*} [M : MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [Fintype m]
    (P : Measure Ω) [IsFiniteMeasure P] {a b : ℝ} (ab : a ≤ b)
    (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → m → ℝ)
    (wd : NativeWindowDriverWitness P F W)
    (X : Icc a b → Ω → S) (σ : S → m → ℝ)
    (xm : ∀ r, @Measurable Ω S (F r) _ (X r))
    (xc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (sm : ∀ j, Measurable (fun x => σ x j)) (sc : ∀ j, Continuous (fun x => σ x j))
    (C : ℝ) (C0 : 0 ≤ C) (Cb : ∀ x j, ‖σ x j‖ ≤ C) :
    let U (r : Icc a b) (n : ℕ) := nativePrefixUniformSum ab X σ W r (n+1)
    ∃ J : Icc a b → Lp ℝ 2 P,
      (∀ r n, Measurable (U r n)) ∧
      (∀ r n, Integrable (fun ω => (U r n ω-J r ω)^2) P) ∧
      (∀ r, Tendsto (fun n => ∫ ω, (U r n ω-J r ω)^2 ∂P) atTop (𝓝 0)) ∧
      (∀ r (v : Lp ℝ 2 P), Tendsto (fun n => ∫ ω, (U r n ω-v ω)^2 ∂P)
        atTop (𝓝 0) → v = J r) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ r n, N ≤ n →
        (∫ ω, (U r n ω-J r ω)^2 ∂P) ≤ ε := by
  classical
  let l : Icc a b := ⟨a,left_mem_Icc.2 ab⟩
  let inc (r : Icc a b) := nativeWindowTimeInclusion l r
  let FR (r : Icc a b) (s : Icc a (r : ℝ)) := F (inc r s)
  let XR (r : Icc a b) := nativeWindowRestriction X l r
  let WR (r : Icc a b) := nativeWindowRestriction W l r
  let U (r : Icc a b) (n : ℕ) := nativePrefixUniformSum ab X σ W r (n+1)
  have cm (r : Icc a b) (j : m) : @Measurable Ω ℝ (F r) _ (fun ω => σ (X r ω) j) := by
    let : MeasurableSpace Ω := F r
    exact (sm j).comp (xm r)
  have cmR (r : Icc a b) (s : Icc a (r : ℝ)) (j : m) :
      @Measurable Ω ℝ (FR r s) _ (fun ω => σ (XR r s ω) j) := cm (inc r s) j
  have xm' (r : Icc a b) : Measurable (X r) := (xm r).mono (wd.pastLe r) le_rfl
  have reading (r : Icc a b) :
      ∃! v : Lp ℝ 2 P, Tendsto (fun n => ∫ ω, (U r n ω-v ω)^2 ∂P) atTop (𝓝 0) :=
    native_uniform_window_L2_integral P r.2.1 (FR r) (WR r) (wd.restrict l r)
      (XR r) σ (fun s => xm' (inc r s)) sm (cmR r)
      (xc.mono fun _ h => h.comp (native_window_time_inclusion_continuous l r)) sc C C0 Cb
  have chosen (r : Icc a b) : ∃ v : Lp ℝ 2 P,
      Tendsto (fun n => ∫ ω, (U r n ω-v ω)^2 ∂P) atTop (𝓝 0) ∧
      ∀ u : Lp ℝ 2 P, Tendsto (fun n => ∫ ω, (U r n ω-u ω)^2 ∂P) atTop (𝓝 0) → u = v :=
    reading r
  choose J hJ using chosen
  have Um (r : Icc a b) (n : ℕ) : Measurable (U r n) :=
    nativeEuler_window_sum_measurable r.2.1 (n+1) (WR r)
      (fun s j => (wd.eval (inc r s) j).mono (wd.pastLe _) le_rfl) (XR r) σ
      (fun s j => (cmR r s j).mono (wd.pastLe _) le_rfl)
  have hs (r : Icc a b) (n : ℕ) : Integrable (fun ω => (U r n ω)^2) P :=
    (native_uniform_window_isometry P r.2.1 (Nat.succ_pos n) (FR r) (WR r) (wd.restrict l r)
      (fun k j ω => σ (XR r (nativeUniformWindowTime r.2.1 (n+1) k) ω) j)
      C C0 (fun k j => cmR r _ j) (fun k j ω => Cb _ j)).1
  have sq_i (r : Icc a b) (n : ℕ) : Integrable (fun ω => (U r n ω-J r ω)^2) P :=
    (memLp_two_iff_integrable_sq
      ((Um r n).aestronglyMeasurable.sub (Lp.aestronglyMeasurable (J r)))).1
      (((memLp_two_iff_integrable_sq (Um r n).aestronglyMeasurable).2 (hs r n)).sub (Lp.memLp (J
        r)))
  refine ⟨J, Um, sq_i, fun r => (hJ r).1, fun r => (hJ r).2, ?_⟩
  intro ε ep
  let e := ε / (2*(b-a+1))
  have e0 : 0 < e := div_pos ep (by linarith)
  obtain ⟨δ, δp, modulus⟩ := native_original_coefficient_uniform_L2 P X σ xm' sm xc sc C C0 Cb e e0
  have mesh : Tendsto (fun n : ℕ => (b-a) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (b-a)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (mesh.eventually (Iio_mem_nhds (half_pos δp)))
  refine ⟨N, fun r n nN => ?_⟩
  have pair (q : ℕ) (qN : N ≤ q) :
      (∫ ω, (U r n ω-U r q ω)^2 ∂P) ≤ (ε/2) := by
    let nn := n+1
    let qq := q+1
    have np : 0 < nn := Nat.succ_pos n
    have qp : 0 < qq := Nat.succ_pos q
    let p := nn*qq
    let w := ((r : ℝ)-a)/(p : ℝ)
    have w0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr r.2.1) (by positivity)
    have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos np qp).ne'
    have wt : (p : ℝ)*w = (r : ℝ)-a := by dsimp only [w]; field_simp
    have eq := (native_uniform_window_pair_energy P r.2.1 (FR r) (WR r) (wd.restrict l r)
      (XR r) σ (cmR r) C C0 Cb np qp).2
    change (∫ ω, (U r n ω-U r q ω)^2 ∂P) = _ at eq
    rw [eq]
    calc
      _ ≤ ∑ _k ∈ range p, w*e := by
        apply sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ w0
        let t := nativeUniformWindowTime r.2.1 nn (k/qq)
        let s := nativeUniformWindowTime r.2.1 qq (k/nn)
        have kn : k/qq < nn := (Nat.div_lt_iff_lt_mul qp).2 (mem_range.mp hk)
        have kq : k/nn < qq := (Nat.div_lt_iff_lt_mul np).2
          (by simpa only [p, Nat.mul_comm nn qq] using mem_range.mp hk)
        have dist_le : dist (inc r t) (inc r s) ≤ ((r : ℝ)-a)/(nn : ℝ)+((r : ℝ)-a)/(qq : ℝ) := by
          change dist (t : ℝ) (s : ℝ) ≤ _
          rw [show (t : ℝ) = _ from native_uniform_window_time_val r.2.1 np kn.le,
            show (s : ℝ) = _ from native_uniform_window_time_val r.2.1 qp kq.le]
          exact native_uniform_pair_left_gap a (r : ℝ) r.2.1 np qp k
        have stop (v : ℕ) :
            ((r : ℝ)-a)/(v : ℝ) ≤ (b-a)/(v : ℝ) :=
          div_le_div_of_nonneg_right (sub_le_sub_right r.2.2 a) (by positivity)
        have dd : dist (inc r t) (inc r s) < δ := by
          have h := dist_le.trans (add_le_add (stop nn) (stop qq))
          exact h.trans_lt (by have f := add_lt_add (hN n nN) (hN q qN); linarith only [f])
        exact (modulus (inc r t) (inc r s) dd).le
      _ = ((r : ℝ)-a)*e := by simp only [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, wt]
      _ ≤ (b-a)*e := mul_le_mul_of_nonneg_right (sub_le_sub_right r.2.2 a) e0.le
      _ ≤ ε/2 := by
        dsimp only [e]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith only [ep]
  have bound : ∀ᶠ q : ℕ in atTop, (∫ ω, (U r n ω-J r ω)^2 ∂P) ≤
      2*(ε/2) + 2*(∫ ω, (U r q ω-J r ω)^2 ∂P) := by
    filter_upwards [eventually_ge_atTop N] with q hq
    have pair_i := (native_uniform_window_pair_energy P r.2.1 (FR r) (WR r)
      (wd.restrict l r) (XR r) σ (cmR r) C C0 Cb (Nat.succ_pos n) (Nat.succ_pos q)).1
    change Integrable (fun ω => (U r n ω-U r q ω)^2) P at pair_i
    have bi := (pair_i.const_mul 2).add ((sq_i r q).const_mul 2)
    have dom (ω : Ω) : (U r n ω-J r ω)^2 ≤
        2*(U r n ω-U r q ω)^2 + 2*(U r q ω-J r ω)^2 := by
      nlinarith only [sq_nonneg ((U r n ω-U r q ω)-(U r q ω-J r ω))]
    calc
      _ ≤ ∫ ω, 2*(U r n ω-U r q ω)^2 + 2*(U r q ω-J r ω)^2 ∂P :=
        integral_mono (sq_i r n) bi dom
      _ = 2*(∫ ω, (U r n ω-U r q ω)^2 ∂P) + 2*(∫ ω, (U r q ω-J r ω)^2 ∂P) := by
        rw [integral_add (pair_i.const_mul 2) ((sq_i r q).const_mul 2)]
        simp only [integral_const_mul, U]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (pair q hq) (by norm_num)) le_rfl
  have hlim : Tendsto (fun q => 2*(ε/2) + 2*(∫ ω, (U r q ω-J r ω)^2 ∂P)) atTop (𝓝 ε) := by
    have hh := (tendsto_const_nhds (x := 2*(ε/2))).add ((hJ r).1.const_mul 2)
    convert hh using 1
    ring_nf
  exact ge_of_tendsto hlim bound

end C201.AppendixB.Path
