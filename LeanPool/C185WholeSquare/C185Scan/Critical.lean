/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Scan.Orders

/-! A fixed-positive-critical-window comparison of the *actual* overlap
statistic with independent-block isolation, in the original order of limits. -/

@[expose] public section

noncomputable section
open Filter C185Square MeasureTheory
open scoped Topology
namespace C185Scan

/-- The probability that the overlapping and isolated counts differ for `u`. -/
def mismatchMass {L : ℕ} (u : Cell L) (μ : Measure ℝ) (m N : ℕ) (s : ℝ) : ℝ :=
  (grid N μ).real {x | countScan u (squareField N s x) ≠
      countIsolated (m:=m) u (squareField N s x)}

theorem critical_overlap_error {L : ℕ} (u : Cell L) (m : ℕ) (hm : winLen L ≤ m)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}
    (T : C185Physical.LinearTail μ c r) {s : ℕ → ℝ} {B C : ℝ}
    (hs : ∀ n, 0 < s n) (h0 : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B))
    (hC : 0 ≤ C) (h7 : ∀ᶠ N in atTop, collaredMass u 7 7 μ (s N) ≤ C*(s N)^4)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, mismatchMass u μ m N (s N) ≤
      C*B^2*(winLen L : ℝ)/((m:ℝ)+1) + ε := by
  let A (N : ℕ) := ((N+1 : ℕ) : ℝ)
  let q := (m : ℝ)+1
  have h2 : Tendsto (fun N : ℕ => A N*(s N)^2) atTop (𝓝 B) := by
    have h := hB.add (h0.pow 2)
    simp only [zero_pow (by decide : 2 ≠ 0),add_zero] at h
    convert h using 1
    funext N
    simp [A]
    ring
  have h44 : Tendsto (fun N : ℕ => (A N)^2*(s N)^4) atTop (𝓝 (B^2)) := by
    convert h2.pow 2 using 1
    funext N
    ring
  have h14 : Tendsto (fun N : ℕ => A N*(s N)^4) atTop (𝓝 0) := by
    have h := h2.mul (h0.pow 2)
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at h
    convert h using 1
    funext N
    ring
  have h45 : Tendsto (fun N : ℕ => A N^2*(s N)^5) atTop (𝓝 0) := by
    have h := h44.mul h0
    rw [mul_zero] at h
    convert h using 1
    funext N
    ring
  let F (N : ℕ) := C * (A N^2 * (winLen L : ℝ)/q + 2*q*A N)*(s N)^4 +
     4*c*C*((m-8 : ℕ) : ℝ)*A N^2*(s N)^5
  have hF : Tendsto F atTop (𝓝 (C*B^2*(winLen L : ℝ)/q)) := by
    have hh := (((h44.const_mul (C*(winLen L : ℝ)/q)).add
      (h14.const_mul (C*2*q))).add (h45.const_mul (4*c*C*((m-8 : ℕ) : ℝ))))
    simp only [mul_zero,add_zero] at hh
    convert hh using 1
    · funext N
      dsimp [F]
      ring
    · congr 1
      ring
  filter_upwards [h7,h0.eventually_lt_const T.radius,
    Filter.eventually_ge_atTop m,hF.eventually_lt_const (lt_add_of_pos_right _ he)] with N hN
      hR hM hlim
  exact (physical_finite_error hm (by omega) u T (hs N).le hR.le hC hN).trans hlim.le

/-- Finite four-degree source rates imply actual same-grid readout at any
fixed positive tolerance, by taking the retained blocks long and then
sending the physical width to zero. No selected-window independence. -/
theorem original_eight_scan_readout {L : ℕ} (u : Cell L)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}
    (T : C185Physical.LinearTail μ c r) {s : ℕ → ℝ} {B : ℝ}
    (hs : ∀ n, 0 < s n) (h0 : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) (d : ℕ→ℕ)
    (O : ∀ k, FourOrder s (fun n => collaredMass u k k μ (s n)) (d k))
    {β : ℝ} (rate8 : Tendsto (normAt s (fun n => collaredMass u 8 8 μ (s n)) 4)
      atTop (𝓝 β)) {ε : ℝ} (he : 0 < ε) :
    ∃ m ≥ winLen L, ∀ᶠ N in atTop, mismatchMass u μ m N (s N) < ε := by
  obtain ⟨α,hα⟩ := seven_rate_of_eight u T hs h0 d O rate8
  let C : ℝ := max α 0 + 1
  have hC : 0 ≤ C := by dsimp [C]; linarith [le_max_right α 0]
  have h7 : ∀ᶠ N in atTop, collaredMass u 7 7 μ (s N) ≤ C*(s N)^4 := by
    have hαC : α < C := by
      dsimp [C]
      linarith [le_max_left α 0]
    filter_upwards [hα.eventually_lt_const hαC] with n hn
    exact ((div_lt_iff₀ (pow_pos (hs n) _)).mp hn).le
  obtain ⟨m,hm⟩ := exists_nat_gt (2*(C*B^2*(winLen L : ℝ))/ε)
  let M := max m (winLen L)
  have hM : winLen L≤M := le_max_right ..
  have hq : 0 < ((M:ℝ)+1) := by positivity
  have hbig : 2*(C*B^2*(winLen L : ℝ))/ε < (M:ℝ)+1 := by
    have hh : (m:ℝ) ≤ (M:ℝ) := by exact_mod_cast (le_max_left m (winLen L))
    linarith
  have hE : C*B^2*(winLen L : ℝ)/((M:ℝ)+1) < ε/2 := by
    have hh := (div_lt_iff₀ he).mp hbig
    apply (div_lt_iff₀ hq).mpr
    nlinarith
  refine ⟨M,hM,?_⟩
  filter_upwards [critical_overlap_error u M hM T hs h0 hB hC h7 (half_pos he)] with n hn
  linarith

end C185Scan
