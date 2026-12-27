/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.PeriodicSampling
public import LeanPool.C19YoungInterference.ScreenPulse
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Periodic placement and screen distances for the prepared pulse -/

@[expose] public section

namespace YoungInterference.ScreenPlacement

noncomputable section
open PeriodicSampling Native Radial Screen Filter
open scoped BigOperators Topology

/-- Fold a Cartesian point into the chosen primary periodic cell. -/
def foldPoint (L : ℝ) (x : Point) : Point := fun i => L * Int.fract (x i / L)

/-- Extend a reference wave by folding its spatial arguments. -/
def periodize (L : ℝ) (u : ℝ → Point → ℝ) : ℝ → Point → ℝ :=
  fun t x => u t (foldPoint L x)

theorem periodize_periodic (L : ℝ) (hL : L ≠ 0) (u : ℝ → Point → ℝ) :
    Periodic L (periodize L u) := by
  intro t x k
  unfold periodize
  congr 1
  funext i
  unfold foldPoint
  rw [show (x i + L * (k i : ℝ)) / L = x i / L + (k i : ℝ) by field_simp,
    Int.fract_add_intCast]

theorem periodize_on_cell (L : ℝ) (hL : 0 < L) (u : ℝ → Point → ℝ)
    (t : ℝ) (x : Point) (hx : ∀ i, 0 ≤ x i ∧ x i < L) :
    periodize L u t x = u t x := by
  unfold periodize
  congr 1
  funext i
  unfold foldPoint
  have hi := hx i
  rw [(Int.fract_eq_self).2 ⟨div_nonneg hi.1 hL.le, (div_lt_one₀ hL).mpr hi.2⟩]
  field_simp

/-- Screen location at the given range and signed baseline projection. -/
def detectorPoint (R s : ℝ) : Point := ![R * s, R * Real.sqrt (1 - s ^ 2), 0]
/-- One source location on the signed baseline. -/
def portPoint (d : ℝ) : Point := ![d / 2, 0, 0]

/-- Euclidean separation between two Cartesian positions. -/
def separation (x y : Point) : ℝ := Real.sqrt (∑ i, (x i - y i) ^ 2)

/-- Translate a radial outgoing waveform to a specified source location. -/
def spherical (u : ℝ → ℝ) (c : ℝ) (center : Point) (t : ℝ) (x : Point) : ℝ :=
  pulse u c t (separation x center)

/-- The two retarded distances are derived from one screen point and the
two translated source positions. -/
theorem distance_positive_port (R d s : ℝ) (hR : 0 < R) (hs : |s| ≤ 1) :
    separation (detectorPoint R s) (portPoint d) = R * radius (-(d * R⁻¹ / 2)) s := by
  have hs₂ : 0 ≤ 1 - s ^ 2 := by
    have h := (abs_le.mp hs)
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - s) (by linarith : 0 ≤ 1 + s)]
  have hr : R ≠ 0 := hR.ne'
  have hsum :
      (∑ i, (detectorPoint R s i - portPoint d i) ^ 2) =
        (R * s - d / 2) ^ 2 + R ^ 2 * (1 - s ^ 2) := by
    simp [detectorPoint, portPoint, Fin.sum_univ_succ, mul_pow, Real.sq_sqrt hs₂]
  rw [separation, hsum, radius]
  have hid :
      (R * s - d / 2) ^ 2 + R ^ 2 * (1 - s ^ 2) =
        R ^ 2 * (1 + (-(d * R⁻¹ / 2)) ^ 2 + 2 * (-(d * R⁻¹ / 2)) * s) := by
    field_simp
    ring
  rw [hid, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]

theorem distance_negative_port (R d s : ℝ) (hR : 0 < R) (hs : |s| ≤ 1) :
    separation (detectorPoint R s) (portPoint (-d)) = R * radius (d * R⁻¹ / 2) s := by
  convert distance_positive_port R (-d) s hR hs using 3
  ring

/-- A local detector reads a delayed radial trace of each spatial solution.
This identity fixes geometry without supplying the fringe phase. -/
theorem spherical_pair_at_detector (R d s c sign t : ℝ) (hR : 0 < R) (hs : |s| ≤ 1)
    (u : ℝ → ℝ) :
    ((spherical u c (portPoint d) t (detectorPoint R s) +
        sign * spherical u c (portPoint (-d)) t (detectorPoint R s) : ℝ) : ℂ) =
      pairTrace c (R * radius (-(d * R⁻¹ / 2)) s) (R * radius (d * R⁻¹ / 2) s)
        sign (fun t => (u t : ℂ)) t := by
  unfold spherical
  rw [distance_positive_port R d s hR hs, distance_negative_port R d s hR hs]
  simp [pulse, pairTrace, outgoingTrace, div_eq_mul_inv, mul_comm]


/-- The outgoing reference clears a finite strip near every face during
the chosen observation interval. -/
def ClearsBoundary (L margin t : ℝ) (u : ℝ → Point → ℝ) : Prop :=
  ∀ x i, x i ≤ margin ∨ L - margin ≤ x i → u t x = 0

private theorem fold_coordinate_at_edge (L margin y : ℝ) (hL : 0 < L)
    (hmL : margin < L) (hy : y ∈ Set.Ioo (-margin) margin) :
    L * Int.fract (y / L) ≤ margin ∨ L - margin ≤ L * Int.fract (y / L) := by
  by_cases hp : 0 ≤ y
  · left
    rw [Int.fract_eq_self.mpr ⟨div_nonneg hp hL.le, (div_lt_one₀ hL).mpr (hy.2.trans hmL)⟩]
    have he : L * (y / L)=y := by field_simp
    linarith [hy.2]
  · right
    have hy₀ : 0 ≤ y + L := by linarith [hy.1]
    have hy₁ : y + L < L := by linarith [lt_of_not_ge hp]
    have hr : Int.fract ((y + L) / L) = (y + L) / L :=
      Int.fract_eq_self.mpr ⟨div_nonneg hy₀ hL.le, (div_lt_one₀ hL).mpr hy₁⟩
    have ha : (y + L) / L = y / L + ((1 : ℤ) : ℝ) := by push_cast; field_simp
    have hb : Int.fract (y / L) = (y + L) / L := by
      rw [← hr, ha, Int.fract_add_intCast]
    rw [hb, show L * ((y + L) / L)=y + L by field_simp]
    linarith [hy.1]

/-- Periodization preserves the local directional curve of a cleared
pulse, including a line passing through a coordinate cut. -/
theorem periodize_line_germ (L margin t : ℝ) (hL : 0 < L)
    (hm : 0 < margin) (hmL : margin < L) (u : ℝ → Point → ℝ)
    (hclear : ClearsBoundary L margin t u) (x v : Point) :
    (fun s => periodize L u t (line x v s)) =ᶠ[𝓝 0]
      (fun s => u t (line (foldPoint L x) v s)) := by
  let z := foldPoint L x
  let k := fun i => ⌊x i / L⌋
  have hreplace (s : ℝ) :
      periodize L u t (line x v s) = periodize L u t (line z v s) := by
    have hcoord : line x v s = fun i => line z v s i + L * (k i : ℝ) := by
      funext i
      unfold z k foldPoint line Int.fract
      field_simp
      ring
    rw [hcoord]
    exact periodize_periodic L hL.ne' u t _ k
  have hzU (i : Fin 3) : z i < L := by
    dsimp [z,foldPoint]
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (x i / L)) hL
  have hz0 (i : Fin 3) : 0 ≤ z i := mul_nonneg hL.le (Int.fract_nonneg _)
  by_cases hz : ∀ i, 0 < z i
  · have interior (i : Fin 3) : ∀ᶠ s : ℝ in 𝓝 0, line z v s i ∈ Set.Ioo 0 L := by
      have hc : ContinuousAt (fun s : ℝ => line z v s i) 0 := by unfold line; fun_prop
      have he : ∀ᶠ y : ℝ in 𝓝 (z i), y ∈ Set.Ioo 0 L := Ioo_mem_nhds (hz i) (hzU i)
      apply hc.eventually
      simpa using he
    filter_upwards [Filter.eventually_all.2 interior] with s hs
    rw [hreplace s]
    exact periodize_on_cell L hL u t _ (fun j => ⟨(hs j).1.le, (hs j).2⟩)
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have hiz : z i = 0 := le_antisymm hi (hz0 i)
    have hc : ContinuousAt (fun s : ℝ => line z v s i) 0 := by unfold line; fun_prop
    have hsmall : ∀ᶠ s : ℝ in 𝓝 0, line z v s i ∈ Set.Ioo (-margin) margin := by
      have he : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), y ∈ Set.Ioo (-margin) margin :=
        Ioo_mem_nhds (neg_lt_zero.mpr hm) hm
      apply hc.eventually
      simpa [hiz] using he
    filter_upwards [hsmall] with s hs
    rw [hreplace s, hclear (line z v s) i (Or.inl hs.2.le)]
    exact hclear _ i (fold_coordinate_at_edge L margin _ hL hmL hs)


theorem distance_ge_axis (x y : Point) (i : Fin 3) :
    |x i - y i| ≤ separation x y := by
  have hn : 0 ≤ ∑ j, (x j - y j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (x j - y j))
  have hs : (x i - y i) ^ 2 ≤ ∑ j, (x j - y j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j - y j)) (Finset.mem_univ i)
  unfold separation
  exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rwa [sq_abs, Real.sq_sqrt hn])

theorem line_shift (x v : Point) (a b : ℝ) :
    line x v (a + b) = line (line x v a) v b := by
  funext i
  simp only [line]
  ring

theorem periodize_line_germ_at (L margin t : ℝ) (hL : 0 < L)
    (hm : 0 < margin) (hmL : margin < L) (u : ℝ → Point → ℝ)
    (hclear : ClearsBoundary L margin t u) (x v : Point) (a : ℝ) :
    (fun b => periodize L u t (line x v b)) =ᶠ[𝓝 a]
      (fun b => u t (line (foldPoint L (line x v a)) v (b - a))) := by
  have hshift : Tendsto (fun b : ℝ => b - a) (𝓝 a) (𝓝 0) := by
    have hc : ContinuousAt (fun b : ℝ => b - a) a := by fun_prop
    simpa only [sub_self] using hc.tendsto
  have hg := (periodize_line_germ L margin t hL hm hmL u hclear
    (line x v a) v).comp_tendsto hshift
  filter_upwards [hg] with b hb
  change periodize L u t (line (line x v a) v (b - a)) = _ at hb
  rw [← line_shift, show a + (b - a)=b by ring] at hb
  exact hb

/-- A geometric box-size condition implies actual boundary clearance for
one prepared outward pulse through the end of the flight. -/
theorem spherical_clears (L margin T c t : ℝ) (hc : 0 < c) (ht : t ≤ T)
    (center : Point)
    (hcenter : ∀ i,
      margin + c * (T + 5 / 2) < center i ∧ center i < L - margin - c * (T + 5 / 2)) :
    ClearsBoundary L margin t (fun t x => spherical ScreenPulse.profile c center t x) := by
  intro x i hi
  have hd := distance_ge_axis x center i
  have hT := mul_le_mul_of_nonneg_left
    (show t + 5 / 2 ≤ T + 5 / 2 by linarith) hc.le
  have hs : c * (t + 5 / 2) < separation x center := by
    rcases hi with hl | hh
    · have ha := (abs_le.mp hd).1
      linarith [(hcenter i).1]
    · have ha := (abs_le.mp hd).2
      linarith [(hcenter i).2]
  exact ScreenPulse.outgoing_shell_outer hc hs


/-- The compact pulse is jointly smooth in time and position on an open
neighborhood of the positive-time flight. -/
theorem spherical_joint_smoothAt (c : ℝ) (hc : 0 < c) (center : Point) (q : ℝ × Point)
    (ht : -(3 / 2 : ℝ) < q.1) :
    ContDiffAt ℝ 4 (fun p : ℝ × Point => spherical ScreenPulse.profile c center p.1 p.2) q := by
  let r := fun p : ℝ × Point => separation p.2 center
  by_cases hr : r q = 0
  · have hcR : Continuous r := by unfold r separation; fun_prop
    have he : ContinuousAt (fun p : ℝ × Point => c * (p.1 + 3 / 2) - r p) q := by fun_prop
    have hval : 0 < c * (q.1 + 3 / 2) - r q := by
      rw [hr, sub_zero]
      exact mul_pos hc (by linarith)
    have hnear : ∀ᶠ p : ℝ × Point in 𝓝 q, r p < c * (p.1 + 3 / 2) := by
      simpa only [sub_pos] using he.eventually (lt_mem_nhds hval)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hnear] with p hp
    exact ScreenPulse.outgoing_shell_inner hc hp
  · have hsq : ∑ i, (q.2 i - center i) ^ 2 ≠ 0 := by
      intro he
      exact hr (by simp [r, separation, he])
    have hd : ContDiffAt ℝ 4 (fun p : ℝ × Point => ∑ i, (p.2 i - center i) ^ 2) q := by fun_prop
    have hR : ContDiffAt ℝ 4 r q := hd.sqrt hsq
    have harg : ContDiffAt ℝ 4 (fun p : ℝ × Point => p.1 - r p / c) q :=
      contDiffAt_fst.sub (hR.div contDiffAt_const hc.ne')
    exact (ScreenPulse.profile_smooth.contDiffAt.comp q harg).div hR hr

/-- The compactness bound applies to the actual outgoing profile, not a
hypothetical far-field phase supplied as data. -/
theorem spherical_compact_fourth (c : ℝ) (hc : 0 < c) (center : Point)
    (K : Set (ℝ × Point)) (hK : IsCompact K) (hflight : ∀ q ∈ K, -(3 / 2 : ℝ) < q.1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x v : ℝ × Point) (a : ℝ), x + a • v ∈ K → ‖v‖ ≤ 1 →
      |iteratedDeriv 4 (fun b : ℝ =>
        spherical ScreenPulse.profile c center (x + b • v).1 (x + b • v).2) a| ≤ C :=
  Sampling.compact_fourth_derivative_bound
    (fun p : ℝ × Point => spherical ScreenPulse.profile c center p.1 p.2) K hK
    (fun q hq => spherical_joint_smoothAt c hc center q (hflight q hq))

end
end YoungInterference.ScreenPlacement
