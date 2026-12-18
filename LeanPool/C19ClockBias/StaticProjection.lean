/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.PatchDepth
public import LeanPool.C19ClockBias.Reconstruction

/-! # Static spatial inference on a freely evolving source -/

@[expose] public section

noncomputable section
namespace Dent.Transient
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter
open Dent.Dynamic (inside inc outer)

open Dent.Dynamic (Duo tick left row reaction right probe)

/-- Embed the one-component material state into the transverse sector. -/
def embed (s : Slice) : Duo := ⟨s.p, fun _ => 0, s.c⟩

theorem exact_tick (x y) : tick (embed x) (embed y) = embed (step h x y) := by
  have e : (fun i => right (embed y) i) = (fun _ => 0) := by
    funext i
    simp [right, embed, ap, probe, area, lap, scalarC19Laplacian]
  have f (i) : right (embed y) i = 0 := congrFun e i
  simp only [tick, f]
  simp [embed, step, left, row, reaction, wt]

/-- Weighted sum of central value minus adjacent value on directed C19 bonds. -/
def curvature (f : Site → ℝ) (i : Site) :=
  ∑ j, c19Weight j * (f i - f (nb i j))

/-- Static regional rule applied to a single axial magnitude field. -/
def estimated (x : Slice) :=
  ∑ i ∈ ball, 38 * curvature (fun j => 19 - ‖x.c j‖) i

/-- Audit the V2 observer's hypotheses on the V3 material background.
The extra transverse material coordinate vanishes. An illuminated
trial additionally has transverse chi and is outside this lemma. -/
def source (t : ℝ) (n : ℕ) := embed (track t n)

theorem admissible (t : ℝ) : Dent.Dynamic.calibrated (source t) := by
  refine ⟨funext fun i => (newbaseline t i).1, funext fun i => (newbaseline t i).2, ?_⟩
  intro n
  simp only [source, exact_tick, newupdate]

theorem freeTrack (t : ℝ) :
    Stage1.FreelyEvolves h (fun n => Dent.Dynamic.fields (source t n)) := by
  intro n
  dsimp only
  rw [(admissible t).2.2]
  exact Dent.Dynamic.coupled_step _ _

/-- Static estimate from the reconstructed material record. -/
def measuredEstimate (t : ℝ) (n : ℕ) :=
  ∑ i ∈ ball, 38 * curvature (fun j =>
    19 - ‖Dent.Dynamic.recover (Dent.Dynamic.logOf (source t)) n j‖) i

/-- Regional energy reconstructed using the record and interlayer beats. -/
def measuredEnergy (t : ℝ) (n : ℕ) :=
  ∑ i ∈ ball, Dent.Dynamic.account (Dent.Dynamic.logOf (source t))
    (fun j => Dent.Dynamic.beat (source t j) (source t (j + 1))) n i

theorem observer (t : ℝ) (n : ℕ) :
    measuredEstimate t n = estimated (track t n) ∧
    measuredEnergy t n = ∑ i ∈ ball,
      Stage2.nativeEnergy (native (track t n)) (native (track t (n + 1))) i := by
  have same (j) : Dent.Dynamic.fields (source t j) = native (track t j) := by
    have p (z : ℂ) : Dent.Dynamic.xy z 0 = px z := by
      funext k
      fin_cases k <;> rfl
    simp only [source, embed, Dent.Dynamic.fields, p, native]
  constructor
  · simp only [measuredEstimate, Dent.Dynamic.reconstruct (admissible t), estimated]
    rfl
  · exact Finset.sum_congr rfl fun i _ => by
      rw [Dent.Dynamic.audit (admissible t), same, same]

/-- Continuous coefficient for 38 times the axial magnitude deficit. -/
def coefficient (n : ℕ) (t : ℝ) (i : Site) :=
  38 * depthCoeff n i t / (19 + ‖(track t n).c i‖)

/-- Regional static estimate with the squared amplitude factored out. -/
def normalized (n : ℕ) (t : ℝ) := ∑ i ∈ ball, curvature (coefficient n t) i

theorem factor (n t) : estimated (track t n) = t^2 * normalized n t := by
  have e (i : Site) : 38 * (19 - ‖(track t n).c i‖) = t^2 * coefficient n t i := by
    rw [coefficient, ← mul_div_assoc, mul_left_comm, ← newd_eq]
    rw [eq_div_iff (by positivity)]
    simp only [deficit, wt, Complex.normSq_eq_norm_sq]
    ring
  rw [estimated, normalized, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [curvature, curvature, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_left_comm 38, mul_left_comm (t^2), mul_sub, mul_sub (t^2), e, e]

theorem regular (n : ℕ) : Continuous (normalized n) := by
  have hc (i : Site) : Continuous (fun t => (track t n).c i) := by
    have h := (newms n i).2
    simp only [track, encode, radius]
    fun_prop
  have c (i : Site) : Continuous (fun t => coefficient n t i) :=
    (continuous_const.mul (newgain_cont n i)).div (continuous_const.add (hc i).norm)
      (fun t => by positivity)
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((c i).sub (c (nb i j)))

/-- Integer difference of the scaled axial deficit at a site. -/
def signed (a : Col) (i : Site) := pairs (B a.f) i
/-- Sum of the signed coefficients over the region. -/
def net (a : Col) := signed a Dent.O + ∑ d, signed a (nb Dent.O d)

theorem evaluated {n r : ℕ} {a : Col} (h : holds (series n 0) n r a) (hr : 2 ≤ r) :
    361^n * normalized n 0 = (net a : ℝ) := by
  have e (i : Site) (hi : inside 2 i) :
      361^n * coefficient n 0 i = (pairs a.f i : ℝ) := by
    have z : (track 0 n).c i = 19 := by simp [track, encode, radius]
    have w : coefficient n 0 i = depthCoeff n i 0 := by
      rw [coefficient, z]
      norm_num
    rw [w, scaledDepth h (inc hi hr)]
  have u (i : Site) (hi : inside 1 i) :
      361^n * curvature (coefficient n 0) i = (signed a i : ℝ) := by
    rw [curvature, Finset.mul_sum, signed, ← pair_lap, ZL, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, mul_sub, e i (inc hi (by decide)), e _ (outer hi j)]
    simp [c19Weight, LeanDirac.c19Weight]
  have o : inside 0 Dent.O := by simp [inside, Dent.O]
  rw [normalized, gather, mul_add, u _ (inc o (by decide)), Finset.mul_sum, net,
    Int.cast_add, Int.cast_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => u _ (outer o j))

theorem signs : net w35 < 0 ∧ net w36 < 0 ∧ 0 < net w37 := by
  simp only [net, C19Neighbor, Fin.sum_univ_succ]
  decide +kernel

attribute [local irreducible] net track normalized estimated
theorem windowSigns : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
    estimated (track t 35) < 0 ∧ estimated (track t 36) < 0 ∧ 0 < estimated (track t 37) := by
  obtain ⟨a, b, c⟩ := signs
  have x : normalized 35 0 < 0 := by
    apply neg_of_mul_neg_right _ (by positivity : (0 : ℝ) ≤ 361^35)
    rw [evaluated c35 (by decide)]
    exact_mod_cast a
  have y : normalized 36 0 < 0 := by
    apply neg_of_mul_neg_right _ (by positivity : (0 : ℝ) ≤ 361^36)
    rw [evaluated c36 (by decide)]
    exact_mod_cast b
  have z : 0 < normalized 37 0 := by
    apply pos_of_mul_pos_right _ (by positivity : (0 : ℝ) ≤ 361^37)
    rw [evaluated c37 (by decide)]
    exact_mod_cast c
  filter_upwards [(regular 35).continuousAt.eventually (gt_mem_nhds x),
    (regular 36).continuousAt.eventually (gt_mem_nhds y),
    (regular 37).continuousAt.eventually (lt_mem_nhds z)] with t u v w ht
  have h := sq_pos_of_pos ht
  rw [factor, factor, factor]
  exact ⟨mul_neg_of_pos_of_neg h u, mul_neg_of_pos_of_neg h v, mul_pos h w⟩

end Dent.Transient
