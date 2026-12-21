/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Topology.ContinuousMap.Compact

/-! # A continuous adapted limit from squared-coordinate crossing bounds -/
@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace C201.AppendixB.Path

/-- Fixed refinement schedule for the almost surely convergent subsequence. -/
def nativeEulerLimitGrid (j : ℕ) : ℕ :=
  16 ^ j

/-- The pointwise real readback of the extended-real coordinate limsup.
At each fixed date this depends only on the interpolants at that date. -/
def nativeEulerPathLimit {Ω T d : Type*} (A : ℕ → T → Ω → d → ℝ) (t : T) (ω : Ω) (i : d) :
    ℝ :=
  (limsup (fun j => (A (nativeEulerLimitGrid j) t ω i : EReal)) atTop).toReal

theorem nativeEulerPathLimit_measurable {Ω T d : Type*} (A : ℕ → T → Ω → d → ℝ)
    (F : T → MeasurableSpace Ω) (hA : ∀ n t, @Measurable Ω (d → ℝ) (F t) _ (A n t)) (t : T) :
    @Measurable Ω (d → ℝ) (F t) _ (nativeEulerPathLimit A t) := by
  let : MeasurableSpace Ω := F t
  apply Measurable.of_eval
  intro i
  exact
    (Measurable.limsup fun j =>
        ((measurable_pi_apply i).comp
            (hA (nativeEulerLimitGrid j) t)).coe_real_ereal).ereal_toReal

theorem nativeEulerPathLimit_eq_of_tendsto {Ω T d : Type*} (A : ℕ → T → Ω → d → ℝ) {t : T}
    {ω : Ω} {i : d} {x : ℝ}
    (h : Tendsto (fun j => A (nativeEulerLimitGrid j) t ω i) atTop (𝓝 x)) :
    nativeEulerPathLimit A t ω i = x := by
  unfold nativeEulerPathLimit
  have h' :
    Tendsto (fun j => (A (nativeEulerLimitGrid j) t ω i : EReal)) atTop (𝓝 (x : EReal)) :=
    (continuous_coe_real_ereal.tendsto x).comp h
  rw [h'.limsup_eq]
  rfl

private theorem limitGrid_pos (j : ℕ) : 0 < nativeEulerLimitGrid j := by
  unfold nativeEulerLimitGrid
  positivity

private theorem limitGrid_inv (j : ℕ) :
    (1 : ℝ) / (nativeEulerLimitGrid j : ℝ) = ((1 : ℝ) / 16) ^ j := by
  simp [nativeEulerLimitGrid]

private theorem limitGrid_inv_tendsto :
    Tendsto (fun j => (1 : ℝ) / (nativeEulerLimitGrid j : ℝ)) atTop (𝓝 0) := by
  simpa only [limitGrid_inv] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 16) (by norm_num) (by norm_num))

private theorem square_crossing {a b r : ℝ} (hr : 0 ≤ r) :
    r < dist a b ↔ r ^ 2 < (a - b) ^ 2 := by
  rw [Real.dist_eq, ← sq_abs (a - b)]
  exact (sq_lt_sq₀ hr (abs_nonneg _)).symm

private theorem dist_crossing_le {Ω T d : Type*} [MeasurableSpace Ω] [Fintype d]
    (P : Measure Ω) [IsFiniteMeasure P] (A B : T → Ω → d → ℝ)
    {r K : ℝ} (hr : 0 < r)
    (h : ∀ i, P.real {ω | ∃ t, r^2 < (A t ω i - B t ω i)^2} ≤ K) :
    P.real {ω | ∃ t, r < dist (A t ω) (B t ω)} ≤ (Fintype.card d : ℝ) * K := by
  let V (i : d) := {ω | ∃ t, r^2 < (A t ω i - B t ω i)^2}
  have hsub : {ω | ∃ t, r < dist (A t ω) (B t ω)} ⊆ ⋃ i, V i := by
    intro ω hω
    obtain ⟨t, ht⟩ := hω
    have hx : ¬ ∀ i, dist (A t ω i) (B t ω i) ≤ r :=
      fun hle => (not_le_of_gt ht) ((dist_pi_le_iff hr.le).2 hle)
    obtain ⟨i, hi⟩ := not_forall.mp hx
    exact mem_iUnion.mpr ⟨i, t, (square_crossing hr.le).1 (lt_of_not_ge hi)⟩
  calc
    _ ≤ P.real (⋃ i, V i) := measureReal_mono hsub
    _ ≤ ∑ i, P.real (V i) := measureReal_iUnion_fintype_le V
    _ ≤ ∑ _i : d, K := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- The supplied finite-path estimate gives almost sure uniform convergence
on one deterministic subsequence. Crossing sets are evaluated by the outer
measure, so their arbitrary-time definition requires no sample completion. -/
theorem nativeEulerPathLimit_ae_uniform {Ω T d : Type*} [MeasurableSpace Ω]
    [TopologicalSpace T] [CompactSpace T] [Finite d] (P : Measure Ω) [IsFiniteMeasure P]
    (A : ℕ → T → Ω → d → ℝ) (hcont : ∀ᵐ ω ∂P, ∀ n, Continuous (A n · ω)) {C : ℝ} (hC : 0 ≤ C)
    (rate :
      ∀ n q : ℕ,
        0 < n →
          0 < q →
            ∀ (i : d) (e : ℝ),
              0 < e →
                e * P.real {ω | ∃ t, e < (A n t ω i - A q t ω i) ^ 2} ≤
                  C * (1 / (n : ℝ) + 1 / (q : ℝ))) :
    ∀ᵐ ω ∂P,
      TendstoUniformly (fun j t => A (nativeEulerLimitGrid j) t ω)
        (fun t => nativeEulerPathLimit A t ω) atTop := by
  let := Fintype.ofFinite d
  let r (j : ℕ) : ℝ := (1 / 2) ^ j
  have rp (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  let D (j : ℕ) :=
    {ω |
      ∃ t, r j < dist (A (nativeEulerLimitGrid j) t ω) (A (nativeEulerLimitGrid (j + 1)) t ω)}
  let K : ℝ := (Fintype.card d : ℝ) * (2 * C)
  have bound (j : ℕ) : P (D j) ≤ ENNReal.ofReal (K * ((1 : ℝ) / 4) ^ j) := by
    rw [← ofReal_measureReal (μ := P) (s := D j)]
    apply ENNReal.ofReal_le_ofReal
    have er : 0 < r j ^ 2 := by positivity
    have invle : (1 : ℝ) / nativeEulerLimitGrid (j + 1) ≤ 1 / nativeEulerLimitGrid j := by
      rw [limitGrid_inv, limitGrid_inv, pow_succ]
      have hnn : 0 ≤ ((1 : ℝ) / 16) ^ j := by positivity
      linarith
    have arith :
      (2 * C * ((1 : ℝ) / nativeEulerLimitGrid j)) / r j ^ 2 = (2 * C) * ((1 : ℝ) / 4) ^ j := by
      rw [limitGrid_inv]
      dsimp only [r]
      rw [← pow_mul, Nat.mul_comm j 2, pow_mul, mul_div_assoc, ← div_pow]
      norm_num
    have coord (i : d) :
      P.real
          {ω |
            ∃ t,
              r j ^ 2 <
                (A (nativeEulerLimitGrid j) t ω i - A (nativeEulerLimitGrid (j + 1)) t ω i) ^
                  2} ≤
        (2 * C) * ((1 : ℝ) / 4) ^ j := by
      rw [← arith]
      apply (le_div_iff₀ er).2
      have h := rate _ _ (limitGrid_pos j) (limitGrid_pos (j + 1)) i _ er
      rw [mul_comm (P.real _) (r j ^ 2)]
      refine h.trans ?_
      calc
        _ ≤ C * (1 / (nativeEulerLimitGrid j : ℝ) + 1 / (nativeEulerLimitGrid j : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (le_refl _) invle) hC
        _ = _ := by ring
    simpa only [D, K, mul_assoc] using dist_crossing_le P _ _ (rp j) coord
  have sm : Summable (fun j : ℕ => K * ((1 : ℝ) / 4) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 : ℝ) / 4) (by norm_num)).mul_left K
  have eventually_good :=
    ae_eventually_notMem (μ := P) (s := D)
      (ne_top_of_le_ne_top sm.tsum_ofReal_ne_top (tsum_le_tsum bound))
  filter_upwards [hcont, eventually_good] with ω hc hgood
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hgood
  let f (j : ℕ) : T →ᵇ (d → ℝ) :=
    BoundedContinuousFunction.mkOfCompact ⟨(A (nativeEulerLimitGrid j) · ω), hc _⟩
  have adj (j : ℕ) (hj : J ≤ j) : dist (f j) (f (j + 1)) ≤ r j := by
    apply (BoundedContinuousFunction.dist_le (rp j).le).2
    intro t
    exact le_of_not_gt (fun ht => hJ j hj ⟨t, ht⟩)
  have sc : Summable (fun j => r (j + J)) := by
    simpa only [r, pow_add, one_div] using
      (summable_geometric_two.mul_right (((1 : ℝ) / 2) ^ J))
  have cau : CauchySeq (fun j => f (j + J)) := by
    apply cauchySeq_of_dist_le_of_summable _ _ sc
    intro j
    rw [show j.succ + J = j + J + 1 by omega]
    exact adj (j + J) (by omega)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete cau
  have hu :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      ((tendsto_add_atTop_iff_nat J).1 hg)
  have eq (t : T) : nativeEulerPathLimit A t ω = g t := by
    funext i
    apply nativeEulerPathLimit_eq_of_tendsto
    exact ((continuous_apply i).tendsto (g t)).comp (hu.tendsto_at t)
  simpa only [eq] using! hu

/-- The same constant controls the squared-coordinate crossing of a finite
interpolant against the limit over the entire physical window. -/
theorem nativeEulerPathLimit_coordinate_rate {Ω T d : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (A : ℕ → T → Ω → d → ℝ)
    (hu :
      ∀ᵐ ω ∂P,
        TendstoUniformly (fun j t => A (nativeEulerLimitGrid j) t ω)
          (fun t => nativeEulerPathLimit A t ω) atTop)
    {C : ℝ} (hC : 0 ≤ C)
    (rate :
      ∀ n q : ℕ,
        0 < n →
          0 < q →
            ∀ (i : d) (e : ℝ),
              0 < e →
                e * P.real {ω | ∃ t, e < (A n t ω i - A q t ω i) ^ 2} ≤
                  C * (1 / (n : ℝ) + 1 / (q : ℝ)))
    (n : ℕ) (hn : 0 < n) (i : d) (e : ℝ) (he : 0 < e) :
    e * P.real {ω | ∃ t, e < (A n t ω i - nativeEulerPathLimit A t ω i) ^ 2} ≤
      C * (1 / (n : ℝ)) := by
  let G := {ω | ∃ t, e < (A n t ω i - nativeEulerPathLimit A t ω i) ^ 2}
  let B (j : ℕ) := {ω | ∃ t, e < (A n t ω i - A (nativeEulerLimitGrid j) t ω i) ^ 2}
  let L (l : ℕ) := ⋂ j ≥ l, B j
  have cover : G ≤ᵐ[P] ⋃ l, L l := by
    filter_upwards [hu] with ω hω h
    obtain ⟨t, ht⟩ := h
    have hc :=
      ((continuous_apply i).tendsto (nativeEulerPathLimit A t ω)).comp (hω.tendsto_at t)
    have hs :
      Tendsto (fun j => (A n t ω i - A (nativeEulerLimitGrid j) t ω i) ^ 2) atTop
        (𝓝 ((A n t ω i - nativeEulerPathLimit A t ω i) ^ 2)) :=
      (tendsto_const_nhds.sub hc).pow 2
    obtain ⟨l, hl⟩ := eventually_atTop.1 (hs.eventually (lt_mem_nhds ht))
    exact mem_iUnion.mpr ⟨l, mem_iInter₂.mpr (fun j hj => ⟨t, hl j hj⟩)⟩
  have mono : Monotone L := by
    intro l k hl ω hω
    exact mem_iInter₂.mpr (fun j hj => mem_iInter₂.mp hω j (hl.trans hj))
  let K : ℝ := C * (1 / (n : ℝ)) / e
  have k0 : 0 ≤ K := by dsimp [K]; positivity
  have b (l : ℕ) : P.real (L l) ≤ K := by
    have hlim :
      Tendsto (fun j => C * (1 / (n : ℝ) + 1 / (nativeEulerLimitGrid j : ℝ)) / e) atTop
        (𝓝 K) := by
      simpa only [K, add_zero] using
        (tendsto_const_nhds.add limitGrid_inv_tendsto).const_mul C |>.div_const e
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop l] with j hj
    apply (le_div_iff₀ he).2
    rw [mul_comm (P.real (L l)) e]
    exact
      (mul_le_mul_of_nonneg_left (measureReal_mono (show L l ⊆ B j from iInter₂_subset j hj))
            he.le).trans
        (rate n _ hn (limitGrid_pos j) i e he)
  have mass : P G ≤ ENNReal.ofReal K := by
    refine (measure_mono_ae cover).trans ?_
    rw [mono.measure_iUnion]
    exact
      iSup_le fun l => by
        rw [← ofReal_measureReal (μ := P) (s := L l)]
        exact ENNReal.ofReal_le_ofReal (b l)
  have re := ENNReal.toReal_mono ENNReal.ofReal_ne_top mass
  rw [ENNReal.toReal_ofReal k0] at re
  calc
    e * P.real G = P.real G * e := mul_comm _ _
    _ ≤ C * (1 / (n : ℝ)) := (le_div_iff₀ he).1 re

/-- Full-sequence uniform convergence in probability, measured by strict
crossing of the finite-dimensional maximum metric. -/
theorem nativeEulerPathLimit_uniform_in_probability {Ω T d : Type*} [MeasurableSpace Ω]
    [Fintype d] (P : Measure Ω) [IsFiniteMeasure P] (A : ℕ → T → Ω → d → ℝ) {C : ℝ}
    (rate :
      ∀ n : ℕ,
        0 < n →
          ∀ (i : d) (e : ℝ),
            0 < e →
              e * P.real {ω | ∃ t, e < (A n t ω i - nativeEulerPathLimit A t ω i) ^ 2} ≤
                C * (1 / (n : ℝ)))
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n => P.real {ω | ∃ t, r < dist (A n t ω) (nativeEulerPathLimit A t ω)}) atTop
      (𝓝 0) := by
  let K : ℝ := (Fintype.card d : ℝ) * (C / r ^ 2)
  have ht : Tendsto (fun n : ℕ => K * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_one_div] using tendsto_const_div_atTop_nhds_zero_nat K
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have ep : 0 < r ^ 2 := by positivity
  have hb (i : d) :
    P.real {ω | ∃ t, r ^ 2 < (A n t ω i - nativeEulerPathLimit A t ω i) ^ 2} ≤
      C * (1 / (n : ℝ)) / r ^ 2 := by
    apply (le_div_iff₀ ep).2
    rw [mul_comm (P.real _) (r ^ 2)]
    exact rate n hn i _ ep
  have b := dist_crossing_le P (A n) (nativeEulerPathLimit A) hr hb
  convert b using 1
  dsimp [K]
  ring

end C201.AppendixB.Path
