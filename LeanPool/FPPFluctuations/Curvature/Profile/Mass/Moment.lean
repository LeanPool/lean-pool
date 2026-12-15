/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Cover
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.CoverAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Flow.Cover
import LeanPool.FPPFluctuations.Curvature.Profile.Mass.Supremum
import LeanPool.FPPFluctuations.Curvature.Profile.Mass.TailIntegral
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.StripWindow
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! The fractional cover moment bound (k:mass and k:mom, pl:2692–2702). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private theorem coverMass_tangent_add (μ : PtNorm 1) (t p : ℝ) (z z' : Vertex 1) :
    tangentLine μ t p (z + z') = tangentLine μ t p z + tangentLine μ t p z' := by
  unfold tangentLine
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add]
  ring

private theorem coverMass_window_tail (P : Measure (Config 1)) (μ : PtNorm 1)
    (t : ℝ) (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) (a : ℤ) (h H c D : ℝ)
    (hD : 1 ≤ D)
    (hbudget : (k : ℝ) * (H * scaleR μ s t) ≤ c * k ^ 2 * scaleR μ ((s : ℝ) / k) t)
    (hcrowd :
      P {ω | ∃ (x y : Fin k → Vertex 1) (π : ∀ i, (latticeGraph 1).Walk (x i) (y i)),
          (∀ i, (π i).IsPath ∧ IsStripWalk a (a + s) (π i) ∧ (x i).1 = a ∧ h ≤ (x i).2 0 ∧
            ((x i).2 0 : ℝ) ≤ h + scaleW μ s t ∧ (y i).1 = a + s) ∧
          Pairwise (fun i j => Disjoint (π i).support.toFinset (π j).support.toFinset) ∧
          ∑ i, reducedCost μ t (deriv (slopeCost μ) t) ω (π i) ≤
            c * k ^ 2 * scaleR μ ((s : ℝ) / k) t} ≤
        ENNReal.ofReal (Real.exp (-(c * k ^ 2)))) :
    P {ω | ENNReal.ofReal (D * k) <
      crossingCoverMassSup (tangentLine μ t (deriv (slopeCost μ) t)) a s
        (coverHeightInterval h (scaleW μ s t)) (H * scaleR μ s t) ω} ≤
      ENNReal.ofReal (Real.exp (-(c * k ^ 2))) := by
  refine (measure_mono ?_).trans hcrowd
  intro ω hω
  by_contra hno
  let ℓ := tangentLine μ t (deriv (slopeCost μ) t)
  let I := coverHeightInterval h (scaleW μ s t)
  let L := H * scaleR μ s t
  change ¬ ∃ (x y : Fin k → Vertex 1) (π : ∀ i, (latticeGraph 1).Walk (x i) (y i)),
    (∀ i, (π i).IsPath ∧ IsStripWalk a (a + s) (π i) ∧ (x i).1 = a ∧ h ≤ (x i).2 0 ∧
      ((x i).2 0 : ℝ) ≤ h + scaleW μ s t ∧ (y i).1 = a + s) ∧
    Pairwise (fun i j => Disjoint (π i).support.toFinset (π j).support.toFinset) ∧
    ∑ i, reducedCost μ t (deriv (slopeCost μ) t) ω (π i) ≤
      c * k ^ 2 * scaleR μ ((s : ℝ) / k) t at hno
  change ENNReal.ofReal (D * k) < crossingCoverMassSup ℓ a s I L ω at hω
  apply (not_lt_of_ge ?_) hω
  refine iSup_le fun V => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨A, hA, hmass⟩ :=
    exists_fracVertexCover_lt_of_not_disjoint_crossings ℓ (coverMass_tangent_add μ t _) ω a s hs
      I V k hk L (by
        rintro ⟨x, y, π, hwalk, hd, hc⟩
        refine hno ⟨x, y, π, ?_, hd, hc.trans hbudget⟩
        intro i
        obtain ⟨hp, hs, hx, ⟨hl, hu⟩, hy, _⟩ := hwalk i
        exact ⟨hp, hs, hx, hl, hu, hy⟩)
  exact (fracCoverMass_le V _ hA).trans (hmass.le.trans (le_mul_of_one_le_left (by positivity) hD))

private theorem coverMass_budget_le {H c k Q R : ℝ} (hH : 0 ≤ H) (hk : 0 ≤ k)
    (hR : 0 ≤ R) (hHk : H ≤ c * Real.sqrt k) (hQ : Q ≤ Real.sqrt k * R) :
    k * (H * Q) ≤ c * k ^ 2 * R := by
  have hh : H * Real.sqrt k ≤ c * k := by
    calc
      _ ≤ (c * Real.sqrt k) * Real.sqrt k :=
        mul_le_mul_of_nonneg_right hHk (Real.sqrt_nonneg _)
      _ = c * k := by rw [mul_assoc, ← pow_two, Real.sq_sqrt hk]
  calc
    k * (H * Q) ≤ k * (H * (Real.sqrt k * R)) := by gcongr
    _ = k * ((H * Real.sqrt k) * R) := by rw [mul_assoc H]
    _ ≤ k * ((c * k) * R) := by gcongr
    _ = c * k ^ 2 * R := by ring

private theorem coverMass_height_windows {h H W : ℝ} (hW : 0 < W) :
    ∀ y ∈ coverHeightInterval h (H * W), ∃ i : Fin (⌈H⌉₊ + 1),
      y ∈ coverHeightInterval (h + (i.val : ℝ) * W) W := by
  rintro y ⟨hy₀, hy₁⟩
  let r := ((y : ℝ) - h) / W
  have hr₀ : 0 ≤ r := div_nonneg (sub_nonneg.mpr hy₀) hW.le
  have hr₁ : r ≤ H := (div_le_iff₀ hW).2 (sub_le_iff_le_add'.2 hy₁)
  let j := ⌊r⌋₊
  have hj : (j : ℝ) ≤ r := Nat.floor_le hr₀
  have hj' : r < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hidx : j < ⌈H⌉₊ + 1 := Nat.lt_succ_of_le (Nat.cast_le.mp (hj.trans (hr₁.trans (Nat.le_ceil
    H))))
  refine ⟨⟨j, hidx⟩, ?_⟩
  exact ⟨by linarith only [(le_div_iff₀ hW).1 hj],
    by linarith only [(div_lt_iff₀ hW).1 hj', show ((j : ℝ) + 1) * W = j * W + W by ring]⟩

private theorem coverMass_wide_tail_le (P : Measure (Config 1)) (ℓ : Vertex 1 → ℝ) (a : ℤ) (s : ℕ)
    (h H W L B c : ℝ) (hW : 0 < W) (hB : 0 ≤ B)
    (htail : ∀ u : ℝ, P {ω | ENNReal.ofReal B <
      crossingCoverMassSup ℓ a s (coverHeightInterval u W) L ω} ≤ ENNReal.ofReal (Real.exp (-c))) :
    P {ω | ENNReal.ofReal ((⌈H⌉₊ + 1 : ℕ) * B) <
      crossingCoverMassSup ℓ a s (coverHeightInterval h (H * W)) L ω} ≤
      ENNReal.ofReal (((⌈H⌉₊ + 1 : ℕ) : ℝ) * Real.exp (-c)) := by
  let N := ⌈H⌉₊ + 1
  let J (i : Fin N) := coverHeightInterval (h + (i.val : ℝ) * W) W
  let E (i : Fin N) := {ω | ENNReal.ofReal B < crossingCoverMassSup ℓ a s (J i) L ω}
  calc
    _ ≤ P (⋃ i, E i) := by
      apply measure_mono
      intro ω hω
      by_contra hn
      have hh := crossingCoverMassSup_le_of_windows (Nat.succ_pos _) ℓ ω a s
        (coverHeightInterval h (H * W)) J L B hB (coverMass_height_windows hW)
        (fun i => le_of_not_gt fun hi => hn (mem_iUnion.mpr ⟨i, hi⟩))
      exact (not_lt_of_ge hh) hω
    _ ≤ ∑ i, P (E i) := measure_iUnion_fintype_le P E
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal (Real.exp (-c)) :=
      Finset.sum_le_sum fun i _ => htail (h + (i.val : ℝ) * W)
    _ = _ := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N]

private theorem coverMass_exp_absorb {c : ℝ} {N K : ℕ} (hK : 1 ≤ K) (hc : 0 ≤ c)
    (hNK : (N : ℝ) + 1 ≤ c * K) (n : ℕ) :
    (N : ℝ) * Real.exp (-(c * (((n + 1) * K : ℕ) : ℝ) ^ 2)) ≤ Real.exp (-((n : ℝ) + 1)) := by
  let k := (n + 1) * K
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hk : (1 : ℝ) ≤ k := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero _) (by omega)))
  have h₁ : (N : ℝ) + ((n : ℝ) + 1) ≤ ((N : ℝ) + 1) * ((n : ℝ) + 1) := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr hn)]
  have h₂ : ((N : ℝ) + 1) * ((n : ℝ) + 1) ≤ c * (k : ℝ) := by
    simpa only [k, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm ((n : ℝ) + 1) (K : ℝ),
      mul_assoc]
      using mul_le_mul_of_nonneg_right hNK (zero_le_one.trans hn)
  have h₃ : c * (k : ℝ) ≤ c * (k : ℝ) ^ 2 := by
    gcongr
    exact le_self_pow₀ hk (by decide)
  calc
    _ ≤ Real.exp N * Real.exp (-(c * (k : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (N : ℝ)]) (Real.exp_nonneg
        _)
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [h₁.trans (h₂.trans h₃)]

/-- Moments of crossing cover mass, conditional on the crowd estimate and scale growth. -/
theorem crossing_coverMass_moment_of_useful_of_inputs
    (h_disjoint_crossings_crowd_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∃ k₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s k : ℕ, k₀ ≤ k →
        (k : ℝ) ≤ ε * s → ∀ a : ℤ, ∀ h : ℝ,
        P {ω | ∃ (x y : Fin k → Vertex 1) (π : ∀ i, (latticeGraph 1).Walk (x i) (y i)),
            (∀ i, (π i).IsPath ∧ IsStripWalk a (a + s) (π i) ∧ (x i).1 = a ∧ h ≤ (x i).2 0 ∧
              ((x i).2 0 : ℝ) ≤ h + scaleW μ s t ∧ (y i).1 = a + s) ∧
            Pairwise (fun i j => Disjoint (π i).support.toFinset (π j).support.toFinset) ∧
            ∑ i, reducedCost μ t (deriv (slopeCost μ) t) ω (π i) ≤
              c * k ^ 2 * scaleR μ ((s : ℝ) / k) t} ≤
          ENNReal.ofReal (Real.exp (-(c * k ^ 2))))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (d : ℝ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 1 ≤ s → ∀ a : ℤ, ∀ h H : ℝ, 1 ≤ H →
      Measurable (fun ω => ⨆ V : Finset (Vertex 1), ENNReal.ofReal (fracCoverMass V
        (crossingSupports (tangentLine μ t (deriv (slopeCost μ) t)) ω a s
          {y : ℤ | h ≤ y ∧ (y : ℝ) ≤ h + H * scaleW μ s t} V (H * scaleR μ s t)))) ∧
      ∫⁻ ω, (⨆ V : Finset (Vertex 1), ENNReal.ofReal (fracCoverMass V
        (crossingSupports (tangentLine μ t (deriv (slopeCost μ) t)) ω a s
          {y : ℤ | h ≤ y ∧ (y : ℝ) ≤ h + H * scaleW μ s t} V (H * scaleR μ s t)))) ^ d ∂P ≤
            ENNReal.ofReal (C * (1 + H) ^ (3 * d)) := by
  obtain ⟨c, ε₀, hc, hε₀, k₀, hcrowd⟩ := h_disjoint_crossings_crowd_of_useful F hU P hP μ hμ
  obtain ⟨_, _, hratio⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨D₀, hD₀, hwidth⟩ := posLem_scaleW_le_linear μ
  obtain ⟨C₀, hC₀, hmoment⟩ := coverMass_lintegral_rpow_le_of_exp_tail P (zero_le_one.trans hd)
  let ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ one_pos
  let D := max 1 ((D₀ + 1) / ε)
  have hD : 1 ≤ D := le_max_left _ _
  -- The threshold must exceed the crowd cutoff, dominate the crossing budget,
  -- and absorb the union bound over the height windows.
  let A := (k₀ : ℝ) + 1 + 1 / c ^ 2 + 3 / c
  have hA : 0 < A := by dsimp [A]; positivity
  let T := 2 * D * (A + 1)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨C₀ * T ^ d, by positivity, ?_⟩
  intro t ht s hs a h H hH
  let ℓ := tangentLine μ t (deriv (slopeCost μ) t)
  let W := scaleW μ s t
  let L := H * scaleR μ s t
  let X := crossingCoverMassSup ℓ a s (coverHeightInterval h (H * W)) L
  have hs₁ : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hW : 0 < W := scaleW_pos μ (zero_lt_one.trans_le hs₁) t
  have hX : Measurable X := measurable_crossingCoverMassSup _ _ _ _ _
  have hfin (ω : Config 1) : X ω ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (crossingCoverMassSup_le_width_add_one ℓ a s h (H * W) L (by positivity) ω)
  refine ⟨hX, ?_⟩
  change (∫⁻ ω, X ω ^ d ∂P) ≤ ENNReal.ofReal (C₀ * T ^ d * (1 + H) ^ (3 * d))
  let N := ⌈H⌉₊ + 1
  let K := ⌈A * (1 + H) ^ 2⌉₊
  have hfac : 1 ≤ (1 + H) ^ 2 := by nlinarith only [hH, sq_nonneg H]
  have hKlo : A * (1 + H) ^ 2 ≤ K := Nat.le_ceil _
  have hAK : A ≤ K := (le_mul_of_one_le_right hA.le hfac).trans hKlo
  have hc₂ : 0 ≤ 1 / c ^ 2 := by positivity
  have hc₃ : 0 ≤ 3 / c := by positivity
  have hA₁ : 1 ≤ A := by
    dsimp [A]
    linarith only [Nat.cast_nonneg (α := ℝ) k₀, hc₂, hc₃]
  have hK₁ : 1 ≤ K := Nat.one_le_cast.mp (hA₁.trans hAK)
  have hk₀ : k₀ ≤ K := by
    have h : (k₀ : ℝ) ≤ A := by
      dsimp [A]
      linarith only [hc₂, hc₃]
    exact Nat.cast_le.mp (h.trans hAK)
  have hNhi : (N : ℝ) ≤ H + 2 := by
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hH)]
  have hNK : (N : ℝ) + 1 ≤ c * K := by
    have h₁ : 3 / c ≤ A := by
      dsimp [A]
      linarith only [Nat.cast_nonneg (α := ℝ) k₀, hc₂]
    have h₂ : 3 / c * (1 + H) ^ 2 ≤ (K : ℝ) :=
      (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans hKlo
    have h₃ := mul_le_mul_of_nonneg_left h₂ hc.le
    rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h₃
    nlinarith only [hNhi, h₃, hH, sq_nonneg H]
  have hHK : H ^ 2 ≤ c ^ 2 * K := by
    have h₁ : 1 / c ^ 2 ≤ A := by
      dsimp [A]
      linarith only [Nat.cast_nonneg (α := ℝ) k₀, hc₃]
    have h₂ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h₁ (sq_nonneg (1 + H))).trans hKlo) (sq_nonneg c)
    rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hc.ne'), one_mul] at h₂
    exact (by nlinarith only [hH] : H ^ 2 ≤ (1 + H) ^ 2).trans h₂
  let B := (N : ℝ) * (D * K)
  have hB : 0 < B := by dsimp [B]; positivity
  have htail (n : ℕ) : P {ω | ENNReal.ofReal (B * ((n : ℝ) + 1)) < X ω} ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) + 1))) := by
    let k := (n + 1) * K
    have hKk : K ≤ k := Nat.le_mul_of_pos_left K (Nat.succ_pos n)
    have hk : 1 ≤ k := hK₁.trans hKk
    have hk₁ : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hthreshold : B * ((n : ℝ) + 1) = (N : ℝ) * (D * k) := by
      simp only [B, k, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [hthreshold]
    refine (coverMass_wide_tail_le P ℓ a s h H W L (D * k) (c * (k : ℝ) ^ 2) hW
      (by positivity) (fun u => ?_)).trans
      (ENNReal.ofReal_le_ofReal (coverMass_exp_absorb hK₁ hc.le hNK n))
    by_cases hks : (k : ℝ) ≤ ε * s
    · have hε₁ : ε ≤ 1 := min_le_right _ _
      have hks₁ : (k : ℝ) ≤ s := hks.trans (mul_le_of_le_one_left (by positivity) hε₁)
      have hr : 1 ≤ (s : ℝ) / k := (le_div_iff₀ (zero_lt_one.trans_le hk₁)).2 (by simpa using hks₁)
      have hrs : (s : ℝ) / k ≤ s := div_le_self (by positivity) hk₁
      have hQ := (hratio t ht _ _ hr hrs).2.1
      have he : (s : ℝ) / ((s : ℝ) / k) = k := by
        field_simp [ne_of_gt (zero_lt_one.trans_le hs₁), ne_of_gt (zero_lt_one.trans_le hk₁)]
      rw [he] at hQ
      have hq : 0 < scaleR μ ((s : ℝ) / k) t :=
        (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hr) t).1
      have hHk : H ≤ c * Real.sqrt k := by
        have hh : H ^ 2 ≤ (c * Real.sqrt k) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
          exact hHK.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hKk) (sq_nonneg c))
        exact le_of_not_gt fun hh' => (pow_lt_pow_left₀ hh' (by positivity) (by decide : 2 ≠
          0)).not_ge hh
      have hbudget := coverMass_budget_le (zero_le_one.trans hH) (Nat.cast_nonneg k) hq.le hHk hQ
      exact coverMass_window_tail P μ t s k hs hk a u H c D hD hbudget
        (hcrowd t ht s k (hk₀.trans hKk)
          (hks.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg s))) a u)
    · -- Outside the range of the crowd estimate the starts alone give the bound.
      have hWD : W + 1 ≤ D * k := calc
        W + 1 ≤ (D₀ + 1) * s := by nlinarith only [hwidth t ht s hs₁, hs₁]
        _ ≤ ((D₀ + 1) / ε) * k := by
          calc
            _ = ((D₀ + 1) / ε) * (ε * s) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge hks) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg k)
      have hempty : {ω | ENNReal.ofReal (D * k) <
          crossingCoverMassSup ℓ a s (coverHeightInterval u W) L ω} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω
        exact not_lt_of_ge ((crossingCoverMassSup_le_width_add_one ℓ a s u W L hW.le ω).trans
          (ENNReal.ofReal_le_ofReal hWD))
      rw [hempty, measure_empty]
      exact zero_le
  have hKhi : (K : ℝ) ≤ (A + 1) * (1 + H) ^ 2 := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ A * (1 + H) ^ 2 by positivity)
    linarith only [hh, hfac]
  have hBT : B ≤ T * (1 + H) ^ 3 := by
    calc
      B ≤ (2 * (1 + H)) * (D * ((A + 1) * (1 + H) ^ 2)) := by
        have hN : (N : ℝ) ≤ 2 * (1 + H) := by linarith only [hNhi, hH]
        dsimp only [B]
        gcongr
      _ = _ := by dsimp [T]; ring
  refine (hmoment hX hfin hB htail).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : (1 + H) ^ (3 * d) = ((1 + H) ^ (3 : ℕ)) ^ d := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul (show 0 ≤ 1 + H by positivity) 3 d
  rw [mul_assoc C₀, hpow, ← Real.mul_rpow hT.le (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB.le hBT (zero_le_one.trans hd)) hC₀.le

end FPPCurvature
