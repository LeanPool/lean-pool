/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.ScaleR
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry

/-! The per-pair cost of imposing layer cuts (pl:3582–3587). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem one_single_layer_path {L : ℕ} (hL : 2 ≤ L) (i y w : ℤ) :
    ∃ p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L (i + 1) w),
      IsLayeredWalk L i (i + 1) p ∧ (p.length : ℝ) ≤ 2 * L + |((w - y : ℤ) : ℝ)| := by
  have hLZ : 2 ≤ (L : ℤ) := by exact_mod_cast hL
  have hLR : 2 ≤ (L : ℝ) := by exact_mod_cast hL
  have hw : (i + 1) * (L : ℤ) = i * L + L := by ring
  obtain ⟨p, hp, _, hlen⟩ :=
    exists_isStripWalk_isPath_length_le
      (u := cutSite L i y) (v := cutSite L (i + 1) w)
      (show i * (L : ℤ) + 2 ≤ (i + 1) * L by omega)
      ⟨le_rfl, by change i * (L : ℤ) ≤ (i + 1) * L; omega⟩
      ⟨by change i * (L : ℤ) ≤ (i + 1) * L; omega, le_rfl⟩
  have hn : (l1Norm (cutSite L (i + 1) w - cutSite L i y) : ℝ) =
      L + |((w - y : ℤ) : ℝ)| := by
    have hz : (l1Norm (cutSite L (i + 1) w - cutSite L i y) : ℤ) = L + |w - y| := by
      simp only [l1Norm, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Nat.cast_add,
        Int.natCast_natAbs, Fin.sum_univ_one, hw, add_sub_cancel_left, abs_of_nonneg (show (0 : ℤ)
          ≤ L by omega)]
    exact_mod_cast hz
  have hpR : (p.length : ℝ) ≤ (l1Norm (cutSite L (i + 1) w - cutSite L i y) : ℝ) + 2 := by
    exact_mod_cast hlen
  refine ⟨p, (isLayeredWalk_iff_isStripWalk (by omega) i p).mpr hp, ?_⟩
  rw [hn] at hpR
  linarith only [hpR, hLR]

private theorem one_layered_walk_nat {L : ℕ} (hL : 2 ≤ L) (i y w : ℤ) (m : ℕ)
    (hm : 0 < m) :
    ∃ p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L (i + m) w),
      IsLayeredWalk L i (i + m) p ∧ (p.length : ℝ) ≤ 2 * m * L + |((w - y : ℤ) : ℝ)| := by
  induction m generalizing w with
  | zero => omega
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc]
    obtain ⟨q, hq, hql⟩ := one_single_layer_path hL (i + m) y w
    by_cases hm' : 0 < m
    · obtain ⟨p, hp, hpl⟩ := ih y hm'
      refine ⟨p.append q, hp.append (by omega) (by omega) hq, ?_⟩
      simp only [Walk.length_append, Nat.cast_add, Nat.cast_succ]
      simp only [sub_self, Int.cast_zero, abs_zero, add_zero] at hpl
      linarith only [hpl, hql]
    · have he : m = 0 := by omega
      subst m
      simp only [Nat.cast_zero, Int.ofNat_zero, add_zero, zero_add, Nat.cast_succ, mul_one]
      rw [show i + 0 + 1 = i + 1 by omega]
      exact one_single_layer_path hL i y w

private theorem one_layered_path {L : ℕ} (hL : 2 ≤ L) {i j : ℤ} (hij : i < j) (y w : ℤ) :
    ∃ p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w),
      IsLayeredWalk L i j p ∧ p.IsPath ∧
        (p.length : ℝ) ≤ 2 * (j - i : ℤ) * L + |((w - y : ℤ) : ℝ)| := by
  let m := (j - i).toNat
  have hm : (m : ℤ) = j - i := Int.toNat_of_nonneg (by omega)
  have hj : i + (m : ℤ) = j := by omega
  have hmR : (m : ℝ) = ((j - i : ℤ) : ℝ) := by exact_mod_cast hm
  have hwalk := one_layered_walk_nat hL i y w m (by omega)
  rw [hj, hmR] at hwalk
  obtain ⟨p, hp, hlen'⟩ := hwalk
  have hsub := p.darts_bypass_sublist_darts
  exact ⟨p.bypass, ⟨fun d hd => hp.1 d (hsub.subset hd), hp.2.sublist (hsub.map _)⟩,
    p.bypass_isPath, (Nat.cast_le.mpr p.length_bypass_le_length).trans hlen'⟩

/-- (CG-ONE) **l:price** (pl:3582–3587) conditional on the published cut repair and scale growth
estimates.
-/
theorem layeredTime_sub_passageTime_tail_of_inputs
    (h_layeredTime_sub_passageTime_le_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A : ℝ) (_hA : 1 ≤ A),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
        ∀ i j : ℤ, i < j →
        ((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19 ≤ A * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        ∀ y w : ℤ, |((w - y : ℤ) : ℝ)| ≤ 2 * (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) →
          (∀ ω, layeredTime (k ^ 19) i j ω y w < ⊤) ∧
          (∀ ω, ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) ≤
            layeredTime (k ^ 19) i j ω y w) ∧
          P {ω | ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) +
                ENNReal.ofReal (C * ((j - i : ℤ) : ℝ) * ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ)) <
              layeredTime (k ^ 19) i j ω y w} ≤
            ENNReal.ofReal (C * Real.exp (-(c * ((k : ℝ) ^ 20) ^ θ))))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C c ω₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ω₀ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ i j : ℤ, i < j → (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) ≤ 16 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100
        : ℝ)) →
      ∀ y w : ℤ, |((w - y : ℤ) : ℝ) - t * (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19)| ≤
          (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) / 4 →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | ENNReal.ofReal ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ) +
            v * scaleR μ (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) t) <
          layeredTime (k ^ 19) i j ω y w} ≤
        ENNReal.ofReal (C * Real.exp (-(c * ((k : ℝ) ^ 20 + v) ^ ω₀))) := by
  obtain ⟨c, C, θ, hc, hC, hθ, k₁, hk₁, hrepair⟩ :=
    h_layeredTime_sub_passageTime_le_of_useful F hU P hP μ hμ 16 (by norm_num)
  obtain ⟨g, hg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨D, d, hD, hd, hpath⟩ := measure_walkCost_gt_le F hU.exp_moment
  let K := max (64 * C / g) (max (512 * D / g) (2 / g))
  refine ⟨max C D, min (c / 2) (d / 2), min θ 1, hC.trans_le (le_max_left ..),
    lt_min (by positivity) (by positivity), lt_min hθ zero_lt_one, max k₁ ⌈K⌉₊, ?_⟩
  intro k hk t ht i j hij hs y w hyw v hv
  have hk₁' : k₁ ≤ k := (le_max_left ..).trans hk
  have hk₂ : 2 ≤ k := hk₁.trans hk₁'
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk₂
  have hkR₁ : (1 : ℝ) ≤ k := by linarith only [hkR]
  have hkK : K ≤ k :=
    Nat.le_ceil K |>.trans (Nat.cast_le.mpr ((le_max_right k₁ ⌈K⌉₊).trans hk))
  have hgk₁ : 64 * C ≤ g * k := by
    rw [mul_comm g (k : ℝ)]
    exact (div_le_iff₀ hg).mp ((le_max_left .. : 64 * C / g ≤ K).trans hkK)
  have hgk₂ : 512 * D ≤ g * k := by
    rw [mul_comm g (k : ℝ)]
    exact (div_le_iff₀ hg).mp (((le_max_left ..).trans (le_max_right ..) : 512 * D / g ≤
      K).trans hkK)
  have hgk₃ : 2 ≤ g * k := by
    rw [mul_comm g (k : ℝ)]
    exact (div_le_iff₀ hg).mp (((le_max_right ..).trans (le_max_right ..) : 2 / g ≤ K).trans hkK)
  let n : ℝ := (k : ℝ) ^ 20
  let s : ℝ := ((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19
  let Q := scaleR μ s t
  change s ≤ _ at hs
  change |((w - y : ℤ) : ℝ) - t * s| ≤ s / 4 at hyw
  have hdiff : 1 ≤ ((j - i : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ j - i by omega)
  have hL : (1 : ℝ) ≤ (k : ℝ) ^ 19 := one_le_pow₀ hkR₁
  have hLs : (k : ℝ) ^ 19 ≤ s := le_mul_of_one_le_left (by positivity) hdiff
  have hs₁ := hL.trans hLs
  have hn : 1 ≤ n := one_le_pow₀ hkR₁
  have hQ : g * (k : ℝ) ^ 4 ≤ Q := by
    have hfour : (k : ℝ) ^ 4 ≤ ((k : ℝ) ^ 19) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast_mul (by positivity) 19, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hkR₁ (by norm_num)
    calc
      _ ≤ g * ((k : ℝ) ^ 19) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hfour hg.le
      _ ≤ g * s ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hLs (by norm_num)) hg.le
      _ ≤ Q := (hgrowth t ht s s hs₁ le_rfl).2.2
  have hQ₀ : 0 ≤ Q := (by positivity : 0 ≤ g * (k : ℝ) ^ 4).trans hQ
  have hsBig : s ≤ 64 * (k : ℝ) ^ 21 := by
    refine hs.trans ?_
    have hpow : ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) ≤ (k : ℝ) ^ 21 := by
      rw [← Real.rpow_natCast_mul (by positivity) 20, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hkR₁ (by norm_num)
    linarith only [hpow]
  have habs : |((w - y : ℤ) : ℝ)| ≤ 2 * s := by
    have htri := abs_add_le (((w - y : ℤ) : ℝ) - t * s) (t * s)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (zero_le_one.trans hs₁)] at htri
    have ht' := mul_le_mul_of_nonneg_right ht (zero_le_one.trans hs₁)
    linarith only [htri, ht', hyw, hs₁]
  let T (ω : Config 1) := (passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0)
  change P {ω | ENNReal.ofReal ((T ω : ℝ) + v * Q) < layeredTime (k ^ 19) i j ω y w} ≤ _
  by_cases hvn : v ≤ n
  · have hδ : C * ((j - i : ℤ) : ℝ) * ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ) ≤ v * Q := by
      have hA : ((j - i : ℤ) : ℝ) ≤ 64 * (k : ℝ) ^ 2 := by
        refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < (k : ℝ) ^ 19 by positivity)
        rw [mul_assoc, ← pow_add]
        exact hsBig
      have hB : ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ) ≤ k := by
        calc
          _ = (k : ℝ) ^ ((19 : ℝ) * (1 / 64)) := (Real.rpow_natCast_mul (by positivity) 19 _).symm
          _ ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hkR₁ (by norm_num)
          _ = k := Real.rpow_one _
      calc
        _ ≤ C * (64 * (k : ℝ) ^ 2) * k :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hC.le) hB (by positivity) (by positivity)
        _ = (64 * C) * (k : ℝ) ^ 3 := by ring
        _ ≤ (g * k) * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hgk₁ (by positivity)
        _ = g * (k : ℝ) ^ 4 := by ring
        _ ≤ Q := hQ
        _ ≤ v * Q := le_mul_of_one_le_left hQ₀ hv
    have hpow : (n + v) ^ min θ 1 ≤ 2 * n ^ θ := by
      calc
        _ ≤ (2 * n) ^ min θ 1 :=
          Real.rpow_le_rpow (by positivity) (by linarith only [hvn]) (le_min hθ.le zero_le_one)
        _ = 2 ^ min θ 1 * n ^ min θ 1 := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ _ := mul_le_mul
          (by
            have hh := Real.rpow_le_rpow_of_exponent_le
              (show (1 : ℝ) ≤ 2 by norm_num) (min_le_right θ 1)
            rwa [Real.rpow_one] at hh)
          (Real.rpow_le_rpow_of_exponent_le hn (min_le_left θ 1)) (by positivity) (by norm_num)
    refine (measure_mono ?_).trans ((hrepair k hk₁' i j hij hs y w habs).2.2.trans ?_)
    · intro ω hω
      change ENNReal.ofReal ((T ω : ℝ) + v * Q) < _ at hω
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_coe_nnreal] at hω
      exact lt_of_le_of_lt (add_le_add_right (ENNReal.ofReal_le_ofReal hδ) _) hω
    · apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul (le_max_left ..) (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_right (min_le_left (c / 2) (d / 2))
        (show 0 ≤ (n + v) ^ min θ 1 by positivity)
      linarith only [this, mul_le_mul_of_nonneg_left hpow (show 0 ≤ c / 2 by positivity)]
  · have hlarge := lt_of_not_ge hvn
    have hkL : 2 ≤ k ^ (19 : ℕ) := hk₂.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ (one_le_two.trans hk₂) (show 1 ≤
        (19 : ℕ) by decide))
    obtain ⟨p, hp, hpPath, hpLen⟩ := one_layered_path hkL hij y w
    have hpL : (p.length : ℝ) ≤ 4 * s := by
      rw [Nat.cast_pow] at hpLen
      change _ ≤ 2 * _ * _ + _ at hpLen
      have hh : 2 * ((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19 = 2 * s := by dsimp [s]; ring
      rw [hh] at hpLen
      linarith only [hpLen, habs]
    have hmean : 2 * (D * p.length) ≤ v * Q := by
      calc
        _ ≤ 2 * (D * (4 * s)) := by gcongr
        _ ≤ 2 * (D * (4 * (64 * (k : ℝ) ^ 21))) := by gcongr
        _ = (512 * D) * (k : ℝ) ^ 21 := by ring
        _ ≤ (g * k) * (k : ℝ) ^ 21 := mul_le_mul_of_nonneg_right hgk₂ (by positivity)
        _ = g * (k : ℝ) ^ 22 := by ring
        _ ≤ g * (k : ℝ) ^ 24 := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hkR₁ (by decide)) hg.le
        _ = n * (g * (k : ℝ) ^ 4) := by dsimp [n]; ring
        _ ≤ v * Q := mul_le_mul hlarge.le hQ (by positivity) (by positivity)
    have hQ₂ : 2 ≤ Q := hgk₃.trans ((mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using pow_le_pow_right₀ hkR₁ (show 1 ≤ (4 : ℕ) by decide))
        hg.le).trans hQ)
    have hvQ : 2 * v ≤ v * Q := by rw [mul_comm 2 v]; exact mul_le_mul_of_nonneg_left hQ₂ (by
      positivity)
    let u := v * Q - D * p.length
    have huv : v ≤ u := by dsimp [u]; linarith only [hmean, hvQ]
    have hpow : (n + v) ^ min θ 1 ≤ 2 * v := by
      calc
        _ ≤ (n + v) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hn, hv])
          (min_le_right ..)
        _ ≤ _ := by rw [Real.rpow_one]; linarith only [hlarge]
    refine (measure_mono ?_).trans ((hpath P hP p hpPath.isTrail u
      (zero_le_one.trans (hv.trans huv))).trans ?_)
    · intro ω hω
      change ENNReal.ofReal ((T ω : ℝ) + v * Q) < _ at hω
      have hw := hω.trans_le (layeredTime_le_walkCost ω hp)
      rw [← ENNReal.ofReal_coe_nnreal] at hw
      have hw' := (ENNReal.ofReal_lt_ofReal_iff'.mp hw).1
      change D * p.length + u < _
      have hT : 0 ≤ (T ω : ℝ) := by positivity
      dsimp [u]
      linarith only [hw', hT]
    · apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul (le_max_right ..) (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
      have hfirst := mul_le_mul_of_nonneg_right (min_le_right (c / 2) (d / 2))
        (show 0 ≤ (n + v) ^ min θ 1 by positivity)
      have hsecond := mul_le_mul_of_nonneg_left hpow (show 0 ≤ d / 2 by positivity)
      have hthird := mul_le_mul_of_nonneg_left huv hd.le
      have hlen : 0 ≤ d * p.length := by positivity
      linarith only [hfirst, hsecond, hthird, hlen]

end FPPCurvature
