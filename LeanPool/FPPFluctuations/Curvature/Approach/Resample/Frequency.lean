/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Independence
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.WeightedTail
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.Generic
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.ShellGeometry

/-! The simultaneous shell-frequency estimate for a common fresh field (pl:4165–4166).
The shells are fixed at the fine location, while the hole may vary arbitrarily with the radius. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem resample_shell_term_exceed {X W : ℝ≥0∞} {Z a χ : ℝ} (hZ : 0 ≤ Z) (hχ : 0 < χ)
    (hX : ENNReal.ofReal Z < X * ENNReal.ofReal (χ ^ (-(a + a))))
    (hW : X * ENNReal.ofReal (χ ^ (-a)) ≤ W) (hfin : W ≠ ⊤) :
    Z * χ ^ a < W.toReal := by
  have hh : 0 < χ ^ a := Real.rpow_pos_of_pos hχ _
  have hn : ENNReal.ofReal (χ ^ a) ≠ 0 := (ENNReal.ofReal_pos.mpr hh).ne'
  have he : ENNReal.ofReal (χ ^ (-(a + a))) =
      ENNReal.ofReal (χ ^ (-a)) * (ENNReal.ofReal (χ ^ a))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hh, ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_neg hχ.le, ← Real.rpow_add hχ, neg_add]
  rw [he, ← mul_assoc, ← div_eq_mul_inv] at hX
  have h := (ENNReal.lt_div_iff_mul_lt (Or.inl hn) (Or.inl ENNReal.ofReal_ne_top)).mp hX
  rw [← ENNReal.ofReal_mul hZ] at h
  exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin).mp (h.trans_le hW)

private theorem resample_shell_length_le {k : ℕ} (hk : 2 ≤ k) :
    ((k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) := by
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hn := one_le_pow₀ (n := 20) hk₁
  rw [Nat.cast_pow]
  calc
    _ ≤ (k : ℝ) ^ 20 := pow_le_pow_right₀ hk₁ (by decide)
    _ ≤ ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1 : ℝ) ≤
        101 / 100)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

/-- A bound for the fraction of atypical shell radii after refilling any family of holes from
one independent field. Empty holes also give the original-field estimate. -/
theorem resample_shell_frequency (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (c₁ uStar ε Cε a C c κ lam₁ lam₂ δ D : ℝ)
    (ha : 0 < a) (hC : 0 < C) (hc : 0 < c) (hκ : 0 < κ)
    (hl₁ : 0 < lam₁) (hl₁₂ : lam₁ < lam₂) (hl₂ : lam₂ < 1 / 20) (hδ : 0 < δ) (hD : 0 < D)
    (k₀ : ℕ)
    (hinterval : ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i j : ℤ, i < j →
      ((j - i) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀ h : ℝ,
      (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ l : ℤ, i ≤ l ∧ l < j ∧ InLayer (k ^ 19) l e) →
          ω e = ω' e) →
        intervalZ μ t h (k ^ 19) i j c₁ uStar ε Cε ω =
          intervalZ μ t h (k ^ 19) i j c₁ uStar ε Cε ω') ∧
      ∀ s : ℝ, 0 ≤ s →
        (Measure.infinitePi fun _ : Edge 1 => F)
          {ω | ENNReal.ofReal s < intervalZ μ t h (k ^ 19) i j c₁ uStar ε Cε ω} ≤
          ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) :
    ∃ Z C' : ℝ, 1 ≤ Z ∧ 0 < C' ∧ ∃ k₁ : ℕ, ∀ k ≥ k₁, ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ (i : ℤ) (h : ℝ) (H : ℕ → Set (Edge 1)),
        let P := Measure.infinitePi fun _ : Edge 1 => F
        let R := radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂
        P.prod P {q : Config 1 × Config 1 |
          δ * (R.card : ℝ) < ((R.filter fun j =>
            ENNReal.ofReal Z < shellZ μ t h (k ^ 19) (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
              c₁ uStar ε Cε (a + a) i ((2 : ℝ) ^ j * (k ^ 19))
              (refill (H j) q.1 q.2)).card : ℝ)} ≤
          ENNReal.ofReal (C' * ((k ^ 20 : ℕ) : ℝ) ^ (-D)) := by
  classical
  obtain ⟨Ct, hCt, htail⟩ := resample_weighted_max_tail (Ω := Config 1 × Config 1)
    C c κ a hC hc hκ ha
  obtain ⟨a', ha', k₂, hk₂⟩ := freq_radiiExps_card_ge lam₁ lam₂ hl₁ hl₁₂ hl₂
  have hA : 0 < 12 / Real.log 2 := div_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨Z, C', hZ, hC', hfreq⟩ := measure_frac_exceed_le (Ω := Config 1 × Config 1)
    Ct (c / 2) κ a (12 / Real.log 2) a' hCt (by positivity) hκ ha hA ha' δ D hδ hD
  refine ⟨Z, C', hZ, hC', max 2 (max k₀ k₂), ?_⟩
  intro k hk t ht i h H
  dsimp only
  let P := Measure.infinitePi fun _ : Edge 1 => F
  let Q := P.prod P
  let n : ℕ := k ^ 20
  let L : ℕ := k ^ 19
  let N := 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)
  let R := radiiExps n L lam₁ lam₂
  let S := shellIntervals (shellCount L N)
  have hk' : 2 ≤ k := (le_max_left _ _).trans hk
  have hkn : 1 ≤ k := by omega
  have hL : 1 ≤ L := one_le_pow₀ hkn
  have hn : 2 ≤ n := hk'.trans (le_self_pow₀ hkn (by decide))
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (Nat.succ_le_iff.mp hL)
  have hlength (I : S) := freq_shellIntervals_length (resample_shell_length_le hk') I.property
  let hI (I : S) : ℝ := ((I.val.2 : ℝ) - I.val.1) * L
  have hpos (I : S) : 0 < hI I := mul_pos (sub_pos.mpr (by exact_mod_cast (hlength I).1)) hLpos
  let X (I : S) := intervalZ μ t h L (i + I.val.1) (i + I.val.2) c₁ uStar ε Cε
  let E (I : S) := {e : Edge 1 | ∃ l : ℤ, i + I.val.1 ≤ l ∧ l < i + I.val.2 ∧ InLayer L l e}
  have hX (I : S) :
      (∀ x y : Config 1, (∀ e ∈ E I, x e = y e) → X I x = X I y) ∧
        ∀ s : ℝ, 0 ≤ s → P {x | ENNReal.ofReal s < X I x} ≤
          ENNReal.ofReal (C * Real.exp (-c * s ^ κ)) := by
    have hN : 0 ≤ N := by positivity
    have hh := (hlength I).2.trans (le_mul_of_one_le_left hN (by norm_num : (1 : ℝ) ≤ 2))
    have hlen : ((↑(i + I.val.2) : ℝ) - ↑(i + I.val.1)) * (k : ℝ) ^ 19 ≤
        2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) := by
      simpa only [Int.cast_add, add_sub_add_left_eq_sub, Nat.cast_pow] using hh
    exact hinterval k ((le_max_left _ _).trans ((le_max_right _ _).trans hk)) t ht (i + I.val.1) (i
    + I.val.2)
      (by have := (hlength I).1; omega) hlen h
  have hdisj : ∀ I J e, e ∈ E I → e ∈ E J → I = J := by
    rintro I J e ⟨l, hl, hl', he⟩ ⟨l', hm, hm', he'⟩
    by_contra hn
    have hne : I.val ≠ J.val := fun h => hn (Subtype.ext h)
    have hll : l = l' := he.2.symm.trans he'.2
    rcases freq_shellIntervals_disjoint I.property J.property hne with hh | hh <;> omega
  let Y (j : ℕ) (q : Config 1 × Config 1) := refill (H j) q.1 q.2
  have hY (j : ℕ) : MeasurePreserving (Y j) Q P := measurePreserving_refill _ _
  let W (I : S) (q : Config 1 × Config 1) := R.sup fun j =>
    X I (Y j q) * ENNReal.ofReal (chiRatio (hI I) ((2 : ℝ) ^ j * L) ^ (-a))
  have hW (I : S) : Measurable (W I) := by
    simp only [W, Finset.sup_eq_iSup]
    exact Measurable.iSup fun j => Measurable.iSup fun _ =>
      ((measurable_intervalZ ..).comp (hY j).measurable).mul_const _
  let V (I : S) (q : Config 1 × Config 1) := (W I q).toReal
  have hV (I : S) : Measurable (V I) := (hW I).ennreal_toReal
  have hInd : iIndepFun V Q := by
    apply resample_iIndepFun_of_disjoint_coordinates _ E hdisj V hV
    intro I q q' hq
    unfold V W
    congr 1
    refine Finset.sup_congr rfl fun j _ => ?_
    congr 1
    apply (hX I).1
    intro e he
    by_cases hj : e ∈ H j
    · simpa only [Y, refill_apply_of_mem _ _ hj] using (hq e he).2
    · simpa only [Y, refill_apply_of_notMem _ _ hj] using (hq e he).1
  have hWt (I : S) (s : ℝ) (hs : 0 ≤ s) :
      Q {q | ENNReal.ofReal s < W I q} ≤ ENNReal.ofReal (Ct * Real.exp (-(c / 2) * s ^ κ)) := by
    obtain ⟨m, hm⟩ := resample_shell_length_dyadic I.property
    have hh : hI I = (2 : ℝ) ^ m * L := by dsimp only [hI]; rw [hm]
    dsimp only [W]
    rw [hh]
    refine htail Q L hLpos m R (fun j q => X I (Y j q)) (fun j _ z hz => ?_) s hs
    have hm : MeasurableSet {x | ENNReal.ofReal z < X I x} :=
      measurableSet_lt measurable_const (measurable_intervalZ ..)
    exact ((hY j).measure_preimage hm.nullMeasurableSet).trans_le ((hX I).2 z hz)
  have htV (I : S) (_h : I ∈ (Finset.univ : Finset S)) (s : ℝ) (hs : 0 ≤ s) :
      Q {q | s < V I q} ≤ ENNReal.ofReal (Ct * Real.exp (-(c / 2) * s ^ κ)) := by
    refine (measure_mono (fun q hq => ?_)).trans (hWt I s hs)
    have hf : W I q ≠ ⊤ := by
      intro ht
      change s < (W I q).toReal at hq
      rw [ht, ENNReal.toReal_top] at hq
      exact (not_lt_of_ge hs) hq
    exact (ENNReal.ofReal_lt_iff_lt_toReal hs hf).mpr hq
  have hfin : ∀ᵐ q ∂Q, ∀ I, W I q ≠ ⊤ :=
    ae_all_iff.mpr fun I => resample_ae_ne_top_of_tail Q (by positivity) hκ (W I) (hWt I)
  have hcard : ((Finset.univ : Finset S).card : ℝ) ≤ (12 / Real.log 2) * Real.log n := by
    simpa only [Finset.card_univ, Fintype.card_coe] using freq_shellIntervals_card_le hk'
  have hbound := hfreq n hn L hL Finset.univ hI R hcard
    (hk₂ k ((le_max_right _ _).trans ((le_max_right _ _).trans hk))) (fun I _ => hpos I)
    Q V hV hInd htV
  refine (measure_mono_ae ?_).trans hbound
  filter_upwards [hfin] with q hq
  intro hbad
  refine hbad.trans_le (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro j hj
  obtain ⟨hjR, hjZ⟩ := Finset.mem_filter.mp hj
  have hZ' : ENNReal.ofReal Z < shellZ μ t h L N c₁ uStar ε Cε (a + a) i
      ((2 : ℝ) ^ j * L) (Y j q) := by
    simpa only [L, Nat.cast_pow] using hjZ
  rw [shellZ, Finset.lt_sup_iff] at hZ'
  obtain ⟨I, hIS, hIt⟩ := hZ'
  let J : S := ⟨I, hIS⟩
  have hχ : 0 < chiRatio (hI J) ((2 : ℝ) ^ j * L) :=
    (div_pos (hpos J) (mul_pos (by positivity) hLpos)).trans_le (le_max_left _ _)
  have hle : X J (Y j q) *
      ENNReal.ofReal (chiRatio (hI J) ((2 : ℝ) ^ j * L) ^ (-a)) ≤ W J q :=
    Finset.le_sup (f := fun j => X J (Y j q) *
      ENNReal.ofReal (chiRatio (hI J) ((2 : ℝ) ^ j * L) ^ (-a))) hjR
  exact Finset.mem_filter.mpr ⟨hjR, J, Finset.mem_univ _, resample_shell_term_exceed
    (zero_le_one.trans hZ) hχ hIt hle (hq J)⟩

end FPPCurvature
