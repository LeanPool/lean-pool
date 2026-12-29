/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.PowContact.Axis
public import LeanPool.FPPFluctuations.Lattice.CorRate
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import LeanPool.FPPFluctuations.Lattice.CorContact.Preliminary
import LeanPool.FPPFluctuations.Lattice.CorSavings
import LeanPool.FPPFluctuations.Lattice.PowContact.Parameters
import LeanPool.FPPFluctuations.Lattice.PowMajorant.Uniform
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.IntermediateValue
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPFluctuations.Lattice.StrictCmp
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! The first contact estimate of power.tex, lines 151–199, from the parameterized
corridor recurrence of corridors.tex, lines 459–521. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance

private theorem powContact_rate_witness {r : ℝ → EReal} {m q u v : ℝ}
    (hu : 0 < u) (hum : u < m / 2) (hm : 0 < m)
    (hv : 0 < v) (hvq : v ≤ q * u ^ 2)
    (hfin : ∀ t < m, 0 ≤ r t ∧ r t < ⊤)
    (hcont : ContinuousOn (fun t => (r t).toReal) (Iio m))
    (hzero : r 0 = 0)
    (hquad : ∀ t ∈ Icc 0 (m / 2), q * t ^ 2 ≤ (r t).toReal) :
    ∃ t ∈ Ioo 0 m, t ≤ u ∧ r t = (v : EReal) := by
  have hsub : Icc 0 u ⊆ Iio m := fun t ht => ht.2.trans_lt (hum.trans (by linarith only [hm]))
  have hmem : v ∈ Icc (r 0).toReal (r u).toReal := by
    refine ⟨?_, hvq.trans (hquad u ⟨hu.le, hum.le⟩)⟩
    rw [hzero, EReal.toReal_zero]
    exact hv.le
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hu.le (hcont.mono hsub) hmem
  have htpos : 0 < t := by
    rcases lt_or_eq_of_le ht.1 with h | h
    · exact h
    · change (r t).toReal = v at he
      rw [← h, hzero, EReal.toReal_zero] at he
      exact (hv.ne he).elim
  have htm := hsub ht
  have ⟨hn, hf⟩ := hfin t htm
  refine ⟨t, ⟨htpos, htm⟩, ht.2, ?_⟩
  rw [← he, EReal.coe_toReal hf.ne ((EReal.bot_lt_coe 0).trans_le hn).ne']

private theorem powContact_tsum_dyadic (j : ℕ) (g : ℕ → ℝ≥0∞) :
    (∑' i : ℕ, g (j + i)) = ∑' i : ℕ, if 2 ^ j ≤ (2 : ℕ) ^ i then g i else 0 := by
  classical
  let e : ℕ ≃ {i : ℕ // j ≤ i} :=
    { toFun := fun i => ⟨j + i, Nat.le_add_right j i⟩
      invFun := fun i => i.val - j
      left_inv := fun i => by change j + i - j = i; omega
      right_inv := fun i => Subtype.ext (by
        change j + (i.val - j) = i.val
        exact Nat.add_sub_of_le i.property) }
  calc
    _ = ∑' i : {i : ℕ // j ≤ i}, g i := e.tsum_eq _
    _ = _ := by
      change (∑' i : (Set.Ici j : Set ℕ), g i) = _
      rw [tsum_subtype]
      refine tsum_congr fun i => ?_
      have hi := (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).le_iff_le
        (a := j) (b := i)
      simp only [Set.indicator, Set.mem_Ici, hi]

private theorem powContact_marked_le {B C t r : ℝ}
    (hC : 0 ≤ C) (hB : 9 ≤ B) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hR : r ≤ 2 * Real.exp t) (hlarge : 64 * C ≤ Real.exp t) :
    C * r ^ 6 * Real.exp ((6 / 5 : ℝ) * t) ≤ Real.exp (B * t) := by
  calc
    _ ≤ C * (2 * Real.exp t) ^ 6 * Real.exp ((6 / 5 : ℝ) * t) := by gcongr
    _ = (64 * C) * Real.exp (6 * t) * Real.exp ((6 / 5 : ℝ) * t) := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      norm_num
      ring
    _ ≤ Real.exp t * Real.exp (6 * t) * Real.exp ((6 / 5 : ℝ) * t) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hB) ht, ht]

private theorem powContact_widen (J : ℝ → ℝ≥0∞) (hmono : Monotone J)
    {C B c r u v : ℝ} (hC : 0 ≤ C) (hCB : C ≤ B) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hu : 0 < u) (huv : u ≤ v) :
    ENNReal.ofReal (C * Real.exp (-(c * r / u))) *
      (ENNReal.ofReal (r ^ 3) + J (C * r)) ≤
    ENNReal.ofReal (B * Real.exp (-(c * r / v))) *
      (ENNReal.ofReal (r ^ 3) + J (B * r)) := by
  apply mul_le_mul'
  · apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul hCB (Real.exp_le_exp.mpr (neg_le_neg
      (div_le_div_of_nonneg_left (mul_nonneg hc hr) hu huv))) (Real.exp_nonneg _) (hC.trans hCB)
  · exact add_le_add_right (hmono (mul_le_mul_of_nonneg_right hCB hr)) _

/-- The uniform first contact estimate, conditional on the published corridor recurrence. -/
theorem pow_first_contact_of_atom_lt_half_of_inputs
    (h_corContactMass_le_recurrence_of_rate_witness :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
      (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
      F {0} < ENNReal.ofReal (bondCriticalProb 1) →
      (∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
          ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) →
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ (μ : PtNorm 1), IsTimeConstant P μ →
      ∀ (κ : ℝ), 0 < κ →
      ∃ aMax C c D M : ℝ, 0 < aMax ∧ 2 ≤ C ∧ 0 < c ∧ 1 ≤ D ∧ 1 ≤ M ∧
        ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
        ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
          corOrderedOffers S T G H (corVertical μ k - κ) →
          (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
          ∀ (b L h : ℝ) (j : ℕ), 0 < b → b ≤ 1 → 2 ≤ L → C * (L / b) ^ D ≤ h →
            let R : ℕ := 2 ^ j
            let ℓ := ⌈L * h⌉₊
            C * ℓ ≤ (R : ℝ) →
            (∀ z : {z : Vertex 1 // z ≠ 0}, corRadius k z.val = ℓ →
              ∃ a ∈ Ioo 0 aMax,
                corRate P μ k z a = ((b * h / ℓ : ℝ) : EReal) ∧
                ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ a →
                  corRate P μ k z t ≤ corRate P μ k z s +
                    ((b / (100 * M) * (t - s) : ℝ) : EReal)) →
            corContactMass P k N S T G H f h ≤
              ENNReal.ofReal (C * (R : ℝ) ^ 6 * Real.exp ((6 / 5 : ℝ) * b * h)) +
              ENNReal.ofReal (C * Real.exp (-(c * R / L ^ D))) *
                ((R : ℝ≥0∞) ^ 3 + corContactMass P k N S T G H f (C * R)) +
              ∑' i : ℕ, ENNReal.ofReal (C * Real.exp (-(c * (2 : ℝ) ^ (j + i)))) *
                (((2 : ℝ≥0∞) ^ (j + i)) ^ 3 +
                  corContactMass P k N S T G H f (C * (2 : ℝ) ^ (j + i))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
        corOrderedOffers S T G H (corVertical μ k - κ) →
        (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
        ∀ h : ℝ, 1 ≤ h →
          corContactMass P k N S T G H f h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a))) := by
  classical
  obtain ⟨m₁, C, c, D, M, hm₁, hC, hc, hD, hM, hrec⟩ :=
    h_corContactMass_le_recurrence_of_rate_witness F hexp
      (zero_atom_lt_bondCriticalProb_of_minWeight hatom) (exists_gap_of_atom_lt_half F hatom) P hP
      μ hμ κ hκ
  obtain ⟨m₀, q, hm₀, hq, hprops⟩ := corRate_properties F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) (exists_gap_of_atom_lt_half F hatom) P hP μ
    hμ
  obtain ⟨A, d₀, hA, hd₀, hsec⟩ := corRate_small_secants F hexp hatom P hP μ hμ
  let a := 1 / (4 * (A + 2))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a < 1 := by
    dsimp [a]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have haA : a * A < 1 / 4 := by
    dsimp [a]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let b (h : ℝ) := Real.log (2 + h) ^ (-a)
  -- Here a * (A + 2) = 1 / 4, so L = exp(b ^ (-(A + 2))) at positive heights.
  let L (h : ℝ) := Real.exp (Real.log (2 + h) ^ (1 / 4 : ℝ))
  let j (h : ℝ) := powContactIndex (b h * h)
  let R (h : ℝ) : ℕ := 2 ^ j h
  let B := max 9 (max C D)
  have hB₉ : 9 ≤ B := le_max_left _ _
  have hB : 1 ≤ B := (by norm_num : (1 : ℝ) ≤ 9).trans hB₉
  have hCB : C ≤ B := (le_max_left C D).trans (le_max_right _ _)
  have hDB : D ≤ B := (le_max_right C D).trans (le_max_right _ _)
  have hC₀ : 0 < C := (by norm_num : (0 : ℝ) < 2).trans_le hC
  have hsize : ∀ᶠ h : ℝ in atTop, 1 ≤ L h ∧ powDyadic (R h) ∧
      b h = Real.log (2 + h) ^ (-a) ∧ Real.exp (b h * h) ≤ (R h : ℝ) ∧
        (R h : ℝ) < 2 * Real.exp (b h * h) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh
    have hlog := powContact_log_pos hh
    have hrad := powContact_index_spec (t := b h * h)
      (mul_nonneg (Real.rpow_nonneg hlog.le _) hh)
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow] at hrad
    exact ⟨Real.one_le_exp (Real.rpow_nonneg hlog.le _), ⟨j h, rfl⟩, rfl, hrad⟩
  have hsep := powContact_tendsto_separation ha (by norm_num : (1 / 4 : ℝ) < 1) hB R
    (hsize.mono fun _ hx => hx.2.2.2.1)
  have hcorr := powContact_eventually_corridor (C := C) ha
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hC₀ (zero_le_one.trans hD)
  have hwin := powContact_eventually_secant_window ha hA haA hM hd₀
    (lt_min hm₀ hm₁) hq
  have hlarge := (Real.tendsto_exp_atTop.comp (powContact_budget_tendsto a)).eventually_ge_atTop
    (64 * C)
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 (hsize.and (hcorr.and (hwin.and hlarge)))
  obtain ⟨H₁, hmajor⟩ := pow_contact_majorant_uniform a B c ha hB hc b L R hsize hsep H₀
  let Htop := max 1 H₁
  let K := max (B + 2) (max 2 (2 * Real.exp ((B + 2) * Htop / Real.log (2 + Htop) ^ a)))
  have hBK : B + 2 ≤ K := le_max_left _ _
  have hK₂ : 2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK : 0 < K := (by norm_num : (0 : ℝ) < 2).trans_le hK₂
  refine ⟨a, ha, ha₁, K, hK, fun k N hk hN S T G H f hord hf h hh => ?_⟩
  let J := corContactMass P k N S T G H f
  have hmono : Monotone J := corContactMass_mono P k N S T G H f
  have hpoly : ∃ E d : ℝ, 0 < E ∧ 0 < d ∧ ∀ x : ℝ, 1 ≤ x →
      J x ≤ ENNReal.ofReal (E * x ^ d) := by
    obtain ⟨E, hE, hpre⟩ := corContactMass_le_poly F hexp
      (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ κ hκ
      k N hk hN S T G H f hord hf
    refine ⟨8 * E, 3, by positivity, by norm_num, fun x hx => (hpre x hx).trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_ofNat]
    calc
      E * (1 + x) ^ 3 ≤ E * (2 * x) ^ 3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) 3) hE.le
      _ = 8 * E * x ^ 3 := by ring
  have hfixed := hmajor J (hmono.monotoneOn _) hpoly
  have hbound := hfixed (by
    intro x hx
    obtain ⟨⟨_, _, _, hRlo, hRhi⟩, ⟨hx₁, hb, hb₁, hL, hscale, hrad⟩,
      ⟨hd, hdlt, hw, hwin⟩, hmark⟩ := hH₀ x hx
    let ℓ := ⌈L x * x⌉₊
    have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
    have hLx : 0 < L x * x := mul_pos ((by norm_num : (0 : ℝ) < 2).trans_le hL) hx₀
    have hℓ : 0 < (ℓ : ℝ) := hLx.trans_le (Nat.le_ceil _)
    have hrate (z : {z : Vertex 1 // z ≠ 0}) (_hz : corRadius k z.val = ℓ) :
        ∃ v ∈ Ioo 0 m₁, corRate P μ k z v = ((b x * x / ℓ : ℝ) : EReal) ∧
          ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ v →
            corRate P μ k z t ≤ corRate P μ k z s +
              ((b x / (100 * M) * (t - s) : ℝ) : EReal) := by
      let d := b x / (100 * M)
      let u := Real.exp (-(d ^ (-A)))
      have hv : b x * x / ℓ ≤ (L x)⁻¹ := by
        rw [← one_div, div_le_div_iff₀ hℓ (by linarith)]
        calc
          b x * x * L x ≤ 1 * x * L x := by gcongr
          _ = L x * x * 1 := by ring
          _ ≤ 1 * (ℓ : ℝ) := by simpa only [one_mul, mul_one] using Nat.le_ceil (L x * x)
      obtain ⟨hfin, _, _, hcont, hzero, hquad⟩ := hprops k hk z
      obtain ⟨v, hvm, hvu, he⟩ := powContact_rate_witness (u := u) (Real.exp_pos _)
        (hw.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))) hm₀
        (div_pos (mul_pos hb hx₀) hℓ) (hv.trans hwin.le)
        (fun t ht => ⟨(hfin t ht).1, (hfin t ht).2.1⟩) hcont (hzero 0 le_rfl) hquad
      have hvm₁ : v < m₁ := hvu.trans_lt (hw.trans_le (by
        have hmin := min_le_right m₀ m₁
        linarith))
      refine ⟨v, ⟨hvm.1, hvm₁⟩, he, fun s t hs hst ht => ?_⟩
      exact (hsec d ⟨hd, hdlt⟩ k hk z s t hs hst (ht.trans hvu)).2.2.2
    have hraw := hrec k N hk hN S T G H f hord hf (b x) (L x) x (j x) hb hb₁ hL hscale
      (hrad.trans hRlo) hrate
    have hmarked : C * (R x : ℝ) ^ 6 * Real.exp ((6 / 5 : ℝ) * b x * x) ≤
        Real.exp (B * b x * x) := by
      simpa only [mul_assoc] using powContact_marked_le hC₀.le hB₉ (mul_nonneg hb.le hx₀.le)
        (Nat.cast_nonneg _) hRhi.le hmark
    have hnear := powContact_widen J hmono hC₀.le hCB hc.le (Nat.cast_nonneg (R x))
      (Real.rpow_pos_of_pos ((by norm_num : (0 : ℝ) < 2).trans_le hL) D)
      (Real.rpow_le_rpow_of_exponent_le ((by norm_num : (1 : ℝ) ≤ 2).trans hL) hDB)
    have hfar (i : ℕ) := powContact_widen J hmono hC₀.le hCB hc.le
      (show 0 ≤ (2 : ℝ) ^ i by positivity) (show (0 : ℝ) < 1 by norm_num) (le_refl (1 : ℝ))
    simp only [div_one] at hfar
    change J x ≤ _ at hraw
    refine hraw.trans (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hmarked) ?_) ?_)
    · simpa only [ENNReal.ofReal_pow (Nat.cast_nonneg (α := ℝ) (R x)), ENNReal.ofReal_natCast]
      using hnear
    · calc
        _ ≤ ∑' i : ℕ, ENNReal.ofReal (B * Real.exp (-(c * (2 : ℝ) ^ (j x + i)))) *
            (ENNReal.ofReal (((2 : ℝ) ^ (j x + i)) ^ 3) + J (B * (2 : ℝ) ^ (j x + i))) := by
          apply tsum_le_tsum
          intro i
          have hpow : ENNReal.ofReal (((2 : ℝ) ^ (j x + i)) ^ 3) =
              ((2 : ℝ≥0∞) ^ (j x + i)) ^ 3 := by
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)),
              ENNReal.ofReal_ofNat]
          dsimp only
          rw [hpow]
          simpa only [hpow] using hfar (j x + i)
        _ = _ := powContact_tsum_dyadic (j x) (fun i =>
          ENNReal.ofReal (B * Real.exp (-(c * (2 : ℝ) ^ i))) *
            (ENNReal.ofReal (((2 : ℝ) ^ i) ^ 3) + J (B * (2 : ℝ) ^ i))))
  by_cases hh₁ : H₁ ≤ h
  · refine (hbound h hh₁).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul hK₂ (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBK (zero_le_one.trans hh))
        (Real.rpow_nonneg (powContact_log_pos (zero_le_one.trans hh)).le _)))
      (Real.exp_nonneg _) hK.le
  · refine (hmono ((le_of_lt (lt_of_not_ge hh₁)).trans (le_max_right 1 H₁))).trans ?_
    refine (hbound Htop (le_max_right 1 H₁)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hK₀ : 2 * Real.exp ((B + 2) * Htop / Real.log (2 + Htop) ^ a) ≤ K :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact hK₀.trans (le_mul_of_one_le_right hK.le (Real.one_le_exp
      (div_nonneg (mul_nonneg hK.le (zero_le_one.trans hh))
        (Real.rpow_nonneg (powContact_log_pos (zero_le_one.trans hh)).le _))))

end FPPLattice
