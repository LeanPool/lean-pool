/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
public import LeanPool.FPPFluctuations.Lattice.CorRate.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import LeanPool.FPPFluctuations.Lattice.CorContact.Preliminary
import LeanPool.FPPFluctuations.Lattice.CorRate
import LeanPool.FPPFluctuations.Lattice.PowAllContact.Majorize
import LeanPool.FPPFluctuations.Lattice.PowAllContact.Parameters
import LeanPool.FPPFluctuations.Lattice.PowMajorant.Uniform
import Mathlib.Topology.Order.IntermediateValue
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-!
For every positive logarithmic exponent, the improved secants yield the
uniform contact bound of power.tex, lines 718–741.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance

private theorem rate_witness
    (P : Measure (Config 1)) (μ : PtNorm 1) (k : ℤ)
    (z : {z : Vertex 1 // z ≠ 0}) {A A' t q x m : ℝ}
    (ht : 0 < t) (htA : t < A) (htA' : t < A')
    (hx : 0 < x) (hxq : x < q * t ^ 2)
    (hfin : ∀ u < A, 0 ≤ corRate P μ k z u ∧ corRate P μ k z u < ⊤)
    (hcont : ContinuousOn (fun u => (corRate P μ k z u).toReal) (Iio A))
    (hzero : corRate P μ k z 0 = 0)
    (hlower : q * t ^ 2 ≤ (corRate P μ k z t).toReal)
    (hsec : ∀ u w : ℝ, 0 ≤ u → u ≤ w → w ≤ t →
      corRate P μ k z w ≤ corRate P μ k z u + ((m * (w - u) : ℝ) : EReal)) :
    ∃ r ∈ Ioo 0 A', corRate P μ k z r = (x : EReal) ∧
      ∀ u w : ℝ, 0 ≤ u → u ≤ w → w ≤ r →
        corRate P μ k z w ≤ corRate P μ k z u + ((m * (w - u) : ℝ) : EReal) := by
  let I := fun u => (corRate P μ k z u).toReal
  have hI₀ : I 0 = 0 := by simp only [I, hzero, EReal.toReal_zero]
  have hI : ContinuousOn I (Icc 0 t) := hcont.mono fun _ hu => hu.2.trans_lt htA
  have hxI : x ∈ Icc (I 0) (I t) := ⟨hI₀.symm ▸ hx.le, hxq.le.trans hlower⟩
  obtain ⟨r, hr, hval⟩ := intermediate_value_Icc ht.le hI hxI
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne hr.1 ?_
    rintro rfl
    exact hx.ne' (hval.symm.trans hI₀)
  obtain ⟨hrnonneg, hrfin⟩ := hfin r (hr.2.trans_lt htA)
  have hrbot := (EReal.bot_lt_coe 0).trans_le hrnonneg
  have hcoe := EReal.coe_toReal hrfin.ne hrbot.ne'
  exact ⟨r, ⟨hr0, hr.2.trans_lt htA'⟩, hcoe.symm.trans (congrArg Real.toEReal hval),
    fun u w hu huw hwr => hsec u w hu huw (hwr.trans hr.2)⟩

/-- The uniform contact bound given the published COR-COUNT rate-witness recurrence. -/
theorem pow_all_contact_of_rate_of_inputs
    (h_corContactMass_le_recurrence_of_rate_witness :
      ∀ (F : Measure ℝ≥0) [_iF : IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
      (_hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P
        F →
        ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
          ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1)) [_iP :
            IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (κ : ℝ) (_hκ : 0 < κ),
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
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ)
    (hrate : ∀ K : ℝ, 0 < K → ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
      ∀ k : ℤ, |k| ≤ 1 → ∀ v : {z : Vertex 1 // z ≠ 0},
      ∀ r t : ℝ, 0 ≤ r → r ≤ t → t ≤ 1 / (s : ℝ) →
        let u := corRate P μ k v r
        let w := corRate P μ k v t
        0 ≤ u ∧ u ≤ w ∧ w < ⊤ ∧ w ≤ u + (((Real.log s) ^ (-K) * (t - r) : ℝ) : EReal)) :
    ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
        corOrderedOffers S T G H (corVertical μ k - κ) →
        (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
        ∀ h : ℝ, 1 ≤ h →
          corContactMass P k N S T G H f h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a))) := by
  intro a ha
  obtain ⟨A', C, c, D, M, hA', hC, hc, hD, hM, hrec⟩ :=
    h_corContactMass_le_recurrence_of_rate_witness F hexp hzero hgap P hP μ hμ κ hκ
  obtain ⟨A, q, hA, hq, hprops⟩ := corRate_properties F hexp hzero hgap P hP μ hμ
  obtain ⟨s₀, _, hsec⟩ := hrate (a + 2) (by linarith)
  let B := max 9 (max C D)
  have hB : 9 ≤ B := le_max_left _ _
  have hB1 : 1 ≤ B := by linarith
  have hCB : C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hDB : D ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  let ε := min (1 / (4 * B)) (a / (4 * B))
  have hB0 : 0 < B := by linarith
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεB : ε * B < a / 2 := by
    have h := (le_div_iff₀ (show 0 < 4 * B by positivity)).1
      (show ε ≤ a / (4 * B) from min_le_right _ _)
    linarith only [ha, h]
  have hεD : 2 * ε * D < 1 := by
    have h := (le_div_iff₀ (show 0 < 4 * B by positivity)).1
      (show ε ≤ 1 / (4 * B) from min_le_left _ _)
    have hle := mul_le_mul_of_nonneg_left hDB (show 0 ≤ 2 * ε by positivity)
    linarith only [h, hle]
  let b := fun h : ℝ => Real.log (2 + h) ^ (-a)
  let L := fun h : ℝ => h ^ ε
  let j := fun h : ℝ => powAllContactIndex (b h * h)
  let R := fun h : ℝ => (2 : ℕ) ^ j h
  have hLparams := powAllContact_eventually_corridor ha hε (show 0 < C by linarith)
    (show 0 ≤ D by linarith) hεD
  have hscales := powAllContact_eventually_scale ha hε
    (lt_min (show 0 < A / 2 by positivity) hA') hq (show 0 < M by linarith) s₀
  have hradius : ∀ᶠ h : ℝ in atTop, Real.exp (b h * h) ≤ (R h : ℝ) ∧
      (R h : ℝ) < 2 * Real.exp (b h * h) := by
    filter_upwards [hLparams] with h ⟨hh, hb, _⟩
    simpa only [R, Nat.cast_pow, Nat.cast_ofNat] using
      powAllContact_index_spec (x := b h * h) (by positivity)
  have hsize : ∀ᶠ h : ℝ in atTop,
      1 ≤ L h ∧ powDyadic (R h) ∧ b h = Real.log (2 + h) ^ (-a) ∧
        Real.exp (b h * h) ≤ (R h : ℝ) ∧ (R h : ℝ) < 2 * Real.exp (b h * h) := by
    filter_upwards [hLparams, hradius] with h ⟨_, _, _, hL, _⟩ hR
    exact ⟨one_le_two.trans hL, ⟨j h, rfl⟩, rfl, hR⟩
  have hsep := powAllContact_tendsto_separation ha hB1 hεB R (hradius.mono fun _ h => h.1)
  have habsorb := (Real.tendsto_exp_atTop.comp
    (powAllContact_budget_tendsto a)).eventually_ge_atTop (64 * C)
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1
    (hLparams.and (hradius.and (hscales.and habsorb)))
  obtain ⟨H₁, hH₁⟩ := pow_contact_majorant_uniform a B c ha hB1 hc b L R hsize hsep H₀
  obtain ⟨Cfinal, hCfinal, hextend⟩ := powAllContact_extend (a := a) (H₁ := H₁) hB1
  refine ⟨Cfinal, hCfinal, fun k N hk hN S T G H f hST hf => ?_⟩
  let J := corContactMass P k N S T G H f
  have hmono : MonotoneOn J (Ici 1) := (corContactMass_mono P k N S T G H f).monotoneOn _
  have hpoly : ∃ U d : ℝ, 0 < U ∧ 0 < d ∧ ∀ h : ℝ, 1 ≤ h →
      J h ≤ ENNReal.ofReal (U * h ^ d) := by
    obtain ⟨U, hU, hpre⟩ := corContactMass_le_poly F hexp hzero P hP μ hμ κ hκ
      k N hk hN S T G H f hST hf
    refine ⟨8 * U, 3, by positivity, by norm_num, fun h hh => (hpre h hh).trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_ofNat]
    calc
      _ ≤ U * (2 * h) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  refine hextend J hmono (hH₁ J hmono hpoly ?_)
  intro h hh
  obtain ⟨⟨hh1, hb, hb1, hL, hsmall, hℓexp⟩, ⟨hRlo, hRhi⟩,
    ⟨hs, ht, hlog, hquad⟩, habs⟩ := hH₀ h hh
  let s := powAllContactScale ε h
  let t := 1 / (s : ℝ)
  let ℓ := ⌈L h * h⌉₊
  have hs2 : 2 ≤ s := (le_max_left _ _).trans hs
  have hs0 : s₀ ≤ s := (le_max_right _ _).trans hs
  have ht0 : 0 < t := by
    have : 0 < s := by omega
    dsimp [t]
    positivity
  have hA2 : A / 2 < A := by linarith
  have htA : t < A := (ht.trans_le (min_le_left _ _)).trans hA2
  have htA' : t < A' := ht.trans_le (min_le_right _ _)
  change 2 ≤ L h at hL
  have hLpos : 0 < L h := by linarith
  have hℓpos : 0 < (ℓ : ℝ) :=
    (mul_pos hLpos (zero_lt_one.trans_le hh1)).trans_le (Nat.le_ceil _)
  have hwitness (z : {z : Vertex 1 // z ≠ 0}) :
      ∃ r ∈ Ioo 0 A', corRate P μ k z r = ((b h * h / ℓ : ℝ) : EReal) ∧
        ∀ u w : ℝ, 0 ≤ u → u ≤ w → w ≤ r →
          corRate P μ k z w ≤ corRate P μ k z u +
            ((b h / (100 * M) * (w - u) : ℝ) : EReal) := by
    obtain ⟨hfin, _, _, hcont, hzero, hlower⟩ := hprops k hk z
    apply rate_witness P μ k z ht0 htA htA' (by positivity) hquad
      (fun u hu => ⟨(hfin u hu).1, (hfin u hu).2.1⟩) hcont (hzero 0 le_rfl)
      (hlower t ⟨ht0.le, ht.le.trans (min_le_left _ _)⟩)
    intro u w hu huw hwt
    refine (hsec s hs0 k hk z u w hu huw hwt).2.2.2.trans ?_
    exact add_le_add_right (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_right hlog (sub_nonneg.mpr huw))) _
  have hbound := hrec k N hk hN S T G H f hST hf (b h) (L h) h (j h)
    hb hb1 hL hsmall (hℓexp.trans hRlo) (fun z _ => hwitness z)
  have hRhi' : (2 : ℝ) ^ j h ≤ 2 * Real.exp (b h * h) := by
    simpa only [R, Nat.cast_pow, Nat.cast_ofNat] using hRhi.le
  have hprod : 0 ≤ b h * h := mul_nonneg hb.le (zero_le_one.trans hh1)
  refine hbound.trans ?_
  simpa only [J, R, mul_assoc (6 / 5 : ℝ) (b h) h, mul_assoc B (b h) h] using
    powAllContact_compare_recurrence (show 1 ≤ C by linarith) hCB hc hDB (one_le_two.trans hL)
      hprod hB habs hRhi' hmono

end FPPLattice
