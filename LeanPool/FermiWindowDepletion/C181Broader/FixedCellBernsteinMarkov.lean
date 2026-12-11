/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellExteriorOrthant
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellTrigArcL2
import all LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Analysis.Complex.Trigonometric
import Lean.Elab.Tactic.Omega
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Bernstein Markov -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function Finset
open scoped ENNReal

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the exterior Bernstein–Markov bound. -/
local instance exteriorBMHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance exteriorBMHaarInvariant : Measure.IsAddHaarMeasure (volume : Measure
  UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance exteriorBMHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Tensor iteration of an endpoint estimate by actual product integration.
No product form of the function or norm is assumed. -/
private theorem fixedCell_iterated_endpoint {d : ℕ}
    (μ : Fin d → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : (Fin d → ℝ) → ℝ≥0∞) (mf : Measurable f) {K : ℝ≥0∞} (kfin : K ≠ ⊤)
    (perCoordinate : ∀ i x, f (Function.update x i 0) ≤
      K * ∫⁻ t, f (Function.update x i t) ∂μ i) :
    f 0 ≤ K^d * ∫⁻ x, f x ∂Measure.pi μ := by
  classical
  have run : ∀ s : Finset (Fin d), ∀ x : Fin d → ℝ, (∀ i ∈ s, x i = 0) →
      f x ≤ K^s.card * lmarginal μ s f x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      simp
    | @insert a s ha ih =>
      intro x hx
      have xa : x a = 0 := hx a (Finset.mem_insert_self a s)
      have xu : Function.update x a 0 = x := Function.update_eq_self_iff.mpr xa.symm
      have h := perCoordinate a x
      rw [xu] at h
      have inside (t : ℝ) : f (Function.update x a t) ≤
          K^s.card * lmarginal μ s f (Function.update x a t) := by
        apply ih
        intro i hi
        have ne : i ≠ a := fun e => ha (e ▸ hi)
        rw [Function.update_of_ne ne]
        exact hx i (Finset.mem_insert_of_mem hi)
      have hpow : K^s.card ≠ ⊤ := ENNReal.pow_ne_top kfin
      have hl : K * (∫⁻ t, f (Function.update x a t) ∂μ a) ≤
          K * ∫⁻ t, K^s.card * lmarginal μ s f (Function.update x a t) ∂μ a := by
        gcongr
        exact inside t
      refine h.trans (hl.trans_eq ?_)
      rw [lintegral_const_mul' _ _ hpow, Finset.card_insert_of_notMem ha, pow_succ,
        MeasureTheory.lmarginal_insert f mf ha]
      ac_rfl
  simpa only [Finset.card_univ, Fintype.card_fin, MeasureTheory.lmarginal_univ] using
    run Finset.univ (0 : Fin d → ℝ) (fun _ _ => rfl)

private def fixedCellOrthantLow (s : ℝ) : ℝ := min 0 (s / 16)
private def fixedCellOrthantHigh (s : ℝ) : ℝ := max 0 (s / 16)

private theorem fixedCell_signed_small_arc
    (m : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) (f : ℝ → ℂ) (fc : Continuous f)
    (a b : ℕ → ℂ)
    (rep : ∀ t, f t = fixedCellComplexTrig m a b (2 * Real.pi * (t - s / 32))) :
    ENNReal.ofReal (‖f 0‖^2) ≤ ENNReal.ofReal (2 * Real.pi * fixedCellTrigArcFactor m (Real.pi /
      16)) *
      ∫⁻ t in Icc (fixedCellOrthantLow s) (fixedCellOrthantHigh s), ENNReal.ofReal (‖f t‖^2) := by
  let lo := fixedCellOrthantLow s
  let hi := fixedCellOrthantHigh s
  let B := fixedCellTrigArcFactor m (Real.pi / 16)
  let φ := fixedCellComplexTrig m a b
  have pi2 : 0 < 2 * Real.pi := by positivity
  have l0 : 0 < Real.pi / 16 := by positivity
  have lsmall : Real.pi / 16 < Real.pi / 2 := by linarith only [Real.pi_pos]
  have coss : Real.cos (Real.pi / 16) < Real.cos ((Real.pi / 16) / 2) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith only [Real.pi_pos])
      (by linarith only [Real.pi_pos])
  have B0 : 0 ≤ B := by
    dsimp [B, fixedCellTrigArcFactor]
    exact div_nonneg (div_nonneg (by positivity) (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr
      coss.le)))
      (sq_nonneg _)
  have θL : 2 * Real.pi * lo + -(2 * Real.pi * (s / 32)) = -(Real.pi / 16) := by
    rcases hs with h | h <;> rw [h] <;> norm_num [lo, fixedCellOrthantLow, h] <;> ring
  have θH : 2 * Real.pi * hi + -(2 * Real.pi * (s / 32)) = Real.pi / 16 := by
    rcases hs with h | h <;> rw [h] <;> norm_num [hi, fixedCellOrthantHigh, h] <;> ring
  have θ0 : 2 * Real.pi * (0-s / 32) = -(Real.pi / 16) ∨ 2 * Real.pi * (0-s / 32) = Real.pi / 16
    := by
    rcases hs with h | h
    · left; rw [h]; ring
    · right; rw [h]; ring
  have hab : lo ≤ hi := (min_le_left _ _).trans (le_max_left _ _)
  have e :
      (∫ t in lo..hi, ‖f t‖^2) = (2 * Real.pi)⁻¹ *
        ∫ θ in (-(Real.pi / 16))..(Real.pi / 16), ‖φ θ‖^2 := by
    simp_rw [rep, mul_sub, sub_eq_add_neg]
    rw [intervalIntegral.integral_comp_mul_add (fun θ => ‖φ θ‖^2) pi2.ne',
      θL, θH, smul_eq_mul]
  have q := fixedCell_complex_trig_arc_endpoints l0 lsmall m a b _ θ0
  change ‖fixedCellComplexTrig m a b (2 * Real.pi * (0-s / 32))‖^2 ≤ B * _ at q
  rw [← rep 0] at q
  have re :
      ‖f 0‖^2 ≤ (2 * Real.pi * B) * (∫ t in Icc lo hi, ‖f t‖^2) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, e]
    convert q using 1
    field_simp [pi2.ne']
    ring
  have hI : IntegrableOn (fun t => ‖f t‖^2) (Icc lo hi) volume :=
    (fc.norm.pow 2).continuousOn.integrableOn_Icc
  have hnon : 0 ≤ 2 * Real.pi * B := mul_nonneg pi2.le B0
  apply (ENNReal.ofReal_le_ofReal re).trans_eq
  rw [ENNReal.ofReal_mul hnon, ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]


/-- One signed integer frequency is a cosine and a signed sine with the
same absolute frequency, including the separate constant-mode case. -/
private theorem fixedCell_single_mode_trig (m : ℕ) (k : ℤ) (hk : k.natAbs ≤ m) (c : ℂ) :
    ∃ a b : ℕ → ℂ, ∀ θ : ℝ,
      c * Complex.exp (Complex.ofReal ((k : ℝ) * θ) * Complex.I) =
        fixedCellComplexTrig m a b θ := by
  classical
  let n := k.natAbs
  let sig : ℝ := if 0 ≤ k then 1 else -1
  let a : ℕ → ℂ := fun j => if j = n then c else 0
  let b : ℕ → ℂ := fun j => if j + 1 = n then c * (Complex.ofReal sig * Complex.I) else 0
  refine ⟨a, b, fun θ => ?_⟩
  have nmem : n ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have cosPart :
      (∑ j ∈ Finset.range (m + 1), a j * Complex.ofReal (Real.cos ((j : ℝ) * θ))) =
        c * Complex.ofReal (Real.cos ((n : ℝ) * θ)) := by
    rw [Finset.sum_eq_single_of_mem n nmem]
    · simp [a]
    · intro j hj hne
      simp [a, hne]
  have sinPart :
      (∑ j ∈ Finset.range m, b j * Complex.ofReal (Real.sin (((j + 1 : ℕ) : ℝ) * θ))) =
        c * (Complex.ofReal sig * Complex.I) *
          Complex.ofReal (Real.sin ((n : ℝ) * θ)) := by
    by_cases hzero : n=0
    · simp [b, hzero]
    · have hn : 0 < n := Nat.pos_of_ne_zero hzero
      have hp : (n-1) + 1=n := Nat.sub_add_cancel hn
      have hm : n-1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single_of_mem (n-1) hm]
      · simp [b, hp]
      · intro j hj hne
        have h : j + 1 ≠ n := by omega
        simp [b, h]
  unfold fixedCellComplexTrig
  rw [cosPart, sinPart, Complex.exp_ofReal_mul_I]
  by_cases hsign : 0 ≤ k
  · have kr : (k : ℝ) = (n : ℝ) := by
      simpa only [n, Int.cast_natCast] using
        congrArg (fun v : ℤ => (v : ℝ)) (Int.natAbs_of_nonneg hsign).symm
    rw [kr]
    simp only [sig, ite_eq_left hsign, Complex.ofReal_one, one_mul]
    ring
  · have kr : (k : ℝ) = -(n : ℝ) := by
      simpa only [n, Int.cast_neg, Int.cast_natCast] using
        congrArg (fun v : ℤ => (v : ℝ)) (Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hsign))
    rw [kr, neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    simp only [sig, ite_eq_right hsign, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
    ring

private theorem fixedCell_sum_complex_trig {ι : Type*} (s : Finset ι) (m : ℕ)
    (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, ∃ a b : ℕ → ℂ, ∀ t, g i t = fixedCellComplexTrig m a b t) :
    ∃ a b : ℕ → ℂ, ∀ t, (∑ i ∈ s, g i t) = fixedCellComplexTrig m a b t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, fun t => by simp [fixedCellComplexTrig]⟩
  | @insert i s hi ih =>
    obtain ⟨a, b, h⟩ := hg i (Finset.mem_insert_self i s)
    obtain ⟨c, e, he⟩ := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    refine ⟨a + c, b + e, fun t => ?_⟩
    rw [Finset.sum_insert hi, h, he]
    simp only [fixedCellComplexTrig, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

private theorem fixedCell_mFourier_add_point {d : ℕ} (k : LaurentModes d)
    (x y : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier k (x + y) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- The actual coordinate slice: the midpoint contributes only a coefficient
phase, and every retained Laurent term keeps its signed coordinate frequency. -/
private theorem fixedCell_centered_laurent_slice {d : ℕ} (p : LaurentCoeffs d)
    (m : ℕ) (degreeBound : ∀ k ∈ p.coeff.support, ∀ i, (k i).natAbs ≤ m)
    (z : UnitAddTorus (Fin d)) (s : ℝ) (i : Fin d) (x : Fin d → ℝ) :
    ∃ a b : ℕ → ℂ, ∀ t : ℝ,
      fixedCellLaurentAt (z + unitQuotient (Function.update x i t)) p =
        fixedCellComplexTrig m a b (2 * Real.pi * (t-s / 32)) := by
  classical
  let zc := z + unitQuotient (Function.update x i (s / 32))
  let cap (k : LaurentModes d) := p.coeff k * UnitAddTorus.mFourier k zc
  let g (k : LaurentModes d) (θ : ℝ) :=
    cap k * Complex.exp (Complex.ofReal (((k i : ℤ) : ℝ) * θ) * Complex.I)
  obtain ⟨a, b, ab⟩ := fixedCell_sum_complex_trig p.coeff.support m g
    (fun k hk => fixedCell_single_mode_trig m (k i) (degreeBound k hk i) (cap k))
  refine ⟨a, b, fun t => ?_⟩
  rw [← ab, fixedCellLaurentAt_readback]
  simp only [Finsupp.sum]
  apply Finset.sum_congr rfl
  intro k hk
  have shift : z + unitQuotient (Function.update x i t) =
      zc + unitQuotient (Pi.single i (t-s / 32)) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [zc, Pi.add_apply, unitQuotient, Function.update_self, Pi.single_eq_same,
        add_assoc, ← AddCircle.coe_add]
      congr 2
      ring
    · simp [zc, Pi.add_apply, unitQuotient, hji]
  have single (u : ℝ) : UnitAddTorus.mFourier k (unitQuotient (Pi.single i u)) =
      fourier (k i) (u : UnitAddCircle) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, unitQuotient]
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j hj hji
      rw [Pi.single_eq_of_ne hji]
      exact fourier_eval_zero _
  rw [shift, fixedCell_mFourier_add_point, single, fourier_coe_apply]
  dsimp only [g, cap]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ) * ((t-s / 32 : ℝ) : ℂ) /
      (↑(1 : ℝ) : ℂ)) = Complex.ofReal (((k i : ℤ) : ℝ) * (2 * Real.pi * (t-s / 32))) * Complex.I
        by
    push_cast
    ring]
  ring


-- Use the ordinary default heartbeat budget.
/-- Terminal exterior norm estimate conditional only on the literal centered
one-coordinate Laurent slice adapter. The product integration, exact normalized
Haar restriction, and quotient from the rooted orthant are derived here. -/
theorem fixedCell_hard_sup_sq_le_exterior_l2_of_slices {d : ℕ} {L : ℝ} (hL : 0 < L)
    (H : Set (PhysicalSpace d)) (hH : Convex ℝ H)
    (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (p : LaurentCoeffs d) (m : ℕ)
    (slices : ∀ (z : UnitAddTorus (Fin d)) (s : ℝ), s = 1 ∨ s = -1 →
      ∀ (i : Fin d) (x : Fin d → ℝ), ∃ a b : ℕ → ℂ, ∀ t : ℝ,
        fixedCellLaurentAt (z + (fun j => ((Function.update x i t j : ℝ) : UnitAddCircle))) p =
          fixedCellComplexTrig m a b (2 * Real.pi * (t-s / 32))) :
    let E := (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ
    (fixedCellHardSup E p)^2 ≤ (2 * Real.pi * fixedCellTrigArcFactor m (Real.pi / 16))^d *
      ∫ y in E, ‖fixedCellLaurentAt y p‖^2 := by
  classical
  dsimp only
  let E := (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ
  let K := 2 * Real.pi * fixedCellTrigArcFactor m (Real.pi / 16)
  let g : UnitAddTorus (Fin d) → ℝ := fun y => ‖fixedCellLaurentAt y p‖^2
  let G : UnitAddTorus (Fin d) → ℝ≥0∞ := fun y => ENNReal.ofReal (g y)
  have hE : IsClosed E := isOpen_interior.isClosed_compl
  have gCont : Continuous g := (fixedCellLaurentAt_continuous p).norm.pow 2
  have gInt : Integrable g volume :=
    gCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mg : Measurable G := ENNReal.measurable_ofReal.comp gCont.measurable
  by_cases he : E.Nonempty
  · obtain ⟨z, hz, peak⟩ := hE.isCompact.exists_isMaxOn he
      (fixedCellLaurentAt_continuous p).norm.continuousOn
    have value : fixedCellHardSup E p = ‖fixedCellLaurentAt z p‖ := by
      apply le_antisymm
      · apply csSup_le (he.image _)
        rintro _ ⟨x, hx, rfl⟩
        exact peak hx
      · exact le_csSup (hE.isCompact.image (fixedCellLaurentAt_continuous p).norm).bddAbove
          ⟨z, hz, rfl⟩
    obtain ⟨σ, sσ, box⟩ := fixedCell_exterior_contains_rooted_orthant hL H hH hSmall z hz
    let S (i : Fin d) := Icc (fixedCellOrthantLow (σ i)) (fixedCellOrthantHigh (σ i))
    let cell := (univ : Set (Fin d)).pi S
    let C := unitSpatialCube d
    let μ (i : Fin d) := (volume : Measure ℝ).restrict (S i)
    have : ∀ i, SigmaFinite (μ i) := fun _ => inferInstance
    let Q : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun x => z + unitQuotient x
    have mp : MeasurePreserving Q (volume.restrict C) volume :=
      (measurePreserving_add_left volume z).comp (unitQuotient_preserves d)
    let f : (Fin d → ℝ) → ℝ≥0∞ := G ∘ Q
    have fM : Measurable f := mg.comp mp.measurable
    have q0 : Q 0 = z := by
      have z0 : unitQuotient (0 : Fin d → ℝ) = 0 := by
        funext i
        exact QuotientAddGroup.mk_zero (AddSubgroup.zmultiples (1 : ℝ))
      dsimp [Q]
      rw [z0, add_zero]
    have each (i : Fin d) (x : Fin d → ℝ) :
        f (Function.update x i 0) ≤ ENNReal.ofReal K *
          ∫⁻ t, f (Function.update x i t) ∂μ i := by
      obtain ⟨a, b, rep⟩ := slices z (σ i) (sσ i) i x
      have qcont : Continuous (unitQuotient : (Fin d → ℝ) → UnitAddTorus (Fin d)) :=
        continuous_pi fun j => (AddCircle.continuous_mk' 1).comp (continuous_apply j)
      have updating : Continuous (Function.update x i) := continuous_pi fun j => by
        by_cases hj : j = i
        · subst j
          change Continuous (fun t : ℝ => Function.update x i t i)
          simp only [Function.update_self]
          exact continuous_id
        · simpa only [Function.update_of_ne hj] using (continuous_const :
            Continuous (fun _ : ℝ => x j))
      have vcont : Continuous (fun t => fixedCellLaurentAt (Q (Function.update x i t)) p) :=
        (fixedCellLaurentAt_continuous p).comp ((continuous_const.add qcont).comp updating)
      exact fixedCell_signed_small_arc m (sσ i) _ vcont a b rep
    have tensor := fixedCell_iterated_endpoint μ f fM ENNReal.ofReal_ne_top each
    have piRest : Measure.pi μ = (volume : Measure (Fin d → ℝ)).restrict cell :=
      (Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) S).symm
    have posEnds (i : Fin d) (hp : σ i=1) : S i = Icc (0 : ℝ) (1 / 16) := by
      dsimp [S, fixedCellOrthantLow, fixedCellOrthantHigh]
      rw [hp, min_eq_left (by norm_num), max_eq_right (by norm_num)]
    have negEnds (i : Fin d) (hp : σ i= -1) : S i = Icc (-(1 : ℝ) / 16) 0 := by
      dsimp [S, fixedCellOrthantLow, fixedCellOrthantHigh]
      rw [hp, min_eq_right (by norm_num), max_eq_left (by norm_num)]
    have lift (x : Fin d → ℝ) (hx : x ∈ cell) :
        x ∈ C ∧ Q x ∈ E := by
      have hx' : ∀ i, x i ∈ S i := Set.mem_univ_pi.mp hx
      constructor
      · intro i
        have h := hx' i
        rcases sσ i with hp | hp
        · rw [posEnds i hp] at h
          exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
        · rw [negEnds i hp] at h
          exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
      · let t : Fin d → ℝ := fun i => σ i * x i
        have ht (i : Fin d) : t i ∈ Icc (0 : ℝ) (1 / 16) := by
          have h := hx' i
          rcases sσ i with hp | hp
          · rw [posEnds i hp] at h
            simpa [t, hp] using h
          · rw [negEnds i hp] at h
            change 0 ≤ σ i * x i ∧ σ i * x i ≤ (1 : ℝ) / 16
            rw [hp, neg_one_mul]
            exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
        have ht' := box t ht
        have sign2 (i : Fin d) : σ i * t i = x i := by
          rcases sσ i with hp | hp <;> simp [t, hp]
        change z + (fun i => ((σ i * t i : ℝ) : UnitAddCircle)) ∈ E at ht'
        change z + (fun i => ((x i : ℝ) : UnitAddCircle)) ∈ E
        simpa only [sign2] using ht'
    let GE := E.indicator G
    have mc : MeasurableSet cell := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
    have up :
        (∫⁻ x, f x ∂Measure.pi μ) ≤ ∫⁻ y in E, G y := by
      rw [piRest]
      calc
        _ = ∫⁻ x in cell, GE (Q x) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem mc] with x hx
          exact (indicator_of_mem (lift x hx).2 G).symm
        _ ≤ ∫⁻ x in C, GE (Q x) := lintegral_mono_set (fun _ hx => (lift _ hx).1)
        _ = _ := by
          have hmap := lintegral_map (μ := (volume : Measure (Fin d → ℝ)).restrict C)
            (mg.indicator hE.measurableSet) mp.measurable
          rw [mp.map_eq, lintegral_indicator hE.measurableSet] at hmap
          exact hmap.symm
    have tail : ENNReal.ofReal K^d * (∫⁻ x, f x ∂Measure.pi μ) ≤
        ENNReal.ofReal K^d * (∫⁻ y in E, G y) := by
      gcongr
    have e := tensor.trans tail
    change G (Q 0) ≤ _ at e
    rw [q0] at e
    have K0 : 0 ≤ K := by
      have cc : Real.cos (Real.pi / 16) < Real.cos ((Real.pi / 16) / 2) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith only [Real.pi_pos])
          (by linarith only [Real.pi_pos])
      dsimp [K, fixedCellTrigArcFactor]
      exact mul_nonneg (by positivity)
        (div_nonneg (div_nonneg (by positivity)
          (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr cc.le))) (sq_nonneg _))
    have gIn : IntegrableOn g E volume := gInt.integrableOn
    have ge0 : 0 ≤ ∫ y in E, g y := integral_nonneg (fun _ => sq_nonneg _)
    change ENNReal.ofReal (g z) ≤ (ENNReal.ofReal K)^d * ∫⁻ y in E, ENNReal.ofReal (g y) at e
    rw [← ENNReal.ofReal_pow K0, ← ofReal_integral_eq_lintegral_ofReal gIn
      (Filter.Eventually.of_forall fun _ => sq_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg K0 d)]
        at e
    rw [value]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg K0 d) ge0)).mp e
  · simp [E, fixedCellHardSup, Set.not_nonempty_iff_eq_empty.mp he]


/-- The actual fixed-body Bernstein–Markov direction on the same closed
exterior and normalized Haar L². If the source support is the grade nF,
compact F bounds m linearly in n, giving the printed polynomial cost. -/
theorem fixedCell_hard_sup_sq_le_exterior_l2 {d : ℕ} {L : ℝ} (hL : 0 < L)
    (H : Set (PhysicalSpace d)) (hH : Convex ℝ H)
    (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (p : LaurentCoeffs d) (m : ℕ)
    (degreeBound : ∀ k ∈ p.coeff.support, ∀ i, (k i).natAbs ≤ m) :
    let E := (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ
    (fixedCellHardSup E p)^2 ≤ (2 * Real.pi * fixedCellTrigArcFactor m (Real.pi / 16))^d *
      ∫ y in E, ‖fixedCellLaurentAt y p‖^2 :=
  fixedCell_hard_sup_sq_le_exterior_l2_of_slices hL H hH hSmall p m
    (fun z s _ i x => fixedCell_centered_laurent_slice p m degreeBound z s i x)

end C181Broader
