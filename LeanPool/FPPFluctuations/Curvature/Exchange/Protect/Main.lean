/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Protect.Geometry
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.IntervalMeasurable
import LeanPool.FPPFluctuations.Curvature.Found.Change.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The guard and fresh failure bound for the four exchange intervals. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem protect_measure_biUnion_finset_le {α ι : Type*} [MeasurableSpace α]
    (Q : Measure α) (S : Finset ι) (V : ι → Set α) (b : ℝ≥0∞)
    (h : ∀ i ∈ S, Q (V i) ≤ b) :
    Q (⋃ i ∈ S, V i) ≤ S.card * b := by
  refine (measure_biUnion_finset_le S V).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    Finset.sum_le_sum (g := fun _ => b) h

private theorem protect_interval_size {k r j : ℕ} (hk : 0 < k)
    (hr : r = 2 ^ (j + 1) * k ^ 19) (hrup : (r : ℝ) ≤ (k : ℝ) ^ 20)
    {I : ℤ × ℤ} (hI : I ∈ fourShells (k ^ 19) r) (i : ℤ) :
    i + I.1 < i + I.2 ∧
      (((i + I.2 - (i + I.1) : ℤ) : ℝ) * (k ^ 19 : ℕ)) ≤
        2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) := by
  obtain ⟨hlt, _, hlen, _⟩ := protect_fourShells (pow_pos hk 19) hr hI
  refine ⟨by omega, ?_⟩
  rw [show i + I.2 - (i + I.1) = I.2 - I.1 by omega]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hbase : 1 ≤ (k : ℝ) ^ 20 := one_le_pow₀ hkR
  have hg := Real.rpow_le_rpow_of_exponent_le hbase (by norm_num : (1 : ℝ) ≤ 101 / 100)
  rw [Real.rpow_one] at hg
  exact hlen.trans (hrup.trans (by linarith))

private theorem protect_threshold_le (lam Z : ℝ) (hlam : 0 < lam) (hZ : 1 ≤ Z)
    {k r j d : ℕ} (hk : 0 < k) (hr : r = 2 ^ (j + 1) * k ^ 19)
    {I : ℤ × ℤ} (hI : I ∈ fourShells (k ^ 19) r) :
    ((2 : ℝ) ^ d) ^ lam ≤ Z * chiRatio (((I.2 - I.1 : ℤ) : ℝ) * (k ^ 19 : ℕ))
      (2 ^ (j + 1 + d) * k ^ 19 : ℕ) ^ lam := by
  obtain ⟨hlt, _, hlen, _⟩ := protect_fourShells (pow_pos hk 19) hr hI
  have hp : (0 : ℝ) < (((I.2 - I.1 : ℤ) : ℝ) * (k ^ 19 : ℕ)) :=
    mul_pos (by exact_mod_cast sub_pos.mpr hlt) (by positivity)
  have heq : ((2 ^ (j + 1 + d) * k ^ 19 : ℕ) : ℝ) = (2 : ℝ) ^ d * r := by
    rw [hr, pow_add]
    push_cast
    ring
  have hχ : (2 : ℝ) ^ d ≤ chiRatio (((I.2 - I.1 : ℤ) : ℝ) * (k ^ 19 : ℕ))
      (2 ^ (j + 1 + d) * k ^ 19 : ℕ) := by
    refine le_max_of_le_right ((le_div_iff₀ hp).mpr ?_)
    rw [heq]
    exact mul_le_mul_of_nonneg_left hlen (by positivity)
  exact (Real.rpow_le_rpow (by positivity) hχ hlam.le).trans
    (le_mul_of_one_le_left (Real.rpow_nonneg ((by positivity : 0 ≤ (2 : ℝ) ^ d).trans hχ) _) hZ)

private theorem protect_measure_shell_fail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (hk : 0 < k) (c₁ uStar ε Cε C c κ : ℝ)
    (htail : ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤
        2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀ h s : ℝ, 0 ≤ s →
      P {ω | ENNReal.ofReal s < intervalZ μ t h (k ^ 19) a b c₁ uStar ε Cε ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * s ^ κ)))
    (o ō : Site) (r j : ℕ) (hr : r = 2 ^ (j + 1) * k ^ 19) (hrup : (r : ℝ) ≤ (k : ℝ) ^ 20)
    (I : ℤ × ℤ) (hI : I ∈ fourShells (k ^ 19) r) (e : Bool)
    (S : ℕ → Set RCoord) (A : Finset ℕ) (w : ℝ) (hw : 0 ≤ w) :
    pairLaw F {z | ENNReal.ofReal w < shellStat μ t k c₁ uStar ε Cε o ō I e
      (arrangement S (siteShift (k ^ 19) (respShift μ k t) o ō) A z)} ≤
      ENNReal.ofReal (C * Real.exp (-c * w ^ κ)) := by
  obtain ⟨_, hne, _, _⟩ := protect_fourShells (pow_pos hk 19) hr hI
  obtain ⟨hab, hlen⟩ := protect_interval_size hk hr hrup hI (pairSite o ō e).1
  let _ : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  have hm : MeasurePreserving (sampleOf e) (pairLaw F) (sampleLaw F) := by
    cases e with
    | false => exact measurePreserving_fst.comp (measurePreserving_sampleOf F)
    | true => exact measurePreserving_snd.comp (measurePreserving_sampleOf F)
  have hmap := ((measurePreserving_primaryField F hP).comp hm).comp
    (measurePreserving_arrangement F S (siteShift (k ^ 19) (respShift μ k t) o ō) A)
  let a := (pairSite o ō e).1 + I.1
  let b := (pairSite o ō e).1 + I.2
  let h := (((pairSite o ō e).2 * respShift μ k t : ℤ) : ℝ) -
    t * (((pairSite o ō e).1 : ℝ) * (k ^ 19 : ℕ))
  let E := {ω | ENNReal.ofReal w < intervalZ μ t h (k ^ 19) a b c₁ uStar ε Cε ω}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_intervalZ ..)
  simp_rw [protect_shellStat_eq μ t k c₁ uStar ε Cε o ō I e hne]
  change pairLaw F (((primaryField ∘ sampleOf e) ∘
    arrangement S (siteShift (k ^ 19) (respShift μ k t) o ō) A) ⁻¹' E) ≤ _
  rw [hmap.measure_preimage hE.nullMeasurableSet]
  exact htail a b hab (by simpa only [Int.cast_sub, Nat.cast_pow] using hlen) h w hw

private theorem protect_fourShells_card (L r : ℕ) : (fourShells L r).card ≤ 4 := by
  unfold fourShells
  calc
    _ ≤ _ + 1 := Finset.card_insert_le _ _
    _ ≤ (_ + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
    _ ≤ ((_ + 1) + 1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
    _ = 4 := by rw [Finset.card_singleton]

private theorem protect_exp_eventually (c p : ℝ) (hc : 0 < c) (hp : 0 < p) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-c * x ^ p) ≤ x ^ (-(2 : ℝ)) := by
  have he := ((isLittleO_exp_neg_mul_rpow_atTop hc (-2 / p)).bound
    (show (0 : ℝ) < 1 from zero_lt_one))
  filter_upwards [(tendsto_rpow_atTop hp).eventually he, eventually_ge_atTop (0 : ℝ)] with x hx hx₀
  have hx' : Real.exp (-c * x ^ p) ≤ (x ^ p) ^ (-2 / p) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hx₀ _) _), one_mul] using hx
  rwa [← Real.rpow_mul hx₀, mul_comm p, div_mul_cancel₀ _ hp.ne'] at hx'

private theorem protect_measure_radius_fail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (hk : 0 < k) (h₀ c₁ uStar ε Cε C c κ : ℝ)
    (htail : ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤
        2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀ h s : ℝ, 0 ≤ s →
      P {ω | ENNReal.ofReal s < intervalZ μ t h (k ^ 19) a b c₁ uStar ε Cε ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * s ^ κ)))
    (lam Z D : ℝ) (hlam : 0 < lam) (hZ : 1 ≤ Z) (o ō : Site) (r j d : ℕ)
    (hr : r = 2 ^ (j + 1) * k ^ 19) (hrup : (r : ℝ) ≤ (k : ℝ) ^ 20) :
    pairLaw F (⋃ I ∈ fourShells (k ^ 19) r,
        (intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I
          (2 ^ (j + 1 + d) * k ^ 19))ᶜ) ≤
      (32 : ℝ≥0∞) * 2 ^ d * ENNReal.ofReal (C * Real.exp (-c * (((2 : ℝ) ^ d) ^ lam) ^ κ)) := by
  classical
  let s := 2 ^ (j + 1 + d) * k ^ 19
  -- Only swaps reaching the annulus can change the statistic of one of its shells.
  let R := (markRadii h₀ k).filter (fun l => 2 ^ j * k ^ 19 ≤ l ∧ l ≤ s)
  let w := ((2 : ℝ) ^ d) ^ lam
  let b := ENNReal.ofReal (C * Real.exp (-c * w ^ κ))
  let V (I : ℤ × ℤ) (A : Finset ℕ) (e : Bool) :=
    {z | ENNReal.ofReal w < shellStat μ t k c₁ uStar ε Cε o ō I e
      (arrangement (swapRegion μ t k D o) (siteShift (k ^ 19) (respShift μ k t) o ō) A z)}
  have hIbound (I : ℤ × ℤ) (hI : I ∈ fourShells (k ^ 19) r) :
      pairLaw F (intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I s)ᶜ ≤ R.powerset.card * (2 * b)
        := by
    have hsub : (intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I s)ᶜ ⊆
        ⋃ A ∈ R.powerset, ⋃ e ∈ (Finset.univ : Finset Bool), V I A e := by
      intro z hz
      change ¬ (∀ A ⊆ (markRadii h₀ k).filter (· ≤ s), ∀ e : Bool, _) at hz
      push Not at hz
      obtain ⟨A, hA, e, hz⟩ := hz
      let A' := A.filter (2 ^ j * k ^ 19 ≤ ·)
      have hA' : A' ∈ R.powerset := by
        apply Finset.mem_powerset.mpr
        intro l hl
        obtain ⟨hmem, hlow⟩ := Finset.mem_filter.mp hl
        obtain ⟨hm, hhigh⟩ := Finset.mem_filter.mp (hA hmem)
        exact Finset.mem_filter.mpr ⟨hm, hlow, hhigh⟩
      refine mem_iUnion₂.mpr ⟨A', hA', mem_iUnion₂.mpr ⟨e, Finset.mem_univ _, ?_⟩⟩
      have hw := (ENNReal.ofReal_le_ofReal (protect_threshold_le lam Z hlam hZ hk hr (d :=
        d) hI)).trans_lt hz
      change _ < shellStat μ t k c₁ uStar ε Cε o ō I e
        (arrangement (swapRegion μ t k D o) (siteShift (k ^ 19) (respShift μ k t) o ō) A' z)
      rw [← protect_shellStat_congr μ t k hk c₁ uStar ε Cε o ō I r j hr hI
        (protect_effective_arrangements μ t D k o ō r j hr A z) e]
      exact hw
    refine (measure_mono hsub).trans (protect_measure_biUnion_finset_le _ _ _ _ fun A _ => ?_)
    simpa using protect_measure_biUnion_finset_le (pairLaw F) (Finset.univ : Finset Bool) (V I A) b
      (fun e _ => protect_measure_shell_fail F P hP μ t k hk c₁ uStar ε Cε C c κ
        htail o ō r j hr hrup I hI e (swapRegion μ t k D o) A w (by dsimp [w]; positivity))
  refine (protect_measure_biUnion_finset_le (pairLaw F) _ _ _ hIbound).trans ?_
  have hfour : ((fourShells (k ^ 19) r).card : ℝ≥0∞) ≤ 4 := by
    exact_mod_cast protect_fourShells_card (k ^ 19) r
  have hR : (R.powerset.card : ℝ≥0∞) ≤ 2 ^ (d + 2) := by
    rw [Finset.card_powerset]
    exact_mod_cast ((pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mpr
      (protect_effective_card h₀ hk j d))
  calc
    _ ≤ 4 * (2 ^ (d + 2) * (2 * b)) := by gcongr
    _ = 32 * 2 ^ d * b := by
      rw [pow_add, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
      calc
        _ = (4 * 4 * 2) * 2 ^ d * b := by ac_rfl
        _ = _ := by norm_num

private theorem protect_measure_guard_fail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (hk : 0 < k) (h₀ c₁ uStar ε Cε C c κ : ℝ) (hC : 0 ≤ C)
    (htail : ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤
        2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀ h s : ℝ, 0 ≤ s →
      P {ω | ENNReal.ofReal s < intervalZ μ t h (k ^ 19) a b c₁ uStar ε Cε ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * s ^ κ)))
    (lam Z D : ℝ) (hlam : 0 < lam) (hZ : 1 ≤ Z) (o ō : Site) (r j B : ℕ)
    (hr : r = 2 ^ (j + 1) * k ^ 19) (hrup : (r : ℝ) ≤ (k : ℝ) ^ 20)
    (hdecay : ∀ d : ℕ, B ≤ d →
      Real.exp (-c * ((2 : ℝ) ^ d) ^ (lam * κ)) ≤ ((2 : ℝ) ^ d) ^ (-(2 : ℝ))) :
    pairLaw F (guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r)ᶜ ≤
      ENNReal.ofReal (64 * C * (1 / 2 : ℝ) ^ B) := by
  let V (n : ℕ) := ⋃ I ∈ fourShells (k ^ 19) r,
    (intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I
      (2 ^ (j + 1 + (B + n)) * k ^ 19))ᶜ
  have hsub : (guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r)ᶜ ⊆ ⋃ n, V n := by
    intro z hz
    change ¬ (∀ s ∈ markRadii h₀ k, 2 ^ B * r ≤ s → ∀ I ∈ fourShells (k ^ 19) r, _) at hz
    push Not at hz
    obtain ⟨s, hs, hsr, I, hI, hz⟩ := hz
    obtain ⟨i, _, rfl, _, _⟩ := (mem_markRadii_iff h₀ k s).mp hs
    rw [hr, ← Nat.mul_assoc, ← pow_add] at hsr
    have hi := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
      (Nat.le_of_mul_le_mul_right hsr (pow_pos hk 19))
    refine mem_iUnion.mpr ⟨i - (j + 1 + B), mem_iUnion₂.mpr ⟨I, hI, ?_⟩⟩
    rwa [show j + 1 + (B + (i - (j + 1 + B))) = i by omega]
  have hpow (d : ℕ) :
      ENNReal.ofReal ((2 : ℝ) ^ d) = (2 : ℝ≥0∞) ^ d := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hhalf (d : ℕ) :
      ENNReal.ofReal ((1 / 2 : ℝ) ^ d) = (1 / 2 : ℝ≥0∞) ^ d := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  -- The arrangement count grows as 2^d and the eventual exponential bound decays as 2^(-2d).
  have hV (n : ℕ) :
      pairLaw F (V n) ≤ ENNReal.ofReal (32 * C * (1 / 2 : ℝ) ^ B) * (1 / 2 : ℝ≥0∞) ^ n := by
    let x := (2 : ℝ) ^ (B + n)
    have hx : 0 < x := by dsimp [x]; positivity
    refine (protect_measure_radius_fail F P hP μ t k hk h₀ c₁ uStar ε Cε C c κ htail
      lam Z D hlam hZ o ō r j (B + n) hr hrup).trans ?_
    change 32 * 2 ^ (B + n) * ENNReal.ofReal (C * Real.exp (-c * (x ^ lam) ^ κ)) ≤ _
    rw [← Real.rpow_mul hx.le, ← hpow, ← ENNReal.ofReal_ofNat (n := 32),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← hhalf, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 32 * x * (C * x ^ (-(2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdecay (B + n) (by omega)) hC) (by
          positivity)
      _ = _ := by
        have hInv : (1 / 2 : ℝ) ^ B * (1 / 2 : ℝ) ^ n = x⁻¹ := by
          rw [← pow_add, one_div, inv_pow]
        rw [Real.rpow_neg hx.le, Real.rpow_two, mul_assoc (32 * C), hInv]
        field_simp
  refine (measure_mono hsub).trans ((measure_iUnion_le V).trans ((tsum_le_tsum hV).trans
    ?_))
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  norm_num
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

private theorem protect_safe_probability (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {S : Set (Bool × RCoord)} {CT : ℝ≥0∞}
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1) S CT)
    (Q : Set PairSample) (hQ : MeasurableSet Q) (η pstar : ℝ) (hη : 0 < η) (hp : 0 < pstar)
    (hfirst : pairLaw F Qᶜ ≤ ENNReal.ofReal (η / 2))
    (hsecond : CT * pairLaw F Qᶜ ≤ (ENNReal.ofReal pstar / 2) * ENNReal.ofReal (η / 2)) :
    MeasurableSet (Q ∩ {z | freshLaw {u | T.toFun (z, u) ∉ Q} ≤ ENNReal.ofReal pstar / 2}) ∧
    ENNReal.ofReal (1 - η) ≤
      pairLaw F (Q ∩ {z | freshLaw {u | T.toFun (z, u) ∉ Q} ≤ ENNReal.ofReal pstar / 2}) := by
  let _ : IsProbabilityMeasure (pairLaw F) := by unfold pairLaw; infer_instance
  let g (z : PairSample) := freshLaw {u | T.toFun (z, u) ∉ Q}
  let a := ENNReal.ofReal pstar / 2
  have hm := T.measurable_toFun hQ.compl
  have hg : Measurable g := measurable_measure_prodMk_left hm
  let G := Q ∩ {z | g z ≤ a}
  have hG : MeasurableSet G := hQ.inter (measurableSet_le hg measurable_const)
  refine ⟨hG, ?_⟩
  have havg : ∫⁻ z, g z ∂pairLaw F ≤ CT * pairLaw F Qᶜ := by
    have heq := Measure.prod_apply (μ := pairLaw F) (ν := freshLaw) hm
    change ((pairLaw F).prod freshLaw) (T.toFun ⁻¹' Qᶜ) = ∫⁻ z, g z ∂pairLaw F at heq
    rw [← heq]
    exact T.measure_preimage_le hQ.compl
  have ha₀ : a ≠ 0 := by
    dsimp [a]
    exact (ENNReal.div_pos (ENNReal.ofReal_pos.mpr hp).ne' (by norm_num)).ne'
  have haT : a ≠ ⊤ := by dsimp [a]; finiteness
  have hbad : pairLaw F {z | a < g z} ≤ ENNReal.ofReal (η / 2) := by
    have hab := (mul_meas_ge_le_lintegral (μ := pairLaw F) hg a).trans (havg.trans hsecond)
    have hmono : pairLaw F {z | a < g z} ≤ pairLaw F {z | a ≤ g z} :=
      measure_mono (fun z hz => show a ≤ g z from le_of_lt (show a < g z from hz))
    exact (ENNReal.mul_le_mul_iff_right ha₀ haT).mp ((mul_le_mul' le_rfl hmono).trans hab)
  have hc : Gᶜ = Qᶜ ∪ {z | a < g z} := by
    ext z
    change ¬ (z ∈ Q ∧ g z ≤ a) ↔ z ∉ Q ∨ a < g z
    rw [not_and_or, not_le]
  have hfail : pairLaw F Gᶜ ≤ ENNReal.ofReal η := calc
    _ ≤ pairLaw F Qᶜ + pairLaw F {z | a < g z} := by rw [hc]; exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hfirst hbad
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  change ENNReal.ofReal (1 - η) ≤ pairLaw F G
  rw [← compl_compl G, measure_compl hG.compl (measure_ne_top _ _), measure_univ,
    ENNReal.ofReal_sub 1 hη.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hfail 1

/-- **Lemma x:protect, conditional form** (pl:5011–5021; AUD-P4c P13: the only probabilistic input
is
the interval tail `htail`, the tail clause of G1a X7's first conjunct). For any `η₁ > 0`,
  for `B` large the two tests x:safe pass
jointly with probability at least `1 − η₁` for any fixed site pair and `r`, for any change of the
four intervals with density bound `C_T`; they are functions of the four intervals at `r` only. -/
theorem guardSafe_of_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1))
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (c₁ uStar ε Cε : ℝ) (_hc₁ : 0 < c₁) (_huStar : 0 < uStar) (_huStar' : uStar ≤ 1 / 4)
    (_hε : 0 < ε) (_hε' : ε < 1) (_hCε : 0 < Cε)
    (htail : ∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀
        h : ℝ,
          ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω}
          ≤
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) :
    ∀ lam : ℝ, 0 < lam → ∀ Z D : ℝ, 1 ≤ Z → 1 ≤ D → ∀ η₁ pstar : ℝ, 0 < η₁ → 0 < pstar →
    ∀ CT : ℝ≥0∞, CT ≠ ⊤ → ∃ B₁ : ℕ, ∀ B : ℕ, B₁ ≤ B → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ t : ℝ, |t| ≤ 1 → ∀ m : ℕ, respLayers (h₀ / 100) k ≤ m → m < 2 * respLayers (h₀ / 100) k →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19)
    (respShift μ k t) (respLayers (h₀ / 100) k), ∀ r ∈ markRadii h₀ k,
    ∀ T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
        (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō)) CT,
      T.ReadsOutside (pairRegion (changeRegion t r (scaleW μ r t) D
        (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō))ᶜ →
      MeasurableSet (guardSafe μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r T) ∧
      IsDeterminedOutside (annulusRegion μ t k o ō r)ᶜ
        (guardSafe μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r T) ∧
      ENNReal.ofReal (1 - η₁) ≤ pairLaw F (guardSafe μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r T)
      := by
  intro lam hlam Z D hZ _hD η₁ pstar hη hp CT hCT
  obtain ⟨C, c, κ, hC, hc, hκ, kTail, hTail⟩ := htail
  -- The first budget controls the original guard. The second pays for the density and Markov
  -- bounds.
  let δ := min (η₁ / 2) (η₁ * pstar / (4 * (1 + CT.toReal)))
  have hδ : 0 < δ := lt_min (half_pos hη) (by positivity)
  have he := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (protect_exp_eventually c (lam * κ) hc (mul_pos hlam hκ))
  obtain ⟨Bd, hBd⟩ := eventually_atTop.mp he
  have hs : Tendsto (fun n : ℕ => 64 * C * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (64 * C)
  obtain ⟨Bs, hBs⟩ := eventually_atTop.mp (hs.eventually (gt_mem_nhds hδ))
  refine ⟨max Bd Bs, fun B hB => ⟨max 4 kTail, ?_⟩⟩
  intro k hk t ht m _hm _hm' o _ho ō _hō r hr T hread
  have hk4 : 4 ≤ k := (le_max_left ..).trans hk
  have hkpos : 0 < k := by omega
  obtain ⟨j, hrj, hrup⟩ := protect_mark_exponent hh₀ hh₀' hk4 hr
  let Q := guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r
  have hQ : MeasurableSet Q := by
    apply measurableSet_setOfPred.mpr
    exact Measurable.forall fun s : ℕ => measurable_const.imp (measurable_const.imp
      (Measurable.forall fun I => measurable_const.imp (measurableSet_setOfPred.mp
        (xDefs_measurableSet_intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I s))))
  have hbase : pairLaw F Qᶜ ≤ ENNReal.ofReal δ := by
    have htk := hTail k ((le_max_right ..).trans hk) t (ht.trans (by norm_num))
    have hdecay (d : ℕ) (hd : B ≤ d) := hBd d ((le_max_left ..).trans (hB.trans hd))
    exact (protect_measure_guard_fail F P hP μ t k hkpos h₀ c₁ uStar ε Cε C c κ hC.le htk
      lam Z D hlam hZ o ō r j B hrj hrup hdecay).trans
      (ENNReal.ofReal_le_ofReal (hBs B ((le_max_right ..).trans hB)).le)
  have hfirst := hbase.trans (ENNReal.ofReal_le_ofReal (min_le_left ..))
  have hsecond : CT * pairLaw F Qᶜ ≤ (ENNReal.ofReal pstar / 2) * ENNReal.ofReal (η₁ / 2) := by
    have hct : CT ≤ ENNReal.ofReal (1 + CT.toReal) :=
      (ENNReal.ofReal_toReal hCT).ge.trans (ENNReal.ofReal_le_ofReal (by linarith))
    refine (mul_le_mul' hct (hbase.trans (ENNReal.ofReal_le_ofReal (min_le_right ..)))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_mul (half_pos hp).le]
    apply ENNReal.ofReal_le_ofReal
    have hn : (0 : ℝ) < 1 + CT.toReal := by positivity
    field_simp
    ring_nf
    exact le_rfl
  obtain ⟨hMeas, hProb⟩ := protect_safe_probability F T Q hQ η₁ pstar hη hp hfirst hsecond
  refine ⟨hMeas, ?_, hProb⟩
  have hLocal := protect_guard_local μ t k hkpos h₀ c₁ uStar ε Cε lam Z D B o ō r j hrj
  have hsection (u : Fresh) : IsDeterminedOutside (annulusRegion μ t k o ō r)ᶜ
      {z | (z, u) ∈ T.toFun ⁻¹' Qᶜ} := by
    intro x y hxy
    change T.toFun (x, u) ∉ Q ↔ T.toFun (y, u) ∉ Q
    apply not_congr
    apply hLocal
    intro i hi
    by_cases hmem : i ∈ pairRegion
        (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō)
    · exact hread (x, u) (y, u) rfl
        (fun v hv => hxy _ (not_not_intro (protect_change_subset μ t D k o ō r (not_not.mp hv)))) i
        hmem
    · rw [T.apply_of_notMem _ _ hmem, T.apply_of_notMem _ _ hmem]
      exact hxy i hi
  intro x y hxy
  have hLower := isDeterminedOutside_freshLaw_section _ hsection
  let g (z : PairSample) := freshLaw {u | T.toFun (z, u) ∉ Q}
  have hcompare (v : ℝ≥0∞) : v ≤ g x ↔ v ≤ g y := hLower v x y hxy
  have hsections : g x = g y :=
    le_antisymm ((hcompare (g x)).mp le_rfl) ((hcompare (g y)).mpr le_rfl)
  change (x ∈ Q ∧ g x ≤ ENNReal.ofReal pstar / 2) ↔
    (y ∈ Q ∧ g y ≤ ENNReal.ofReal pstar / 2)
  rw [hLocal x y hxy, hsections]

end FPPCurvature
