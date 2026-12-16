/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Freq.Bounds
import LeanPool.FPPFluctuations.Curvature.Exchange.Freq.MaxTail
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.ShellGeometry
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii

/-! Frequency of the exchange interval tests at all retained site pairs (pl:4945–4975). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem cxFreq_unweight {w : ℝ≥0∞} {x Z α : ℝ} (hx : 0 < x) (hZ : 0 ≤ Z)
    (h : w * ENNReal.ofReal (x ^ (-α)) ≤ ENNReal.ofReal (Z * x ^ α)) :
    w ≤ ENNReal.ofReal (Z * x ^ (2 * α)) := by
  calc
    w = (w * ENNReal.ofReal (x ^ (-α))) * ENNReal.ofReal (x ^ α) := by
      rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
        ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal (Z * x ^ α) * ENNReal.ofReal (x ^ α) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hZ (Real.rpow_nonneg hx.le _)), mul_assoc,
        ← Real.rpow_add hx, two_mul]

private theorem cxFreq_interval_of_max_le
    (h_one_intervalZ_congr : ∀ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (a b : ℤ)
      (c₁ uStar ε Cε : ℝ) {ω ω' : Config 1}
      (_hω : ∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer L i e) → ω e = ω' e),
      intervalZ μ t h L a b c₁ uStar ε Cε ω =
        intervalZ μ t h L a b c₁ uStar ε Cε ω')
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (hk : 0 < k) (h₀ c₁ uStar ε Cε α Z D : ℝ)
    (hZ : 0 ≤ Z) (o ō : Site) (I : ℤ × ℤ) (a j : ℕ)
    (ha : I.2 - I.1 = (2 : ℤ) ^ a) (hfar : a = 0 ∨ (2 : ℤ) ^ a ≤ I.1 ∨ I.2 ≤ -(2 : ℤ) ^ a)
    (hj : j ∈ cxFreqExponents h₀ k) (z : PairSample)
    (hz : cxFreqMax μ t k c₁ uStar ε Cε D o ō (cxFreqExponents h₀ k) a I α z ≤
      ENNReal.ofReal (Z * ((2 : ℝ) ^ (j - a + (a - j))) ^ α)) :
    z ∈ intervalTest μ t k h₀ c₁ uStar ε Cε (2 * α) Z D o ō I (2 ^ j * k ^ 19) := by
  classical
  let R := cxFreqExponents h₀ k
  let x := (2 : ℝ) ^ (j - a + (a - j))
  have hx : 0 < x := by dsimp [x]; positivity
  have hc : chiRatio (((I.2 - I.1 : ℤ) : ℝ) * (k ^ 19 : ℕ)) (2 ^ j * k ^ 19 : ℕ) = x := by
    rw [ha]
    push_cast
    exact cxFreq_chi_dyadic _ (by positivity) a j
  intro A hA e
  apply cxFreq_shellStat_le
  intro q hq
  have hsub : A ⊆ (R.image (fun l => 2 ^ l * k ^ 19)).filter (· ≤ 2 ^ j * k ^ 19) := by
    rw [cxFreq_markRadii_image]
    exact hA
  let A' := A ∩ cxFreqEffective R k a j
  have hentry : (A', e, q) ∈ cxFreqEntries (respShift μ k t) k a j R o ō I :=
    cxFreq_mem_entries.mpr ⟨Finset.inter_subset_right, hq⟩
  let f (l : ℕ) (p : Finset ℕ × Bool × Option ℤ) :=
    cxFreqArranged μ t k c₁ uStar ε Cε D o ō I p z *
      ENNReal.ofReal (((2 : ℝ) ^ (l - a + (a - l))) ^ (-α))
  have hs : f j (A', e, q) ≤ cxFreqMax μ t k c₁ uStar ε Cε D o ō R a I α z := by
    exact (Finset.le_sup (f := f j) hentry).trans
      (Finset.le_sup (f := fun l => (cxFreqEntries (respShift μ k t) k a l R o ō I).sup (f l)) hj)
  change cxFreqArranged μ t k c₁ uStar ε Cε D o ō I (A, e, q) z ≤
    ENNReal.ofReal (Z * chiRatio _ _ ^ (2 * α))
  rw [cxFreq_reduce_arrangement μ t k c₁ uStar ε Cε D o ō h_one_intervalZ_congr
    hk R I a j ha hfar A hsub e q hq z, hc]
  exact cxFreq_unweight hx hZ (hs.trans hz)

private theorem cxFreq_layer_length {k : ℕ} (hk : 1 ≤ k) :
    ((k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (1 : ℝ) ≤ (k : ℝ) ^ 20 := one_le_pow₀ hkR
  rw [Nat.cast_pow]
  calc
    _ ≤ (k : ℝ) ^ 20 := pow_le_pow_right₀ hkR (by decide)
    _ ≤ ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one ((k : ℝ) ^ 20)]
      exact Real.rpow_le_rpow_of_exponent_le hkp (by norm_num)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

private theorem cxFreq_stat_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (hk : 1 ≤ k) (c₁ uStar ε Cε D C c κ : ℝ)
    (htail : ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤
      2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀ h : ℝ,
      ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h (k ^ 19) a b c₁ uStar ε Cε ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * s ^ κ)))
    (o ō : Site) (I : ℤ × ℤ) (hI : I ∈ centerShells k)
    (p : Finset ℕ × Bool × Option ℤ) (s : ℝ) (hs : 0 ≤ s) :
    pairLaw F {z | ENNReal.ofReal s < cxFreqArranged μ t k c₁ uStar ε Cε D o ō I p z} ≤
      ENNReal.ofReal (C * Real.exp (-c * s ^ κ)) := by
  let o' := pairSite o ō p.2.1
  let b := ((o'.2 * respShift μ k t : ℤ) : ℝ) - t * ((o'.1 : ℝ) * (k ^ 19 : ℕ))
  let T := intervalZ μ t b (k ^ 19) (o'.1 + I.1) (o'.1 + I.2) c₁ uStar ε Cε
  have hmeas : MeasurableSet {ω | ENNReal.ofReal s < T ω} :=
    measurableSet_lt measurable_const (measurable_intervalZ ..)
  have heq : pairLaw F {z | ENNReal.ofReal s < cxFreqArranged μ t k c₁ uStar ε Cε D o ō I p z} =
      P {ω | ENNReal.ofReal s < T ω} :=
    (cxFreq_arranged_mp μ t k D o ō F P hP p).measure_preimage hmeas.nullMeasurableSet
  rw [heq]
  obtain ⟨hab, hlen⟩ := freq_shellIntervals_length (cxFreq_layer_length hk) hI
  refine htail _ _ (by omega) ?_ b s hs
  have hN : 0 ≤ 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) := by positivity
  have hlen' : ((o'.1 : ℝ) + I.2 - ((o'.1 : ℝ) + I.1)) * (k ^ 19 : ℕ) ≤
      2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) := by
    rw [show (o'.1 : ℝ) + I.2 - ((o'.1 : ℝ) + I.1) = (I.2 : ℝ) - I.1 by ring]
    linarith only [hlen, hN]
  simpa only [Int.cast_add, Int.cast_natCast, Nat.cast_pow] using hlen'

open Classical in
/-- Conditional form of x:freq (pl:4956–4972). The threshold is chosen uniformly in the
transverse bound. The interval tail is the tail clause of X7. -/
theorem shellTest_freq_of_tail_of_inputs
    (h_measure_frac_exceed_le : ∀ {Ω : Type} [MeasurableSpace Ω]
        (C c κ lam A a' : ℝ) (_hC : 0 < C) (_hc : 0 < c) (_hκ : 0 < κ) (_hlam : 0 < lam) (_hA : 0 <
        A)
        (_ha' : 0 < a') (δ₀ D : ℝ) (_hδ₀ : 0 < δ₀) (_hD : 0 < D),
        ∃ Z C' : ℝ, 1 ≤ Z ∧ 0 < C' ∧ ∀ n : ℕ, 2 ≤ n → ∀ L : ℕ, 1 ≤ L →
          ∀ {ι : Type} (S : Finset ι) (hI : ι → ℝ) (R : Finset ℕ),
            (S.card : ℝ) ≤ A * Real.log n → a' * Real.log n ≤ R.card → (∀ I ∈ S, 0 < hI I) →
            ∀ (Q : Measure Ω) [IsProbabilityMeasure Q] (V : ι → Ω → ℝ),
              (∀ I, Measurable (V I)) → iIndepFun V Q →
              (∀ I ∈ S, ∀ s : ℝ, 0 ≤ s → Q {ω | s < V I ω} ≤ ENNReal.ofReal (C * Real.exp (-c * s ^
              κ))) →
              Q {ω | δ₀ * R.card < ((R.filter fun j => ∃ I ∈ S,
                  Z * chiRatio (hI I) ((2 : ℝ) ^ j * L) ^ lam < V I ω).card : ℝ)} ≤
                ENNReal.ofReal (C' * (n : ℝ) ^ (-D)))
    (h_one_intervalZ_congr : ∀ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (a b : ℤ)
      (c₁ uStar ε Cε : ℝ) {ω ω' : Config 1}
      (_hω : ∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer L i e) → ω e = ω' e),
      intervalZ μ t h L a b c₁ uStar ε Cε ω =
        intervalZ μ t h L a b c₁ uStar ε Cε ω')
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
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
    ∀ lam : ℝ, 0 < lam → ∀ δ₁ P₀ : ℝ, 0 < δ₁ → 0 < P₀ → ∃ Z : ℝ, 1 ≤ Z ∧
    ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
    ∀ m : ℕ, respLayers (h₀ / 100) k ≤ m → m < 2 * respLayers (h₀ / 100) k →
      pairLaw F {z | ∃ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) m, ∃ ō ∈ siteSet h₀ (k ^
      20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
        δ₁ * (markRadii h₀ k).card < (((markRadii h₀ k).filter fun r =>
          z ∉ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r).card : ℝ)} ≤
        ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-P₀)) := by
  obtain ⟨C, c, κ, hC, hc, hκ, kt, htail⟩ := htail
  obtain ⟨B, hB, hshift⟩ := cxFreq_shift_le μ
  obtain ⟨a', ha', kr, hradii⟩ := markRadii_card_ge h₀ hh₀ hh₀'
  intro lam hlam δ₁ P₀ hδ₁ hP₀
  let α := lam / 2
  have hα : 0 < α := half_pos hlam
  obtain ⟨G, hG, hmaxTail⟩ := cxFreq_max_tail_constants hc hκ hα 39
  let M := 4 * (B + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  let C₁ := G * M * C + Real.exp (c / 2)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hA : 0 < 12 / Real.log 2 := div_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨Z, C', hZ, hC', hgeneric⟩ := h_measure_frac_exceed_le (Ω := PairSample)
    C₁ (c / 2) κ α (12 / Real.log 2) (a' / 20) hC₁ (half_pos hc) hκ hα hA
    (by positivity) δ₁ (P₀ + 10) hδ₁ (by positivity)
  refine ⟨Z, hZ, fun D _ => ⟨36 * C', by positivity, max 2 (max kt kr), ?_⟩⟩
  intro k hk t ht m _ hm
  let n : ℕ := k ^ 20
  let L : ℕ := k ^ 19
  let d := respShift μ k t
  let R := cxFreqExponents h₀ k
  let S := centerShells k
  have hk₂ : 2 ≤ k := (le_max_left _ _).trans hk
  have hk₁ : 1 ≤ k := by omega
  have hk₀ : 0 < k := by omega
  have hkt : kt ≤ k := by omega
  have hkr : kr ≤ k := by omega
  have hn₂ : 2 ≤ n := hk₂.trans (Nat.le_self_pow (by decide) _)
  have hL : 1 ≤ L := one_le_pow₀ hk₁
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have himage : R.image (fun j => 2 ^ j * k ^ 19) = markRadii h₀ k := cxFreq_markRadii_image _ _
  have hRcard : R.card = (markRadii h₀ k).card := by
    rw [← himage, Finset.card_image_of_injective _ (cxFreq_radius_injective hk₀)]
  have hR : (a' / 20) * Real.log (n : ℝ) ≤ R.card := by
    rw [hRcard, show (n : ℝ) = (k : ℝ) ^ 20 by simp [n], Real.log_pow]
    convert hradii k hkr using 1
    ring
  have hS : ((Finset.univ : Finset S).card : ℝ) ≤ (12 / Real.log 2) * Real.log (n : ℝ) := by
    change (S.attach.card : ℝ) ≤ _
    rw [Finset.card_attach]
    exact freq_shellIntervals_card_le hk₂
  have hgeom (I : S) := cxFreq_shell_exponent I.property
  let a (I : S) := Classical.choose (hgeom I)
  have ha (I : S) := Classical.choose_spec (hgeom I)
  let s (I : S) := (2 : ℝ) ^ a I * L
  let E (o ō : Site) := {z : PairSample | δ₁ * (markRadii h₀ k).card <
    (((markRadii h₀ k).filter fun r => z ∉ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r).card :
    ℝ)}
  have hsite (o ō : Site) : pairLaw F (E o ō) ≤ ENNReal.ofReal (C' * (n : ℝ) ^ (-(P₀ + 10))) := by
    let W (I : S) := cxFreqMax μ t k c₁ uStar ε Cε D o ō R (a I) I α
    let V (I : S) (z : PairSample) := (W I z).toReal
    have hW (I : S) : Measurable (W I) :=
      cxFreq_measurable_max μ t k c₁ uStar ε Cε D o ō F P hP R (a I) I α
    have hV (I : S) : Measurable (V I) := (hW I).ennreal_toReal
    have hInd : iIndepFun V (pairLaw F) := by
      refine cxFreq_iIndepFun_of_local (fun e : Bool × RCoord => coordLaw F e.2.1)
        (fun I : S => cxFreqBand L d o ō I) ?_ V hV ?_
      · intro I J e he hf
        by_contra hne
        have hsep := freq_shellIntervals_disjoint I.property J.property (fun h => hne (Subtype.ext
        h))
        have hI := (cxFreq_mem_band (show 0 < L by omega) o ō I e.1 e.2).mp he
        have hJ := (cxFreq_mem_band (show 0 < L by omega) o ō J e.1 e.2).mp hf
        rcases hsep with h | h <;> omega
      · intro I x y hxy
        exact congrArg ENNReal.toReal
          (cxFreq_max_agree μ t k c₁ uStar ε Cε D o ō h_one_intervalZ_congr hk₀ R (a I) I α hxy)
    have htailW (I : S) (u : ℝ) (hu : 0 ≤ u) :
        pairLaw F {z | ENNReal.ofReal u < W I z} ≤ ENNReal.ofReal (C₁ * Real.exp (-(c / 2) * u ^ κ))
        :=
      hmaxTail F μ t k c₁ uStar ε Cε D o ō R (a I) I M C hM.le hC.le
        (fun j hj => cxFreq_entries_poly μ t k hk₁ h₀ hh₀' B hB (hshift k hk₁ t ht) o ō I (a I) (ha
        I).1 j hj)
        (cxFreq_stat_tail F P hP μ t k hk₁ c₁ uStar ε Cε D C c κ
          (htail k hkt t (ht.trans (by norm_num))) o ō I I.property) u hu
    have hfin : ∀ᵐ z ∂pairLaw F, ∀ I : S, W I z ≠ ⊤ :=
      ae_all_iff.mpr fun I => cxFreq_ae_ne_top (pairLaw F) (W I) (half_pos hc) hκ (htailW I)
    have htailV (I : S) (u : ℝ) (hu : 0 ≤ u) :
        pairLaw F {z | u < V I z} ≤ ENNReal.ofReal (C₁ * Real.exp (-(c / 2) * u ^ κ)) := by
      refine (measure_mono_ae ?_).trans (htailW I u hu)
      filter_upwards [hfin] with z hz h
      rw [← ENNReal.ofReal_toReal (hz I)]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu).mpr h
    let : IsProbabilityMeasure (pairLaw F) := by unfold pairLaw; infer_instance
    refine (measure_mono_ae ?_).trans (hgeneric n hn₂ L hL (Finset.univ : Finset S) s R hS hR
      (fun I _ => mul_pos (by positivity) hLpos) (pairLaw F) V hV hInd (fun I _ => htailV I))
    filter_upwards [hfin] with z hz hbad
    change δ₁ * (markRadii h₀ k).card < _ at hbad
    rw [← hRcard, ← himage, Finset.filter_image,
      Finset.card_image_of_injective _ (cxFreq_radius_injective hk₀)] at hbad
    apply lt_of_lt_of_le hbad
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hjR, hjbad⟩ := Finset.mem_filter.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨hjR, ?_⟩
    by_contra! hgood
    apply hjbad
    intro I hI
    let J : S := ⟨I, hI⟩
    have hVJ := hgood J (Finset.mem_univ _)
    have hchi := cxFreq_chi_dyadic (L : ℝ) hLpos (a J) j
    rw [show s J = (2 : ℝ) ^ a J * L from rfl, hchi] at hVJ
    have hWJ : W J z ≤ ENNReal.ofReal (Z * ((2 : ℝ) ^ (j - a J + (a J - j))) ^ α) := by
      rw [← ENNReal.ofReal_toReal (hz J)]
      exact ENNReal.ofReal_le_ofReal hVJ
    rw [show lam = 2 * α by dsimp [α]; ring]
    exact cxFreq_interval_of_max_le h_one_intervalZ_congr μ t k hk₀ h₀ c₁ uStar ε Cε α Z D
      (by linarith only [hZ]) o ō I (a J) j (ha J).1 (ha J).2 hjR z hWJ
  have hM' : respLayers (h₀ / 100) k ≤ n := cxFreq_respLayers_le hk₁ (by linarith only [hh₀'])
  have hm' : m ≤ 2 * n := hm.le.trans (Nat.mul_le_mul_left 2 hM')
  have hm'' : respLayers (h₀ / 100) k ≤ 2 * n := hM'.trans (by omega)
  simpa only [E, n, L, d, Nat.cast_pow, Set.mem_ofPred_eq] using
    cxFreq_site_union (pairLaw F) (by omega) hm' hm'' h₀ C' P₀ hC' E hsite

end FPPCurvature
