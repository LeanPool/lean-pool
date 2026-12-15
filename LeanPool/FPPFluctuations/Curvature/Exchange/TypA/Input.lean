/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Channel
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Adapters to the option floor and approaching-walk hypotheses of pl:4677–4686. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The two-sided estimate on infima of option minima implies the pointwise lower floor. -/
theorem typA_optionFloor_of_near (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (o : Site) (a ρ : ℝ) (ha : a ≤ ρ) (ω : RSample)
    (h : ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
      ∃ v M : ℝ,
        (⨅ (y : ℤ) (w : ℤ),
          optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w) = (v : EReal) ∧
        levelMin μ t L pr J (primaryField ω) = (M : EReal) ∧ |v - M| ≤ a) :
    OptionFloor μ t L d pr o ρ ω := by
  intro J κ hκ y w
  obtain ⟨v, M, hv, hM, hnear⟩ := h J κ hκ
  have hle : (v : EReal) ≤ optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w := by
    rw [← hv]
    exact (iInf_le _ y).trans (iInf_le _ w)
  rw [hM]
  calc
    (M : EReal) ≤ (v : EReal) + (ρ : EReal) := by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith only [(abs_le.mp hnear).1, ha]
    _ ≤ _ := add_le_add_left hle _

/-- Increasing the polylogarithmic slack and restricting the approach to the central transition
preserve the encounter needed by the exchange input. -/
theorem typA_encounter_of_mem_encounterSet (μ : PtNorm 1) (t : ℝ) (n L : ℕ)
    (i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal) (p P R : ℝ) (o : ℤ × ℤ) (ω : Config 1)
    (hp : p ≤ P) (hL : 0 < L)
    (h : o ∈ encounterSet μ t n L i₀ i₁ f g p R ω) :
    IsEncounter μ t L i₀ i₁ f g P 0 o.1 (o.2 * ⌊scaleW μ L t⌋₊) ω := by
  classical
  unfold encounterSet at h
  have he := (Finset.mem_filter.mp h).2.2.2.2
  obtain ⟨a, b, y, π, π', hπ, hd⟩ := he
  refine ⟨a, b, y, π, π', ?_, hd⟩
  intro J
  obtain ⟨hleft, hright, htop, hbot, hcost, hh, _⟩ := hπ J
  have hLR : 0 < (L : ℝ) := by exact_mod_cast hL
  refine ⟨hleft, hright, htop, hbot, hcost.trans ?_, hh.trans ?_, ?_⟩
  · apply add_le_add_right
    exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right hp ((FPPLattice.Provider.scaleR_spec
    μ hLR t).1).le)
  · exact mul_le_mul_of_nonneg_right hp (scaleW_pos μ hLR t).le
  · intro j _ _ hj hj'
    exact (not_le_of_gt hLR (hj.trans hj')).elim

/-- The mark radii and the exponents in the good-marks estimates index the same finite family. -/
theorem typA_markRadii_image (h₀ : ℝ) (hh₀ : 0 ≤ h₀) {k : ℕ} (hk : 0 < k) :
    (radiiExps (k ^ 20) (k ^ 19) (h₀ / 8) (h₀ / 4)).image (fun i => 2 ^ i * k ^ 19) =
      markRadii h₀ k := by
  classical
  ext r
  simp only [Finset.mem_image, mem_markRadii_iff]
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn : (1 : ℝ) ≤ (k : ℝ) ^ 20 := one_le_pow₀ (by exact_mod_cast hk)
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp (by simpa only [radiiExps] using hi :
      i ∈ (Finset.range (k ^ 20 + 1)).filter fun j =>
        ((k ^ 20 : ℕ) : ℝ) ^ (1 - h₀ / 4) ≤ (2 : ℝ) ^ j * (k ^ 19 : ℕ) ∧
        (2 : ℝ) ^ j * (k ^ 19 : ℕ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - h₀ / 8))
    simp only [Nat.cast_pow] at hlo hhi
    have hu : (2 : ℝ) ^ i * (k : ℝ) ^ 19 ≤ (k : ℝ) ^ 20 := hhi.trans (by
      conv_rhs => rw [← Real.rpow_one ((k : ℝ) ^ 20)]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith))
    have hpow : (2 : ℝ) ^ i ≤ k := by
      apply le_of_mul_le_mul_right _ (pow_pos hkR 19)
      simpa only [pow_succ, mul_comm (k : ℝ)] using hu
    have hi' : i ≤ k := Nat.lt_two_pow_self.le.trans (by exact_mod_cast hpow)
    exact ⟨i, hi', rfl, by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hlo,
      by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hhi⟩
  · rintro ⟨i, hi, rfl, hlo, hhi⟩
    refine ⟨i, ?_, rfl⟩
    unfold radiiExps
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans (Nat.le_self_pow (by decide) _))), ?_⟩
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using And.intro hlo hhi

/-- Two samples with two radius tests each consume four equal portions of the input failure budget.
-/
theorem typA_filter_four {ι : Type*} (R : Finset ι) (δ : ℝ)
    (a b c d input : ι → Prop) [DecidablePred a] [DecidablePred b] [DecidablePred c]
    [DecidablePred d] [DecidablePred input]
    (ha : (1 - δ / 4) * R.card ≤ ((R.filter a).card : ℝ))
    (hb : (1 - δ / 4) * R.card ≤ ((R.filter b).card : ℝ))
    (hc : (1 - δ / 4) * R.card ≤ ((R.filter c).card : ℝ))
    (hd : (1 - δ / 4) * R.card ≤ ((R.filter d).card : ℝ))
    (h : ∀ i ∈ R, a i → b i → c i → d i → ¬ input i) :
    ((R.filter input).card : ℝ) ≤ δ * R.card := by
  classical
  let A := R.filter fun i => ¬ a i
  let B := R.filter fun i => ¬ b i
  let C := R.filter fun i => ¬ c i
  let D := R.filter fun i => ¬ d i
  have hs : R.filter input ⊆ A ∪ B ∪ C ∪ D := by
    intro i hi
    obtain ⟨hiR, hi⟩ := Finset.mem_filter.mp hi
    simp only [A, B, C, D, Finset.mem_union, Finset.mem_filter, hiR, true_and]
    by_contra hn
    push Not at hn
    exact h i hiR hn.1.1.1 hn.1.1.2 hn.1.2 hn.2 hi
  have hcount : (R.filter input).card ≤ A.card + B.card + C.card + D.card :=
    (Finset.card_le_card hs).trans <| (Finset.card_union_le ..).trans <|
      Nat.add_le_add_right ((Finset.card_union_le ..).trans
        (Nat.add_le_add_right (Finset.card_union_le ..) _)) _
  have hx : ((R.filter input).card : ℝ) ≤ (A.card : ℝ) + B.card + C.card + D.card := by
    exact_mod_cast hcount
  have hpart (p : ι → Prop) [DecidablePred p] :
      ((R.filter p).card : ℝ) + (R.filter fun i => ¬ p i).card = R.card := by
    exact_mod_cast R.card_filter_add_card_filter_not p
  linarith only [hx, ha, hb, hc, hd, hpart a, hpart b, hpart c, hpart d]

/-- The cutoffs of a retained site are among those of the extended option-minimum estimate. -/
theorem typA_optionKind_ext_of_site {h : ℝ} {n L d m : ℕ} {o : Site} (ho : o ∈ siteSet h n L d m)
    (hd : (d : ℝ) ≤ (n : ℝ) ^ 3 / 2) {κ : OptionKind} (hκ : κ.IsAdmissible (siteCell d o.2)) :
    κ.IsExtAdmissible n := by
  classical
  unfold siteSet at ho
  have hy := (Finset.mem_filter.mp ho).2.2.2
  rcases hκ with h | ⟨z, hz, hcut, hdisp⟩
  · exact Or.inl h
  · refine Or.inr ⟨↑(z : ℝ), hcut, hdisp, Or.inr (Or.inr ⟨z, ?_, rfl⟩)⟩
    obtain ⟨hl, hh⟩ := Finset.mem_Ico.mp hz
    have hl' : (o.2 : ℝ) * d ≤ (z : ℝ) := by exact_mod_cast hl
    have hh' : (z : ℝ) < ((o.2 : ℝ) + 1) * d := by exact_mod_cast hh
    have hn₀ : 0 ≤ (n : ℝ) ^ 3 := by positivity
    have hh'' : (z : ℝ) < (o.2 : ℝ) * d + d := by simpa only [add_mul, one_mul] using hh'
    apply abs_le.mpr
    constructor
    · linarith only [hl', (abs_le.mp hy).1, hn₀]
    · linarith only [hh'', (abs_le.mp hy).2, hd]


/-- A polynomial bound on the number of retained sites, used to sum overwhelming-probability
estimates over pairs. -/
theorem typA_siteSet_card_le {h : ℝ} {n L d m : ℕ} (hn : 1 ≤ n) (hm : m ≤ 2 * n) :
    ((siteSet h n L d m).card : ℝ) ≤ 6 * (n : ℝ) ^ 4 := by
  classical
  unfold siteSet
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₃ : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hnR
  have hI : ((Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3)).card : ℝ) ≤ 3 * (n : ℝ) ^ 3 := by
    have hc : (Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3)).card = 2 * n ^ 3 + 1 := by
      rw [Int.card_Icc]
      have he : (n : ℤ) ^ 3 + 1 - -((n : ℤ) ^ 3) = ((2 * n ^ 3 + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [he, Int.toNat_natCast]
    rw [hc]
    push_cast
    linarith only [hn₃]
  calc
    _ ≤ (((Finset.range m ×ˢ Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le ..)
    _ ≤ (2 * (n : ℝ)) * (3 * (n : ℝ) ^ 3) := by
      rw [Finset.card_product, Finset.card_range, Nat.cast_mul]
      exact mul_le_mul (by exact_mod_cast hm) hI (by positivity) (by positivity)
    _ = _ := by ring

/-- The layer-end estimates can use the same larger polylogarithmic slack as the option and
encounter estimates. -/
theorem typA_layerEnds_mono {μ : PtNorm 1} {t R a a' b b' : ℝ} {L : ℕ} {ω : Config 1}
    (h : LayerEndsAt μ t L R a b ω) (ha : a ≤ a') (hb : b ≤ b') :
    LayerEndsAt μ t L R a' b' ω := by
  intro i v hv₁ hv₂ hi₁ hi₂
  obtain ⟨⟨p, hp, hp₁, hp₂⟩, ⟨q, hq, hq₁, hq₂⟩⟩ := h i v hv₁ hv₂ hi₁ hi₂
  exact ⟨⟨p, hp, hp₁.trans ha, fun x hx => (hp₂ x hx).trans hb⟩,
    ⟨q, hq, hq₁.trans ha, fun x hx => (hq₂ x hx).trans hb⟩⟩

/-- Enlarging the transverse range constant preserves the two-sided centre estimate. -/
theorem typA_centerBound_mono {μ : PtNorm 1} {t r C D : ℝ} {L d : ℕ} {pr : LayerProblem}
    {o : Site} {ω : RSample} (hr : 0 < r) (hCD : C ≤ D) (h : CenterBound μ t L d pr o r C ω) :
    CenterBound μ t L d pr o r D ω := by
  intro J W hW hvis
  obtain ⟨hY, hQ, hM⟩ := h J W hW hvis
  have hQr := (FPPLattice.Provider.scaleR_spec μ hr t).1
  refine ⟨fun i hi hu => (hY i hi hu).trans hCD, ?_, ?_⟩
  · intro i j hij hj hiU hjU
    exact (hQ i j hij hj hiU hjU).trans (mul_le_mul_of_nonneg_right hCD hQr.le)
  · intro i j hi hj hiU hjU v hv huv
    have hv₀ := (abs_nonneg _).trans huv
    exact (hM i j hi hj hiU hjU v hv huv).trans
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (by positivity) _))

/-- The window radius is polynomially larger than the layer length. -/
theorem typA_radius_ratio {h₀ : ℝ} {k r : ℕ} (hk : 0 < k) (hr : r ∈ markRadii h₀ k) :
    ((k : ℝ) ^ 20) ^ (1 / 20 - h₀ / 4) ≤ (r : ℝ) / (k : ℝ) ^ 19 := by
  let n : ℝ := (k : ℝ) ^ 20
  have hn : 0 < n := by dsimp [n]; positivity
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hL : (k : ℝ) ^ 19 = n ^ (19 / 20 : ℝ) := by
    dsimp [n]
    rw [← Real.rpow_natCast (k : ℝ) 20, ← Real.rpow_mul hkR.le]
    norm_num
  apply (le_div_iff₀ (pow_pos hkR _)).mpr
  rw [hL, ← Real.rpow_add hn, show 1 / 20 - h₀ / 4 + 19 / 20 = 1 - h₀ / 4 by ring]
  exact ((mem_markRadii_iff h₀ k r).mp hr).choose_spec.2.2.1

/-- The time margins on the two sides imply that both window cuts lie inside the problem. -/
theorem typA_window_cuts {L r i m : ℕ} {h : ℝ} (hL : 0 < L) (hi : i ≤ m) (hh : h ≤ 1)
    (hl : (r : ℝ) ≤ (i : ℝ) * L) (hr : (r : ℝ) ≤ ((m - i : ℕ) : ℝ) * L) :
    ⌊h * r / L⌋₊ ≤ i ∧ i + ⌊h * r / L⌋₊ ≤ m := by
  have hL' : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hr' : h * r ≤ (r : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) r)
  constructor
  · exact Nat.floor_le_of_le ((div_le_iff₀ hL').mpr (hr'.trans hl))
  · have H : ⌊h * r / L⌋₊ ≤ m - i :=
      Nat.floor_le_of_le ((div_le_iff₀ hL').mpr (hr'.trans hr))
    omega

end FPPCurvature
