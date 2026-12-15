/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Square.Sampling
public import LeanPool.C185WholeSquare.C185Physical.Slices

/-!
# Alternating square events

Product laws for alternating low and high sites and their exterior extensions.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
namespace C185Square

/-- Position of the `j`th even-indexed site in the nine-site window. -/
def evenSite (j : Fin 5) : Fin 9 := ⟨2*j.val,by have := j.isLt; omega⟩

/-- Position of the `j`th odd-indexed site in the nine-site window. -/
def oddSite (j : Fin 4) : Fin 9 := ⟨2*j.val+1,by have := j.isLt; omega⟩
private def paritySite : Fin 5 ⊕ Fin 4 → Fin 9 := Sum.elim evenSite oddSite

private theorem parity_inj : Function.Injective paritySite := by
  rintro (a|a) (b|b) h <;> have he := congrArg Fin.val h
  · apply congrArg Sum.inl; apply Fin.ext; change 2*_=2*_ at he; omega
  · change 2*_=2*_+1 at he; omega
  · change 2*_+1=2*_ at he; omega
  · apply congrArg Sum.inr; apply Fin.ext; change 2*_+1=2*_+1 at he; omega

/-- Heights on the five even positions of the alternating window. -/
abbrev High := Fin 5 → ℝ

/-- Heights on the four odd positions of the alternating window. -/
abbrev Low := Fin 4 → ℝ

/-- Product of five copies of the site measure for the even positions. -/
abbrev highLaw (μ : Measure ℝ) := Measure.pi fun _ : Fin 5 => μ

/-- Product of four copies of the site measure for the odd positions. -/
abbrev lowLaw (μ : Measure ℝ) := Measure.pi fun _ : Fin 4 => μ

private theorem parity_preserves (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : Fin 9 → ℝ => (fun j => x (evenSite j), fun j => x (oddSite j)))
      (oneBlock 8 μ) ((highLaw μ).prod (lowLaw μ)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin 5 ⊕ Fin 4 => μ)).comp
    (sampled_pi μ paritySite parity_inj)

/-- Removing the left/right exterior comparison leaves the inward one at that low. -/
def loPeak (L : Bool) (j : Fin 4) : Fin 5 :=
  if j=0 ∧ L=false then j.succ else j.castSucc

/-- Index of the upper neighbor on the right, or the inward one if that exterior link is off. -/
def hiPeak (R : Bool) (j : Fin 4) : Fin 5 :=
  if j=3 ∧ R=false then j.castSucc else j.succ

/-- The smaller of the two enabled neighboring heights that bound the low site. -/
def cap (L R : Bool) (h : High) (j : Fin 4) := min (h (loPeak L j)) (h (hiPeak R j))

/-- Six interior arrows, with optional left and right outer arrows. The event
is on the literal nine successive heights. The four masks have spans 6, 7, 7 and 8. -/
def alternating (L R : Bool) (s : ℝ) : Set (Fin 9 → ℝ) :=
  {x | ∀ j, x (oddSite j) < s*x (evenSite (loPeak L j)) ∧
              x (oddSite j) < s*x (evenSite (hiPeak R j))}

/-- Fourth-order rate given by the product of the four caps integrated over high sites, times `c ^
4`. -/
def altRate (μ : Measure ℝ) (c : ℝ) (L R : Bool) :=
  c^4 * ∫ h : High, ∏ j : Fin 4, cap L R h j ∂(highLaw μ)

theorem measurable_alternating (L R : Bool) (s : ℝ) : MeasurableSet (alternating L R s) := by
  unfold alternating
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun j => (measurableSet_lt (measurable_pi_apply (oddSite j))
    (measurable_const.mul (measurable_pi_apply (evenSite (loPeak L j))))).inter
    (measurableSet_lt (measurable_pi_apply (oddSite j)) (measurable_const.mul
      (measurable_pi_apply (evenSite (hiPeak R j)))))

/-- Exact finite-width rates for all four positive exterior-extension events
of the four-low anchor, not independent-rate assumptions for overlapping words. -/
theorem alternating_rates {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {c r s : ℝ} (H : C185Physical.LinearTail μ c r) (hs : 0 < s) (hr : s ≤ r) (L R : Bool) :
    (oneBlock 8 μ).real (alternating L R s) = altRate μ c L R * s^4 := by
  let E : Set (High × Low) := {p | ∀ j, p.2 j < s*p.1 (loPeak L j) ∧ p.2 j < s*p.1 (hiPeak R j)}
  have hm : MeasurableSet E := by
    dsimp only [E]; rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    exact (measurableSet_lt ((measurable_pi_apply j).comp measurable_snd)
      (measurable_const.mul ((measurable_pi_apply (loPeak L j)).comp measurable_fst))).inter
      (measurableSet_lt ((measurable_pi_apply j).comp measurable_snd)
      (measurable_const.mul ((measurable_pi_apply (hiPeak R j)).comp measurable_fst)))
  have he := (parity_preserves μ).measureReal_preimage hm.nullMeasurableSet
  change (oneBlock 8 μ).real (alternating L R s) = _ at he
  rw [he,C185Physical.real_prod_apply _ _ E hm]
  have hH : ∀ᵐ h ∂(highLaw μ), ∀ j, h j ∈ Ioc (0:ℝ) 1 :=
    ae_all_iff.mpr fun j => (measurePreserving_eval (fun _ : Fin 5 => μ)
      j).quasiMeasurePreserving.ae H.supported
  calc
    _ = ∫ h : High, ((c*s)^4 * ∏ j : Fin 4, cap L R h j) ∂(highLaw μ) := by
      apply integral_congr_ae
      filter_upwards [hH] with h hb
      have hset : Prod.mk h ⁻¹' E = univ.pi (fun j => Iio (s*cap L R h j)) := by
        ext z
        simp only [E,mem_preimage,mem_ofPred_eq,Set.mem_pi,mem_univ,true_implies,mem_Iio,cap,
          mul_min_of_nonneg _ _ hs.le,lt_min_iff]
      rw [hset,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
      change (∏ j : Fin 4, μ.real (Iio (s*cap L R h j))) = _
      have hcap (j : Fin 4) : cap L R h j ∈ Ioc (0:ℝ) 1 :=
        ⟨lt_min (hb _).1 (hb _).1,(min_le_left ..).trans (hb _).2⟩
      simp_rw [C185Physical.strict_cdf H (mul_nonneg hs.le (hcap _).1.le)
        ((mul_le_of_le_one_right hs.le (hcap _).2).trans hr),← mul_assoc, Finset.prod_mul_distrib]
      simp [mul_pow]
    _ = _ := by rw [integral_const_mul]; unfold altRate; ring

end C185Square
