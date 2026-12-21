/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzziIntegratedBudget

/-! Supports the binary-movie formalization, beginning with `price`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
variable (g : X → X → ℝ) (hg : ∀ j i, g j i ∈ Icc 0 1)
local notation "P" => palmPass C b g hg
/-- Dissipation-and-entrance cost allowance with a logarithmic dependence on the cutoff. -/
def price (Λ : ℝ) := dissipation C/2+pastIntensity C b g hg*(1+Real.log Λ)+3/2
theorem local_marked_budget {Λ L R : ℝ} (hΛ : 1 ≤ Λ) (peak : ∀ i,
    exits C i ≤ Λ) (hL : 0 ≤ L) (hlr : L ≤ R)
    (hp : ∀ t ∈ Icc 0 R, ∀ i, 0 < ageRow P t i) (a : Inside b → X → ℝ) (ha : ∀ i e, a i e ∈ Icc 0 1)
    (hs : ∀ t ∈ Icc L R, 0 < successDensity P a t) :
    (∫ t in L..R,A62U12.scoreEnergy (successDensity P a)
      (selectedSlope P a) t) ≤ price C b g hg Λ := by
  let F:=cash C b g hg;let d:=cashRate C b g hg;let H:=allowance C b g hg Λ
  let E:=A62U12.scoreEnergy (successDensity P a) (selectedSlope P a)
  have ce : ContinuousOn E (Icc L R) := by
    have c1 : Continuous (successDensity P
      a) := continuous_iff_continuousAt.mpr fun t => (success_slope P a t).continuousAt
    have c2 : Continuous (selectedSlope P
      a) := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun e _ =>
      ((continuous_iff_continuousAt.mpr (fun t =>
        (row_sensitivity P t i).continuousAt)).mul continuous_const).mul continuous_const
    exact (((c1.add (continuous_id.mul c2)).pow 2).continuousOn).div c1.continuousOn (fun t h =>
      (hs t h).ne')
  have h0r:=hL.trans hlr
  have hd (t : ℝ) (h : t∈Icc 0 R) : HasDerivAt F (d t) t:=cash_deriv C b g hg t (hp t h)
  have cF : ContinuousOn F (Icc 0 R) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have cH : Continuous H:=allowance_cont C b g hg Λ
  have rate (t : ℝ) (h : t∈Icc 0 R) : d t+2*E t≤H t :=
    marked_entropy_rate C b g hg Λ (lt_of_lt_of_le zero_lt_one hΛ) peak a ha t h.1 (hp t h)
  have posE (t : ℝ) (ht : t∈Icc 0 R) : 0≤E t := div_nonneg (sq_nonneg _) (success_le_exit P a ha t
    ht.1).1
  have c1 : F L-F 0≤∫ t in 0..L,H t :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hL (cF.mono (Icc_subset_Icc_right hlr))
      (fun t ht => (hd t ⟨ht.1.le,ht.2.le.trans
        hlr⟩).hasDerivWithinAt) (cH.continuousOn.integrableOn_Icc)
      (fun t ht => by have h : t∈Icc 0 R:=⟨ht.1.le,ht.2.le.trans hlr⟩;linarith [rate t h,posE t h])
  have c2 : F R-F L≤∫ t in L..R,H t-2*E t :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hlr (cF.mono (Icc_subset_Icc_left hL))
      (fun t ht => (hd t ⟨hL.trans ht.1.le,ht.2.le⟩).hasDerivWithinAt)
      (cH.continuousOn.sub (continuousOn_const.mul ce)).integrableOn_Icc
      (fun t ht => by linarith [rate t ⟨hL.trans ht.1.le,ht.2.le⟩])
  rw [intervalIntegral.integral_sub (cH.intervalIntegrable ..) ((uIcc_of_le hlr ▸
    ce).intervalIntegrable.const_mul _),intervalIntegral.integral_const_mul] at c2
  have add:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (a:=0)
      (b:=L) (c:=R) (cH.intervalIntegrable ..) (cH.intervalIntegrable ..)
  have total:=allowance_budget C b g hg hΛ peak h0r
  have init:=cash_initial C b g hg (lt_of_lt_of_le zero_lt_one hΛ) peak
  have floor:=cash_floor C b g hg R h0r
  unfold price;change (∫ t in L..R,E t)≤_
  change F 0≤_ at init;change -1≤F R at floor;change (∫ t in 0..R,H t)≤_ at total
  linarith
theorem marked_adjacent_inverse {Λ B u s : ℝ} (hΛ : 1 ≤ Λ) (peak : ∀ i, exits C i ≤ Λ)
    (hu : 0 < u) (hs : 0 < s) (hl : 0 < B - s) (a : Inside b → X → ℝ)
    (ha : ∀ i e, a i e ∈ Icc 0 1) (hp : ∀ t ∈ Icc 0 (B + s), ∀ i, 0 < ageRow P t i)
    (hf : ∀ t ∈ Icc (B - s) (B + s), 0 < successDensity P a t) :
    (2 * B * (B - s) / (u * s ^ 2)) *
        (A62U12.gap (u * (∫ t in B..B + s, successDensity P a t))
            (u * (∫ t in B - s..B, successDensity P a t))) ^
          2 ≤
      price C b g hg Λ := by
  refine
    A62U12.fisher_from_adjacent_bins (successDensity P a) (selectedSlope P a) hu hs hl hf
      (fun t _ => success_slope P a t) ?_ le_rfl le_rfl ?_
  · exact
      (continuous_finsetSum _ fun i _ =>
          continuous_finsetSum _ fun e _ =>
            ((continuous_iff_continuousAt.mpr
                      (fun t => (row_sensitivity P t i).continuousAt)).mul
                  continuous_const).mul
              continuous_const).continuousOn
  · intro l r h1 h2 h3
    exact
      local_marked_budget C b g hg hΛ peak (hl.le.trans h1) h2
        (fun t ht => hp t ⟨ht.1, ht.2.trans h3⟩) a ha
        (fun t ht => hf t ⟨h1.trans ht.1, ht.2.trans h3⟩)
end A62U12.Ideal
