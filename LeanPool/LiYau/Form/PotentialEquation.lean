/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LocalPotential
public import LeanPool.LiYau.Form.SliceWeak

/-! # The weak equation for every derivative of a finite heat potential -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
variable {χ : X → ℝ} {M : F →L[ℝ] F} {o : X} {R : ℝ}
include K m

theorem potential_slice (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) {ν : Measure X} {T : ℝ}
    (i : ∀ t ∈ Ioo 0 T, ∀ x, Integrable (p t x) ν)
    (l : LipschitzWith 1 χ) (u : ∀ x, |χ x| ≤ 1) (j : tsupport χ ⊆ ball o R)
    (e : ∀ f, ∀ᵐ x ∂μ, D.j (M f) x = χ x * D.j f x)
    {U : Set X} (oU : IsOpen U) (jU : ∀ x ∈ U, χ x = 1)
    (k : ℕ) (ht : t ∈ Ioo 0 T) (φ : F) (w : D.Test U φ) :
    D.mass φ (K.localPotential h ν M (k+1) t) +
      D.energy (K.localPotential h ν M k t) φ = 0 := by
  have I (n : ℕ) := (K.local_potential_jet h d m hA hΛ hδ L i l u j e n ht).1
  have E (a : F) : ∀ᵐ x ∂μ, x ∈ U → D.j (M a) x = D.j a x := by
    filter_upwards [e a] with x hx hx'
    rw [hx,jU x hx',one_mul]
  rw [h.symm,localPotential,localPotential,← (D.mass φ).integral_comp_comm (I (k+1)),
    ← (D.energy φ).integral_comp_comm (I k),← integral_add
      ((D.mass φ).integrable_comp (I (k+1))) ((D.energy φ).integrable_comp (I k))]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  rw [mass_congr w (E _),h.symm φ,energy_congr h.locality oU w (E _),
    K.formRow_equation k ht.1 y,add_neg_cancel]
  rfl

theorem potential_patch (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) {ν : Measure X} {T : ℝ}
    (i : ∀ t ∈ Ioo 0 T, ∀ x, Integrable (p t x) ν) [SFinite ν]
    (z : X) (k : ℕ) {J : Set ℝ} (hj : IsCompact J) (hi : J ⊆ Ioo 0 T)
    {U : Set X} (oU : IsOpen U) (hU : IsCompact (closure U))
    (eq : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → v t =ᵐ[μ] potentialJet p ν k t) :
    ∃ w, D.Lift v J U w ∧ D.Equation J U w := by
  obtain ⟨r,H⟩ := hU.isBounded.subset_ball z
  let R := max r 1
  have pR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  let χ := LiYau.cutoff z R 1
  have l : LipschitzWith 1 χ := by simpa [χ] using cutoff_lip (o := z) (r := R) one_pos
  have j : tsupport χ ⊆ ball z (R+2) :=
    (tsupport_cutoff pR one_pos).trans (closedBall_subset_ball (by linarith))
  have b (x : X) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg (cutoff_mem one_pos x).1]
    exact (cutoff_mem one_pos x).2
  have q (x : X) (hx : x ∈ U) : χ x = 1 :=
    cutoff_one (ball_subset_ball (le_max_left _ _) (H (subset_closure hx)))
  obtain ⟨M,e,_⟩ := (h.intrinsic_compatible d m).multiplier h l b
  have D₁ (n : ℕ) (t : ℝ) (ht : t ∈ J) :=
    (K.local_potential_jet h d m hA hΛ hδ L i l b j e n (hi ht)).2
  refine patch_of_slice hj ?_ (D₁ k) (fun t ht =>
    (D₁ (k+1) t ht).continuousAt.continuousWithinAt) (fun t ht =>
      K.potential_slice h d m hA hΛ hδ L i l b j e oU q k (hi ht))
  filter_upwards [eq] with t he ht
  filter_upwards [he (hi ht),K.local_potential_ae h d m hA hΛ hδ L i l b j e k (hi ht)]
    with x hx hy hx'
  rw [hy,q x hx',one_mul,hx]
end Kernel
end
end LiYau.FormData.IsDirichlet
