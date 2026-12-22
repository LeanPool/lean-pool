/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.RowMultiplier
public import LeanPool.LiYau.Form.PotentialJet
public import LeanPool.LiYau.L2Dominated

/-! # Local form-valued integrals of arbitrary finite potentials -/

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


/-- Integrate the transformed form-valued time-derivative row against the measure. -/
def localPotential (ν : Measure X) (M : F →L[ℝ] F) (k : ℕ) (t : ℝ) :=
  ∫ y, M (K.formRow k t y) ∂ν

include K m

theorem local_potential_jet (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) {ν : Measure X} {T : ℝ}
    (i : ∀ t ∈ Ioo 0 T, ∀ x, Integrable (p t x) ν)
    (l : LipschitzWith 1 χ) (u : ∀ x, |χ x| ≤ 1) (j : tsupport χ ⊆ ball o R)
    (e : ∀ f, ∀ᵐ x ∂μ, D.j (M f) x = χ x * D.j f x)
    (k : ℕ) (ht : t ∈ Ioo 0 T) :
    Integrable (fun y => M (K.formRow k t y)) ν ∧
    HasDerivAt (K.localPotential h ν M k) (K.localPotential h ν M (k+1) t) t := by
  obtain ⟨a,ha,at'⟩ := exists_between ht.1
  obtain ⟨b,tb,bT⟩ := exists_between ht.2
  obtain ⟨c,bc,cT⟩ := exists_between bT
  have ab := at'.trans tb
  have I := i c ⟨(ha.trans ab).trans bc,cT⟩ o
  have C (n : ℕ) (s : ℝ) (hs : 0 < s) : Continuous (fun y => M (K.formRow n s y)) :=
    M.continuous.comp (K.formRow_continuous n hs)
  obtain ⟨B,H⟩ := K.localized_jet h d m hA hΛ hδ L k ha ab bc l u j e
  have V : Integrable (fun y => M (K.formRow k t y)) ν :=
    (I.const_mul B).mono' (C k t ht.1).aestronglyMeasurable
      (Eventually.of_forall (H _ ⟨at'.le,tb.le⟩))
  obtain ⟨D₁,E⟩ := K.localized_jet h d m hA hΛ hδ L (k+1) ha ab bc l u j e
  refine ⟨V,?_⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := t)
    (F := fun s y => M (K.formRow k s y)) (F' := fun s y => M (K.formRow (k+1) s y))
    (bound := fun y => D₁ * p c o y) (Ioo_mem_nhds at' tb)
    ((eventually_gt_nhds ht.1).mono fun s hs => (C k s hs).aestronglyMeasurable)
    V (C (k+1) t ht.1).aestronglyMeasurable
    (Eventually.of_forall fun y s hs => E _ (Ioo_subset_Icc_self hs) y)
    (I.const_mul D₁) (Eventually.of_forall fun y s hs =>
      M.hasFDerivAt.comp_hasDerivAt _ (K.formRow_deriv k (ha.trans hs.1) y))).2

theorem local_potential_ae (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) {ν : Measure X} {T : ℝ}
    (i : ∀ t ∈ Ioo 0 T, ∀ x, Integrable (p t x) ν) [SFinite ν]
    (l : LipschitzWith 1 χ) (u : ∀ x, |χ x| ≤ 1) (j : tsupport χ ⊆ ball o R)
    (e : ∀ f, ∀ᵐ x ∂μ, D.j (M f) x = χ x * D.j f x)
    (k : ℕ) (ht : t ∈ Ioo 0 T) :
    ⇑(D.j (K.localPotential h ν M k t)) =ᵐ[μ] fun x => χ x * potentialJet p ν k t x := by
  obtain ⟨a,ha,at'⟩ := exists_between ht.1
  obtain ⟨b,tb,bT⟩ := exists_between ht.2
  obtain ⟨c,bc,cT⟩ := exists_between bT
  have ab := at'.trans tb
  have I := i c ⟨(ha.trans ab).trans bc,cT⟩ o
  obtain ⟨B,hB,H⟩ := K.jet_window h d m hA hΛ hδ L k ha ab bc o R
  let g (y x : X) := χ x * iteratedDeriv k (fun s => p s x y) t
  have F : Continuous (Function.uncurry g) :=
    (l.continuous.comp continuous_snd).mul ((K.point_joint k).comp_continuous
      (f := fun q : X × X => (t,q.2,q.1)) (by fun_prop) (fun _ => ⟨ht.1,mem_univ _⟩))
  have V := (K.local_potential_jet h d m hA hΛ hδ L i l u j e k ht).1
  rw [localPotential,← D.j.integral_comp_comm V]
  have P (y x : X) : |g y x| ≤ B * p c o y := by
    unfold g
    by_cases b : x ∈ ball o R
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (u x)).trans
        (H _ ⟨at'.le,tb.le⟩ x (ball_subset_closedBall b) y)
    · rw [image_eq_zero_of_notMem_tsupport (mt (@j _) b),zero_mul,abs_zero]
      exact mul_nonneg hB.le (K.pos _ ((ha.trans ab).trans bc) _ _).le
  refine (dominated_L2_ae (D.j.integrable_comp V) F.measurable (I.const_mul B) P ?_).trans ?_
  · intro y
    filter_upwards [e (K.formRow k t y),K.point_version k ht.1 y] with x hx hy
    rw [hx,hy,K.point_symm k ht.1 y x]
  · filter_upwards with x
    unfold g potentialJet
    rw [integral_const_mul]
end Kernel
end
end LiYau.FormData.IsDirichlet
