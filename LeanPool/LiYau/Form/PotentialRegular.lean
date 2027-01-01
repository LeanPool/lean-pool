/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PositiveIff
public import LeanPool.LiYau.Form.Caloric

/-! # Every time derivative of a finite heat potential is a regular solution -/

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
variable [Nonempty X] {I : Set ℝ} {T : ℝ}

open scoped ContDiff
include K m

theorem potential_regular (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hi : IsOpen I) (hc : OrdConnected I)
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ I) (hp : ∀ t ∈ I, 0 < t)
    {ν : Measure X} [SFinite ν] (i : ∀ t ∈ I, ∀ x, Integrable (p t x) ν) (k : ℕ) :
    D.RegularOn I univ (potentialJet p ν k) (potentialJet p ν (k+1)) := by
  let z := Classical.arbitrary X
  have E (t : ℝ) (ht : t ∈ I) : ∃ T : ℝ, t ∈ Ioo 0 T ∧ Ioo 0 T ⊆ I := by
    obtain ⟨T,_,q,j⟩ := strip_window hi hc h0 hp isCompact_singleton (singleton_subset_iff.mpr ht)
    exact ⟨T,q (mem_singleton _),j⟩
  have H (n : ℕ) (t : ℝ) (ht : t ∈ I) (x : X) :
      ContinuousAt (fun q : ℝ × X => potentialJet p ν n q.1 q.2) (t,x) ∧
      HasDerivAt (fun s => potentialJet p ν n s x) (potentialJet p ν (n+1) t x) t := by
    obtain ⟨T,b,j⟩ := E _ ht
    exact (K.potential_jet_regular h d m hA hΛ hδ L (fun t ht => i t (j ht)) n b x).2
  have C (n : ℕ) : ContinuousOn (fun q : ℝ × X => potentialJet p ν n q.1 q.2) (I ×ˢ univ) :=
    fun q hq => (H n q.1 hq.1 q.2).1.continuousWithinAt
  refine ⟨⟨?_,?_⟩,⟨fun n => potentialJet p ν (k+n),rfl,rfl,fun n =>
    ⟨C _,fun t ht x _ => (H _ t ht x).2⟩⟩,?_⟩
  · classical
    convert (C k).measurable_piecewise (g := fun _ => 0)
      continuousOn_const (hi.measurableSet.prod MeasurableSet.univ) using 1
    ext x
    simp [indicator,piecewise]
  · intro J hj _ j U o c _
    obtain ⟨T,_,b,f⟩ := strip_window hi hc h0 hp hj j
    exact K.potential_patch h d m hA hΛ hδ L (ν := ν) (fun t ht => i t (f ht)) z k hj b o c
      (Eventually.of_forall fun _ _ => EventuallyEq.rfl)
  intro ψ B hψ hK _
  obtain ⟨r,Hr⟩ := hK.isBounded.subset_ball z
  let R := max r 1
  have pR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  let χ := LiYau.cutoff z R 1
  have l : LipschitzWith 1 χ := by simpa [χ] using cutoff_lip (o := z) (r := R) one_pos
  have j : tsupport χ ⊆ ball z (R+2) :=
    (tsupport_cutoff pR one_pos).trans (closedBall_subset_ball (by linarith))
  have b (x : X) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg (cutoff_mem one_pos x).1]
    exact (cutoff_mem one_pos x).2
  obtain ⟨M,e,_⟩ := (h.intrinsic_compatible d m).multiplier h l b
  obtain ⟨P,hP⟩ := hK.exists_bound_of_continuous hψ.continuous
  obtain ⟨N,w,_⟩ := (h.intrinsic_compatible d m).multiplier h hψ (M := P)
    (fun x => by simpa using hP x)
  let f (n : ℕ) := K.localPotential h ν M n
  have Q (n : ℕ) (t : ℝ) (ht : t ∈ I) : HasDerivAt (f n) (f (n+1) t) t := by
    obtain ⟨T,b₀,j₀⟩ := E _ ht
    exact (K.local_potential_jet h d m hA hΛ hδ L (fun t ht => i t (j₀ ht)) l b j e n b₀).2
  have S (k : ℕ) : ContDiffOn ℝ ∞ (f k) I := by
    apply contDiffOn_infty.mpr
    intro n
    induction n generalizing k with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      exact fun t ht => (Q k t ht).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hi]
      exact ⟨fun t ht => (Q k t ht).differentiableAt.differentiableWithinAt,
        by simp,(ih (k+1)).congr fun t ht => (Q k t ht).deriv⟩
  refine ⟨N ∘ f k,N.contDiff.comp_contDiffOn (S k),?_⟩
  intro t ht
  obtain ⟨T,b₀,j₀⟩ := E _ ht
  filter_upwards [w (f k t),K.local_potential_ae h d m hA hΛ hδ L (fun t ht => i t (j₀ ht))
    l b j e k b₀] with x hx hy
  erw [Function.comp_apply,hx]
  by_cases hx' : x ∈ tsupport ψ
  · have u : χ x = 1 := cutoff_one (ball_subset_ball (le_max_left _ _) (Hr hx'))
    unfold f
    erw [hy,u,one_mul]
  · simp [image_eq_zero_of_notMem_tsupport hx']
end Kernel
end
end LiYau.FormData.IsDirichlet
