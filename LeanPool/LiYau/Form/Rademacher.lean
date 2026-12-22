/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicMetric

/-! # Intrinsic Rademacher theorem from compact lattice approximation -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


variable (m : h.Intrinsic d) {f : X → ℝ} {K : Set X}

include m

theorem intrinsic_approx (k : IsCompact K) (l : LipschitzWith 1 f) {ε : ℝ} (p : 0 < ε) :
    ∃ g, h.Admissible d g ∧ ∀ x ∈ K, |g x - f x| ≤ ε := by
  let P := fun g => h.Admissible d g ∧ ∀ y ∈ K, -f y - ε < g y
  have t (x : X) : ∃ g, P g ∧ g x < -f x + ε := by
    obtain ⟨g,b,e,q⟩ := h.intrinsic_minorant d m k l x p
    refine ⟨_,⟨h.admissible_negative d b,fun y hy => ?_⟩,?_⟩
    · linarith [q y hy]
    · linarith
  obtain ⟨M,b⟩ := k.exists_bound_of_continuousOn l.continuous.continuousOn
  have a : ∃ g, P g := by
    refine ⟨_,h.admissible_constant d M,fun y hy => ?_⟩
    have r : |f y| ≤ M := b y hy
    linarith [(abs_le.mp r).1]
  obtain ⟨g,⟨hg,e⟩,r⟩ := h.compact_minimum d k (l.continuous.neg.add continuous_const)
    P (fun _ q => q.1) (fun _ _ i j => ⟨h.admissible_minimum d i.1 j.1,
      fun y hy => lt_min (i.2 y hy) (j.2 y hy)⟩) a t
  refine ⟨_,h.admissible_negative d hg,fun x hx => abs_le.mpr ?_⟩
  have i : g x < -f x + ε := r x hx
  constructor <;> linarith [e x hx,r x hx]

theorem intrinsic_unit (l : LipschitzWith 1 f) : h.Admissible d f := by
  apply h.admissible_of_approx d l.continuous
  intro K k
  obtain ⟨M,b⟩ := k.exists_bound_of_continuousOn l.continuous.continuousOn
  refine ⟨|M|,fun ε he => ?_⟩
  obtain ⟨g,hg,r⟩ := h.intrinsic_approx d m k l he
  refine ⟨_,h.admissible_minimum d (h.admissible_constant d |M|)
    (h.admissible_maximum d (h.admissible_constant d (-|M|)) hg),?_,?_⟩
  · intro x
    exact abs_le.mpr ⟨le_min (by linarith [abs_nonneg M]) (le_max_left _ _),min_le_left _ _⟩
  intro x hx
  have i : |f x| ≤ |M| := (b x hx).trans (le_abs_self _)
  have j := abs_le.mp (r x hx)
  obtain ⟨u,v⟩ := abs_le.mp i
  simp only [abs_le]
  grind

theorem intrinsic_rademacher : h.Rademacher d := by
  intro U g k o l
  obtain ⟨f,t,e⟩ := l.extend_real
  have z : D.LocalDomain univ f ∧ ∀ᵐ x ∂μ, h.localGamma d f x ≤ (k:ℝ)^2 := by
    rcases k.coe_nonneg.eq_or_lt with q|q
    · by_cases j : Nonempty X
      · obtain ⟨x⟩ := j
        have a : f = fun _ => f x := by
          ext y
          exact dist_le_zero.mp (by simpa [← q] using t.dist_le_mul y x)
        rw [a]
        exact ⟨h.local_const _ _,(h.localGamma_constant d _).mono fun _ hx =>
          hx.trans_le (sq_nonneg _)⟩
      exact ⟨fun x _ => (j ⟨x⟩).elim,Eventually.of_forall fun x => (j ⟨x⟩).elim⟩
    have a : LipschitzWith 1 (fun y => f y / (k:ℝ)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,abs_div,abs_of_pos q,
        div_le_iff₀ q]
      simpa [Real.dist_eq,mul_comm] using t.dist_le_mul x y
    obtain ⟨_,i,j⟩ := h.intrinsic_unit d m a
    obtain ⟨r,s⟩ := h.localGamma_smul d i (k:ℝ)
    have v : (fun y => (k:ℝ) * (f y / k)) = f := by ext y; field_simp
    rw [v] at r s
    rw [Measure.restrict_univ] at s
    refine ⟨r,?_⟩
    filter_upwards [s,j] with x hx hy
    rw [hx]
    exact mul_le_of_le_one_right (sq_nonneg _) hy
  constructor
  · intro x hx
    obtain ⟨V,p,i,a,r⟩ := z.1 x (mem_univ _)
    refine ⟨V ∩ U,p.inter o,⟨i,hx⟩,a,?_⟩
    filter_upwards [r] with y hy hi
    rw [hy hi.1,e hi.2]
  have r : h.localGamma d g =ᵐ[μ.restrict U] h.localGamma d f :=
    h.localGamma_local d o (c := 0) (Eventually.of_forall fun x hx => by rw [e hx,add_zero])
  filter_upwards [r,ae_restrict_of_ae z.2] with x hx hi
  rwa [hx]

end
end LiYau.FormData.IsDirichlet
