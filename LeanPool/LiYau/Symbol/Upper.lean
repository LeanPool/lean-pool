/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Envelope
public import LeanPool.LiYau.Vector.EnvelopeAC
public import LeanPool.LiYau.RightComparison

/-! # Upper gradients for polar paths of a smooth nonnegative symbol -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable {y : X} {γ : ℝ → X} {σ : ℝ → ℝ} {a b u w t r : ℝ}
open LiYau.Envelope
variable {A} {K T : Set X} {L : ℝ}

theorem ACPath.chart (h : A.ACPath γ σ a b) {d : ℕ} {φ : X → EuclideanSpace ℝ (Fin d)}
    (c : CMDiff ∞ φ) (k : IsCompact K) (m : K.Nonempty)
    (t : IsCompact T) (s : T ⊆ interior K) (i : InjOn φ K)
    (l : ∀ x ∈ K, ∀ y ∈ K, ∀ u : EuclideanSpace ℝ (Fin d), √(A.coordForm φ x u u) ≤
      √(A.coordForm φ y u u) + L * ‖u‖ * ‖φ x-φ y‖)
    (j : MapsTo γ (Icc a b) T) (q : Continuous f) (p : A.Contact f) :
    f (γ a) - f (γ b) ≤ ∫ t in a..b, σ t := by
  let R := ∫ t in a..b, σ t
  by_contra! e
  obtain ⟨r,pr,hr⟩ := exists_between (show 0 < (f (γ a) - f (γ b) - R) / (2 + |R|)
    from div_pos (sub_pos.mpr e) (by positivity))
  rw [lt_div_iff₀ (by positivity : 0 < 2+|R|)] at hr
  obtain ⟨n,A,H,M,B,G⟩ := branch_approx c k m t s i l q p pr
  let F := fun t => branch f (cost φ) n (γ t) (A (γ t))
  have C : AbsolutelyContinuousOnInterval F a b :=
    envelope_ac k c.continuous f H M i (by
      rw [uIcc_of_le h.ordered]
      exact fun _ ht => interior_subset (s (j ht))) (h.ac d φ c)
  have w : 0 < 1+r := by linarith
  have P : F a / (1+r) - F b / (1+r) ≤ R := by
    refine h.compare (g:=fun t => F t / (1+r)) ?_ ?_
    · simpa only [div_eq_inv_mul] using (C.const_mul (1+r)⁻¹)
    intro z hz
    refine ⟨scaled φ f n (1+r) (A (γ z)),scaled_smooth c f n _ _,
      (G _ (j hz) _ (H _) (M _)).le,?_⟩
    filter_upwards with v
    change F z / (1+r) - F z / (1+r) ≤ F v / (1+r) - branch f (cost φ) n (γ v) (A (γ z)) / (1+r)
    rw [sub_self]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (M _ (H _)) w.le)
  rw [← sub_div,div_le_iff₀ w] at P
  have left : |F a - f (γ a)| ≤ r := B _ (j (left_mem_Icc.mpr h.ordered))
  have right : |F b - f (γ b)| ≤ r := B _ (j (right_mem_Icc.mpr h.ordered))
  linarith [abs_le.mp left,abs_le.mp right,mul_le_mul_of_nonneg_left (le_abs_self R) pr.le]

variable [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X]

theorem ACPath.upper (h : A.ACPath γ σ 0 1) (q : Continuous f) (p : A.Contact f) :
    f (γ 0) - f (γ 1) ≤ ∫ t in (0:ℝ)..1, σ t := by
  let G := fun z => f (γ z) + ∫ t in (0:ℝ)..z, σ t
  have C : ContinuousOn G (Icc 0 1) :=
    (q.comp_continuousOn h.continuous).add
      ((intervalIntegral.continuousOn_primitive_interval' h.integrable left_mem_uIcc).mono
        Icc_subset_uIcc)
  suffices G 0 ≤ G 1 by
    simp [G] at this
    linarith
  by_contra! R
  obtain ⟨ε,j,e⟩ := exists_between (sub_pos.mpr R)
  have z : G 0 + ε*0 ≤ G 1 + ε*1 := by
    apply compare_right zero_le_one C
    intro u hu
    obtain ⟨φ,K,L,c,k,m,i,l⟩ := A.coord_patch (γ u) toEuclidean
    obtain ⟨T,t,v,s⟩ := exists_compact_subset isOpen_interior m
    have d : ∀ᶠ z in 𝓝 u, z ∈ Icc (0:ℝ) 1 → γ z ∈ T :=
      eventually_nhdsWithin_iff.mp
        (h.continuous u (Ico_subset_Icc_self hu) (mem_interior_iff_mem_nhds.mp v))
    obtain ⟨δ,pδ,g⟩ := Metric.mem_nhds_iff.mp d
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u pδ),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu.2)] with w hw ow ew
    have a : u < w := hw
    have J : Icc u w ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hu.1 ew.le
    have B : MapsTo γ (Icc u w) T := by
      intro z hz
      refine g (Metric.mem_ball.mpr ?_) (J hz)
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
      exact lt_of_le_of_lt (sub_le_sub_right hz.2 _) ((le_abs_self _).trans_lt
        (by simpa [mem_ball,Real.dist_eq] using ow : |w-u| < δ))
    have r := h.restrict a.le J
    have y := r.chart c k ⟨_,interior_subset m⟩ t s i l B q p
    have o := h.restrict hu.1 (Icc_subset_Icc le_rfl hu.2.le)
    have E := intervalIntegral.integral_add_adjacent_intervals o.integrable r.integrable
    unfold G
    linarith [mul_lt_mul_of_pos_left a j]
  linarith

theorem SubunitDistance.upper (h : A.SubunitDistance) (q : Continuous f) (p : A.Contact f) :
    LipschitzWith 1 f := by
  have l (x y : X) : f x - f y ≤ dist x y := by
    apply (h x y).2
    rintro _ ⟨γ,σ,k,rfl,rfl,rfl⟩
    exact k.upper q p
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  exact ⟨by linarith [l y x,dist_comm x y],l x y⟩

end DiffusionSymbol
end
end LiYau
