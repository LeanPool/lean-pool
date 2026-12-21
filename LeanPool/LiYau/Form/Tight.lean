/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicA
public import LeanPool.LiYau.Form.PatchCompare

/-! # Uniform tightness of evolved bounded sets from the first moment -/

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
include K m

theorem first_moment (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (x : X) :
    Integrable (fun z => dist x z * p t x z) μ ∧
    ∫ z, dist x z * p t x z ∂μ ≤ Real.sqrt Λ * t + 2 * Real.sqrt (A*t) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicGradient h d m
  have a : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  rw [← K.intrinsicHeat_pos_eq h d m ht]
  exact (G.moment hA hΛ hδ a ht x).2

theorem tight_indicator (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (z : X)
    (j : Bornology.IsBounded E) (i : MeasurableSet E) (k : μ E < ⊤)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : Set X, IsCompact B ∧ E ⊆ B ∧
      ∀ s ∈ Ioc 0 t, ∀ᵐ x ∂μ, x ∉ B →
        h.heat s (indicatorConstLp 2 i k.ne (1:ℝ)) x ≤ ε := by
  let : ProperSpace X := h.intrinsic_proper d m
  obtain ⟨R,r⟩ := j.subset_ball z
  let M := Real.sqrt Λ * t + 2 * Real.sqrt (A*t)
  let H := M / ε
  have hm : 0 < M := by unfold M; positivity
  have hh : 0 < H := div_pos hm he
  refine ⟨closedBall z (H+R),isCompact_closedBall _ _,r.trans
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))),?_⟩
  intro s hs
  filter_upwards [K.heat_indicator h i k hs.1] with x hx hx'
  rw [hx,show (fun y => p s y x) = p s x from funext fun y => K.symm s hs.1 y x]
  obtain ⟨J,T⟩ := K.first_moment h d m hA hΛ hδ L hs.1 x
  have B : Real.sqrt Λ * s + 2 * Real.sqrt (A*s) ≤ M :=
    add_le_add (mul_le_mul_of_nonneg_left hs.2 (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs.2 hA.le))
        (by norm_num))
  apply le_of_mul_le_mul_left _ hh
  rw [← integral_const_mul,show H*ε = M from div_mul_cancel₀ _ he.ne']
  refine le_trans ?_ ((setIntegral_le_integral (s := E) J (Eventually.of_forall fun y =>
    mul_nonneg dist_nonneg (K.pos _ hs.1 x y).le)).trans (T.trans B))
  apply integral_mono_ae ((K.integrable hs.1 x).integrableOn.const_mul _) J.integrableOn
  filter_upwards [ae_restrict_mem i] with y hy
  apply mul_le_mul_of_nonneg_right _ (K.pos _ hs.1 x y).le
  rw [mem_closedBall,not_le] at hx'
  linarith [mem_ball.mp (r hy),dist_triangle x y z]

/-- Comparison on all bounded Borel sets simultaneously for each good pair. -/
theorem set_compare (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (z : X) (q : D.PatchWindow v S)
    (ha : a ∈ S) (hb : b ∈ S) (ab : a < b)
    (j : Bornology.IsBounded E) (i : MeasurableSet E) :
    IntegrableOn (v b) E μ ∧
    Integrable (fun x => (∫ y in E, p (b-a) y x ∂μ) * v a x) μ ∧
    (∫ x, (∫ y in E, p (b-a) y x ∂μ) * v a x ∂μ) ≤ ∫ y in E, v b y ∂μ := by
  obtain ⟨R,r⟩ := j.subset_ball z
  have k := (measure_mono r).trans_lt (h.intrinsic_ball_finite d m z R)
  let u := indicatorConstLp 2 i k.ne (1:ℝ)
  have e : ⇑u =ᵐ[μ] E.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have n : ∀ᵐ x ∂μ, 0 ≤ u x := by
    filter_upwards [e] with x hx
    rw [hx]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  obtain ⟨H,I,B⟩ := q.heat_compare (h := h) ha hb ab n (by
    intro ε he
    obtain ⟨P,hP,c,f⟩ := K.tight_indicator h d m hA hΛ hδ L (sub_pos.mpr ab) z j i k ε he
    refine ⟨P,hP,?_,f⟩
    filter_upwards [e] with x hx hx'
    rw [hx,indicator_of_notMem (mt (@c _) hx')])
  have e₁ : (fun x => u x * v b x) =ᵐ[μ] E.indicator (v b) := by
    filter_upwards [e] with x hx
    by_cases h : x ∈ E <;> simp [hx,h]
  have e₂ := (K.heat_indicator h i k (sub_pos.mpr ab)).mul (EventuallyEq.refl (ae μ) (v a))
  refine ⟨(integrable_indicator_iff i).mp (H.congr e₁),I.congr e₂,?_⟩
  rw [← integral_indicator i,← integral_congr_ae e₁]
  exact (integral_congr_ae e₂).symm.le.trans B
end Kernel
end
end LiYau.FormData.IsDirichlet
