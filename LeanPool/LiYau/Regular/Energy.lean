/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Regular.Test
public import LeanPool.LiYau.Form.IntrinsicHeat

/-! # Sublevel Caccioppoli inequality without continuity assumptions -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
namespace Regularity
variable {f g v w χ : X → ℝ} {U : Set X} {α β : ℝ}


/-- The part of the indicated ball where the function is below the level. -/
def sublevel (o : X) (s k : ℝ) (f : X → ℝ) := ball o s ∩ {y | f y < k}

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem level_meas (o : X) (s k : ℝ) (q : Measurable f) :
    MeasurableSet (sublevel o s k f) :=
  measurableSet_ball.inter (measurableSet_lt q measurable_const)

variable (m : h.Intrinsic d) [CompleteSpace X]

include m in
theorem energy (j : r < s) {k : ℝ} (u : k ≤ 1) (p : 0 ≤ M)
    (H : Super h d (ball o s) f M) :
    ∃ a : F, Integrable (D.j a) μ ∧
      (∫ y, |D.j a y| ∂μ) ≤ μ.real (sublevel o s k f) ∧
      D.energy a a ≤ (((s-r)⁻¹)^2 + M) * μ.real (sublevel o s k f) ∧
      ∀ᵐ y ∂μ, y ∈ ball o r → D.j a y = low f k y := by
  obtain ⟨χ,l,b,e,z,g,w⟩ := cutoff h d m o j
  have B : Bdd χ := ⟨1,fun x => (abs_of_nonneg (b x).1).trans_le (b x).2⟩
  let v := low f k
  have L := (low_rule h d H.1 l k).1
  have n (x : X) : 0 ≤ v x := le_max_right _ _
  have t (x : X) : v x ≤ 1 := max_le ((sub_le_self _ (H.2.2.1 x)).trans u) zero_le_one
  have A : Bdd v := ⟨1,fun x => (abs_of_nonneg (n x)).trans_le (t x)⟩
  obtain ⟨a,ha⟩ := h.bounded_support_lift (h.local_product l L B A) (bdd_mul b A) (w v)
  let S := sublevel o s k f
  have i : MeasurableSet S := level_meas o s k H.2.1
  have fin : μ S < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_left)
    (h.intrinsic_ball_finite d m o s)
  have out (x : X) (hx : x ∉ S) : χ x = 0 ∨ v x = 0 := by
    by_cases h₀ : x ∈ ball o s
    · exact Or.inr (max_eq_right (sub_nonpos.mpr (le_of_not_gt fun h₁ => hx ⟨h₀,h₁⟩)))
    exact Or.inl (z x h₀)
  have l₁ : ∀ᵐ x ∂μ, |D.j a x| ≤ S.indicator (fun _ => (1:ℝ)) x := by
    filter_upwards [ha] with x hx
    rw [hx,abs_mul,abs_of_nonneg (b x).1,abs_of_nonneg (n x)]
    by_cases h₀ : x ∈ S
    · rw [indicator_of_mem h₀]
      exact (mul_le_of_le_one_left (n x) (b x).2).trans (t x)
    rcases out x h₀ with h₁|h₁ <;> simp [h₁,h₀]
  have I := (integrableOn_const (C:=(1:ℝ)) fin.ne).integrable_indicator i
  have J : Integrable (D.j a) μ := I.mono' (Lp.aestronglyMeasurable _) l₁
  refine ⟨a,J,(integral_mono_ae J.abs I l₁).trans_eq ?_,?_,?_⟩
  · rw [integral_indicator i,setIntegral_const,smul_eq_mul,mul_one]
  · obtain ⟨i₀,r₀⟩ := h.localGamma_energy d ha
    obtain ⟨i₁,r₁,F₁⟩ := test h d H l b z w L A n
    let W := ((s-r)⁻¹)^2 + M
    have i₂ := (integrableOn_const (C:=W) fin.ne).integrable_indicator i
    rw [r₀]
    refine (le_add_of_nonneg_right r₁).trans ?_
    rw [← integral_add i₀ i₁]
    refine (integral_mono_ae (i₀.add i₁) i₂ ?_).trans_eq ?_
    · have h₀ := h.local_level_zero d l
      rw [Measure.restrict_univ] at h₀
      filter_upwards [F₁,product h d l B L A,(low_rule h d H.1 L k).2,
        (low_rule h d H.1 l k).2,h.localBilin_self d L,bilin_zero h d f L,g,h₀]
        with x hx hy hv hχ hd hf hg ht
      have E : v x = 0 ∨ f x < k := or_iff_not_imp_left.mpr fun h₁ =>
        lt_of_not_ge fun h₂ => h₁ (max_eq_right (sub_nonpos.mpr h₂))
      have R : h.localGamma d v x = -h.localBilin d f v x := by
        rw [← hd,hv]
        split_ifs with h₁
        · rw [h.localBilin_symm d v f]
        rw [hf (E.resolve_right h₁),neg_zero]
      have T : v x*h.localBilin d v χ x = -(v x*h.localBilin d f χ x) := by
        rw [h.localBilin_symm d v χ,hχ]
        split_ifs with h₁
        · rw [h.localBilin_symm d χ f,mul_neg]
        simp [E.resolve_right h₁]
      rw [Pi.add_apply,hy,hx,R]
      have id : χ x ^ 2 * -h.localBilin d f v x + 2*χ x*v x*h.localBilin d v χ x +
          v x ^ 2*h.localGamma d χ x + (χ x ^ 2*h.localBilin d f v x +
            2*χ x*v x*h.localBilin d f χ x + M*(χ x*(χ x*v x))) =
          v x ^ 2*h.localGamma d χ x + M*(χ x*(χ x*v x)) := by linear_combination 2*χ x*T
      rw [id]
      by_cases h₁ : x ∈ S
      · rw [indicator_of_mem h₁]
        exact add_le_add ((mul_le_of_le_one_left (h.localGamma_nonneg d χ x)
          (pow_le_one₀ (n x) (t x))).trans hg)
          (mul_le_of_le_one_right p ((mul_le_of_le_one_left (mul_nonneg (b x).1 (n x))
            (b x).2).trans ((mul_le_of_le_one_left (n x) (b x).2).trans (t x))))
      rw [indicator_of_notMem h₁]
      rcases out x h₁ with l'|l'
      · simp [l',ht l']
      simp [l']
    rw [integral_indicator i,setIntegral_const,smul_eq_mul,mul_comm]
  filter_upwards [ha] with x hx hy
  rw [hx,e x hy,one_mul]

end Regularity
end
end LiYau.FormData.IsDirichlet
