/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BoundedLift
public import LeanPool.LiYau.Form.ClosedLevel

/-! # Localizing a uniformly bounded family with bounded energy -/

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

variable {f g χ : X → ℝ} {M Δ : ℝ} {U : Set X}

variable {V : Set X} {a : F} {B : ℝ}

/-- Integrate a local form function’s energy density on U. -/
def patchEnergy (U : Set X) (f : X → ℝ) :=
  ∫⁻ x in U, ENNReal.ofReal (h.localGamma d f x) ∂μ

theorem patch_integral (p : 0 ≤ B) (i : h.patchEnergy d U f ≤ ENNReal.ofReal B) :
    IntegrableOn (h.localGamma d f) U μ ∧ (∫ x in U, h.localGamma d f x ∂μ) ≤ B := by
  have n := Eventually.of_forall (f := ae (μ.restrict U)) (h.localGamma_nonneg d f)
  have j : IntegrableOn (h.localGamma d f) U μ :=
    ⟨(h.localGamma_measurable d f).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal n).mpr (i.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨j,?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff p,ofReal_integral_eq_lintegral_ofReal j n]
  exact i

theorem patch_cutoff (o : IsOpen U) (hf : D.LocalDomain U f) (p : 0 ≤ M)
    (b : ∀ x ∈ U, |f x| ≤ M) (r : 0 ≤ B) (i : h.patchEnergy d U f ≤ ENNReal.ofReal B)
    (c : Continuous χ) (k : HasCompactSupport χ) (j : tsupport χ ⊆ U)
    (e : ⇑(D.j a) =ᵐ[μ] χ) (t : ∀ x, χ x ∈ Icc 0 1) :
    ∃ w : F, (⇑(D.j w) =ᵐ[μ] fun x => χ x * f x) ∧
      D.energy w w ≤ 2*B + 2*M^2*D.energy a a := by
  classical
  have q : D.LocalDomain U (U.indicator f) := by
    intro x hx
    obtain ⟨V,l,m,u,z⟩ := hf x hx
    refine ⟨V ∩ U,l.inter o,⟨m,hx⟩,u,?_⟩
    filter_upwards [z] with y he hy
    rw [indicator_of_mem hy.2,he hy.1]
  have z (x : X) : |U.indicator f x| ≤ M := by
    by_cases v : x ∈ U
    · simpa [v] using b x v
    simpa [v] using p
  obtain ⟨g,u,hu,l,y⟩ := h.bounded_extension q z p k.isCompact j
  have eq (x : X) (hx : x ∈ Function.support χ) : g x = f x :=
    (y (subset_tsupport _ hx)).trans (indicator_of_mem (j (subset_tsupport _ hx)) _)
  have m : (fun x => χ x * f x) = fun x => χ x * g x := by
    ext x
    by_cases hx : χ x = 0
    · simp [hx]
    rw [eq x hx]
  have s (x : X) : |χ x| ≤ 1 := by rw [abs_of_nonneg (t x).1]; exact (t x).2
  obtain ⟨v,hv⟩ := h.localGamma_product d (.of_global e) (.of_global hu) ⟨1,s⟩ ⟨M,l⟩
  obtain ⟨w,hw⟩ := h.bounded_support_lift v
    ⟨1*M,fun x => by rw [abs_mul]; exact mul_le_mul (s x) (l x) (abs_nonneg _) zero_le_one⟩
    k.mul_right
  refine ⟨w,m.symm ▸ hw,?_⟩
  obtain ⟨iw,ew⟩ := h.localGamma_energy d hw
  obtain ⟨ia,ea⟩ := h.localGamma_energy d e
  obtain ⟨ig,eg⟩ := h.patch_integral d r i
  have ig' := ig.integrable_indicator o.measurableSet
  have eq' := (ae_restrict_iff' c.isOpen_support.measurableSet).mp
    (h.localGamma_local d (f := g) (g := f) (c := 0) c.isOpen_support
      (Eventually.of_forall fun x hx => by rw [eq x hx,add_zero]))
  rw [ew,ea]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left eg (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  rw [← integral_indicator o.measurableSet,← integral_const_mul,← integral_const_mul,
    ← integral_add (ig'.const_mul 2) (ia.const_mul (2*M^2))]
  apply integral_mono_ae iw ((ig'.const_mul _).add (ia.const_mul _))
  filter_upwards [hv,eq'] with x hx he
  have a1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  rw [Real.sq_sqrt (h.localGamma_nonneg d _ _)] at a1
  have aux (r s : ℝ) : (r+s)^2 ≤ 2*r^2 + 2*s^2 := by nlinarith [sq_nonneg (r-s)]
  apply (a1.trans (aux _ _)).trans
  rw [mul_pow,mul_pow,Real.sq_sqrt (h.localGamma_nonneg d _ _),
    Real.sq_sqrt (h.localGamma_nonneg d _ _),← mul_assoc 2 (|g x|^2)]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    by_cases hx' : χ x = 0
    · rw [hx',abs_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
      exact indicator_nonneg (fun _ _ => h.localGamma_nonneg d _ _) _
    rw [he hx',indicator_of_mem (j (subset_tsupport _ hx'))]
    exact mul_le_of_le_one_left (h.localGamma_nonneg d _ _)
      (pow_le_one₀ (abs_nonneg _) (s x))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (l x) 2) (by norm_num))
    (h.localGamma_nonneg d _ _)

end
end LiYau.FormData.IsDirichlet
