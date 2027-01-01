/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.JumpSlope
public import LeanPool.LiYau.Form.JumpAmbient

/-! # The killed energy estimate on bounded generator-domain data -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] {h : D.IsDirichlet}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable {o : IsOpen U} {s t : ℝ} {u v : Lp ℝ 2 μ}
variable {p : ℝ → X → X → ℝ} {K : h.Kernel p}
namespace Kernel
namespace KilledRows
variable (R : KilledRows h K o)
variable [SigmaFinite μ] [μ.IsOpenPosMeasure]
  {w z : Lp ℝ 2 μ}

variable (d : h.EnergyDominant) {M : ℝ} {a₂ : F}

include R in
theorem jump_operator (i : ∀ᵐ x ∂μ, |D.j a x| ≤ M)
    (j : ⇑z =ᵐ[μ] U.indicator (fun _ => (1 : ℝ)))
    (e : ∀ᵐ x ∂μ, D.j a₂ x = (D.j a x) ^ 2)
    (l : D.HasOperator (D.j a) w) (ht : 0 < t) :
    h.jump o t (D.j a) (D.j a₂) z ≤ 2*t * ∫ x in U, h.formGamma d a x ∂μ := by
  have g : ∀ᵐ x ∂μ, 0 ≤ z x ∧ z x ≤ 1 := by
    filter_upwards [j] with x hx
    by_cases q : x ∈ U <;> simp [hx,q]
  have m := (memLp_indicator_iff_restrict o.measurableSet.nullMeasurableSet).mpr
    ((Lp.memLp (D.j a)).restrict (s := U))
  let v := m.toLp _
  have b : ⇑v =ᵐ[μ] fun x => D.j a x * z x := by
    filter_upwards [m.coeFn_toLp,j] with x hx hy
    by_cases q : x ∈ U <;> simp [v,hx,hy,q]
  have c := h.jump_ambient_limit d i g b e l
  have k : (∫ x, h.formGamma d a x * z x ∂μ) = ∫ x in U, h.formGamma d a x ∂μ := by
    rw [← integral_indicator o.measurableSet]
    apply integral_congr_ae
    filter_upwards [j] with x hx
    by_cases q : x ∈ U <;> simp [hx,q]
  rw [k] at c
  have r : Tendsto (fun n : ℕ => t / 2^n) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)), Eventually.of_forall fun n =>
        show 0 < t / 2^n by positivity⟩
  rw [mul_right_comm,← div_le_iff₀ ht]
  apply ge_of_tendsto' (c.comp r)
  intro n
  apply le_trans _ (div_le_div_of_nonneg_right
    (R.jump_ambient (show 0 < t/2^n by positivity) (EventuallyEq.refl _ _) e j b)
    (by positivity))
  induction n with
  | zero => simp
  | succ n ih =>
    apply ih.trans
    have q : t/2^n = t/2^(n+1) + t/2^(n+1) := by rw [pow_succ]; ring
    let s := t/2^(n+1)
    have hs : 0 < s := by unfold s; positivity
    dsimp only
    rw [q,div_le_div_iff₀ (add_pos hs hs) hs]
    exact (mul_le_mul_of_nonneg_right
      (R.jump_double hs (EventuallyEq.refl _ _) e j) hs.le).trans_eq (by ring)

end KilledRows
end Kernel
end IsDirichlet
end
end LiYau.FormData
