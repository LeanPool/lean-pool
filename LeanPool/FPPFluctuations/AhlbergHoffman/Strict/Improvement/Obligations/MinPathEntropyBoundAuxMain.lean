/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MinPathEntropyBoundAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.EntropyTensorization

/-!
# The entropy bound for a minimum of path sums

Proof of `minPath_entropy_bound` for the minimum `Fc` of the path sums of the weights clipped to
`[0, M]`: with `Δ_e = F_e^max - F`, the increments satisfy `0 ≤ Δ_e ≤ M` and `∑_e Δ_e² ≤ L M²`,
entropy tensorization and the bound `Ent_e(Z) ≤ E_e[Z log (Z/c) - Z + c]` for `c = e^{l F_e^max}`
give the claim, and the weights agree with their clipped version almost surely.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Improvement.MinPathEntropy

section Increments

variable {E : Type} [DecidableEq E] (M : ℝ) (fam : Finset (Finset E))
  (hfam : fam.Nonempty)

/-- The increment `Δ_e = F_e^max - F` of the clipped minimum. -/
noncomputable def Δ (e : E) (w : E → ℝ) : ℝ :=
  Fc M fam hfam (Function.update w e M) - Fc M fam hfam w

include hfam

theorem Δ_nonneg (hM : 0 ≤ M) (e : E) (w : E → ℝ) : 0 ≤ Δ M fam hfam e w := by
  unfold Δ
  have := Fc_update_le M fam hfam hM w e (w e)
  rw [Function.update_eq_self] at this
  linarith

theorem Δ_update (e : E) (w : E → ℝ) (y : ℝ) :
    Δ M fam hfam e (Function.update w e y) =
      Fc M fam hfam (Function.update w e M) - Fc M fam hfam (Function.update w e y) := by
  simp [Δ]

theorem Δ_le_ite (hM : 0 ≤ M) (w : E → ℝ) :
    ∃ γ ∈ fam, ∀ e, Δ M fam hfam e w ≤ if e ∈ γ then M else 0 := by
  obtain ⟨γ, hγ, h⟩ := exists_minimizer_update_le fam hfam
    (u := fun e => clip M (w e)) (fun e => clip_nonneg M (w e)) M
  refine ⟨γ, hγ, fun e => ?_⟩
  have := h e
  have e1 : Fc M fam hfam (Function.update w e M) =
      pathMin fam hfam (Function.update (fun i => clip M (w i)) e M) := by
    unfold Fc
    rw [clip_update, clip_self hM]
  unfold Δ
  rw [e1]
  unfold Fc
  linarith

theorem Δ_le (hM : 0 ≤ M) (e : E) (w : E → ℝ) : Δ M fam hfam e w ≤ M := by
  obtain ⟨γ, _, h⟩ := Δ_le_ite M fam hfam hM w
  refine (h e).trans ?_
  split_ifs <;> simp [hM]

theorem sum_Δ_sq_le [Fintype E] (hM : 0 ≤ M) {L : ℕ} (hL : ∀ γ ∈ fam, γ.card ≤ L) (w : E → ℝ) :
    ∑ e, (Δ M fam hfam e w) ^ 2 ≤ L * M ^ 2 := by
  obtain ⟨γ, hγ, h⟩ := Δ_le_ite M fam hfam hM w
  calc ∑ e, (Δ M fam hfam e w) ^ 2 ≤ ∑ e, (if e ∈ γ then M ^ 2 else 0) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have h0 := Δ_nonneg M fam hfam hM e w
        have h1 := h e
        split_ifs with he
        · simp only [he, ↓reduceIte] at h1
          exact pow_le_pow_left₀ h0 h1 2
        · simp only [he, ↓reduceIte] at h1
          have : Δ M fam hfam e w = 0 := le_antisymm h1 h0
          simp [this]
    _ = γ.card * M ^ 2 := by simp
    _ ≤ L * M ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hL γ hγ) (sq_nonneg M)

end Increments

section Main

variable {E : Type} [Fintype E] [DecidableEq E] (M : ℝ) (fam : Finset (Finset E))
  (hfam : fam.Nonempty)

/-- The integrand `Z (e^{lΔ_e} - lΔ_e - 1)` of the bound for the coordinate entropies. -/
noncomputable def Kfun (l : ℝ) (e : E) (w : E → ℝ) : ℝ :=
  Real.exp (l * Fc M fam hfam w) *
    (Real.exp (l * Δ M fam hfam e w) - l * Δ M fam hfam e w - 1)

include hfam

omit [Fintype E] in
theorem bdd_Δ [Countable E] (hM : 0 ≤ M) (e : E) : Bdd (Δ M fam hfam e) := by
  refine Bdd.of_bounds (a := 0) (b := M) ?_ fun w => ⟨Δ_nonneg M fam hfam hM e w,
    Δ_le M fam hfam hM e w⟩
  exact ((Fc_measurable M fam hfam).comp measurable_update_left).sub (Fc_measurable M fam hfam)

omit [Fintype E] in
theorem bdd_Kfun [Countable E] (hM : 0 ≤ M) (l : ℝ) (e : E) {L : ℕ} (hL : ∀ γ ∈ fam, γ.card ≤ L) :
    Bdd (Kfun M fam hfam l e) := by
  have hF : Bdd (Fc M fam hfam) :=
    Bdd.of_bounds (a := 0) (b := L * M) (Fc_measurable M fam hfam) fun w =>
      ⟨Fc_nonneg M fam hfam w, Fc_le M fam hfam hM hL w⟩
  have hZ : Bdd (fun w => Real.exp (l * Fc M fam hfam w)) := ((Bdd.const l).mul hF).exp
  have hΔ := (Bdd.const l).mul (bdd_Δ M fam hfam hM e)
  exact hZ.mul (((hΔ.exp).sub hΔ).sub (Bdd.const 1))

theorem Kfun_sum_le (hM : 0 ≤ M) {L : ℕ} (hL : ∀ γ ∈ fam, γ.card ≤ L) (l : ℝ) (w : E → ℝ) :
    ∑ e, Kfun M fam hfam l e w ≤
      Real.exp (l * Fc M fam hfam w) *
        (l ^ 2 / 2 * Real.exp (max (l * M) 0) * ((L : ℝ) * M ^ 2)) := by
  have hterm : ∀ e, Real.exp (l * Δ M fam hfam e w) - l * Δ M fam hfam e w - 1 ≤
      l ^ 2 / 2 * Real.exp (max (l * M) 0) * (Δ M fam hfam e w) ^ 2 := by
    intro e
    have h0 := Δ_nonneg M fam hfam hM e w
    have h1 := Δ_le M fam hfam hM e w
    have hmax : max (l * Δ M fam hfam e w) 0 ≤ max (l * M) 0 := by
      refine max_le ?_ (le_max_right _ _)
      rcases le_total 0 l with hl | hl
      · exact (mul_le_mul_of_nonneg_left h1 hl).trans (le_max_left _ _)
      · exact (mul_nonpos_of_nonpos_of_nonneg hl h0).trans (le_max_right _ _)
    calc _ ≤ (l * Δ M fam hfam e w) ^ 2 / 2 * Real.exp (max (l * Δ M fam hfam e w) 0) :=
          exp_sub_one_sub_le _
      _ ≤ (l * Δ M fam hfam e w) ^ 2 / 2 * Real.exp (max (l * M) 0) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmax) (by positivity)
      _ = _ := by ring
  have hpos : 0 ≤ l ^ 2 / 2 * Real.exp (max (l * M) 0) := by positivity
  unfold Kfun
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc ∑ e, (Real.exp (l * Δ M fam hfam e w) - l * Δ M fam hfam e w - 1)
      ≤ ∑ e, l ^ 2 / 2 * Real.exp (max (l * M) 0) * (Δ M fam hfam e w) ^ 2 :=
        Finset.sum_le_sum fun e _ => hterm e
    _ = l ^ 2 / 2 * Real.exp (max (l * M) 0) * ∑ e, (Δ M fam hfam e w) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Δ_sq_le M fam hfam hM hL w) hpos

omit [DecidableEq E] in
/-- The entropy inequality for `e^{lF}`, with `F` the minimum of the path sums of clipped weights.
-/
theorem entropy_bound_Fc (ν : E → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    (hM : 0 ≤ M) {L : ℕ} (hL : ∀ γ ∈ fam, γ.card ≤ L) (l : ℝ) :
    l * (∫ w, Fc M fam hfam w * Real.exp (l * Fc M fam hfam w) ∂(Measure.pi ν)) -
        (∫ w, Real.exp (l * Fc M fam hfam w) ∂(Measure.pi ν)) *
          Real.log (∫ w, Real.exp (l * Fc M fam hfam w) ∂(Measure.pi ν)) ≤
      l ^ 2 / 2 * Real.exp (max (l * M) 0) * ((L : ℝ) * M ^ 2) *
        ∫ w, Real.exp (l * Fc M fam hfam w) ∂(Measure.pi ν) := by
  classical
  have hFm := Fc_measurable M fam hfam
  have hZm : Measurable (fun w => Real.exp (l * Fc M fam hfam w)) :=
    Real.measurable_exp.comp (measurable_const.mul hFm)
  have hZb : ∀ w, Real.exp (-(|l| * (L * M))) ≤ Real.exp (l * Fc M fam hfam w) ∧
      Real.exp (l * Fc M fam hfam w) ≤ Real.exp (|l| * (L * M)) := by
    intro w
    have h : |l * Fc M fam hfam w| ≤ |l| * (L * M) := by
      rw [abs_mul, abs_of_nonneg (Fc_nonneg M fam hfam w)]
      exact mul_le_mul_of_nonneg_left (Fc_le M fam hfam hM hL w) (abs_nonneg l)
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp h).1, Real.exp_le_exp.mpr (abs_le.mp h).2⟩
  have hZ : Bdd (fun w => Real.exp (l * Fc M fam hfam w)) := Bdd.of_bounds hZm hZb
  have hT := entropy_tensorization E ν (fun w => Real.exp (l * Fc M fam hfam w)) hZm _ _
    (Real.exp_pos _) hZb
  have hlog : (∫ w, Real.exp (l * Fc M fam hfam w) * Real.log (Real.exp (l * Fc M fam hfam w))
      ∂(Measure.pi ν)) =
      l * ∫ w, Fc M fam hfam w * Real.exp (l * Fc M fam hfam w) ∂(Measure.pi ν) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [Real.log_exp]
    ring
  rw [hlog] at hT
  have hK := bdd_Kfun M fam hfam hM l
  -- the bound for each coordinate entropy
  have hcoord : ∀ e : E,
      (∫ w, ((∫ y, Real.exp (l * Fc M fam hfam (Function.update w e y)) *
            Real.log (Real.exp (l * Fc M fam hfam (Function.update w e y))) ∂(ν e)) -
          (∫ y, Real.exp (l * Fc M fam hfam (Function.update w e y)) ∂(ν e)) *
            Real.log (∫ y, Real.exp (l * Fc M fam hfam (Function.update w e y)) ∂(ν e)))
        ∂(Measure.pi ν)) ≤ ∫ w, Kfun M fam hfam l e w ∂(Measure.pi ν) := by
    intro e
    have hle : ∀ w, ((∫ y, Real.exp (l * Fc M fam hfam (Function.update w e y)) *
            Real.log (Real.exp (l * Fc M fam hfam (Function.update w e y))) ∂(ν e)) -
          (∫ y, Real.exp (l * Fc M fam hfam (Function.update w e y)) ∂(ν e)) *
            Real.log (∫ y, Real.exp (l * Fc M fam hfam (Function.update w e y)) ∂(ν e))) ≤
        ∫ y, Kfun M fam hfam l e (Function.update w e y) ∂(ν e) := by
      intro w
      have hf : Bdd (fun y => Real.exp (l * Fc M fam hfam (Function.update w e y))) :=
        hZ.comp (measurable_update w)
      refine (ent_le_const hf (Real.exp_pos (-(|l| * (L * M)))) (fun y => (hZb _).1)
        (c := Real.exp (l * Fc M fam hfam (Function.update w e M))) (Real.exp_pos _)).trans_eq ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [Kfun, Δ_update, Real.log_exp]
      have hc : Real.exp (l * Fc M fam hfam (Function.update w e y)) *
          Real.exp (l * (Fc M fam hfam (Function.update w e M) -
            Fc M fam hfam (Function.update w e y))) =
          Real.exp (l * Fc M fam hfam (Function.update w e M)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linear_combination (-1 : ℝ) * hc
    have hKint : Integrable (fun w => ∫ y, Kfun M fam hfam l e (Function.update w e y) ∂(ν e))
        (Measure.pi ν) :=
      (((hK e hL).comp (measurable_update' (a := e))).integral_right (ν e)).integrable _
    have hEint := (bdd_coordEnt ν hZ (Real.exp_pos (-(|l| * (L * M))))
      (fun w => (hZb w).1) e).integrable (Measure.pi ν)
    calc _ ≤ ∫ w, ∫ y, Kfun M fam hfam l e (Function.update w e y) ∂(ν e) ∂(Measure.pi ν) :=
          integral_mono hEint hKint hle
      _ = ∫ w, Kfun M fam hfam l e w ∂(Measure.pi ν) := integral_integral_update ν e (hK e hL)
  have hsum : ∑ e, ∫ w, Kfun M fam hfam l e w ∂(Measure.pi ν) ≤
      l ^ 2 / 2 * Real.exp (max (l * M) 0) * ((L : ℝ) * M ^ 2) *
        ∫ w, Real.exp (l * Fc M fam hfam w) ∂(Measure.pi ν) := by
    rw [← integral_finsetSum _ (fun e _ => (hK e hL).integrable _)]
    calc ∫ w, ∑ e, Kfun M fam hfam l e w ∂(Measure.pi ν)
        ≤ ∫ w, Real.exp (l * Fc M fam hfam w) *
            (l ^ 2 / 2 * Real.exp (max (l * M) 0) * ((L : ℝ) * M ^ 2)) ∂(Measure.pi ν) :=
          integral_mono (integrable_finsetSum _ fun e _ => (hK e hL).integrable _)
            ((hZ.mul (Bdd.const _)).integrable _) (Kfun_sum_le M fam hfam hM hL l)
      _ = _ := by rw [integral_mul_const, mul_comm]
  exact hT.trans ((Finset.sum_le_sum fun e _ => hcoord e).trans hsum)

end Main

/-- The statement of `minPath_entropy_bound`: the weights agree almost surely with their clipped
version, so the bound for the clipped minimum `Fc` transfers to `Fv`. -/
theorem entropy_bound_ae {E : Type} [Fintype E] (ν : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (ν e)] (M : ℝ) (hM : 0 ≤ M) (L : ℕ)
    (hν : ∀ e, ∀ᵐ x ∂(ν e), x ∈ Set.Icc 0 M) (fam : Finset (Finset E)) (hfam : fam.Nonempty)
    (hL : ∀ γ ∈ fam, γ.card ≤ L) (Fv : (E → ℝ) → ℝ)
    (hFv : ∀ w, Fv w = fam.inf' hfam (fun γ => ∑ e ∈ γ, w e)) (l : ℝ) :
    l * (∫ w, Fv w * Real.exp (l * Fv w) ∂(Measure.pi ν)) -
        (∫ w, Real.exp (l * Fv w) ∂(Measure.pi ν)) *
          Real.log (∫ w, Real.exp (l * Fv w) ∂(Measure.pi ν)) ≤
      l ^ 2 / 2 * Real.exp (max (l * M) 0) * ((L : ℝ) * M ^ 2) *
        ∫ w, Real.exp (l * Fv w) ∂(Measure.pi ν) := by
  classical
  have hmem : ∀ᵐ w ∂(Measure.pi ν), ∀ e, w e ∈ Set.Icc 0 M := by
    rw [ae_all_iff]
    intro e
    exact (measurePreserving_eval ν e).quasiMeasurePreserving.ae (hν e)
  have hFae : ∀ᵐ w ∂(Measure.pi ν), Fv w = Fc M fam hfam w := by
    filter_upwards [hmem] with w hw
    rw [hFv w]
    unfold Fc pathMin
    refine Finset.inf'_congr hfam rfl fun γ _ => Finset.sum_congr rfl fun e _ => ?_
    exact (clip_of_mem (hw e)).symm
  have h1 : ∫ w, Fv w * Real.exp (l * Fv w) ∂(Measure.pi ν) =
      ∫ w, Fc M fam hfam w * Real.exp (l * Fc M fam hfam w) ∂(Measure.pi ν) :=
    integral_congr_ae (hFae.mono fun w hw => by simp only [hw])
  have h2 : ∫ w, Real.exp (l * Fv w) ∂(Measure.pi ν) =
      ∫ w, Real.exp (l * Fc M fam hfam w) ∂(Measure.pi ν) :=
    integral_congr_ae (hFae.mono fun w hw => by simp only [hw])
  rw [h1, h2]
  exact entropy_bound_Fc M fam hfam ν hM hL l

end AhlbergHoffman.Strict.Improvement.MinPathEntropy
