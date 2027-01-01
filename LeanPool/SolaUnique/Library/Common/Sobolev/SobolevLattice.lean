/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Common.ScalarComposition
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz

/-!
# Positive parts and maxima of Sobolev functions
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology Set
variable {n : ℕ}

/-- Lipschitz composition in the graph: for a Lipschitz `F` with `|F t| ≤ |t|`, some element of
`W^{1,r}(Ω)` has value `F ∘ u` and gradient `F'(u) Du`, a.e. in `Ω`. -/
theorem exists_sobolev_lipschitz_comp {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1
    ≤ r)]
    (w : SobolevSpace Ω r) {K : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith K F)
    (hFt : ∀ t, |F t| ≤ |t|) :
    ∃ z : SobolevSpace Ω r,
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), z.value x = F (w.value x)) ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), z.grad x = deriv F (w.value x) • w.grad x := by
  have hr : 1 ≤ r := Fact.out
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hw : MemSobolev Ω r hr (⇑w.value) (fun x i => w.grad x i) :=
    ⟨Lp.memLp _, e.toContinuousLinearMap.comp_memLp w.grad, w.property⟩
  have hv : MemLp (F ∘ ⇑w.value) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp w.value).of_le (hF.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using hFt (w.value x))
  have hz := lipschitz_comp_jet hr hw hF hv
  have hgE : MemLp (fun x => e.symm (deriv F (w.value x) • fun i => w.grad x i))
      (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    e.symm.toContinuousLinearMap.comp_memLp' hz.2.1
  have hmem : HasWeakGradient Ω (⇑(hv.toLp _)) (fun x i => (hgE.toLp _) x i) := by
    refine hasWeakGradient_congr_of_aeEq hz.2.2 hv.coeFn_toLp.symm ?_
    filter_upwards [hgE.coeFn_toLp] with x hx
    funext i
    rw [hx]
    rfl
  let z : SobolevSpace Ω r := ⟨WithLp.toLp _ (hv.toLp _, hgE.toLp _), hmem⟩
  have hzv : z.value = hv.toLp _ := rfl
  have hzg : z.grad = hgE.toLp _ := rfl
  refine ⟨z, ?_, ?_⟩
  · rw [hzv]
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx]
    rfl
  · rw [hzg]
    filter_upwards [hgE.coeFn_toLp] with x hx
    rw [hx, map_smul]
    congr 1

/-- The maximum of two elements of `W^{1,r}(Ω)`: some element has value `max u v` and, at a.e.
point, the gradient of `u` or that of `v`. -/
theorem exists_sobolev_max {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (u v : SobolevSpace Ω r) :
    ∃ z : SobolevSpace Ω r,
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), z.value x = max (u.value x) (v.value x)) ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), z.grad x = u.grad x ∨ z.grad x = v.grad x := by
  obtain ⟨y, hyv, hyg⟩ := exists_sobolev_lipschitz_comp (v - u) lipschitzWith_posPart abs_posPart_le
  refine ⟨u + y, ?_, ?_⟩
  · have hv : (u + y).value = u.value + y.value := rfl
    have hd : (v - u).value = v.value - u.value := rfl
    filter_upwards [Lp.coeFn_add u.value y.value, Lp.coeFn_sub v.value u.value, hyv]
      with x h1 h2 h3
    rw [hv, h1, Pi.add_apply, h3, hd, h2, Pi.sub_apply]
    rcases le_total (u.value x) (v.value x) with h | h
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right h]
      ring
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left h]
      ring
  · have hg : (u + y).grad = u.grad + y.grad := rfl
    have hd : (v - u).grad = v.grad - u.grad := rfl
    filter_upwards [Lp.coeFn_add u.grad y.grad, Lp.coeFn_sub v.grad u.grad, hyg]
      with x h1 h2 h3
    rw [hg, h1, Pi.add_apply, h3, hd, h2, Pi.sub_apply, deriv_posPart]
    split_ifs
    · right
      rw [one_smul]
      abel
    · left
      rw [zero_smul, add_zero]

/-- The energy `‖w‖ʳ = ∫ |w|ʳ + ∫ |Dw|ʳ` of the `r`-product norm, as extended reals. -/
theorem sobolev_energy_eq {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (w : SobolevSpace Ω r) :
    ENNReal.ofReal (‖w‖ ^ r) =
      (∫⁻ x in (Ω : Set (Fin n → ℝ)), ‖w.value x‖ₑ ^ r) +
        ∫⁻ x in (Ω : Set (Fin n → ℝ)), ‖w.grad x‖ₑ ^ r := by
  have hr : 1 ≤ r := Fact.out
  have hr0 : 0 < r := by linarith
  have hpt : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0.le
  have hn : ‖w‖ = (‖w.value‖ ^ r + ‖w.grad‖ ^ r) ^ (1 / r) := by
    have := WithLp.prod_norm_eq_add (p := ENNReal.ofReal r) (by rw [hpt]; exact hr0) w.val
    rw [hpt] at this
    exact this
  rw [hn, one_div, Real.rpow_inv_rpow (by positivity) hr0.ne',
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_Lp_norm_rpow hr,
    ofReal_Lp_norm_rpow hr]

/-- If at a.e. point the value of `z` is that of `u` or of `v`, and likewise for the gradients,
then the energy of `z` is at most the sum of the energies of `u` and `v`. -/
theorem sobolev_energy_le_of_ae_choice {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1
    ≤ r)]
    {u v z : SobolevSpace Ω r}
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      z.value x = u.value x ∨ z.value x = v.value x)
    (hg : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      z.grad x = u.grad x ∨ z.grad x = v.grad x) :
    ENNReal.ofReal (‖z‖ ^ r) ≤ ENNReal.ofReal (‖u‖ ^ r) + ENNReal.ofReal (‖v‖ ^ r) := by
  rw [sobolev_energy_eq, sobolev_energy_eq, sobolev_energy_eq, add_add_add_comm]
  gcongr ?_ + ?_
  · calc (∫⁻ x in (Ω : Set (Fin n → ℝ)), ‖z.value x‖ₑ ^ r)
        ≤ ∫⁻ x in (Ω : Set (Fin n → ℝ)), (‖u.value x‖ₑ ^ r + ‖v.value x‖ₑ ^ r) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hv] with x hx
          rcases hx with h | h <;> rw [h]
          · exact le_self_add
          · exact le_add_self
      _ = _ := lintegral_add_left' ((Lp.aestronglyMeasurable u.value).eNorm.pow_const r) _
  · calc (∫⁻ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ₑ ^ r)
        ≤ ∫⁻ x in (Ω : Set (Fin n → ℝ)), (‖u.grad x‖ₑ ^ r + ‖v.grad x‖ₑ ^ r) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hg] with x hx
          rcases hx with h | h <;> rw [h]
          · exact le_self_add
          · exact le_add_self
      _ = _ := lintegral_add_left' ((Lp.aestronglyMeasurable u.grad).eNorm.pow_const r) _

end

end PLaplace

end
