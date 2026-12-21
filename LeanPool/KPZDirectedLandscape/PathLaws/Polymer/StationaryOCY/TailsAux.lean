/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.Moments
public import Mathlib.Basic.Real.Sign

/-! # Tails aux -/

@[expose] public section

/-!
# Translation and Gibbs densities on ordered tails

Z: `eq:Q`, `eq:first-jump-tail`, and `eq:mixed-sign-identification`.
R: `quen_c`. Translation exposes the memoryless reference and the
factorization of the Hamiltonian used in quenched switching.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace PathLaws.StationaryOCY

/-- A noninitial jump translates with the tail; Z, `eq:H`. -/
theorem jump_add {m : ℕ} (γ : JumpTimes m) (d : ℝ) (j : Fin (m + 1))
    (hj : j.val ≠ 0) : jump (fun i => γ i + d) j = jump γ j + d := by
  simp only [jump, hj, ↓reduceDIte]

/-- Translating every jump changes only the initial Brownian increment;
Z, `eq:first-jump-tail`, R, `quen_c`. -/
theorem H_translate {n : ℕ} (B : Environment n) (x d : ℝ)
    (k : Fin (n + 1)) (hm : 0 < n - k.val) (γ : JumpTimes (n - k.val)) :
    H B x k (fun i => γ i + d) = H B (x + d) k γ + B k (x + d) - B k x := by
  let z : Fin (n - k.val) := ⟨0, hm⟩
  have hs (j : Fin (n - k.val)) :
      B ⟨k.val + j.val, by omega⟩ (x + jump (fun i => γ i + d) j.succ) -
        B ⟨k.val + j.val, by omega⟩ (x + jump (fun i => γ i + d) j.castSucc) =
      (B ⟨k.val + j.val, by omega⟩ ((x + d) + jump γ j.succ) -
        B ⟨k.val + j.val, by omega⟩ ((x + d) + jump γ j.castSucc)) +
          if j = z then B k (x + d) - B k x else 0 := by
    rw [jump_add γ d j.succ (by simp only [Fin.val_succ]; omega)]
    have he : x + (jump γ j.succ + d) = (x + d) + jump γ j.succ := by ring
    rw [he]
    by_cases hj : j = z
    · subst j
      have hi : (⟨k.val + z.val, by omega⟩ : Fin (n + 1)) = k := Fin.ext (Nat.add_zero _)
      have hz : z.castSucc = 0 := rfl
      rw [hi, hz, jump_zero, jump_zero, add_zero, add_zero, ite_eq_left rfl]
      ring
    · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      rw [jump_add γ d j.castSucc hj0, ite_eq_right hj]
      have he' : x + (jump γ j.castSucc + d) = (x + d) + jump γ j.castSucc := by ring
      rw [he', add_zero]
  unfold H
  rw [jump_add γ d (Fin.last (n - k.val)) (Nat.ne_of_gt hm),
    show x + (jump γ (Fin.last (n - k.val)) + d) =
      (x + d) + jump γ (Fin.last (n - k.val)) by ring]
  simp_rw [hs]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- The physical Gibbs density on the ordered simplex has the printed
normalization, with beta powers cancelled; Z, `eq:Q`. -/
theorem Q_eq_withDensity {β : PositiveReal} {n : ℕ} (M : Model β n)
    (x : ℝ) (k : Fin (n + 1)) (hm : 0 < n - k.val) :
    Q M x k = (volume.restrict (simplex (n - k.val))).withDensity
      (fun γ => ENNReal.ofReal (Real.exp (β.val *
        (H M.val x k γ - jump γ (Fin.last (n - k.val)))) / Z M x k)) := by
  have hz : 0 < Z M x k := (M.property x k).2
  have hd : Measurable (fun γ : JumpTimes (n - k.val) =>
      ENNReal.ofReal (normalization β (n - k.val) * weight β M.val x k γ / Z M x k)) := by
    have hc := continuous_H M.val x k
    unfold weight
    fun_prop
  rw [Q, reference_density_provider β _ hm, ← withDensity_mul _ (by
    unfold jump
    split <;> fun_prop) hd]
  congr 1
  funext γ
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (show 0 ≤
    β.val ^ (n - k.val) * Real.exp (-β.val * jump γ (Fin.last (n - k.val))) from
      mul_nonneg (pow_nonneg β.property.le _) (Real.exp_nonneg _))]
  congr 1
  have he : Real.exp (-β.val * jump γ (Fin.last (n - k.val))) * weight β M.val x k γ =
      Real.exp (β.val * (H M.val x k γ - jump γ (Fin.last (n - k.val)))) := by
    rw [weight, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = (β.val ^ (n - k.val) * (β.val ^ (n - k.val))⁻¹) *
      (Real.exp (-β.val * jump γ (Fin.last (n - k.val))) * weight β M.val x k γ) / Z M x k := by
      unfold normalization
      ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ β.property.ne'), one_mul, he]

/-- A translated ordered tail has its first jump past d precisely when
the untranslated tail lies in the original simplex; R, `quen_c`. -/
theorem simplex_add_preimage (m : ℕ) (hm : 0 < m) (d : ℝ) (hd : 0 ≤ d) :
    (fun γ : JumpTimes m => fun i => γ i + d) ⁻¹'
      ({γ : JumpTimes m | d < γ ⟨0, hm⟩} ∩ simplex m) = simplex m := by
  ext γ
  change (d < γ ⟨0, hm⟩ + d ∧ StrictMono (jump (fun i => γ i + d))) ↔ StrictMono (jump γ)
  rw [Fin.strictMono_iff_lt_succ, Fin.strictMono_iff_lt_succ]
  constructor
  · rintro ⟨hfirst, hmono⟩ j
    by_cases hj : j.val = 0
    · have hj' : j = ⟨0, hm⟩ := Fin.ext hj
      have hj'' : j.castSucc = 0 := Fin.ext hj
      rw [hj'', jump_zero, jump_succ, hj']
      linarith only [hfirst]
    · have hh := hmono j
      rw [jump_add γ d j.castSucc hj,
        jump_add γ d j.succ (by simp only [Fin.val_succ]; omega)] at hh
      exact (add_lt_add_iff_right d).mp hh
  · intro hmono
    have hfirst := hmono ⟨0, hm⟩
    have hz : (⟨0, hm⟩ : Fin m).castSucc = 0 := rfl
    rw [hz, jump_zero, jump_succ] at hfirst
    refine ⟨by linarith only [hfirst], fun j => ?_⟩
    by_cases hj : j.val = 0
    · have hj' : j = ⟨0, hm⟩ := Fin.ext hj
      have hj'' : j.castSucc = 0 := Fin.ext hj
      rw [hj'', jump_zero, jump_succ, hj']
      linarith only [hfirst, hd]
    · rw [jump_add γ d j.castSucc hj,
        jump_add γ d j.succ (by simp only [Fin.val_succ]; omega)]
      linarith only [hmono j]

/-- Rebase the tail after its first jump; Z, `eq:H`, the factorization in
the proof of `eq:mixed-sign-identification`. -/
theorem jump_after_first {m : ℕ} (γ : JumpTimes (m + 1)) (j : Fin (m + 1)) :
    γ 0 + jump (fun i : Fin m => γ i.succ - γ 0) j = jump γ j.succ := by
  rw [jump_succ]
  by_cases hj : j.val = 0
  · have hz : j = 0 := Fin.ext hj
    rw [hz, jump_zero, add_zero]
  · simp only [jump, hj, ↓reduceDIte]
    have hi : (⟨j.val - 1, by omega⟩ : Fin m).succ = j := by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    rw [hi]
    ring

/-- The Hamiltonian splits into the first Brownian increment and the
rebased upper Hamiltonian; Z, `eq:H`, `eq:mixed-sign-identification`.
This is the weight factorization needed for prefix disintegration. -/
theorem H_after_first {n : ℕ} (B : Environment (n + 1)) (x : ℝ)
    (γ : JumpTimes (n + 1)) :
    H B x 0 γ = B 0 (x + γ 0) - B 0 x +
      H (fun i : Fin (n + 1) => B i.succ) (x + γ 0) 0
        (fun i : Fin n => γ i.succ - γ 0) := by
  have hs (j : Fin (n + 1)) :
      x + γ 0 + jump (fun i : Fin n => γ i.succ - γ 0) j = x + jump γ j.succ := by
    rw [add_assoc, jump_after_first]
  have hz {m : ℕ} (W : Environment m) (a : ℝ) (η : JumpTimes m) :
      H W a 0 η = W (Fin.last m) (a + jump η (Fin.last m)) +
        ∑ j : Fin m, (W j.castSucc (a + jump η j.succ) - W j.castSucc (a + jump η j.castSucc)) := by
    simp only [H, Fin.val_zero, Nat.sub_zero, zero_add]
    rfl
  rw [hz, hz]
  rw [Fin.sum_univ_succ]
  simp_rw [hs]
  simp only [Fin.castSucc_zero, jump_zero, jump_succ, add_zero]
  simp_rw [← Fin.succ_castSucc, jump_succ]
  rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl, jump_succ]
  ring

/-- The upper polymer on the common polynomial domain, with its integral
conditions supplied by the proved growth estimate; Z, the relabeling in
`eq:mixed-sign-identification`, R, `D_grow`. -/
def upperModel {β : PositiveReal} {n : ℕ} (M : Model β (n + 1))
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) : Model β n :=
  ⟨fun i => M.val i.succ, integral_domain_of_polynomial β _ A hA (fun i t => hb i.succ t)⟩

/-- The reference density formula also covers the zero-dimensional tail;
Z, `eq:shifted-reference`, `eq:top`. -/
theorem reference_density_all (β : PositiveReal) (m : ℕ) :
    reference β m = (volume.restrict (simplex m)).withDensity
      (fun γ => ENNReal.ofReal (β.val ^ m * Real.exp (-β.val * jump γ (Fin.last m)))) := by
  by_cases hm : m = 0
  · subst m
    have hs : simplex 0 = univ := by
      ext γ
      simp only [simplex, mem_ofPred_eq, mem_univ, iff_true]
      intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      omega
    simp only [reference, ↓reduceIte, hs, Measure.restrict_univ,
      pow_zero, jump, Fin.val_last, ↓reduceDIte, mul_zero,
      Real.exp_zero, one_mul, ENNReal.ofReal_one]
    change Measure.dirac (fun _ : Fin 0 => (0 : ℝ)) = (volume : Measure (JumpTimes 0)).withDensity 1
    rw [withDensity_one]
    exact (Measure.volume_pi_eq_dirac (fun _ : Fin 0 => (0 : ℝ))).symm
  · exact reference_density_provider β m (Nat.pos_of_ne_zero hm)

/-- First jump and rebased tail coordinates; Z, the prefix decomposition
in `eq:mixed-sign-identification`, R, `sw_prime`. -/
def firstJumpEquiv (n : ℕ) : (ℝ × JumpTimes n) ≃ᵐ JumpTimes (n + 1) where
  toFun z := Fin.cons z.1 (fun i => z.2 i + z.1)
  invFun γ := (γ 0, fun i => γ i.succ - γ 0)
  left_inv z := by
    rcases z with ⟨t, η⟩
    simp only [Fin.cons_zero, Fin.cons_succ, add_sub_cancel_right]
  right_inv γ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
    · simp only [Fin.cons_succ, sub_add_cancel]
  measurable_toFun := by
    change Measurable (fun z : ℝ × JumpTimes n => (Fin.cons z.1 (fun i => z.2 i + z.1) : JumpTimes
      (n + 1)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun γ : JumpTimes (n + 1) => (γ 0, fun i : Fin n => γ i.succ - γ 0))
    fun_prop

/-- The first-jump coordinate change preserves Lebesgue volume;
Z, `eq:shifted-reference`, R, the memoryless calculation in `sw_postp`. -/
theorem firstJumpEquiv_volume_preserving (n : ℕ) :
    MeasurePreserving (firstJumpEquiv n) volume volume := by
  have hs : MeasurePreserving (fun z : ℝ × JumpTimes n => (z.1, fun i => z.2 i + z.1)) volume volume
    :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product (by fun_prop)
      (Eventually.of_forall fun t => map_add_right_eq_self volume (fun _ => t))
  have hc := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  convert hc.comp hs using 1
  funext z
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Fin.insertNth_zero, firstJumpEquiv, MeasurableEquiv.coe_mk]
  rfl

/-- A tail starting with t is ordered exactly when t is positive and the
rebased upper tail is ordered; Z, `eq:shifted-reference`. -/
theorem firstJumpEquiv_simplex (n : ℕ) :
    (firstJumpEquiv n) ⁻¹' simplex (n + 1) = Ioi 0 ×ˢ simplex n := by
  ext z
  have h0 : firstJumpEquiv n z 0 = z.1 := rfl
  have hj (j : Fin (n + 1)) : z.1 + jump z.2 j = jump (firstJumpEquiv n z) j.succ := by
    simpa only [firstJumpEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      Fin.cons_zero, Fin.cons_succ, add_sub_cancel_right] using jump_after_first (firstJumpEquiv n
        z) j
  change StrictMono (jump (firstJumpEquiv n z)) ↔ 0 < z.1 ∧ StrictMono (jump z.2)
  constructor
  · intro h
    constructor
    · have hh := h (Fin.succ_pos (0 : Fin (n + 1)))
      rw [jump_zero, jump_succ, h0] at hh
      exact hh
    · intro i j hij
      have hh := h (Fin.succ_lt_succ_iff.mpr hij)
      rw [← hj, ← hj] at hh
      linarith only [hh]
  · rintro ⟨ht, hu⟩
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.castSucc_zero, jump_zero, jump_succ, h0]
      exact ht
    · rw [← Fin.succ_castSucc, ← hj, ← hj]
      linarith only [hu i.castSucc_lt_succ]

/-- The Poisson reference decomposes into its first exponential jump and
an independent rebased reference tail; Z, `eq:reference`, R, `sw_prime`. -/
theorem reference_first_jump (β : PositiveReal) (n : ℕ) :
    ((StationaryOneLevel.reference β 0).prod (reference β n)).map (firstJumpEquiv n) =
      reference β (n + 1) := by
  let e := firstJumpEquiv n
  have hd : Measurable (fun z : ℝ × JumpTimes n =>
      ENNReal.ofReal (β.val * Real.exp (-β.val * z.1)) *
        ENNReal.ofReal (β.val ^ n * Real.exp (-β.val * jump z.2 (Fin.last n)))) := by
    unfold jump
    split <;> fun_prop
  have hev : (((volume : Measure ℝ).restrict (Ioi 0)).prod
      (volume.restrict (simplex n))).map e = volume.restrict (simplex (n + 1)) := by
    rw [Measure.prod_restrict]
    conv_lhs => rw [← firstJumpEquiv_simplex n]
    rw [← e.restrict_map]
    have hv : (volume : Measure (ℝ × JumpTimes n)).map e = volume :=
      (firstJumpEquiv_volume_preserving n).map_eq
    change ((volume : Measure (ℝ × JumpTimes n)).map e).restrict _ = _
    rw [hv]
  rw [StationaryOneLevel.reference, ite_eq_left rfl, reference_density_all β n,
    prod_withDensity (by fun_prop) (by unfold jump; split <;> fun_prop),
    PathLaws.map_withDensity_equiv _ e _ hd, hev, reference_density_all β (n + 1)]
  congr 1
  funext γ
  obtain ⟨z, rfl⟩ := e.surjective γ
  simp only [e.symm_apply_apply]
  have hj : jump (e z) (Fin.last (n + 1)) = z.1 + jump z.2 (Fin.last n) := by
    have hh := jump_after_first (e z) (Fin.last n)
    have h0 : e z 0 = z.1 := rfl
    have htail : (fun i : Fin n => e z i.succ - e z 0) = z.2 := by
      funext i
      simp only [e, firstJumpEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Fin.cons_zero, Fin.cons_succ, add_sub_cancel_right]
    rw [htail, h0] at hh
    change jump (e z) (Fin.last n).succ = _
    exact hh.symm
  rw [hj, ← ENNReal.ofReal_mul (mul_nonneg β.property.le (Real.exp_nonneg _))]
  congr 1
  have hexp : Real.exp (-β.val * z.1) * Real.exp (-β.val * jump z.2 (Fin.last n)) =
      Real.exp (-β.val * (z.1 + jump z.2 (Fin.last n))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [pow_succ]
  calc
    _ = (β.val ^ n * β.val) *
      (Real.exp (-β.val * z.1) * Real.exp (-β.val * jump z.2 (Fin.last n))) := by ring
    _ = _ := by rw [hexp]

/-- The normalized weight factors into the first-jump marginal weight
and the normalized upper-tail weight; Z, `eq:Q`, mixed-level tail argument. -/
theorem first_jump_density_factorization {β : PositiveReal} {n : ℕ}
    (M : Model β (n + 1)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (x : ℝ)
    (z : ℝ × JumpTimes n) :
    normalization β (n + 1) * weight β M.val x 0 (firstJumpEquiv n z) / Z M x 0 =
      (β.val⁻¹ * Real.exp (β.val * (M.val 0 (x + z.1) - M.val 0 x)) *
        Z (upperModel M A hA hb) (x + z.1) 0 / Z M x 0) *
      (normalization β n * weight β (upperModel M A hA hb).val (x + z.1) 0 z.2 /
        Z (upperModel M A hA hb) (x + z.1) 0) := by
  let e := firstJumpEquiv n
  have h0 : e z 0 = z.1 := rfl
  have ht : (fun i : Fin n => e z i.succ - e z 0) = z.2 := by
    funext i
    simp only [e, firstJumpEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      Fin.cons_zero, Fin.cons_succ, add_sub_cancel_right]
  have hh := H_after_first M.val x (e z)
  rw [ht, h0] at hh
  have hz : Z (upperModel M A hA hb) (x + z.1) 0 ≠ 0 :=
    ((upperModel M A hA hb).property (x + z.1) 0).2.ne'
  unfold weight
  rw [hh, mul_add, Real.exp_add]
  unfold normalization
  rw [pow_succ, mul_inv_rev]
  field_simp [hz]
  dsimp only [upperModel]

/-- Pulling the quenched law back to first-jump coordinates gives its
factored density; Z, `eq:Q`, prefix-conditioned disintegration. -/
theorem Q_first_jump_density {β : PositiveReal} {n : ℕ}
    (M : Model β (n + 1)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (x : ℝ) :
    (Q M x 0).map (firstJumpEquiv n).symm =
      ((StationaryOneLevel.reference β 0).prod (reference β n)).withDensity
        (fun z => ENNReal.ofReal (β.val⁻¹ * Real.exp (β.val * (M.val 0 (x + z.1) - M.val 0 x)) *
          Z (upperModel M A hA hb) (x + z.1) 0 / Z M x 0) *
          ENNReal.ofReal (normalization β n * weight β (upperModel M A hA hb).val (x + z.1) 0 z.2 /
            Z (upperModel M A hA hb) (x + z.1) 0)) := by
  let e := firstJumpEquiv n
  have hd : Measurable (fun γ : JumpTimes (n + 1) => ENNReal.ofReal
      (normalization β (n + 1) * weight β M.val x 0 γ / Z M x 0)) := by
    have hc := continuous_H M.val x (0 : Fin (n + 1 + 1))
    unfold weight
    fun_prop
  change ((reference β (n + 1)).withDensity (fun γ : JumpTimes (n + 1) =>
    ENNReal.ofReal (normalization β (n + 1) * weight β M.val x 0 γ / Z M x 0))).map e.symm = _
  rw [PathLaws.map_withDensity_equiv _ e.symm _ hd, ← reference_first_jump β n,
    Measure.map_map e.symm.measurable e.measurable]
  simp only [e.symm_apply_apply, Function.comp_def, Measure.map_id']
  congr 1
  funext z
  apply (congrArg ENNReal.ofReal (first_jump_density_factorization M A hA hb x z)).trans
  exact ENNReal.ofReal_mul (div_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr β.property.le)
    (Real.exp_nonneg _)) ((upperModel M A hA hb).property _ _).2.le) (M.property x 0).2.le)

/-- Tonelli disintegrates a jointly measurable product density into its
first-coordinate weight and conditional second-coordinate densities;
Z, prefix conditioning in `eq:mixed-sign-identification`. -/
theorem withDensity_prod_disintegration {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) [SFinite μ] [SFinite ν]
    (a : E → ℝ≥0∞) (d : E → F → ℝ≥0∞) (ha : Measurable a)
    (hd : Measurable (Function.uncurry d)) (s : Set (E × F)) (hs : MeasurableSet s) :
    ((μ.prod ν).withDensity (fun z => a z.1 * d z.1 z.2)) s =
      ∫⁻ t, a t * (ν.withDensity (d t)) {η | (t, η) ∈ s} ∂μ := by
  classical
  have hmeas : Measurable (s.indicator (fun z : E × F => a z.1 * d z.1 z.2)) :=
    ((ha.comp measurable_fst).mul hd).indicator hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_prod _ hmeas.aemeasurable]
  apply lintegral_congr_ae (Eventually.of_forall fun t => ?_)
  have hs' : MeasurableSet {η | (t, η) ∈ s} := hs.preimage (measurable_const.prodMk measurable_id)
  have hd' : Measurable (d t) := hd.comp (measurable_const.prodMk measurable_id)
  rw [withDensity_apply _ hs', ← lintegral_indicator hs', ← lintegral_const_mul _ (hd'.indicator
    hs')]
  apply lintegral_congr_ae (Eventually.of_forall fun η => ?_)
  by_cases h : (t, η) ∈ s
  · have h' : η ∈ {η | (t, η) ∈ s} := h
    rw [indicator_of_mem h, indicator_of_mem h']
  · have h' : η ∉ {η | (t, η) ∈ s} := h
    rw [indicator_of_notMem h, indicator_of_notMem h', mul_zero]

/-- The logarithm of a subcritical quenched endpoint exponential moment
has a polynomial envelope bound; R, the tilt argument in `expec_Q`. -/
theorem Q_terminal_exponential_bound (β : PositiveReal) {n : ℕ}
    (k : Fin (n + 1)) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Model β n) (A : ℝ), 1 ≤ A →
      (∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) → ∀ x, |x| ≤ K →
      Integrable (fun γ => Real.exp (β.val / 4 * jump γ (Fin.last (n - k.val)))) (Q M x k) ∧
      (∫ γ, Real.exp (β.val / 4 * jump γ (Fin.last (n - k.val))) ∂Q M x k) ≤
        Real.exp (C * (1 + A ^ 4)) := by
  obtain ⟨D, hD, hlog⟩ := uniform_log_Z_bound β k K hK
  obtain ⟨C, hC, hH⟩ := H_polynomial_bound k K hK
  let δ := β.val / 4
  have hδ : 0 < δ := div_pos β.property (by norm_num)
  let b := β.val * C
  have hb : 0 < b := mul_pos β.property hC
  let d := b ^ 4 / δ ^ 3
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  let N := normalization β (n - k.val)
  have hN : 0 < N := inv_pos.mpr (pow_pos β.property _)
  let B : Environment n := fun _ => 0
  have hB (i : Fin (n + 1)) (t : ℝ) : |B i t| ≤ 0 * (1 + |t| ^ (3 / 4 : ℝ)) := by simp [B]
  have hi : Integrable (fun γ => Real.exp (β.val / 2 * jump γ (Fin.last (n - k.val)))) (reference β
    (n - k.val)) := by
    simpa only [zero_mul, add_zero] using integrable_exp_tilted_H_of_polynomial β B 0 le_rfl hB 0 k
      0 (β.val / 2)
      le_rfl (by linarith only [β.property])
  let J := N * ∫ γ, Real.exp (β.val / 2 * jump γ (Fin.last (n - k.val))) ∂reference β (n - k.val)
  have hJ : 0 ≤ J := mul_nonneg hN.le (integral_nonneg fun _ => (Real.exp_pos _).le)
  refine ⟨|J| + b + d + D + 1, by positivity, fun M A hA hAM x hx => ?_⟩
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hA4 : A ≤ A ^ 4 := by nlinarith only [hA, sq_nonneg (A - 1), sq_nonneg (A ^ 2 - 1)]
  have hz : 0 < Z M x k := (M.property x k).2
  have hq := integrable_Q_exp_terminal_of_polynomial M A hA0 hAM x k δ (by
    dsimp only [δ]; linarith only [β.property])
  refine ⟨hq, ?_⟩
  have hinv : (Z M x k)⁻¹ ≤ Real.exp (D * (1 + A ^ 4)) := by
    calc
      _ = Real.exp (-Real.log (Z M x k)) := by rw [Real.exp_neg, Real.exp_log hz]
      _ ≤ _ := Real.exp_le_exp.mpr ((neg_le_abs _).trans (hlog M A hA hAM x hx))
  have hnum : N * (∫ γ, weight β M.val x k γ * Real.exp (δ * jump γ (Fin.last (n - k.val)))
      ∂reference β (n - k.val)) ≤ J * Real.exp (b * A + d * A ^ 4) := by
    have hh := integral_mono_ae ((integrable_Q_iff M x k _).mp hq)
      (hi.const_mul (Real.exp (b * A + d * A ^ 4))) ?_
    · have hh' := mul_le_mul_of_nonneg_left hh hN.le
      simpa only [integral_const_mul, J, mul_assoc, mul_comm, mul_left_comm] using hh'
    · filter_upwards [reference_ae_closedSimplex β (n - k.val)] with γ hγ
      have ht := (jump_bounds hγ (Fin.last (n - k.val))).1
      have hy := PathLaws.mul_rpow_three_quarters_le (b * A) δ _ (mul_nonneg hb.le hA0) hδ ht
      rw [mul_pow, mul_div_right_comm] at hy
      have hHamiltonian : β.val * H M.val x k γ ≤ b * A *
          (1 + jump γ (Fin.last (n - k.val)) ^ (3 / 4 : ℝ)) := by
        simpa only [b, mul_assoc] using mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hH M.val A hA0 hAM x hx γ hγ)) β.property.le
      rw [weight, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change b * A * jump γ (Fin.last (n - k.val)) ^ (3 / 4 : ℝ) ≤
        δ * jump γ (Fin.last (n - k.val)) + d * A ^ 4 at hy
      dsimp only [δ] at hy ⊢
      nlinarith only [hy, hHamiltonian]
  have hJe : J ≤ Real.exp |J| := (le_abs_self J).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |J|))
  rw [(integral_Q M x k _ hq).2, div_eq_mul_inv]
  calc
    _ ≤ (J * Real.exp (b * A + d * A ^ 4)) * (Z M x k)⁻¹ :=
      mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hz.le)
    _ ≤ (Real.exp |J| * Real.exp (b * A + d * A ^ 4)) * Real.exp (D * (1 + A ^ 4)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hJe (Real.exp_pos _).le) hinv
        (inv_nonneg.mpr hz.le) (by positivity)
    _ = Real.exp (|J| + b * A + d * A ^ 4 + D * (1 + A ^ 4)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      nlinarith only [hA4, hA0, hb, hd, hD, abs_nonneg J, sq_nonneg (A ^ 2)])

/-- Every quenched endpoint moment has a polynomial envelope bound,
uniformly over bounded starts; R, `expec_Q`. -/
theorem Q_terminal_moment_bound (β : PositiveReal) {n : ℕ}
    (k : Fin (n + 1)) (K : ℝ) (hK : 0 ≤ K) (p : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : Model β n) (A : ℝ), 1 ≤ A →
      (∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) → ∀ x, |x| ≤ K →
      Integrable (fun γ => jump γ (Fin.last (n - k.val)) ^ p) (Q M x k) ∧
      (∫ γ, jump γ (Fin.last (n - k.val)) ^ p ∂Q M x k) ≤ D * (1 + A ^ (4 * p)) := by
  obtain ⟨C, hC, he⟩ := Q_terminal_exponential_bound β k K hK
  let δ := β.val / 4
  have hδ : 0 < δ := div_pos β.property (by norm_num)
  let a := (2 * C / δ) ^ p * 2 ^ (p - 1)
  let b := (p.factorial : ℝ) / (δ / 2) ^ p
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  refine ⟨a + b + 1, by positivity, fun M A hA hAM x hx => ?_⟩
  have hp : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  have hi := integrable_Q_terminal_pow_of_polynomial M A (zero_le_one.trans hA) hAM x k p
  have hs : ∀ᵐ γ ∂Q M x k, γ ∈ closedSimplex (n - k.val) :=
    (withDensity_absolutelyContinuous _ _).ae_le (reference_ae_closedSimplex β (n - k.val))
  have hT : ∀ᵐ γ ∂Q M x k, 0 ≤ jump γ (Fin.last (n - k.val)) :=
    hs.mono fun γ hγ => (jump_bounds hγ (Fin.last (n - k.val))).1
  have hL : 0 ≤ C * (1 + A ^ 4) := by positivity
  have hh := moment_le_of_exponential_moment (Q M x k) (fun γ => jump γ (Fin.last (n - k.val))) p
    δ (C * (1 + A ^ 4)) hδ hL hT hi (he M A hA hAM x hx).1 (he M A hA hAM x hx).2
  refine ⟨hi, hh.trans ?_⟩
  have hexp : 2 * (C * (1 + A ^ 4)) / δ = (2 * C / δ) * (1 + A ^ 4) := by ring
  rw [hexp, mul_pow]
  have hsum : (1 + A ^ 4) ^ p ≤ 2 ^ (p - 1) * (1 + A ^ (4 * p)) := by
    simpa only [one_pow, ← pow_mul] using add_pow_le (show (0 : ℝ) ≤ 1 by norm_num) (pow_nonneg
      (zero_le_one.trans hA) 4) p
  have hmul := mul_le_mul_of_nonneg_left hsum
    (pow_nonneg (div_nonneg (show 0 ≤ 2 * C by positivity) hδ.le) p)
  have hbp := mul_nonneg hb (pow_nonneg (zero_le_one.trans hA) (4 * p))
  dsimp only [a, b] at *
  nlinarith only [hmul, hbp, pow_nonneg (zero_le_one.trans hA) (4 * p)]

/-- Successive prefix increments followed by the remaining rebased tail;
R, `sw_prime`. Prefix coordinates are nested in their chronological order. -/
def PrefixTail (n : ℕ) : ℕ → Type
  | 0 => JumpTimes n
  | r + 1 => ℝ × PrefixTail n r

instance prefixTailMeasurableSpace (n : ℕ) : (r : ℕ) → MeasurableSpace (PrefixTail n r)
  | 0 => inferInstanceAs (MeasurableSpace (JumpTimes n))
  | r + 1 => @Prod.instMeasurableSpace ℝ (PrefixTail n r) _ (prefixTailMeasurableSpace n r)

/-- Reassembling any finite prefix and its rebased tail is a measurable
coordinate change; R, `sw_prime`, iterated at each prefix jump. -/
def prefixTailEquiv (n : ℕ) : (r : ℕ) → PrefixTail n r ≃ᵐ JumpTimes (n + r)
  | 0 => MeasurableEquiv.refl _
  | r + 1 => ((MeasurableEquiv.refl ℝ).prodCongr (prefixTailEquiv n r)).trans
      (firstJumpEquiv (n + r))

/-- The actual quenched joint law of a finite prefix and its residual
tail, with the prefix removed and the tail rebased; R, `sw_prime`. -/
noncomputable def prefixQuenchedLaw {β : PositiveReal} (n r : ℕ)
    (M : Model β (n + r)) (x : ℝ) : Measure (PrefixTail n r) :=
  (Q M x 0).map (prefixTailEquiv n r).symm

/-- The zero-length prefix leaves the original quenched tail law;
R, `sw_prime`. This is the base case of prefix disintegration. -/
theorem prefixQuenchedLaw_zero {β : PositiveReal} {n : ℕ} (M : Model β n) (x : ℝ) :
    prefixQuenchedLaw n 0 M x = Q M x 0 := by
  change (Q M x 0).map id = Q M x 0
  exact Measure.map_id

/-- The successive nonnegative integrals over a prefix, ending in the
quenched law of the remaining upper model; R, `sw_prime`, `sw_postp`.
The polynomial domain ensures finiteness, proved in
`prefix_conditioned_quenched_disintegration`. -/
noncomputable def prefixDisintegratedMass {β : PositiveReal} (n : ℕ) :
    (r : ℕ) → (M : Model β (n + r)) → (A : ℝ) → (hA : 0 ≤ A) →
      (∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) →
      ℝ → Set (PrefixTail n r) → ℝ≥0∞
  | 0, M, _, _, _, x, s => (Q M x 0) s
  | r + 1, M, A, hA, hb, x, s =>
      let U := upperModel M A hA hb
      ∫⁻ t, ENNReal.ofReal (β.val⁻¹ * Real.exp (β.val * (M.val 0 (x + t) - M.val 0 x)) *
          Z U (x + t) 0 / Z M x 0) *
        prefixDisintegratedMass n r U A hA (fun i t => hb i.succ t) (x + t)
          {η | (t, η) ∈ s} ∂StationaryOneLevel.reference β 0

/-- The four boundary signs of two path intervals; R, `sw_postp`. -/
noncomputable def fourSign (a b c d : ℝ) : ℝ :=
  Real.sign (b - d) - Real.sign (a - d) - Real.sign (b - c) + Real.sign (a - c)

/-- The real sign is a measurable bounded test function in the switch;
R, `sw_postp`. -/
theorem measurable_real_sign : Measurable Real.sign := by
  unfold Real.sign
  exact measurable_const.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)

/-- Each real sign has absolute value at most one; R, `sw_postp`. -/
theorem abs_real_sign_le_one (u : ℝ) : |Real.sign u| ≤ 1 := by
  rcases Real.sign_apply_eq u with h | h | h <;> rw [h] <;> norm_num

/-- Exchanging the two path intervals negates their four-sign kernel;
R, the antisymmetry in `sw_postp`. -/
theorem fourSign_antisymm (a b c d : ℝ) : fourSign c d a b = -fourSign a b c d := by
  have hs (u v : ℝ) : Real.sign (u - v) = -Real.sign (v - u) := by
    rw [show u - v = -(v - u) by ring, Real.sign_neg]
  unfold fourSign
  rw [hs d b, hs c b, hs d a, hs c a]
  ring

/-- The four-sign observable is bounded, so its quenched integral is
integrable without any endpoint moment assumption; R, `sw_postp`. -/
theorem abs_fourSign_le_four (a b c d : ℝ) : |fourSign a b c d| ≤ 4 := by
  have h1 := abs_le.mp (abs_real_sign_le_one (b - d))
  have h2 := abs_le.mp (abs_real_sign_le_one (a - d))
  have h3 := abs_le.mp (abs_real_sign_le_one (b - c))
  have h4 := abs_le.mp (abs_real_sign_le_one (a - c))
  unfold fourSign
  exact abs_le.mpr ⟨by linarith only [h1, h2, h3, h4], by linarith only [h1, h2, h3, h4]⟩

end PathLaws.StationaryOCY
