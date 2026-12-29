/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaMarkovAux
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Toda whittaker -/

@[expose] public section

/-! # The zero-drift Whittaker integral

Source: O'Connell 0910.0069, equations `if` and `ior`.
The guarded integral is smooth and satisfies the zero-drift rank recursion.
-/

open MeasureTheory Set
open scoped ContDiff Topology

namespace PathLaws.Polymer.OCY

/-- For positive `c`, `exp (-c * |y|)` is integrable on ℝ. This scalar tail
estimate justifies integrability in O'Connell's Whittaker integral, equation `if`. -/
theorem integrable_exp_neg_mul_abs (c : ℝ) (hc : 0 < c) :
    Integrable (fun y : ℝ => Real.exp (-c * |y|)) := by
  have hp : IntegrableOn (fun y : ℝ => Real.exp (-c * |y|)) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).congr_fun
    · intro y hy
      simp only [abs_of_pos hy]
    · exact measurableSet_Ioi
  have hn : IntegrableOn (fun y : ℝ => Real.exp (-c * |y|)) (Iic 0) := by
    apply (integrableOn_exp_mul_Iic hc 0).congr_fun
    · intro y hy
      change Real.exp (c * y) = Real.exp (-c * |y|)
      rw [abs_of_nonpos hy]
      congr 1
      ring
    · exact measurableSet_Iic
  have h := hn.union hp
  rwa [Iic_union_Ioi, integrableOn_univ] at h

/-- O'Connell, equation `if`: every positive multiple of the triangular energy
has an integrable negative exponential. -/
theorem whittaker_weight_integrable (N : ℕ) (x : TodaState N)
    (a : ℝ) (ha : 0 < a) :
    Integrable (fun u : TriangleCoordinates N => Real.exp (-a * whittakerEnergy N x u)) := by
  let C : ℝ := ((Fintype.card (Σ k : Fin N, Fin (k.val + 1)) + 1 : ℕ) : ℝ) *
    (N + 1 : ℕ)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hc : 0 < a / C := div_pos ha hC
  -- A product of one-dimensional exponential tails is integrable.
  have hprod : Integrable (fun u : TriangleCoordinates N =>
      ∏ i, Real.exp (-(a / C) * |u i|)) :=
    Integrable.fintype_prod fun _ => integrable_exp_neg_mul_abs (a / C) hc
  have hmajor := hprod.const_mul (Real.exp (a * ‖x‖))
  -- The coordinate bound converts the triangular weight to this majorant.
  apply hmajor.mono'
    (Real.continuous_exp.comp (((contDiff_whittaker_energy N).continuous.comp
      (continuous_const.prodMk continuous_id)).const_mul (-a))).aestronglyMeasurable
  apply ae_of_all
  intro u
  change |Real.exp (-a * whittakerEnergy N x u)| ≤
    Real.exp (a * ‖x‖) * ∏ i, Real.exp (-(a / C) * |u i|)
  rw [abs_of_pos (Real.exp_pos _)]
  exact whittaker_weight_le N x u a ha.le

/-- O'Connell, equation `if`: the positive Whittaker integral has a unique
guarded value at every last row. -/
theorem existsUnique_whittaker_value (N : ℕ) (x : TodaState N) :
    ∃! r : ℝ, whittakerValue N x r := by
  -- The exponential tail bound supplies the integral certificate.
  have hi : Integrable (fun u : TriangleCoordinates N =>
      Real.exp (-whittakerEnergy N x u)) := by
    simpa only [neg_one_mul] using whittaker_weight_integrable N x 1 zero_lt_one
  -- The everywhere positive integrand has strictly positive integral.
  refine ⟨∫ u : TriangleCoordinates N, Real.exp (-whittakerEnergy N x u),
    ⟨hi, integral_exp_pos hi, rfl⟩, ?_⟩
  intro r hr
  exact hr.2.2

/-- O'Connell, equation `if`: the unique positive guarded Whittaker values
form a continuous function of the fixed last row. -/
theorem exists_continuous_whittaker_values (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, (∀ x, whittakerValue N x (ψ x)) ∧ Continuous ψ := by
  -- Select values only after proving their existence and uniqueness everywhere.
  choose ψ hψ using fun x => (existsUnique_whittaker_value N x).exists
  refine ⟨ψ, hψ, ?_⟩
  have heq : ψ = fun x => ∫ u : TriangleCoordinates N, Real.exp (-whittakerEnergy N x u) :=
    funext fun x => (hψ x).2.2
  rw [heq]
  apply continuous_iff_continuousAt.mpr
  intro x₀
  let C : ℝ := ((Fintype.card (Σ k : Fin N, Fin (k.val + 1)) + 1 : ℕ) : ℝ) *
    (N + 1 : ℕ)
  have hC : 0 < C := by dsimp only [C]; positivity
  let bound : TriangleCoordinates N → ℝ := fun u =>
    Real.exp (‖x₀‖ + 1) * ∏ i, Real.exp (-(1 / C) * |u i|)
  have hbound : Integrable bound :=
    (Integrable.fintype_prod fun _ =>
      integrable_exp_neg_mul_abs (1 / C) (div_pos zero_lt_one hC)).const_mul _
  have hweight : Continuous (fun p : TodaState N × TriangleCoordinates N =>
      Real.exp (-whittakerEnergy N p.1 p.2)) :=
    Real.continuous_exp.comp (contDiff_whittaker_energy N).continuous.neg
  -- The majorant is independent of the last row in this neighborhood.
  apply continuousAt_of_dominated (bound := bound)
  · exact Filter.Eventually.of_forall fun x =>
      (hweight.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · have hnear : ∀ᶠ x : TodaState N in 𝓝 x₀, ‖x‖ < ‖x₀‖ + 1 :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖x₀‖))
    filter_upwards [hnear] with x hx
    apply ae_of_all
    intro u
    change ‖Real.exp (-whittakerEnergy N x u)‖ ≤ bound u
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h := whittaker_weight_le N x u 1 zero_le_one
    simp only [neg_one_mul, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.le)
      (Finset.prod_nonneg fun i _ => Real.exp_nonneg _))
  · exact hbound
  · exact ae_of_all _ fun u =>
      (hweight.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- O'Connell, equation `if`: derivatives of each order of the triangular
weight have a common integrable bound on a neighborhood of every last row. -/
theorem whittaker_weight_derivatives_locally_dominated (N : ℕ) (n : ℕ) (x : TodaState N) :
    ∃ g : TriangleCoordinates N → ℝ, Integrable g ∧
      ∀ y ∈ Metric.ball x 1, ∀ u,
        ‖iteratedFDeriv ℝ n (fun z => Real.exp (-whittakerEnergy N z u)) y‖ ≤ g u := by
  let C : ℝ := ((Fintype.card (Σ k : Fin N, Fin (k.val + 1)) + 1 : ℕ) : ℝ) *
    (N + 1 : ℕ)
  have hC : 0 < C := by dsimp only [C]; positivity
  let A : ℝ := (n.factorial : ℝ) * (2 ^ n * (n.factorial : ℝ) * Real.exp (1 / 2))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let tail : TriangleCoordinates N → ℝ := fun u =>
    ∏ i, Real.exp (-((1 / 2 : ℝ) / C) * |u i|)
  have htail : Integrable tail := Integrable.fintype_prod fun _ =>
    integrable_exp_neg_mul_abs ((1 / 2 : ℝ) / C) (by positivity)
  refine ⟨fun u => A * (Real.exp ((1 / 2 : ℝ) * (‖x‖ + 1)) * tail u),
    (htail.const_mul _).const_mul _, ?_⟩
  intro y hy u
  have hy' : ‖y - x‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hynorm : ‖y‖ ≤ ‖x‖ + 1 := by
    have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
      calc
        _ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    exact htri.trans (add_le_add (le_refl ‖x‖) hy'.le)
  have hw := whittaker_weight_le N y u (1 / 2) (by norm_num)
  change Real.exp (-(1 / 2 : ℝ) * whittakerEnergy N y u) ≤
    Real.exp ((1 / 2 : ℝ) * ‖y‖) * tail u at hw
  calc
    _ ≤ A * Real.exp (-(1 / 2 : ℝ) * whittakerEnergy N y u) :=
      norm_iteratedFDeriv_whittaker_weight_exp_bound N u n y
    _ ≤ A * (Real.exp ((1 / 2 : ℝ) * ‖y‖) * tail u) :=
      mul_le_mul_of_nonneg_left hw hA
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hynorm (by norm_num)))
          (Finset.prod_nonneg fun i _ => Real.exp_nonneg _)) hA

/-- O'Connell, equation `if`: the unique positive guarded Whittaker values
form a smooth function of the fixed last row. -/
theorem exists_smooth_whittaker_values (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, (∀ x, whittakerValue N x (ψ x)) ∧ ContDiff ℝ ∞ ψ := by
  choose ψ hψ using fun x => (existsUnique_whittaker_value N x).exists
  refine ⟨ψ, hψ, ?_⟩
  have heq : ψ = fun x => ∫ u : TriangleCoordinates N, Real.exp (-whittakerEnergy N x u) :=
    funext fun x => (hψ x).2.2
  rw [heq]
  -- Differentiate under the integral using all the local exponential bounds.
  apply MeasureTheory.contDiff_integral_of_locally_dominated volume
    (fun x u => Real.exp (-whittakerEnergy N x u))
  · exact (contDiff_whittaker_energy N).neg.exp
  · intro x
    simpa only [neg_one_mul] using whittaker_weight_integrable N x 1 zero_lt_one
  · exact whittaker_weight_derivatives_locally_dominated N

/-- O'Connell, equation `if`: every derivative of the Whittaker function is
the integral of the corresponding derivative of the triangular weight.
Every derivative integrand is integrable. -/
theorem whittaker_values_iteratedFDeriv (N : ℕ) (ψ : TodaState N → ℝ)
    (hψ : ∀ x, whittakerValue N x (ψ x)) :
    (∀ (n : ℕ) (x : TodaState N), Integrable (fun u : TriangleCoordinates N =>
      iteratedFDeriv ℝ n (fun y => Real.exp (-whittakerEnergy N y u)) x)) ∧
      ∀ (n : ℕ) (x : TodaState N), iteratedFDeriv ℝ n ψ x =
        ∫ u : TriangleCoordinates N,
          iteratedFDeriv ℝ n (fun y => Real.exp (-whittakerEnergy N y u)) x := by
  have heq : ψ = fun x => ∫ u : TriangleCoordinates N, Real.exp (-whittakerEnergy N x u) :=
    funext fun x => (hψ x).2.2
  obtain ⟨hi, hd⟩ := MeasureTheory.iteratedFDeriv_integral_of_locally_dominated volume
    (fun x u => Real.exp (-whittakerEnergy N x u))
    (contDiff_whittaker_energy N).neg.exp (fun x => (hψ x).1)
    (whittaker_weight_derivatives_locally_dominated N)
  exact ⟨hi, fun n x => by rw [heq]; exact hd n x⟩

/-- The free indices at the next rank split into the lower triangle and its
last free row, as in O'Connell, equation `ior`. -/
noncomputable def triangleIndexSplit (N : ℕ) :
    ((Σ k : Fin N, Fin (k.val + 1)) ⊕ Fin (N + 1)) ≃
      (Σ k : Fin (N + 1), Fin (k.val + 1)) :=
  Equiv.ofBijective
    (Sum.elim (fun a => ⟨a.1.castSucc, a.2⟩) (fun i => ⟨Fin.last N, i⟩)) (by
    constructor
    · intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          rcases a with ⟨k, i⟩
          rcases b with ⟨l, j⟩
          have hkl : k = l := Fin.ext (congrArg (fun z => z.1.val) hab)
          subst l
          have hij : i = j := Fin.ext (congrArg (fun z => z.2.val) hab)
          subst j
          rfl
        | inr b =>
          have h := congrArg (fun z => z.1.val) hab
          have hk := a.1.isLt
          dsimp at h
          omega
      | inr a =>
        cases b with
        | inl b =>
          have h := congrArg (fun z => z.1.val) hab
          have hk := b.1.isLt
          dsimp at h
          omega
        | inr b =>
          congr 1
          exact Fin.ext (congrArg (fun z => z.2.val) hab)
    · rintro ⟨k, i⟩
      revert i
      refine Fin.lastCases ?_ (fun k => ?_) k
      · intro i
        exact ⟨Sum.inr i, rfl⟩
      · intro i
        exact ⟨Sum.inl ⟨k, i⟩, rfl⟩)

/-- Splitting triangular coordinates in O'Connell, equation `ior`, is a finite
coordinate reindexing, with the lower triangle followed by its last free row. -/
noncomputable def triangleCoordinatesEquiv (N : ℕ) :
    TriangleCoordinates N × TodaState N ≃ᵐ TriangleCoordinates (N + 1) :=
  (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : (Σ k : Fin N, Fin (k.val + 1)) ⊕ Fin (N + 1) => ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Σ k : Fin (N + 1), Fin (k.val + 1) => ℝ)
        (triangleIndexSplit N))

/-- The coordinate split of O'Connell, equation `ior`, preserves product
Lebesgue volume. -/
theorem triangleCoordinatesEquiv_measurePreserving (N : ℕ) :
    MeasurePreserving (triangleCoordinatesEquiv N) volume volume := by
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : Σ k : Fin (N + 1), Fin (k.val + 1) => ℝ) (triangleIndexSplit N)).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm
        (fun _ : (Σ k : Fin N, Fin (k.val + 1)) ⊕ Fin (N + 1) => ℝ))

/-- The lower triangular entries are unchanged by the split in O'Connell `ior`. -/
theorem triangleCoordinatesEquiv_lower (N : ℕ) (u : TriangleCoordinates N) (y : TodaState N)
    (k : Fin N) (i : Fin (k.val + 1)) :
    triangleCoordinatesEquiv N (u, y) ⟨k.castSucc, i⟩ = u ⟨k, i⟩ := by
  change (Equiv.piCongrLeft (fun _ : Σ k : Fin (N + 1), Fin (k.val + 1) => ℝ)
    (triangleIndexSplit N) (Sum.elim u y)) (triangleIndexSplit N (Sum.inl ⟨k, i⟩)) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

/-- The last free row is the row variable in O'Connell `ior`. -/
theorem triangleCoordinatesEquiv_top (N : ℕ) (u : TriangleCoordinates N) (y : TodaState N)
    (i : Fin (N + 1)) : triangleCoordinatesEquiv N (u, y) ⟨Fin.last N, i⟩ = y i := by
  change (Equiv.piCongrLeft (fun _ : Σ k : Fin (N + 1), Fin (k.val + 1) => ℝ)
    (triangleIndexSplit N) (Sum.elim u y)) (triangleIndexSplit N (Sum.inr i)) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

/-- Below the fixed last row, the coordinate split in O'Connell `ior` agrees
with the same triangular entries at the preceding rank. -/
theorem triangleEntry_coordinate_split (N : ℕ) (x : TodaState (N + 1))
    (u : TriangleCoordinates N) (y : TodaState N) (k : Fin (N + 1)) (i : Fin (k.val + 1)) :
    triangleEntry (N + 1) x (triangleCoordinatesEquiv N (u, y)) k.castSucc i =
      triangleEntry N y u k i := by
  revert i
  refine Fin.lastCases ?_ (fun k => ?_) k
  · intro i
    simp only [triangleEntry, Fin.val_castSucc, Fin.val_last]
    rw [dite_eq_left (Nat.lt_succ_self N), dite_eq_right (Nat.lt_irrefl N)]
    exact triangleCoordinatesEquiv_top N u y i
  · intro i
    simp only [triangleEntry, Fin.val_castSucc]
    rw [dite_eq_left (lt_trans k.isLt (Nat.lt_succ_self N)), dite_eq_left k.isLt]
    exact triangleCoordinatesEquiv_lower N u y k i

/-- O'Connell, equation `ior`: splitting off the last free row splits the
approved triangular energy into the preceding energy and the link energy. -/
theorem whittaker_energy_succ_split (N : ℕ) (x : TodaState (N + 1))
    (u : TriangleCoordinates N) (y : TodaState N) :
    whittakerEnergy (N + 1) x (triangleCoordinatesEquiv N (u, y)) =
      whittakerEnergy N y u + ∑ i : Fin (N + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)) := by
  unfold whittakerEnergy
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_castSucc, triangleCoordinatesEquiv_lower, ← Fin.castSucc_succ,
      triangleEntry_coordinate_split]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_last, triangleCoordinatesEquiv_top, Fin.succ_last, triangleEntry,
      lt_self_iff_false, dite_false]

/-- O'Connell, equation `ior`, at zero drift: a guarded value at the next
rank is the zero-drift link integral of the guarded values at the preceding
rank. The outer integral is integrable, including when the lower triangle is empty. -/
theorem whittaker_value_succ_integral (N : ℕ) (x : TodaState (N + 1))
    (ψ : TodaState N → ℝ) (hψ : ∀ y, whittakerValue N y (ψ y))
    (r : ℝ) (hr : whittakerValue (N + 1) x r) :
    Integrable (fun y : TodaState N => Real.exp (-(∑ i : Fin (N + 1),
      (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) * ψ y) ∧
      r = ∫ y : TodaState N, Real.exp (-(∑ i : Fin (N + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) * ψ y := by
  let F : TriangleCoordinates N × TodaState N → ℝ := fun p =>
    Real.exp (-whittakerEnergy (N + 1) x (triangleCoordinatesEquiv N p))
  -- Finite reindexing preserves the already integrable triangular weight.
  have hi : Integrable F :=
    (triangleCoordinatesEquiv_measurePreserving N).integrable_comp_of_integrable hr.1
  have hsplit (u : TriangleCoordinates N) (y : TodaState N) : F (u, y) =
      Real.exp (-(∑ i : Fin (N + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) *
          Real.exp (-whittakerEnergy N y u) := by
    dsimp only [F]
    rw [whittaker_energy_succ_split, neg_add, Real.exp_add, mul_comm]
  have hinner (y : TodaState N) : (∫ u : TriangleCoordinates N, F (u, y)) =
      Real.exp (-(∑ i : Fin (N + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) * ψ y := by
    calc
      _ = ∫ u : TriangleCoordinates N,
          Real.exp (-(∑ i : Fin (N + 1),
            (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) *
              Real.exp (-whittakerEnergy N y u) :=
        integral_congr_ae (ae_of_all _ fun u => hsplit u y)
      _ = _ := by rw [integral_const_mul, ← (hψ y).2.2]
  -- Fubini gives both the integrable outer function and its value.
  refine ⟨hi.integral_prod_right.congr (ae_of_all _ hinner), ?_⟩
  calc
    r = ∫ u : TriangleCoordinates (N + 1), Real.exp (-whittakerEnergy (N + 1) x u) := hr.2.2
    _ = ∫ p : TriangleCoordinates N × TodaState N, F p :=
      ((triangleCoordinatesEquiv_measurePreserving N).integral_comp' _).symm
    _ = ∫ y : TodaState N, ∫ u : TriangleCoordinates N, F (u, y) := integral_prod_symm F hi
    _ = _ := integral_congr_ae (ae_of_all _ hinner)

/-- O'Connell, equation `if`: Lean rank zero is the one-coordinate case,
whose zero-drift Whittaker value is one. -/
theorem whittaker_value_zero_iff (x : TodaState 0) (r : ℝ) :
    whittakerValue 0 x r ↔ r = 1 := by
  let : ∀ a : (Σ k : Fin 0, Fin (k.val + 1)), IsProbabilityMeasure (volume : Measure ℝ) :=
    fun a => Fin.elim0 a.1
  have : IsProbabilityMeasure (volume : Measure (TriangleCoordinates 0)) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Σ k : Fin 0, Fin (k.val +
        1) => (volume : Measure
      ℝ))
    infer_instance
  have hvalue : whittakerValue 0 x 1 := by
    simp only [whittakerValue, whittakerEnergy, Finset.univ_eq_empty, Finset.sum_empty,
      neg_zero, Real.exp_zero, integrable_const, integral_const, probReal_univ,
      smul_eq_mul, one_mul, zero_lt_one, and_self]
  constructor
  · intro h
    exact (existsUnique_whittaker_value 0 x).unique h hvalue
  · rintro rfl
    exact hvalue

end PathLaws.Polymer.OCY

end
