/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NivenCounts
public import LeanPool.FiniteStateNormality.Agafonov.FiniteVariance

/-! Finite product probabilities and concentration, without full support. -/

@[expose] public section


namespace Agafonov
open scoped BigOperators

/-- Finite-word occurrence indicator; callers control the endpoint. -/
def finiteBlockIndicator {b : ℕ} (w u : List (Fin b)) (i : ℕ) : ℕ :=
  if (u.drop i).take w.length = w then 1 else 0

/-- Fully contained starts in a fixed residue class. -/
def finiteResidueCount {b : ℕ} (w u : List (Fin b)) (s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (u.length - (w.length - 1)),
    if i % w.length = s then finiteBlockIndicator w u i else 0

/-- Explicit coordinates of a fully contained subword. -/
theorem take_drop_ofFn {b t k i : ℕ} (u : Fin t → Fin b) (h : i + k ≤ t) :
    ((List.ofFn u).drop i).take k =
      List.ofFn (fun j : Fin k => u ⟨i + j, by omega⟩) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro j hj hj'
    simp

/-- Coordinate formulation of the finite occurrence indicator. -/
theorem finiteBlockIndicator_ofFn {b t : ℕ} (w : List (Fin b))
    (u : Fin t → Fin b) (i : ℕ) (h : i + w.length ≤ t) :
    (finiteBlockIndicator w (List.ofFn u) i : ℝ) =
      if ∀ j : Fin w.length, u ⟨i + j, by omega⟩ = w.get j then 1 else 0 := by
  classical
  unfold finiteBlockIndicator
  rw [take_drop_ofFn u h]
  have heq : List.ofFn (fun j : Fin w.length => u ⟨i + j, by omega⟩) = w ↔
      ∀ j : Fin w.length, u ⟨i + j, by omega⟩ = w.get j := by
    conv_lhs => rhs; rw [← List.ofFn_get w]
    rw [List.ofFn_inj, funext_iff]
  simp only [heq]
  split <;> norm_num

/-- Choose the window length so that every residue has exactly `m` starts. -/
theorem finiteResidueCount_eq_sum {b : ℕ} (w u : List (Fin b))
    (m s : ℕ) (hs : s < w.length)
    (hu : u.length = m * w.length + (w.length - 1)) :
    finiteResidueCount w u s =
      ∑ j ∈ Finset.range m, finiteBlockIndicator w u (s + j * w.length) := by
  unfold finiteResidueCount
  rw [hu, Nat.add_sub_cancel, sum_range_mul_eq_blocks]
  apply Finset.sum_congr rfl
  intro j hj
  have hmod (r : ℕ) (hr : r ∈ Finset.range w.length) :
      (j * w.length + r) % w.length = r := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
  calc
    (∑ r ∈ Finset.range w.length,
      if (j * w.length + r) % w.length = s then finiteBlockIndicator w u (j * w.length +
        r) else 0) =
        ∑ r ∈ Finset.range w.length,
          if r = s then finiteBlockIndicator w u (j * w.length + r) else 0 := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [hmod r hr]
    _ = _ := by simp [hs, Nat.add_comm]

namespace LetterDistribution
variable {b : ℕ}

/-- Product probability of a coordinate cylinder. -/
theorem sum_cylinder (α : LetterDistribution b) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (v : ι → Fin b) :
    ∑ u : ι → Fin b, (∏ i, α.prob (u i)) *
      (if ∀ i ∈ S, u i = v i then (1 : ℝ) else 0) =
        ∏ i ∈ S, α.prob (v i) := by
  classical
  calc
    _ = ∑ u : ι → Fin b, ∏ i, if i ∈ S → u i = v i then α.prob (u i) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Fintype.prod_ite_zero]
      by_cases h : ∀ i ∈ S, u i = v i <;> simp [h]
    _ = ∏ i, ∑ a : Fin b, if i ∈ S → a = v i then α.prob a else 0 :=
      (Fintype.prod_sum (fun (i : ι) (a : Fin b) =>
        if i ∈ S → a = v i then α.prob a else 0)).symm
    _ = ∏ i, if i ∈ S then α.prob (v i) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [hi, α.sum_eq_one]
    _ = _ := by simp [Finset.prod_ite_mem]

/-- The alphabet of a probability vector is nonempty. -/
theorem alphabet_pos (α : LetterDistribution b) : 0 < b := by
  by_contra h
  have hb : b = 0 := by omega
  subst b
  have := α.sum_eq_one
  simp at this

/-- A marginal on any injectively selected coordinates is the same product law. -/
theorem sum_injective_cylinder (α : LetterDistribution b)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) (v : κ → Fin b) :
    ∑ u : ι → Fin b, (∏ i, α.prob (u i)) *
      (if ∀ j, u (e j) = v j then (1 : ℝ) else 0) = ∏ j, α.prob (v j) := by
  classical
  let V : ι → Fin b := Function.extend e v (fun _ => ⟨0, α.alphabet_pos⟩)
  have hV (j : κ) : V (e j) = v j := he.extend_apply _ _ j
  have hc := α.sum_cylinder (Finset.univ.image e) V
  have hevent (u : ι → Fin b) :
      (∀ i ∈ Finset.univ.image e, u i = V i) ↔ ∀ j, u (e j) = v j := by
    simp [hV]
  simp_rw [hevent] at hc
  rw [Finset.prod_image (fun i _ j _ h => he h)] at hc
  simpa only [hV] using hc

/-- Disjoint coordinate cylinders have product probability. -/
theorem sum_two_injective_cylinders (α : LetterDistribution b)
    {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype ν]
    (e : κ → ι) (f : ν → ι) (he : Function.Injective e) (hf : Function.Injective f)
    (hef : ∀ j l, e j ≠ f l) (v : κ → Fin b) (z : ν → Fin b) :
    ∑ u : ι → Fin b, (∏ i, α.prob (u i)) *
      ((if ∀ j, u (e j) = v j then (1 : ℝ) else 0) *
       (if ∀ l, u (f l) = z l then (1 : ℝ) else 0)) =
      (∏ j, α.prob (v j)) * (∏ l, α.prob (z l)) := by
  classical
  have hinj : Function.Injective (Sum.elim e f) := by
    intro x y hxy
    cases x with
    | inl j => cases y with
      | inl j' => exact congrArg Sum.inl (he hxy)
      | inr l => exact False.elim (hef j l hxy)
    | inr l => cases y with
      | inl j => exact False.elim (hef j l hxy.symm)
      | inr l' => exact congrArg Sum.inr (hf hxy)
  have hc := α.sum_injective_cylinder (Sum.elim e f) hinj (Sum.elim v z)
  rw [Fintype.prod_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall] at hc
  convert hc using 1
  apply Finset.sum_congr rfl
  intro u _
  by_cases h₁ : ∀ j, u (e j) = v j <;>
    by_cases h₂ : ∀ l, u (f l) = z l <;> simp [h₁, h₂]

/-- Exact expected occurrence at an arbitrary contained offset. -/
theorem expect_finiteBlockIndicator (α : LetterDistribution b)
    (w : List (Fin b)) {t : ℕ} (i : ℕ) (h : i + w.length ≤ t) :
    ∑ u : Fin t → Fin b, α.wordMass (List.ofFn u) *
      (finiteBlockIndicator w (List.ofFn u) i : ℝ) = α.wordMass w := by
  classical
  simp_rw [wordMass_ofFn, finiteBlockIndicator_ofFn w _ i h]
  let e : Fin w.length → Fin t := fun j => ⟨i + j, by omega⟩
  have he : Function.Injective e := by
    intro j l hjl
    apply Fin.ext
    have := congrArg Fin.val hjl
    simp only [e] at this
    omega
  convert α.sum_injective_cylinder e he w.get using 1
  · apply Finset.sum_congr rfl
    intro u _
    congr 1
    split_ifs <;> simp_all [e]
  · rw [← wordMass_ofFn, List.ofFn_get]

/-- Disjoint finite-word occurrences are independent, also at zero word mass. -/
theorem expect_finiteBlockIndicator_mul (α : LetterDistribution b)
    (w : List (Fin b)) {t : ℕ} (i j : ℕ)
    (hi : i + w.length ≤ t) (hj : j + w.length ≤ t)
    (hij : i + w.length ≤ j ∨ j + w.length ≤ i) :
    ∑ u : Fin t → Fin b, α.wordMass (List.ofFn u) *
      ((finiteBlockIndicator w (List.ofFn u) i : ℝ) *
       (finiteBlockIndicator w (List.ofFn u) j : ℝ)) = (α.wordMass w)^2 := by
  classical
  simp_rw [wordMass_ofFn, finiteBlockIndicator_ofFn w _ i hi,
    finiteBlockIndicator_ofFn w _ j hj]
  let e : Fin w.length → Fin t := fun l => ⟨i + l, by omega⟩
  let f : Fin w.length → Fin t := fun l => ⟨j + l, by omega⟩
  have he : Function.Injective e := by
    intro l m hlm
    apply Fin.ext
    have := congrArg Fin.val hlm
    simp only [e] at this
    omega
  have hf : Function.Injective f := by
    intro l m hlm
    apply Fin.ext
    have := congrArg Fin.val hlm
    simp only [f] at this
    omega
  have hef : ∀ l m, e l ≠ f m := by
    intro l m hlm
    have := congrArg Fin.val hlm
    simp only [e, f] at this
    rcases hij with hij | hij <;> omega
  convert α.sum_two_injective_cylinders e f he hf hef w.get w.get using 1
  · apply Finset.sum_congr rfl
    intro u _
    congr 2 <;> split_ifs <;> simp_all [e, f]
  · rw [← wordMass_ofFn, List.ofFn_get, pow_two]

/-- Exact phase-count variance in a window with `m` starts in every phase. -/
theorem variance_finiteResidueCount (α : LetterDistribution b)
    (w : List (Fin b)) (m s : ℕ) (hs : s < w.length) :
    ∑ u : Fin (m * w.length + (w.length - 1)) → Fin b,
      α.wordMass (List.ofFn u) *
        ((finiteResidueCount w (List.ofFn u) s : ℝ) - m * α.wordMass w)^2 =
      (m : ℝ) * α.wordMass w * (1 - α.wordMass w) := by
  classical
  let t := m * w.length + (w.length - 1)
  let X (j : Fin m) (u : Fin t → Fin b) : ℝ :=
    finiteBlockIndicator w (List.ofFn u) (s + j * w.length)
  have hinside (j : Fin m) : s + j * w.length + w.length ≤ t := by
    have hj := Nat.mul_le_mul_right w.length (Nat.succ_le_of_lt j.isLt)
    dsimp [t]
    nlinarith [show 0 < w.length by omega, Nat.sub_add_cancel (show 1 ≤ w.length by omega)]
  have hX (j : Fin m) (u : Fin t → Fin b) : X j u = 0 ∨ X j u = 1 := by
    dsimp [X, finiteBlockIndicator]
    split_ifs <;> simp
  have hmean (j : Fin m) : ∑ u : Fin t → Fin b, α.wordMass (List.ofFn u) * X j u =
      α.wordMass w := α.expect_finiteBlockIndicator w _ (hinside j)
  have hpair (i j : Fin m) (hij : i ≠ j) :
      ∑ u : Fin t → Fin b, α.wordMass (List.ofFn u) * (X i u * X j u) =
        (α.wordMass w)^2 := by
    apply α.expect_finiteBlockIndicator_mul w _ _ (hinside i) (hinside j)
    have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hv with h | h
    · left
      have hh := Nat.mul_le_mul_right w.length (Nat.succ_le_of_lt h)
      nlinarith
    · right
      have hh := Nat.mul_le_mul_right w.length (Nat.succ_le_of_lt h)
      nlinarith
  have hc (u : Fin t → Fin b) :
      (finiteResidueCount w (List.ofFn u) s : ℝ) = ∑ j : Fin m, X j u := by
    rw [finiteResidueCount_eq_sum w _ m s hs (by simp [t])]
    simp only [Nat.cast_sum, X]
    exact (Fin.sum_univ_eq_sum_range (fun j =>
      (finiteBlockIndicator w (List.ofFn u) (s + j * w.length) : ℝ)) m).symm
  have hv := finite_weighted_bernoulli_variance
    (fun u : Fin t → Fin b => α.wordMass (List.ofFn u)) X (α.wordMass w)
    (α.sum_wordMass t) hX hmean hpair
  simpa only [← hc, Fintype.card_fin] using hv

/-- An `L¹` phase-concentration estimate valid on the closed probability simplex. -/
theorem phase_abs_deviation_le (α : LetterDistribution b)
    (w : List (Fin b)) (m s : ℕ) (hs : s < w.length) :
    ∑ u : Fin (m * w.length + (w.length - 1)) → Fin b,
      α.wordMass (List.ofFn u) *
        |(finiteResidueCount w (List.ofFn u) s : ℝ) - m * α.wordMass w| ≤
      Real.sqrt (m : ℝ) := by
  apply finite_weighted_abs_sum_le_sqrt_of_second_moment_le
    _ _ (fun u => α.wordMass_nonneg _) (α.sum_wordMass _) (m : ℝ)
  rw [α.variance_finiteResidueCount w m s hs]
  have hp0 := α.wordMass_nonneg w
  have hp1 := α.wordMass_le_one w
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg hm (sq_nonneg (α.wordMass w)),
    mul_nonneg hm (sub_nonneg.mpr hp1)]

/-- One common exceptional set controls every local phase simultaneously.
This repairs the phase-selection gap in the source's Niven argument. -/
theorem all_phase_bad_mass_le (α : LetterDistribution b)
    (w : List (Fin b)) (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin (m * w.length + (w.length - 1)) → Fin b =>
      ∃ s : Fin w.length,
        δ ≤ |(finiteResidueCount w (List.ofFn u) s : ℝ) - m * α.wordMass w|),
      α.wordMass (List.ofFn u)) ≤ (w.length : ℝ) * m / δ^2 := by
  classical
  let Ω := Fin (m * w.length + (w.length - 1)) → Fin b
  let Y (s : Fin w.length) (u : Ω) : ℝ :=
    (finiteResidueCount w (List.ofFn u) s : ℝ) - m * α.wordMass w
  let B : Finset Ω := Finset.univ.filter (fun u => ∃ s : Fin w.length, δ ≤ |Y s u|)
  have hbound : δ^2 * (∑ u ∈ B, α.wordMass (List.ofFn u)) ≤
      (w.length : ℝ) * ((m : ℝ) * α.wordMass w * (1 - α.wordMass w)) := by
    calc
      _ = ∑ u ∈ B, α.wordMass (List.ofFn u) * δ^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ ≤ ∑ u ∈ B, α.wordMass (List.ofFn u) * ∑ s : Fin w.length, (Y s u)^2 := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hu).2
        have hsq : δ^2 ≤ (Y s u)^2 := by nlinarith [sq_abs (Y s u)]
        have hsingle : (Y s u)^2 ≤ ∑ r : Fin w.length, (Y r u)^2 :=
          Finset.single_le_sum (f := fun r : Fin w.length => (Y r u)^2)
            (fun r _ => sq_nonneg (Y r u)) (Finset.mem_univ s)
        exact mul_le_mul_of_nonneg_left (hsq.trans hsingle) (α.wordMass_nonneg _)
      _ ≤ ∑ u : Ω, α.wordMass (List.ofFn u) * ∑ s : Fin w.length, (Y s u)^2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro u _ _
        exact mul_nonneg (α.wordMass_nonneg _) (Finset.sum_nonneg (fun s _ => sq_nonneg _))
      _ = ∑ s : Fin w.length, ∑ u : Ω, α.wordMass (List.ofFn u) * (Y s u)^2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = _ := by
        have hv (s : Fin w.length) :
            ∑ u : Ω, α.wordMass (List.ofFn u) * (Y s u)^2 =
              (m : ℝ) * α.wordMass w * (1 - α.wordMass w) :=
          α.variance_finiteResidueCount w m s s.isLt
        simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp0 := α.wordMass_nonneg w
  have hp1 := α.wordMass_le_one w
  have hp : α.wordMass w * (1 - α.wordMass w) ≤ 1 := by nlinarith [sq_nonneg (α.wordMass w)]
  have htotal : (w.length : ℝ) * ((m : ℝ) * α.wordMass w * (1 - α.wordMass w)) ≤
      (w.length : ℝ) * m := by
    have := mul_le_mul_of_nonneg_left hp (mul_nonneg (Nat.cast_nonneg w.length) (Nat.cast_nonneg m))
    nlinarith
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).2
  exact (by simpa only [mul_comm] using hbound.trans htotal)

end LetterDistribution
end Agafonov
