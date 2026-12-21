/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzdRegularVersion

/-! Agreement at each deterministic real time is a theorem, not a
separability premise. Rational samples approach from above on a summable
geometric schedule; Borel--Cantelli and the rational right germ agree.
We never assert simultaneous equality on all reals outside a null set. -/

@[expose] public section
noncomputable section


namespace A62U12.Path
open Set MeasureTheory Filter
open scoped ENNReal Topology
variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
omit [Fintype S] in
theorem regularize_coordinate [Finite S] {μ : Measure (ℝ → S)} (seed : S) (D : ℝ) (d : 0 ≤ D)
    (bd : ∀ a b : ℝ, a ≤ b → μ {f | f a ≠ f b} ≤ ENNReal.ofReal ((b - a) * D)) (t : ℝ) :
    ∀ᵐ f ∂μ, regularize seed f t = f t := by
  let : Fintype S := Fintype.ofFinite S
  classical
  have hq (n : ℕ) : ∃ q : ℚ, t < q ∧ (q : ℝ) < t + (2⁻¹ : ℝ) ^ n :=
    exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose q lo hi using hq
  let E (n : ℕ) := {f : ℝ → S | f t ≠ f (q n)}
  have each n : μ (E n) ≤ (2⁻¹ : ℝ≥0∞) ^ n * ENNReal.ofReal D := by
    refine (bd t (q n) (lo n).le).trans ?_
    have h : (q n : ℝ) - t ≤ (2⁻¹ : ℝ) ^ n := by linarith [hi n]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h d)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have summ : (∑' n, μ (E n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum each)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]; finiteness
  filter_upwards [finite_skeleton_variation D d bd, ae_eventually_notMem summ] with f good
    tail
  obtain ⟨b, hb, g⟩ := regularize_germ seed good t
  have cv :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2⁻¹ : ℝ))
      (by norm_num : (2⁻¹ : ℝ) < 1)
  have close := cv.eventually_lt_const (sub_pos.mpr hb)
  obtain ⟨n, hn, en⟩ := (close.and tail).exists
  have near : q n < b := by exact_mod_cast (show (q n : ℝ) < b by linarith [hi n])
  have ex : f t = f (q n) := not_not.mp en
  exact (g (q n) (lo n) near).symm.trans ex.symm
/-- Real-time state paths that are right-continuous and locally constant on each side of every
time. -/
abbrev RegularPath (S : Type*) := {f : ℝ→S // stepRegular f}
/-- Package the regularized path with its proof of step regularity. -/
def takeRegular (seed : S) (f : ℝ → S) : RegularPath S := ⟨regularize seed f,paths_regular seed f⟩
omit [Fintype S] in
theorem takeRegular_meas [Finite S] (seed : S) : Measurable
    (takeRegular seed) := by
  classical
  let := Fintype.ofFinite S
  exact
    (regularize_meas seed).subtype_mk
omit [Fintype S] in
theorem modification_law [Finite S]
    {μ : Measure (ℝ → S)} [IsProbabilityMeasure μ] (seed : S) (D : ℝ) (d : 0 ≤ D)
    (bd : ∀ a b : ℝ,a≤b→μ {f | f a≠f b}≤ENNReal.ofReal ((b-a)*D)) :
    (μ.map (takeRegular seed)).map Subtype.val=μ := by
  let : Fintype S := Fintype.ofFinite S
  rw [Measure.map_map measurable_subtype_coe (takeRegular_meas seed)]
  let fam (i : Finset ℝ) := μ.map (i.restrict (π:=fun _ => S))
  have lim : IsProjectiveLimit (α:=fun _ : ℝ => S) μ fam := fun _ => rfl
  symm;apply lim.unique
  intro i;change (μ.map (regularize seed)).map i.restrict=μ.map i.restrict
  rw [Measure.map_map (Finset.measurable_restrict (X:=fun _ : ℝ => S) i) (regularize_meas seed)]
  apply Measure.map_congr
  have all : ∀ᵐ f ∂μ,∀ t:i,regularize seed f t=f t :=
    ae_all_iff.mpr (fun t => regularize_coordinate seed D d bd t)
  exact all.mono (fun f h => funext (fun t => h t))
end A62U12.Path
