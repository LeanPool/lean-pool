/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryModeLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryOccupiedEnvelope
public import Mathlib.Topology.Algebra.Order.Floor

/-! The complementary edge mesh. The floor estimate and rationalization are
adapted from Yuchen Liao's HermiteEdgeIndex at f8bbc66a5d513a59247c13ac9effc37bc0d7af61;
see `docs/airy-line-uniqueness/UPSTREAM-APACHE-2.0.txt`. -/

@[expose] public section

namespace PathLaws
open Filter
open scoped Topology

/-- The floor on the inverse cubic edge mesh recovers its nonnegative coordinate,
as in the complementary-index mesh of Adler–van Moerbeke, Proposition 7.1. -/
theorem complementary_mesh_floor_limit {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => (n : ℝ)^(-(1/3 : ℝ)) *
      (⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊ : ℝ)) atTop (𝓝 z) := by
  -- The floor error is between zero and one mesh width.
  have hh : Tendsto (fun n : ℕ => (n : ℝ)^(-(1/3 : ℝ))) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
        tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => z - (n : ℝ)^(-(1/3 : ℝ))) atTop (𝓝 z) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := z)).sub hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n : ℝ)^(-(1/3 : ℝ)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
    have hf := Nat.lt_floor_add_one (z / (n : ℝ)^(-(1/3 : ℝ)))
    have hf' := (div_lt_iff₀ hp).mp hf
    nlinarith only [hf']
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n : ℝ)^(-(1/3 : ℝ)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
    exact (mul_comm ((n : ℝ)^(-(1/3 : ℝ))) (⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊ : ℝ)).symm ▸
      (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hz hp.le))

/-- Rationalizing the two turning points gives the adjusted coordinate in
Adler–van Moerbeke, Proposition 7.1, for positive ranks. -/
theorem complementary_adjusted_coordinate (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (x : ℝ) :
    (m : ℝ)^((1 : ℝ)/6) *
      (2 * Real.sqrt n + (n : ℝ)^(-(1/6 : ℝ)) * x - 2 * Real.sqrt m) =
    ((m : ℝ)/(n : ℝ))^((1 : ℝ)/6) *
      (x + (((n : ℝ)-(m : ℝ)) * (n : ℝ)^(-(1/3 : ℝ))) *
        (2/(1+Real.sqrt ((m : ℝ)/(n : ℝ))))) := by
  let a := (n : ℝ)
  let b := (m : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr hn
  have hb : 0 < b := Nat.cast_pos.mpr hm
  -- Factor the ratio of the sixth-root spatial scales.
  have hA : a^(-(1/6:ℝ))*b^(1/6:ℝ) = (b/a)^(1/6:ℝ) := by
    rw [Real.div_rpow hb.le ha.le, Real.rpow_neg ha.le, div_eq_mul_inv]
    ring
  have hB : a^(-(1/3:ℝ))*Real.sqrt a = a^(1/6:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha]
    norm_num
  have hR : Real.sqrt (b/a) = Real.sqrt b/Real.sqrt a := Real.sqrt_div hb.le _
  -- Rationalize the difference of square roots.
  have hRoot : 2*Real.sqrt a-2*Real.sqrt b =
      a^(-(1/6:ℝ))*((a-b)*a^(-(1/3:ℝ))*(2/(1+Real.sqrt (b/a)))) := by
    rw [hR, show 1+Real.sqrt b/Real.sqrt a = (Real.sqrt a+Real.sqrt b)/Real.sqrt a by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr ha)]]
    rw [div_div_eq_mul_div]
    have hs : 0 < Real.sqrt a+Real.sqrt b := add_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
    have he : a^(-(1/6:ℝ))*((a-b)*a^(-(1/3:ℝ))*(2*Real.sqrt a/(Real.sqrt a+Real.sqrt b))) =
        ((a-b)*2*(a^(-(1/6:ℝ))*(a^(-(1/3:ℝ))*Real.sqrt a)))/(Real.sqrt a+Real.sqrt b) := by ring
    rw [he, hB, ← Real.rpow_add ha]
    norm_num only [show -(1/6:ℝ)+1/6 = 0 by norm_num, Real.rpow_zero, mul_one]
    apply (eq_div_iff hs.ne').mpr
    nlinarith only [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  change b^(1/6:ℝ)*(2*Real.sqrt a+a^(-(1/6:ℝ))*x-2*Real.sqrt b) = _
  rw [show 2*Real.sqrt a+a^(-(1/6:ℝ))*x-2*Real.sqrt b =
    (2*Real.sqrt a-2*Real.sqrt b)+a^(-(1/6:ℝ))*x by ring,
    hRoot, ← mul_add, ← mul_assoc, mul_comm (b^(1/6:ℝ)), hA]
  rw [add_comm]

/-- The complementary index has signed edge displacement `-z`, by the floor
estimate in Adler–van Moerbeke, Proposition 7.1. -/
theorem complementary_mesh_offset_limit {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => ((n : ℝ) -
      ((n + ⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊ : ℕ) : ℝ)) *
      (n : ℝ)^(-(1/3 : ℝ))) atTop (𝓝 (-z)) := by
  -- The added degree changes the sign of the floor displacement.
  have hf := (complementary_mesh_floor_limit hz).neg
  refine hf.congr' (Eventually.of_forall fun n => ?_)
  simp only [Nat.cast_add]
  ring

/-- A bounded signed edge displacement forces the moving degree-to-rank ratio
to converge to one, as used in Adler–van Moerbeke, Proposition 7.1. -/
theorem complementary_degree_ratio_limit {m : ℕ → ℕ} {z : ℝ}
    (hm : Tendsto (fun n : ℕ => ((n : ℝ) - (m n : ℝ)) *
      (n : ℝ)^(-(1/3 : ℝ))) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  -- Multiplying the edge displacement by the remaining inverse power yields
  -- the difference of the degree ratio from one.
  have hzero : Tendsto (fun n : ℕ => (n : ℝ)^(-(2/3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3 : ℝ))).comp tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hm.mul hzero)
  simp only [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp : (n : ℝ)^(-(1/3 : ℝ)) * (n : ℝ)^(-(2/3 : ℝ)) = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_add hn']
    norm_num [Real.rpow_neg_one]
  rw [mul_assoc, hp]
  field_simp
  ring

/-- The adjusted coordinate tends to `u - z` on the complementary mesh, by
`complementary_adjusted_coordinate` and the floor displacement in
Adler–van Moerbeke, Proposition 7.1. -/
theorem complementary_mesh_coordinate_limit {z u : ℝ} (hz : 0 ≤ z)
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 u)) :
    Tendsto (fun n : ℕ =>
      ((n + ⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊ : ℕ) : ℝ)^((1 : ℝ)/6) *
        (2 * Real.sqrt n + (n : ℝ)^(-(1/6 : ℝ)) * x n -
          2 * Real.sqrt (n + ⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊ : ℕ)))
      atTop (𝓝 (u-z)) := by
  let m : ℕ → ℕ := fun n => n + ⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊
  -- The normalized degree and signed floor displacement have their mesh limits.
  have ho : Tendsto (fun n : ℕ => ((n : ℝ) - (m n : ℝ)) *
      (n : ℝ)^(-(1/3 : ℝ))) atTop (𝓝 (-z)) := complementary_mesh_offset_limit hz
  have hr := complementary_degree_ratio_limit ho
  have hroot : Tendsto (fun n : ℕ => Real.sqrt ((m n : ℝ)/(n : ℝ))) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one] using hr.sqrt
  have hp : Tendsto (fun n : ℕ => ((m n : ℝ)/(n : ℝ))^((1 : ℝ)/6))
      atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hr.rpow_const (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
  have hc : Tendsto (fun n : ℕ => 2/(1+Real.sqrt ((m n : ℝ)/(n : ℝ))))
      atTop (𝓝 1) := by
    convert (tendsto_const_nhds (x := (2 : ℝ))).div (tendsto_const_nhds.add hroot)
      (by norm_num : (1 : ℝ) + 1 ≠ 0) using 1
    norm_num
  -- Rationalization identifies the shifted edge coordinate.
  have ht := hp.mul (hx.add (ho.mul hc))
  simp only [mul_one, one_mul, ← sub_eq_add_neg] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (complementary_adjusted_coordinate n (m n) hn
    (lt_of_lt_of_le hn (Nat.le_add_right _ _)) (x n)).symm

-- The checked reindexing argument from the held occupied-branch candidate.
private theorem tendsto_mode_along_rank {F : ℕ → ℝ → ℝ} {L : ℝ → ℝ}
    (hF : ∀ (w : ℕ → ℝ) (a : ℝ), Tendsto w atTop (𝓝 a) →
      Tendsto (fun n => F n (w n)) atTop (𝓝 (L a)))
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (v : ℕ → ℝ) (a : ℝ)
    (hv : Tendsto v atTop (𝓝 a)) :
    Tendsto (fun n => F (m n) (v n)) atTop (𝓝 (L a)) := by
  classical
  -- Extract a subsequence whose mode indices increase strictly.
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨φ, hφ, hp⟩ := Filter.strictMono_subseq_of_tendsto_atTop (hm.comp hns)
  let p : ℕ → ℕ := fun k => m (ns (φ k))
  let q : ℕ → ℝ := fun k => v (ns (φ k))
  have hp' : StrictMono p := hp
  have hq : Tendsto q atTop (𝓝 a) := hv.comp (hns.comp hφ.tendsto_atTop)
  let w : ℕ → ℝ := fun k => if k ∈ Set.range p then q (Function.invFun p k) else a
  -- Extend by the limit off the image; increasing indices preserve convergence.
  have hw : Tendsto w atTop (𝓝 a) := by
    rw [tendsto_def]
    intro s hs
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hq.eventually_mem hs)
    apply Filter.eventually_atTop.mpr
    refine ⟨p K, ?_⟩
    intro k hk
    by_cases hmem : k ∈ Set.range p
    · obtain ⟨i, rfl⟩ := hmem
      have hi : K ≤ i := hp'.le_iff_le.mp hk
      have hinv : Function.invFun p (p i) = i := Function.leftInverse_invFun hp'.injective i
      simpa only [w, Set.mem_range_self, ↓reduceIte, hinv] using hK i hi
    · simpa only [w, hmem, ↓reduceIte] using mem_of_mem_nhds hs
  -- Apply the mode-indexed limit and restrict it back to the extracted image.
  refine ⟨φ, ?_⟩
  have ht := (hF w a hw).comp hp'.tendsto_atTop
  apply ht.congr'
  filter_upwards with k
  have hi : Function.invFun p (p k) = k := Function.leftInverse_invFun hp'.injective k
  simp only [Function.comp_def, w, Set.mem_range_self, ↓reduceIte, hi, p, q]

/-- The sequential Hermite mode limit when rank and spatial position vary together;
obtained from `tendsto_hermiteMode_airyContour` by the checked reindexing
argument from the held occupied-branch candidate. -/
theorem tendsto_hermiteMode_airyContour_reindexed (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (v : ℕ → ℝ) (u : ℝ)
    (hv : Tendsto v atTop (𝓝 u)) :
    MeasureTheory.Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1+(s : ℂ)*Complex.I))).re) ∧
    Tendsto (fun n : ℕ => (m n : ℝ)^((1 : ℝ)/12) *
      hermiteMode (m n) (2 * Real.sqrt (m n : ℝ) +
        (m n : ℝ)^(-(1 : ℝ)/6) * v n))
      atTop (𝓝 ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
        ((1+(s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1+(s : ℂ)*Complex.I))).re)) := by
  -- The native theorem supplies contour integrability and the fixed-rank moving limit.
  refine ⟨(tendsto_hermiteMode_airyContour v u hv).1, ?_⟩
  apply tendsto_mode_along_rank
    (F := fun n x => (n : ℝ)^((1 : ℝ)/12) * hermiteMode n
      (2 * Real.sqrt (n : ℝ) + (n : ℝ)^(-(1 : ℝ)/6) * x))
    (L := fun x => (2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - (x : ℂ)*(1+(s : ℂ)*Complex.I))).re)
    ?_ m hm v u hv
  intro w x hw
  exact (tendsto_hermiteMode_airyContour w x hw).2

/-- The complementary Hermite mode converges at the rationalized coordinate
`u-z` (Adler–van Moerbeke, Proposition 7.1, `t<s`). -/
theorem tendsto_hermiteMode_complementary_mesh {z u : ℝ} (hz : 0 ≤ z)
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 u)) :
    MeasureTheory.Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - ((u-z : ℝ) : ℂ)*(1+(s : ℂ)*Complex.I))).re) ∧
    Tendsto (fun n : ℕ =>
      let m := n + ⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊
      (m : ℝ)^((1 : ℝ)/12) * hermiteMode m
        (2 * Real.sqrt n + (n : ℝ)^(-(1/6 : ℝ)) * x n))
      atTop (𝓝 ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
        ((1+(s : ℂ)*Complex.I)^3/3 - ((u-z : ℝ) : ℂ)*(1+(s : ℂ)*Complex.I))).re)) := by
  let m : ℕ → ℕ := fun n => n + ⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊
  let v : ℕ → ℝ := fun n => (m n : ℝ)^((1 : ℝ)/6) *
    (2 * Real.sqrt n + (n : ℝ)^(-(1/6 : ℝ)) * x n - 2 * Real.sqrt (m n : ℝ))
  -- The degree diverges and the adjusted coordinate tends to the shifted position.
  have hm : Tendsto m atTop atTop :=
    Filter.tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id
  have hv : Tendsto v atTop (𝓝 (u-z)) := by
    simpa only [v, m] using complementary_mesh_coordinate_limit hz hx
  obtain ⟨hi, ht⟩ := tendsto_hermiteMode_airyContour_reindexed m hm v (u-z) hv
  refine ⟨hi, ht.congr' ?_⟩
  -- Restore the original edge coordinate using the accepted scale identity.
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hmpos : 0 < (m n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hn (Nat.le_add_right n _))
  simpa only [v, neg_div] using congrArg ((m n : ℝ)^((1 : ℝ)/12) * ·)
    (congrArg (hermiteMode (m n))
      (hermite_occupied_coordinate (n : ℝ) (m n : ℝ) (x n) hmpos).symm)

/-- The complementary pair with its positive clock factor converges to the
weighted Airy contour product (Adler–van Moerbeke, Proposition 7.1, `t<s`). -/
theorem tendsto_hermiteMode_complementary_mesh_weighted {z u v d : ℝ} (hz : 0 ≤ z)
    {x y clock : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 u))
    (hy : Tendsto y atTop (𝓝 v)) (hd : Tendsto clock atTop (𝓝 d)) :
    MeasureTheory.Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - ((u-z : ℝ) : ℂ)*(1+(s : ℂ)*Complex.I))).re) ∧
    MeasureTheory.Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - ((v-z : ℝ) : ℂ)*(1+(s : ℂ)*Complex.I))).re) ∧
    Tendsto (fun n : ℕ =>
      let m := n + ⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊
      Real.exp (-clock n * ((n : ℝ)^(-(1/3 : ℝ)) *
          (⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊ : ℝ))) *
        ((n : ℝ)^((1 : ℝ)/12) * hermiteMode m
          (2 * Real.sqrt n + (n : ℝ)^(-(1/6 : ℝ)) * x n)) *
        ((n : ℝ)^((1 : ℝ)/12) * hermiteMode m
          (2 * Real.sqrt n + (n : ℝ)^(-(1/6 : ℝ)) * y n))) atTop
      (𝓝 (Real.exp (-d * z) *
        ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
          ((1+(s : ℂ)*Complex.I)^3/3 - ((u-z : ℝ) : ℂ)*(1+(s : ℂ)*Complex.I))).re) *
        ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
          ((1+(s : ℂ)*Complex.I)^3/3 - ((v-z : ℝ) : ℂ)*(1+(s : ℂ)*Complex.I))).re))) := by
  -- The signed displacement gives the finite clock coordinate.
  have ho := complementary_mesh_offset_limit hz
  have hf := ho.neg
  simp only [neg_neg] at hf
  have hf' : Tendsto (fun n : ℕ => (n : ℝ)^(-(1/3 : ℝ)) *
      (⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊ : ℝ)) atTop (𝓝 z) := by
    refine hf.congr' (Eventually.of_forall fun n => ?_)
    simp only [Nat.cast_add]
    ring
  -- The rank-to-degree ratio transfers each twelfth-root normalization.
  have hr := complementary_degree_ratio_limit ho
  have hp : Tendsto (fun n : ℕ => ((n : ℝ) /
      ((n + ⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊ : ℕ) : ℝ))^((1 : ℝ)/12))
      atTop (𝓝 1) := by
    have hi := hr.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    have hp := hi.rpow_const (p := (1 : ℝ)/12) (Or.inl (by norm_num : (1 : ℝ)⁻¹ ≠ 0))
    simpa only [one_div, inv_div, inv_one, Real.one_rpow] using hp
  have hmode (w : ℕ → ℝ) (a : ℝ) (hw : Tendsto w atTop (𝓝 a)) :
      Tendsto (fun n : ℕ =>
        let m := n + ⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊
        (n : ℝ)^((1 : ℝ)/12) * hermiteMode m
          (2 * Real.sqrt n + (n : ℝ)^(-(1/6 : ℝ)) * w n))
        atTop (𝓝 ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
          ((1+(s : ℂ)*Complex.I)^3/3 - ((a-z : ℝ) : ℂ)*(1+(s : ℂ)*Complex.I))).re)) := by
    have ht := hp.mul (tendsto_hermiteMode_complementary_mesh hz hw).2
    simp only [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hm : 0 < ((n + ⌊z / (n : ℝ)^(-(1/3 : ℝ))⌋₊ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hn (Nat.le_add_right n _))
    rw [Real.div_rpow (Nat.cast_nonneg n) hm.le, ← mul_assoc, div_mul_cancel₀ _
      (Real.rpow_pos_of_pos hm _).ne']
  -- Multiply the transferred modes by the convergent finite clock weight.
  refine ⟨(tendsto_hermiteMode_complementary_mesh hz hx).1,
    (tendsto_hermiteMode_complementary_mesh hz hy).1, ?_⟩
  exact (((Real.continuous_exp.tendsto (-d * z)).comp (hd.neg.mul hf')).mul
    (hmode x u hx)).mul (hmode y v hy)

end PathLaws
