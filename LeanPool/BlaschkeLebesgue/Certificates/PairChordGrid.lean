/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.PairChordCell
public import LeanPool.BlaschkeLebesgue.Certificates.ProjectivePointIntegral

/-! The checked corner sums bound the completion integral over a full parameter rectangle. -/

@[expose] public noncomputable section

open Set MeasureTheory

namespace BlaschkeLebesgue.Certificates.PairChord

open FixedPoint ProjectiveExpressions ParameterChord ProjectivePointIntegral

private theorem interpolated_zeros (p : ℕ) (u v : ℝ) : interpolated p u v zeros = 0 := by
  simp [interpolated,bilinear,blend,zeros,value_zero]

private theorem interpolated_add (p : ℕ) (u v : ℝ) (x y : Corners ℤ) :
    interpolated p u v (x.add y) = interpolated p u v x + interpolated p u v y := by
  simp only [interpolated,bilinear,blend,Corners.add,value_add]
  ring

private theorem sum_lower {p n : ℕ} {u v : ℝ} {f : ℕ → Option (Corners ℤ)} {g : ℕ → ℝ} {out :
    Corners ℤ}
    (h : PairChord.sumRange n f = some out)
    (hg : ∀ i < n, ∀ z, f i = some z → interpolated p u v z ≤ g i) :
    interpolated p u v out ≤ ∑ i ∈ Finset.range n, g i := by
  induction n generalizing out with
  | zero =>
    simp only [PairChord.sumRange, Option.some.injEq] at h
    subst out
    simp [interpolated_zeros]
  | succ n ih =>
    simp only [PairChord.sumRange, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pref,hpref,last,hlast,rfl⟩ := h
    rw [Finset.sum_range_succ, interpolated_add]
    exact add_le_add (ih hpref (fun i hi ↦ hg i (Nat.lt_succ_of_lt hi))) (hg n (Nat.lt_succ_self n)
      last hlast)

theorem cell_sound {p n i j : ℕ} {pr : Prepared} {AS TS : Interval} {masks : Array ℕ}
    {al ah tl th u v : ℝ} {out : Corners ℤ} (cfg : PreparedOK p pr AS TS al ah tl th)
    (hc : cell p n masks pr i j = some out) (hi : i < n) (hj : j < n)
    (haOrder : al ≤ ah) (htOrder : tl ≤ th) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1)
    (ha : 0 ≤ blend u al ah * (1 - blend v tl th))
    (hchi : |Completion.obliquity (blend u al ah * (1 - blend v tl th)) (blend u al ah * blend v tl
      th)|
      < 1) :
    interpolated p u v out ≤ ∫ s in UniformGrid.point n i..UniformGrid.point n (i + 1),
      ∫ t in UniformGrid.point n j..UniformGrid.point n (j + 1),
        Completion.unitSquareDensity (blend u al ah * (1 - blend v tl th)) (blend u al ah * blend v
          tl
          th) s t := by
  unfold cell at hc
  split at hc
  · have hn := Nat.zero_lt_of_lt hi
    rw [UniformGrid.point_eq_midpoint_sub hn i, UniformGrid.point_succ_eq_midpoint_add hn i,
      UniformGrid.point_eq_midpoint_sub hn j, UniformGrid.point_succ_eq_midpoint_add hn j]
    apply lower_sound hc cfg haOrder htOrder hu hv
    · intro s hs
      apply span_contains
      rwa [UniformGrid.point_eq_midpoint_sub hn i, UniformGrid.point_succ_eq_midpoint_add hn i]
    · intro t ht
      apply span_contains
      rwa [UniformGrid.point_eq_midpoint_sub hn j, UniformGrid.point_succ_eq_midpoint_add hn j]
    · exact midpoint_contains p n i
    · exact midpoint_contains p n j
    · exact halfWidth_contains p n
    · exact area_contains p n
    · exact UniformGrid.halfWidth_nonneg n
    · have hs := UniformGrid.cell_subset_unitSquare hi hj
      dsimp only [UniformGrid.cell] at hs
      rwa [UniformGrid.point_eq_midpoint_sub hn i, UniformGrid.point_succ_eq_midpoint_add hn i,
        UniformGrid.point_eq_midpoint_sub hn j, UniformGrid.point_succ_eq_midpoint_add hn j] at hs
    · exact ha
    · exact hchi
  · have eq : zeros = out := Option.some.inj hc
    subst out
    rw [interpolated_zeros]
    apply intervalIntegral.integral_nonneg (UniformGrid.point_mono n (Nat.le_succ i))
    intro s hs
    apply intervalIntegral.integral_nonneg (UniformGrid.point_mono n (Nat.le_succ j))
    intro t ht
    have hst := UniformGrid.cell_subset_unitSquare hi hj (show (s,t) ∈ UniformGrid.cell n i j from
      ⟨hs,ht⟩)
    exact Completion.unitSquareDensity_nonneg_of_obliquity ha hchi hst.1.1 t

theorem check_sound {p n : ℕ} {masks : Array ℕ} {A₀ A₁ T₀ T₁ : Interval} {out : Corners ℤ}
    {al ah tl th u v : ℝ} (hc : check p n masks A₀ A₁ T₀ T₁ = some out) (hn : 0 < n)
    (hal : A₀.Contains p al) (hah : A₁.Contains p ah) (htl : T₀.Contains p tl) (hth : T₁.Contains p
      th)
    (haOrder : al ≤ ah) (htOrder : tl ≤ th) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1)
    (ha0 : 0 ≤ al) (ha1 : ah ≤ 2 / 25) (ht0 : 0 ≤ tl) (ht1 : th ≤ 1) :
    interpolated p u v out ≤ Completion.F (blend u al ah * (1 - blend v tl th)) (blend u al ah *
      blend v
      tl th) := by
  let A := blend u al ah
  let T := blend v tl th
  have a := blend_mem hu haOrder
  have t := blend_mem hv htOrder
  have ha : 0 ≤ A * (1 - T) := mul_nonneg (ha0.trans a.1) (sub_nonneg.mpr (t.2.trans ht1))
  have hb : 0 ≤ A * T := mul_nonneg (ha0.trans a.1) (ht0.trans t.1)
  have hab : A * (1 - T) + A * T ≤ 2 / 25 := by linarith only [show A ≤ 2 / 25 from a.2.trans ha1]
  have hchi := Completion.obliquity_abs_lt_one_of_total_lt_one hb (show A * (1 - T) + A * T<1 by
    linarith)
  obtain ⟨pr,hp,hg⟩ := Option.bind_eq_some_iff.mp hc
  have cfg := prepare_sound hp hal hah htl hth
  let H := fun q : ℝ × ℝ ↦ Completion.unitSquareDensity (A * (1 - T)) (A * T) q.1 q.2
  have hcont : Continuous H := Completion.continuous_unitSquareDensity_of_obliquity hchi
  have hh := sum_lower hg (g := fun i ↦ ∑ j ∈ Finset.range n,
      ∫ s in UniformGrid.point n i..UniformGrid.point n (i + 1),
        ∫ t in UniformGrid.point n j..UniformGrid.point n (j + 1), H (s,t))
    (fun i hi _ hrow ↦ sum_lower hrow (fun j hj _ hval ↦ cell_sound cfg hval hi hj haOrder htOrder
      hu hv ha hchi))
  rw [Completion.F_eq_fixedSquareIntegral ha hb hab]
  exact hh.trans_eq (UniformGrid.integral_unitSquare_eq_sum hcont hn).symm

end BlaschkeLebesgue.Certificates.PairChord
