/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Planar.Approx.Lattice
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Sampling connected planar sets on a square grid

Use the open square of radius one mesh length about each lattice point.
Shared points give nearest-neighbour walks of length at most two because any
intermediate coordinatewise corner shares the same point.
-/

@[expose] public section

namespace FPPFluctuations.Planar

open Set Filter
open scoped Topology

/-- Location of a lattice point in the grid of mesh size `e`. -/
def approxGridPoint (e : ℝ) (z : ℤ × ℤ) : ℝ × ℝ :=
  (e * z.1, e * z.2)

/-- The lattice points whose open grid squares meet a given planar set. -/
def approxSample (e : ℝ) (S : Set (ℝ × ℝ)) : Set (ℤ × ℤ) :=
  {z | (S ∩ Metric.ball (approxGridPoint e z) e).Nonempty}

theorem approxSample_mono {e : ℝ} {S T : Set (ℝ × ℝ)} (h : S ⊆ T) :
    approxSample e S ⊆ approxSample e T := by
  rintro z ⟨x, hx, hz⟩
  exact ⟨x, h hx, hz⟩

/-- Round each coordinate down to its grid index. -/
noncomputable def approxIndex (e : ℝ) (x : ℝ × ℝ) : ℤ × ℤ :=
  (⌊x.1 / e⌋, ⌊x.2 / e⌋)

private theorem round_bound {e : ℝ} (he : 0 < e) (x : ℝ) :
    dist x (e * ⌊x / e⌋) < e := by
  have h₁ := Int.floor_le (x / e)
  have h₂ := Int.lt_floor_add_one (x / e)
  have h₁' := (le_div_iff₀ he).mp h₁
  have h₂' := (div_lt_iff₀ he).mp h₂
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [h₁', h₂', he]

theorem approxIndex_mem_ball {e : ℝ} (he : 0 < e) (x : ℝ × ℝ) :
    x ∈ Metric.ball (approxGridPoint e (approxIndex e x)) e := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨round_bound he x.1, round_bound he x.2⟩

theorem approxIndex_mem_sample {e : ℝ} (he : 0 < e) {S : Set (ℝ × ℝ)}
    {x : ℝ × ℝ} (hx : x ∈ S) : approxIndex e x ∈ approxSample e S :=
  ⟨x, hx, approxIndex_mem_ball he x⟩

private theorem close_indices {e x : ℝ} (he : 0 < e) {a b : ℤ}
    (ha : dist x (e * a) < e) (hb : dist x (e * b) < e) : |a - b| ≤ 1 := by
  have hd := dist_triangle_left (e * a) (e * b) x
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos he] at hd
  have hlt : |(a : ℝ) - (b : ℝ)| < 2 := by
    apply lt_of_mul_lt_mul_left _ he.le
    linarith only [ha, hb, hd]
  have hi : |a - b| < (2 : ℤ) := by exact_mod_cast hlt
  omega

private theorem axis_step {e : ℝ} {S : Set (ℝ × ℝ)} {a b : ℤ × ℤ}
    (ha : a ∈ approxSample e S) (hb : b ∈ approxSample e S)
    (h₁ : |a.1 - b.1| ≤ 1) (h₂ : |a.2 - b.2| ≤ 1) (h : a.1 = b.1 ∨ a.2 = b.2) :
    ApproxWalk (approxSample e S) a b := by
  by_cases hab : a = b
  · subst b
    exact ApproxWalk.refl ha
  have hdiff : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
    by_contra hn
    push Not at hn
    exact hab (Prod.ext hn.1 hn.2)
  apply ApproxWalk.single ha hb
  change |a.1 - b.1| + |a.2 - b.2| = 1
  rcases h with hx | hy
  · have hy := hdiff.resolve_left (not_not_intro hx)
    have hpos := abs_pos.mpr (sub_ne_zero.mpr hy)
    simpa only [hx, sub_self, abs_zero, zero_add] using (show |a.2 - b.2| = 1 by omega)
  · have hx := hdiff.resolve_right (not_not_intro hy)
    have hpos := abs_pos.mpr (sub_ne_zero.mpr hx)
    simpa only [hy, sub_self, abs_zero, add_zero] using (show |a.1 - b.1| = 1 by omega)

private theorem walk_of_shared_point {e : ℝ} (he : 0 < e) {S : Set (ℝ × ℝ)}
    {a b : ℤ × ℤ} {x : ℝ × ℝ} (hx : x ∈ S)
    (ha : x ∈ Metric.ball (approxGridPoint e a) e)
    (hb : x ∈ Metric.ball (approxGridPoint e b) e) : ApproxWalk (approxSample e S) a b := by
  have coord {z : ℤ × ℤ} (hz : x ∈ Metric.ball (approxGridPoint e z) e) :
      dist x.1 (e * z.1) < e ∧ dist x.2 (e * z.2) < e :=
    max_lt_iff.mp (Metric.mem_ball.mp hz)
  let m := (b.1, a.2)
  have hm : m ∈ approxSample e S := ⟨x, hx,
    Metric.mem_ball.mpr (max_lt_iff.mpr ⟨(coord hb).1, (coord ha).2⟩)⟩
  have h₁ := close_indices he (coord ha).1 (coord hb).1
  have h₂ := close_indices he (coord ha).2 (coord hb).2
  exact (axis_step ⟨x, hx, ha⟩ hm h₁ (by simp [m]) (Or.inr rfl)).trans
    (axis_step hm ⟨x, hx, hb⟩ (by simp [m]) h₂ (Or.inl rfl))

/-- The open squares meeting a preconnected set form a nearest-neighbour connected set. -/
theorem approxSample_connected {e : ℝ} (he : 0 < e) {S : Set (ℝ × ℝ)}
    (hS : IsPreconnected S) : LatConnected (approxSample e S) := by
  classical
  intro a ha b hb
  by_contra hab
  let W (z : ℤ × ℤ) := ApproxWalk (approxSample e S) a z
  let U := ⋃ z : {z // z ∈ approxSample e S ∧ W z}, Metric.ball (approxGridPoint e z.val) e
  let V := ⋃ z : {z // z ∈ approxSample e S ∧ ¬ W z}, Metric.ball (approxGridPoint e z.val) e
  have hcover : S ⊆ U ∪ V := by
    intro x hx
    let z := approxIndex e x
    have hz : z ∈ approxSample e S := approxIndex_mem_sample he hx
    by_cases hw : W z
    · exact Or.inl (mem_iUnion.mpr ⟨⟨z, hz, hw⟩, approxIndex_mem_ball he x⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨z, hz, hw⟩, approxIndex_mem_ball he x⟩)
  obtain ⟨u, huS, hua⟩ := ha
  obtain ⟨v, hvS, hvb⟩ := hb
  have hU : (S ∩ U).Nonempty :=
    ⟨u, huS, mem_iUnion.mpr ⟨⟨a, ⟨u, huS, hua⟩, ApproxWalk.refl ⟨u, huS, hua⟩⟩, hua⟩⟩
  have hV : (S ∩ V).Nonempty :=
    ⟨v, hvS, mem_iUnion.mpr ⟨⟨b, ⟨v, hvS, hvb⟩, hab⟩, hvb⟩⟩
  obtain ⟨x, hxS, hxU, hxV⟩ :=
    hS U V (isOpen_iUnion fun _ => Metric.isOpen_ball) (isOpen_iUnion fun _ => Metric.isOpen_ball)
      hcover hU hV
  obtain ⟨a', ha'⟩ := mem_iUnion.mp hxU
  obtain ⟨b', hb'⟩ := mem_iUnion.mp hxV
  exact b'.property.2 (a'.property.2.trans (walk_of_shared_point he hxS ha' hb'))

/-- Disjoint compact sets have disjoint samples for all sufficiently small positive meshes. -/
theorem approxSample_eventually_disjoint {S T : Set (ℝ × ℝ)}
    (hS : IsCompact S) (hT : IsCompact T) (hST : Disjoint S T) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), Disjoint (approxSample e S) (approxSample e T) := by
  obtain ⟨d, hd, hdist⟩ := Metric.exists_pos_forall_lt_edist hS hT.isClosed hST
  have hd' : (0 : ℝ) < d / 2 := by positivity
  filter_upwards [(eventually_lt_nhds hd').filter_mono nhdsWithin_le_nhds] with e he
  refine disjoint_left.mpr fun z ⟨x, hxS, hxz⟩ ⟨y, hyT, hyz⟩ => ?_
  have hxy : (d : ℝ) < dist x y := by
    have h := hdist x hxS y hyT
    rw [edist_dist] at h
    exact ENNReal.toReal_lt_of_lt_ofReal h
  have h := dist_triangle_right x y (approxGridPoint e z)
  have hx := Metric.mem_ball.mp hxz
  have hy := Metric.mem_ball.mp hyz
  linarith only [h, hx, hy, hxy, he]

/-- Box radius, with a one-cell margin for points of norm at most `M`. -/
noncomputable def approxBoxRadius (e M : ℝ) : ℤ := ⌈M / e⌉ + 1

private theorem gridPoint_norm (e : ℝ) (he : 0 < e) (z : ℤ × ℤ) :
    ‖approxGridPoint e z‖ = e * max (|z.1| : ℝ) (|z.2| : ℝ) := by
  simp only [approxGridPoint, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_pos he,
    mul_max_of_nonneg _ _ he.le]

theorem approxSample_subset_inner {e M : ℝ} (he : 0 < e) {S : Set (ℝ × ℝ)}
    (hS : ∀ x ∈ S, ‖x‖ ≤ M) : approxSample e S ⊆ LatBox (approxBoxRadius e M - 1) := by
  rintro z ⟨x, hx, hz⟩
  have h := norm_le_insert' (approxGridPoint e z) x
  rw [← dist_eq_norm, dist_comm (approxGridPoint e z) x, gridPoint_norm e he] at h
  have hceil := (div_le_iff₀ he).mp (Int.le_ceil (M / e))
  have hm := hS x hx
  have hz' := Metric.mem_ball.mp hz
  have hcast : max (|z.1| : ℝ) (|z.2| : ℝ) < (↑(⌈M / e⌉ : ℤ) : ℝ) + 1 := by
    apply lt_of_mul_lt_mul_left _ he.le
    linarith only [h, hceil, hm, hz']
  rw [max_lt_iff] at hcast
  change |z.1| ≤ ⌈M / e⌉ + 1 - 1 ∧ |z.2| ≤ ⌈M / e⌉ + 1 - 1
  have h₁ : |z.1| < ⌈M / e⌉ + 1 := by exact_mod_cast hcast.1
  have h₂ : |z.2| < ⌈M / e⌉ + 1 := by exact_mod_cast hcast.2
  omega

theorem approxIndex_not_mem_box {e M : ℝ} (he : 0 < e) (he1 : e < 1) {x : ℝ × ℝ}
    (hx : M + 3 ≤ ‖x‖) : approxIndex e x ∉ LatBox (approxBoxRadius e M) := by
  intro hz
  let z := approxIndex e x
  change |z.1| ≤ ⌈M / e⌉ + 1 ∧ |z.2| ≤ ⌈M / e⌉ + 1 at hz
  have hceil := (lt_div_iff₀ he).mp (show (↑(⌈M / e⌉ : ℤ) : ℝ) - 1 < M / e by
    linarith only [Int.ceil_lt_add_one (M / e)])
  have hmax : max (|z.1| : ℝ) (|z.2| : ℝ) ≤ (↑(⌈M / e⌉ : ℤ) : ℝ) + 1 := by
    exact max_le (by exact_mod_cast hz.1) (by exact_mod_cast hz.2)
  have hgrid : ‖approxGridPoint e z‖ < M + 2 * e := by
    rw [gridPoint_norm e he]
    have hmul := mul_le_mul_of_nonneg_left hmax he.le
    linarith only [hmul, hceil]
  have hdist := Metric.mem_ball.mp (approxIndex_mem_ball he x)
  have h := norm_le_insert' x (approxGridPoint e z)
  change dist x (approxGridPoint e z) < e at hdist
  rw [← dist_eq_norm] at h
  linarith only [h, hgrid, hdist, hx, he1]

end FPPFluctuations.Planar
