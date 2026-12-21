/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanPool.LiYau.ContinuousDiagonal
public import LeanPool.LiYau.Form.HeatTaylor

/-! # Strict positivity by time continuation and connectedness -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet.EvaluationRows
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} [μ.IsOpenPosMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} (P : EvaluationRows h)
  {s t r : ℝ} {x y z : X}
variable (nz : ∀ t > 0, ∀ x, P.row t x ≠ 0)
include nz

theorem zero_earlier (hs : 0 < s) (j : s ≤ t) (e : P.kernel t x y = 0) :
    P.kernel s x y = 0 := by
  rcases j.eq_or_lt with rfl|l
  · exact e
  apply le_antisymm _ (P.nonneg hs _ _)
  by_contra! a
  have q := P.propagate hs (sub_pos.mpr l) a (P.diagonal nz (sub_pos.mpr l) y)
  rw [add_sub_cancel,e] at q
  exact lt_irrefl _ q

omit nz in
theorem zero_later (nz : ∀ t > 0, ∀ x, P.row t x ≠ 0)
    (ht : 0 < t) (e : P.kernel t x y = 0) :
    P.kernel (101/100*t) x y = 0 := by
  let a := t/4
  let b := 49/100*t
  let c := 51/100*t
  have ha : 0 < a := by unfold a;positivity
  have hb : 0 < b := by unfold b;positivity
  have hc : b < c := by unfold b c;linarith
  have j (s : ℝ) (hs : 0 < s) :
      inner ℝ (h.heat s (P.row a x)) (P.row a y) = P.kernel (a+s+a) x y := by
    rw [P.add (add_pos ha hs) ha,P.evolution ha hs]
  rw [show 101/100*t = a+c+a by unfold a c;ring,← j c (hb.trans hc)]
  apply h.heat_pair_zero hb hc
  · rw [div_mul_eq_mul_div,div_lt_iff₀ hb,one_mul]
    have l := mul_lt_mul_of_pos_right (show 2*exp 1 < 6 by linarith [Real.exp_one_lt_three])
      (sub_pos.mpr hc)
    unfold c b at *
    linarith
  filter_upwards [Ioo_mem_nhds hb (by unfold b;linarith : b < t/2)] with s hs
  rw [j s hs.1]
  apply P.zero_earlier nz (by linarith [hs.1]) _ e
  unfold a
  linarith [hs.2]

theorem zero_all (ht : 0 < t) (e : P.kernel t x y = 0) (hs : 0 < s) :
    P.kernel s x y = 0 := by
  have a (n : ℕ) : P.kernel ((101/100)^n*t) x y = 0 := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact P.zero_later nz (by positivity) ih
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (s/t) (by norm_num : (1:ℝ) < 101/100)
  exact P.zero_earlier nz hs ((div_lt_iff₀ ht).mp hn).le (a n)

theorem positive [GeodesicSpace X] (ht : 0 < t) (x y : X) : 0 < P.kernel t x y := by
  let S := {z | 0 < P.kernel t x z}
  have o : IsOpen S := isOpen_lt continuous_const
    ((P.spatial ht).comp (continuous_const.prodMk continuous_id))
  have k : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have a : P.kernel t x z = 0 := le_antisymm (not_lt.mp hz) (P.nonneg ht _ _)
    have l : Continuous (fun w => P.kernel t w z) :=
      (P.spatial ht).comp (continuous_id.prodMk continuous_const)
    filter_upwards [l.continuousAt.eventually (lt_mem_nhds (P.diagonal nz ht z))] with w hw
    intro i
    exact (P.propagate ht ht (show 0 < P.kernel t x w from i) hw).ne'
      (P.zero_all nz ht a (add_pos ht ht))
  obtain ⟨γ,j,l,b⟩ := GeodesicSpace.exists_curve x y
  have c : Continuous γ :=
    (LipschitzWith.of_dist_le_mul (K:=⟨dist x y,dist_nonneg⟩)
      (fun a r => by rw [Real.dist_eq];exact b a r)).continuous
  have r : IsClopen (γ ⁻¹' S) := ⟨isOpen_compl_iff.mp (k.preimage c),o.preimage c⟩
  have u := r.eq_univ ⟨0,show γ 0 ∈ S by rw [j];exact P.diagonal nz ht x⟩
  have v : γ 1 ∈ S := show (1:ℝ) ∈ γ ⁻¹' S by rw [u]; trivial
  rwa [l] at v

theorem isKernel [GeodesicSpace X] : h.Kernel P.kernel :=
  ⟨fun _ ht => P.positive nz ht,fun t _ => P.symm t,fun _ ht => P.spatial ht,
    fun _ hs _ ht => P.ck hs ht,fun _ ht => P.represents ht⟩

end
end LiYau.FormData.IsDirichlet.EvaluationRows

namespace LiYau.FormData.IsDirichlet.ContinuousRows
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} [μ.IsOpenPosMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} (P : ContinuousRows h)
  {s t r : ℝ} {x y z : X}
variable [BorelSpace X] [ProperSpace X] [IsLocallyFiniteMeasure μ]

theorem zero_earlier (hs : 0 < s) (j : s ≤ t) (e : P.kernel t x y = 0) :
    P.kernel s x y = 0 :=
  P.evaluation.zero_earlier (fun _ ht => P.row_ne ht) hs j e

theorem zero_later (ht : 0 < t) (e : P.kernel t x y = 0) :
    P.kernel (101/100*t) x y = 0 :=
  P.evaluation.zero_later (fun _ ht => P.row_ne ht) ht e

theorem zero_all (ht : 0 < t) (e : P.kernel t x y = 0) (hs : 0 < s) :
    P.kernel s x y = 0 :=
  P.evaluation.zero_all (fun _ ht => P.row_ne ht) ht e hs

theorem positive [GeodesicSpace X] (ht : 0 < t) (x y : X) : 0 < P.kernel t x y :=
  P.evaluation.positive (fun _ ht => P.row_ne ht) ht x y

theorem isKernel [GeodesicSpace X] : h.Kernel P.kernel :=
  P.evaluation.isKernel (fun _ ht => P.row_ne ht)

end
end LiYau.FormData.IsDirichlet.ContinuousRows
