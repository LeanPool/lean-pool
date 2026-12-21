/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GoodTimes

/-! # A canonical version using any earlier good time -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [SecondCountableTopology X]
  [BorelSpace X] (h : D.IsDirichlet)
variable [SigmaFinite μ]
variable
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
open scoped ENNReal
variable {I : Set ℝ}
namespace GoodTimes
variable (G : GoodTimes μ p I v S)
include G

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] [SigmaFinite μ] in
theorem earlier (hi : IsOpen I) (ht : t ∈ I) : ∃ a ∈ S, a < t := by
  have E : ∀ᶠ a in 𝓝[<] t, a ∈ I := mem_nhdsWithin_of_mem_nhds (hi.mem_nhds ht)
  obtain ⟨x,i,j⟩ := (E.and self_mem_nhdsWithin).exists
  obtain ⟨a,⟨k,l⟩,e⟩ := (Measure.dense_of_ae G.full).inter_open_nonempty
    (I ∩ Iio t) (hi.inter isOpen_Iio) ⟨x,i,j⟩
  exact ⟨a,e k,l⟩

open scoped Classical in
/-- The semigroup representative constructed from an earlier good time on the interval. -/
def version (G : GoodTimes μ p I v S) (hi : IsOpen I) (t : ℝ) (x : X) :=
  if ht : t ∈ I then
    let a := (G.earlier hi ht).choose
    ∫ y, p (t-a) x y * v a y ∂μ
  else 0

include K

omit [SecondCountableTopology X] [BorelSpace X] [SigmaFinite μ] in
theorem propagate_pair (ha : a ∈ S) (ht : t ∈ I) (at' : a < t) (x : X) :
    propagate μ p (t-a) (fun y => ENNReal.ofReal (v a y)) x =
      ENNReal.ofReal (∫ y, p (t-a) x y * v a y ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (G.moment a ha t ht at' x)
    ((G.slice a ha).2.mono fun y hy => mul_nonneg (K.pos _ (sub_pos.mpr at') _ _).le hy.le)]
  exact lintegral_congr fun y => (ENNReal.ofReal_mul (K.pos _ (sub_pos.mpr at') x y).le).symm

theorem propagate_shift (ha : a ∈ S) (hb : b ∈ S) (ab : a < b) (bt : b < t) (x : X) :
    propagate μ p (t-a) (fun y => ENNReal.ofReal (v a y)) x =
      propagate μ p (t-b) (fun y => ENNReal.ofReal (v b y)) x := by
  rw [show t-a = t-b+(b-a) by ring,K.propagate_add h (sub_pos.mpr bt)
    (sub_pos.mpr ab) (G.slice a ha).1.ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [G.evolve _ ha _ hb ab] with y hy
  rw [hy]

theorem version_propagate (hi : IsOpen I) (ha : a ∈ S) (ht : t ∈ I) (at' : a < t) (x : X) :
    ENNReal.ofReal (G.version hi t x) =
      propagate μ p (t-a) (fun y => ENNReal.ofReal (v a y)) x := by
  rw [version,dite_eq_left ht]
  obtain ⟨i,j⟩ := (G.earlier hi ht).choose_spec
  rw [← G.propagate_pair h K i ht j x]
  rcases lt_trichotomy (G.earlier hi ht).choose a with l|l|l
  · exact G.propagate_shift h K i ha l at' x
  · rw [l]
  · exact (G.propagate_shift h K ha i l j x).symm

omit [SecondCountableTopology X] [BorelSpace X] [SigmaFinite μ] in
theorem version_pos [μ.IsOpenPosMeasure] (hi : IsOpen I) (ht : t ∈ I) (x : X) :
    0 < G.version hi t x := by
  rw [version,dite_eq_left ht]
  let a := (G.earlier hi ht).choose
  obtain ⟨i,j⟩ := (G.earlier hi ht).choose_spec
  have E : ∀ᵐ y ∂μ, 0 < p (t-a) x y * v a y :=
    (G.slice a i).2.mono fun y hy => mul_pos (K.pos _ (sub_pos.mpr j) x y) hy
  have n := E.mono fun _ hy => hy.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae n) fun z => ?_
  have eq := (integral_eq_zero_iff_of_nonneg_ae n (G.moment _ i _ ht j x)).mp z.symm
  obtain ⟨y,_,hy,hy'⟩ := (Measure.dense_of_ae (E.and eq)).inter_open_nonempty
    univ isOpen_univ ⟨x,mem_univ _⟩
  exact hy.ne' hy'

variable [μ.IsOpenPosMeasure]

theorem version_eq (hi : IsOpen I) (ha : a ∈ S) (ht : t ∈ I) (at' : a < t) (x : X) :
    G.version hi t x = ∫ y, p (t-a) x y * v a y ∂μ := by
  have E := congrArg ENNReal.toReal ((G.version_propagate h K hi ha ht at' x).trans
    (G.propagate_pair h K ha ht at' x))
  rw [ENNReal.toReal_ofReal (G.version_pos h K hi ht x).le,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae ((G.slice a ha).2.mono fun y hy =>
      mul_nonneg (K.pos _ (sub_pos.mpr at') _ _).le hy.le))] at E
  exact E

theorem version_agrees (hi : IsOpen I) :
    ∀ᵐ t ∂volume, t ∈ I → v t =ᵐ[μ] G.version hi t := by
  filter_upwards [G.full] with t H ht
  obtain ⟨a,i,j⟩ := G.earlier hi ht
  filter_upwards [G.evolve _ i _ (H ht) j,(G.slice t (H ht)).2] with x hx hy
  have E := congrArg ENNReal.toReal ((G.version_propagate h K hi i ht j x).trans hx)
  rwa [ENNReal.toReal_ofReal (G.version_pos h K hi ht x).le,ENNReal.toReal_ofReal hy.le,
    eq_comm] at E

theorem version_measurable (hi : IsOpen I) (ht : t ∈ I) :
    Measurable (G.version hi t) := by
  obtain ⟨a,i,j⟩ := G.earlier hi ht
  have E : G.version hi t = fun x =>
      (propagate μ p (t-a) (fun y => ENNReal.ofReal (v a y)) x).toReal := by
    ext x
    rw [← G.version_propagate h K hi i ht j,ENNReal.toReal_ofReal (G.version_pos h K hi ht x).le]
  rw [E]
  exact (K.propagate_measurable h (sub_pos.mpr j) (G.slice a i).1.ennreal_ofReal).ennreal_toReal

theorem version_evolves (hi : IsOpen I) (hs : s ∈ I) (ht : t ∈ I) (st : s < t) (x : X) :
    Integrable (fun y => p (t-s) x y * G.version hi s y) μ ∧
    G.version hi t x = ∫ y, p (t-s) x y * G.version hi s y ∂μ := by
  obtain ⟨a,i,j⟩ := G.earlier hi hs
  have E : ENNReal.ofReal (G.version hi t x) =
      ∫⁻ y, ENNReal.ofReal (p (t-s) x y * G.version hi s y) ∂μ := by
    rw [G.version_propagate h K hi i ht (j.trans st),show t-a = t-s+(s-a) by ring,
      K.propagate_add h (sub_pos.mpr st) (sub_pos.mpr j) (G.slice a i).1.ennreal_ofReal]
    apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_mul (K.pos _ (sub_pos.mpr st) x y).le,
      G.version_propagate h K hi i hs j]
  have n : ∀ᵐ y ∂μ, 0 ≤ p (t-s) x y * G.version hi s y :=
    Eventually.of_forall fun y => mul_nonneg (K.pos _ (sub_pos.mpr st) x y).le
      (G.version_pos h K hi hs y).le
  have l : Integrable (fun y => p (t-s) x y * G.version hi s y) μ :=
    ⟨(K.mem (sub_pos.mpr st) x).aestronglyMeasurable.mul
      (G.version_measurable h K hi hs).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal n).mpr (E.symm.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal l n] at E
  exact ⟨l,by simpa only [ENNReal.toReal_ofReal (G.version_pos h K hi ht x).le,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae n)] using congrArg ENNReal.toReal E⟩
end GoodTimes
end Kernel
end
end LiYau.FormData.IsDirichlet
