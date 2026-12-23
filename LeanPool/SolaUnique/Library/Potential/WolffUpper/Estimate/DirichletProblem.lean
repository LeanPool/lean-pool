/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import LeanPool.SolaUnique.Library.Common.Potential.PenaltyOperator

/-!
# The homogeneous Dirichlet problem

Browder–Minty gives the zero-trace correction used in the annular replacement.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section DirichletSolvability

open _root_.PLaplace.Positive
open scoped ENNReal NNReal

theorem WU2_young_split {p a y M : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hy : 0 ≤ y) (hM : 0 < M) :
    a ^ (p - 1) * y ≤ a ^ p / M + M ^ (p - 1) * y ^ p := by
  have hp0 : 0 ≤ p - 1 := by linarith
  have hsplit : ∀ z : ℝ, 0 ≤ z → z ^ p = z ^ (p - 1) * z := fun z hz => by
    rw [← Real.rpow_add_one' hz (by linarith), sub_add_cancel]
  rcases le_or_gt y (a / M) with h | h
  · have h1 : a ^ (p - 1) * y ≤ a ^ (p - 1) * (a / M) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha _)
    have h2 : a ^ (p - 1) * (a / M) = a ^ p / M := by
      rw [hsplit a ha]
      ring
    have h3 : 0 ≤ M ^ (p - 1) * y ^ p :=
      mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hy _)
    linarith
  · have hay : a ≤ M * y := by
      have := (div_lt_iff₀ hM).1 h
      linarith
    have h1 : a ^ (p - 1) ≤ (M * y) ^ (p - 1) := Real.rpow_le_rpow ha hay hp0
    have h2 : (M * y) ^ (p - 1) * y = M ^ (p - 1) * y ^ p := by
      rw [Real.mul_rpow hM.le hy, hsplit y hy]
      ring
    have h3 : a ^ (p - 1) * y ≤ (M * y) ^ (p - 1) * y := mul_le_mul_of_nonneg_right h1 hy
    have h4 : 0 ≤ a ^ p / M := div_nonneg (Real.rpow_nonneg ha _) hM.le
    linarith

theorem WU2_exists_dirichlet_operator {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) {ν Λ : ℝ} (hΛ : 0 ≤ Λ)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn B p ν Λ b)
    {F0 : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))) :
    ∃ A : zeroTraceSubspace B p → StrongDual ℝ (zeroTraceSubspace B p),
      ∀ w z : zeroTraceSubspace B p, A w z =
        ∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x)) := by
  have hq : MemLp (fun _ : Fin n → ℝ => (0 : ℝ)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (B : Set (Fin n → ℝ))) := MemLp.zero
  choose A hA using fun w : zeroTraceSubspace B p => PLaplace.exists_flux_functional hp1
    (PLaplace.memLp_shiftFlux hp1 hΛ hb hF0 (w : SobolevSpace B p)) hq
  refine ⟨A, fun w z => ?_⟩
  rw [hA]
  simp

theorem WU2_dirichlet_monotone {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) {ν Λ : ℝ} (hΛ : 0 ≤ Λ)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn B p ν Λ b)
    (hmono : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x η) (ξ - η))
    {F0 : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    {A : zeroTraceSubspace B p → StrongDual ℝ (zeroTraceSubspace B p)}
    (hA : ∀ w z : zeroTraceSubspace B p, A w z =
        ∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x)))
    (u v : zeroTraceSubspace B p) : 0 ≤ (A u - A v) (u - v) := by
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have i1 : ∀ w : zeroTraceSubspace B p, Integrable (fun x => dot (b x (F0 x +
      (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
      ((EuclideanSpace.equiv (Fin n) ℝ) (((u - v : zeroTraceSubspace B p) :
        SobolevSpace B p).grad x))) (volume.restrict (B : Set (Fin n → ℝ))) := fun w =>
    PLaplace.integrable_dot (PLaplace.memLp_shiftFlux hp1 hΛ hb hF0 (w : SobolevSpace B p))
      (PLaplace.memLp_gradField _)
  rw [sub_apply, hA u (u - v), hA v (u - v), ← integral_sub (i1 u) (i1 v)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hmono, PLaplace.gradField_sub u v] with x hx hxd
  simp only [Pi.zero_apply]
  rw [hxd, ← PLaplace.dot_sub_left]
  have e2 : (EuclideanSpace.equiv (Fin n) ℝ) ((u : SobolevSpace B p).grad x) -
      (EuclideanSpace.equiv (Fin n) ℝ) ((v : SobolevSpace B p).grad x) =
      (F0 x + (EuclideanSpace.equiv (Fin n) ℝ) ((u : SobolevSpace B p).grad x)) -
        (F0 x + (EuclideanSpace.equiv (Fin n) ℝ) ((v : SobolevSpace B p).grad x)) := by abel
  rw [e2]
  exact hx _ _

theorem WU2_dirichlet_lower {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 ≤ Λ)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn B p ν Λ b)
    {F0 : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    {A : zeroTraceSubspace B p → StrongDual ℝ (zeroTraceSubspace B p)}
    (hA : ∀ w z : zeroTraceSubspace B p, A w z =
        ∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x)))
    (u : zeroTraceSubspace B p) :
    ν / (2 * 2 ^ p) * ‖(u : SobolevSpace B p).grad‖ ^ p -
        (ν / 2 + (Λ + 1) * (2 * (Λ + 1) / ν) ^ (p - 1)) *
          ∫ x in (B : Set (Fin n → ℝ)), len (F0 x) ^ p ≤ A u u := by
  have hp0 : 0 < p := by linarith
  have hpq : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  obtain ⟨-, -, hbs⟩ := id hb
  set D : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun x => (EuclideanSpace.equiv (Fin n) ℝ) ((u : SobolevSpace B p).grad x) with hD
  have hlenp : ∀ {G : (Fin n → ℝ) → (Fin n → ℝ)},
      MemLp G (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) →
      Integrable (fun x => len (G x) ^ p) (volume.restrict (B : Set (Fin n → ℝ))) := by
    intro G hG
    have h1 := (PLaplace.memLp_len hG).integrable_norm_rpow hpq ENNReal.ofReal_ne_top
    refine h1.congr (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (PLaplace.len_nonneg _)]
  rw [hA u u]
  have hflux : (ν / (2 * 2 ^ p)) * (∫ x in (B : Set (Fin n → ℝ)), len (D x) ^ p) -
      (ν / 2 + (Λ + 1) * (2 * (Λ + 1) / ν) ^ (p - 1)) *
        (∫ x in (B : Set (Fin n → ℝ)), len (F0 x) ^ p) ≤
      ∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x + D x)) (D x) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hlenp (PLaplace.memLp_gradField _)).const_mul _) ((hlenp hF0).const_mul _)]
    refine integral_mono_ae (((hlenp (PLaplace.memLp_gradField _)).const_mul _).sub
      ((hlenp hF0).const_mul _)) (PLaplace.integrable_dot (PLaplace.memLp_shiftFlux hp1 hΛ hb hF0 _)
        (PLaplace.memLp_gradField _)) ?_
    filter_upwards [hbs] with x hx
    have h := PLaplace.coercive_pointwise hp1 hν hΛ (F := F0 x) (hx (F0 x + D x)).1 (hx (F0 x +
        D x)).2
    rw [add_sub_cancel_left] at h
    exact h
  rw [← PLaplace.integral_len_rpow (u : SobolevSpace B p)]
  exact hflux

theorem WU2_continuous_flux_integral {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp1 : 1 < p) {ν Λ : ℝ} (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b) {F0 Du Dv Dz : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (mDu : MemLp Du (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (mDv : MemLp Dv (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (mDz : MemLp Dz (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))) :
    Continuous fun t : ℝ =>
      ∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x + (Du x + t • Dv x))) (Dz x) := by
  obtain ⟨-, ⟨hbm, hbc⟩, hbs⟩ := hb
  refine continuous_iff_continuousAt.2 fun t0 => ?_
  set T : ℝ := |t0| + 1 with hT
  set Ψ : (Fin n → ℝ) → ℝ := fun x => len (F0 x) + len (Du x) + T * len (Dv x) with hΨ
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x =>
    add_nonneg (add_nonneg (PLaplace.len_nonneg _) (PLaplace.len_nonneg _))
      (mul_nonneg (by positivity) (PLaplace.len_nonneg _))
  have hΨm : MemLp Ψ (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) :=
    ((PLaplace.memLp_len hF0).add (PLaplace.memLp_len mDu)).add ((PLaplace.memLp_len
        mDv).const_mul T)
  have hΨq : MemLp (fun x => Ψ x ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (B : Set (Fin n → ℝ))) := by
    have h := hΨm.norm_rpow_div (ENNReal.ofReal (p - 1))
    rw [(ENNReal.ofReal_div_of_pos (by linarith)).symm, ENNReal.toReal_ofReal (by linarith)] at h
    exact h.ae_eq (ae_of_all _ fun x => by simp only [Real.norm_of_nonneg (hΨ0 x)])
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hbound : Integrable (fun x => ((n : ℝ) * Λ * Ψ x ^ (p - 1)) * ‖Dz x‖)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    memLp_one_iff_integrable.1 (MemLp.of_bilin (fun a d : ℝ => a * d) 1
      (hΨq.const_mul ((n : ℝ) * Λ)) mDz.norm continuous_mul
      (ae_of_all _ fun x => by rw [nnNorm_mul, one_mul]))
  refine continuousAt_of_dominated (F := fun t x => dot (b x (F0 x + (Du x + t • Dv x))) (Dz x))
    (bound := fun x => ((n : ℝ) * Λ * Ψ x ^ (p - 1)) * ‖Dz x‖) ?_ ?_ hbound ?_
  · exact Eventually.of_forall fun t => PLaplace.continuous_dot.comp_aestronglyMeasurable
      ((PLaplace.aestronglyMeasurable_flux_of_aeContinuous hbm hbc (hF0.aestronglyMeasurable.add
        (mDu.aestronglyMeasurable.add (mDv.aestronglyMeasurable.const_smul t)))).prodMk
        mDz.aestronglyMeasurable)
  · filter_upwards [Metric.ball_mem_nhds t0 one_pos] with t ht
    filter_upwards [hbs] with x hx
    have htT : |t| ≤ T := by
      have h1 : |t - t0| < 1 := by
        rw [← Real.dist_eq]
        exact ht
      have h2 := abs_sub_abs_le_abs_sub t t0
      rw [hT]
      linarith
    have hlen : len (F0 x + (Du x + t • Dv x)) ≤ Ψ x := by
      calc len (F0 x + (Du x + t • Dv x)) ≤ len (F0 x) + len (Du x + t • Dv x) :=
            PLaplace.len_add_le _ _
        _ ≤ len (F0 x) + (len (Du x) + len (t • Dv x)) := by
            gcongr
            exact PLaplace.len_add_le _ _
        _ = len (F0 x) + len (Du x) + |t| * len (Dv x) := by rw [PLaplace.len_smul]; ring
        _ ≤ Ψ x := by
            change _ ≤ len (F0 x) + len (Du x) + T * len (Dv x)
            have := mul_le_mul_of_nonneg_right htT (PLaplace.len_nonneg (Dv x))
            linarith
    have hb1 : ‖b x (F0 x + (Du x + t • Dv x))‖ ≤ Λ * Ψ x ^ (p - 1) :=
      (PLaplace.norm_le_len _).trans ((hx _).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (PLaplace.len_nonneg _) hlen (by linarith)) hΛ))
    calc ‖dot (b x (F0 x + (Du x + t • Dv x))) (Dz x)‖
        ≤ (n : ℝ) * ‖b x (F0 x + (Du x + t • Dv x))‖ * ‖Dz x‖ := PLaplace.norm_dot_le _ _
      _ ≤ (n : ℝ) * (Λ * Ψ x ^ (p - 1)) * ‖Dz x‖ := by gcongr
      _ = ((n : ℝ) * Λ * Ψ x ^ (p - 1)) * ‖Dz x‖ := by ring
  · filter_upwards [hbc] with x hx
    exact (PLaplace.continuous_dot.comp ((hx.comp (continuous_const.add (continuous_const.add
      (continuous_id.smul continuous_const)))).prodMk continuous_const)).continuousAt

theorem WU2_dirichlet_hemicontinuous {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) {ν Λ : ℝ} (hΛ : 0 ≤ Λ)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn B p ν Λ b)
    {F0 : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    {A : zeroTraceSubspace B p → StrongDual ℝ (zeroTraceSubspace B p)}
    (hA : ∀ w z : zeroTraceSubspace B p, A w z =
        ∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x)))
    (u v z : zeroTraceSubspace B p) : Continuous fun t : ℝ => A (u + t • v) z := by
  have key : (fun t : ℝ => A (u + t • v) z) = fun t =>
      ∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
          ((EuclideanSpace.equiv (Fin n) ℝ) ((u : SobolevSpace B p).grad x) +
            t • (EuclideanSpace.equiv (Fin n) ℝ) ((v : SobolevSpace B p).grad x))))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x)) := by
    funext t
    rw [hA]
    refine integral_congr_ae ?_
    filter_upwards [PLaplace.gradField_add_smul u v t] with x hx
    rw [hx]
  rw [key]
  exact WU2_continuous_flux_integral hp1 hΛ hb hF0
    (PLaplace.memLp_gradField (u : SobolevSpace B p)) (PLaplace.memLp_gradField (v :
        SobolevSpace B p))
    (PLaplace.memLp_gradField (z : SobolevSpace B p))

/-- The Dirichlet problem on a bounded open `B` with data `F0 ∈ Lᵖ(B)`: some `w ∈ W^{1,p}_0(B)`
satisfies `∫_B b(x, F0 + ∇w) · ∇z = 0` for every `z ∈ W^{1,p}_0(B)` (Browder–Minty). -/
theorem WU2_exists_dirichlet {n : ℕ} (hn : 1 ≤ n) {B : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b)
    (hmono : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x η) (ξ - η))
    {F0 : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))) :
    ∃ w : zeroTraceSubspace B p, ∀ z : zeroTraceSubspace B p,
      ∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x)) = 0 := by
  have hp1 : 1 < p := by linarith
  obtain ⟨A, hA⟩ := WU2_exists_dirichlet_operator hp1 hΛ hb hF0
  obtain ⟨K, hK, hKn⟩ := PLaplace.norm_le_grad hn (p := p) hB
  have hcoer := PLaplace.coercive_of_lower (Φ := fun u => A u u)
    (g := fun u => ‖(u : SobolevSpace B p).grad‖) hp2
    (div_pos hν (by positivity)) hK
    (WU2_dirichlet_lower hp1 hν hΛ hb hF0 hA) hKn
  obtain ⟨w, hw⟩ := @surjective_of_monotone_hemicontinuous (zeroTraceSubspace B p) _
    (zeroTraceSubspace B p).normedSpace _
    (reflexive_w1pZero B p hp1) A
    (WU2_dirichlet_monotone hp1 hΛ hb hmono hF0 hA)
    (WU2_dirichlet_hemicontinuous hp1 hΛ hb hF0 hA) hcoer 0
  refine ⟨w, fun z => ?_⟩
  rw [← hA w z, hw]
  rfl

end DirichletSolvability

end PLaplace

end
