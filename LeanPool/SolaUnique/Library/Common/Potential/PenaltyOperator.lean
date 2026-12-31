/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.ScalarComposition
public import LeanPool.SolaUnique.Library.FunctionalAnalysis.BrowderMinty.Surjective
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive

/-!
# Penalized operators and their coercivity and continuity
-/

public section

open MeasureTheory Filter Topology Metric PLaplace.Positive
open scoped ENNReal NNReal

namespace PLaplace

/-- A superlinear lower bound implies coercivity of the operator pairing. -/
theorem coercive_of_lower {X : Type*} [NormedAddCommGroup X] {Φ g : X → ℝ} {p c0 I K : ℝ}
    (hp : 2 ≤ p) (hc0 : 0 < c0) (hK : 0 < K)
    (hlow : ∀ u, c0 * g u ^ p - I ≤ Φ u) (hnorm : ∀ u, ‖u‖ ≤ K * g u) :
    ∀ β : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ u : X, R ≤ ‖u‖ → β ≤ Φ u / ‖u‖ := by
  intro β
  set a : ℝ := c0 / K ^ p with ha
  have hapos : 0 < a := div_pos hc0 (Real.rpow_pos_of_pos hK p)
  refine ⟨max 1 ((|β| + |I|) / a), lt_max_of_lt_left one_pos, fun u hu => ?_⟩
  have hN1 : 1 ≤ ‖u‖ := (le_max_left _ _).trans hu
  have hNa : |β| + |I| ≤ a * ‖u‖ := by
    have := (le_max_right _ _).trans hu
    rw [div_le_iff₀ hapos] at this
    linarith
  have hgN : ‖u‖ / K ≤ g u := by rw [div_le_iff₀ hK]; linarith [hnorm u]
  have h1 : (‖u‖ / K) ^ p ≤ g u ^ p :=
    Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hK.le) hgN (by linarith)
  have h2 : ‖u‖ ^ (2 : ℝ) ≤ ‖u‖ ^ p := Real.rpow_le_rpow_of_exponent_le hN1 hp
  have h3 : (‖u‖ / K) ^ p = ‖u‖ ^ p / K ^ p := Real.div_rpow (norm_nonneg _) hK.le p
  have h4 : ‖u‖ ^ (2 : ℝ) = ‖u‖ * ‖u‖ := by rw [Real.rpow_two, sq]
  have hKp : 0 < K ^ p := Real.rpow_pos_of_pos hK p
  have h5 : a * (‖u‖ * ‖u‖) ≤ c0 * g u ^ p := by
    calc a * (‖u‖ * ‖u‖) = c0 * (‖u‖ ^ (2 : ℝ) / K ^ p) := by rw [ha, h4]; ring
      _ ≤ c0 * (‖u‖ ^ p / K ^ p) := by gcongr
      _ = c0 * (‖u‖ / K) ^ p := by rw [h3]
      _ ≤ c0 * g u ^ p := by gcongr
  rw [le_div_iff₀ (by linarith)]
  have h6 : (|β| + |I|) * ‖u‖ ≤ a * ‖u‖ * ‖u‖ :=
    mul_le_mul_of_nonneg_right hNa (norm_nonneg _)
  have h7 : β * ‖u‖ ≤ |β| * ‖u‖ := mul_le_mul_of_nonneg_right (le_abs_self β) (norm_nonneg _)
  have h8 : |I| ≤ |I| * ‖u‖ := le_mul_of_one_le_right (abs_nonneg I) hN1
  have h9 := hlow u
  have h10 : I ≤ |I| := le_abs_self I
  nlinarith

/-- The structural bounds give a coercive lower estimate for the flux with an obstacle gradient. -/
theorem coercive_pointwise {n : ℕ} {p ν Λ : ℝ} (hp : 1 < p) (hν : 0 < ν) (hΛ : 0 ≤ Λ)
    {B ξ F : Fin n → ℝ} (hco : ν * len ξ ^ p ≤ dot B ξ) (hgr : len B ≤ Λ * len ξ ^ (p - 1)) :
    ν / (2 * 2 ^ p) * len (ξ - F) ^ p -
        (ν / 2 + (Λ + 1) * (2 * (Λ + 1) / ν) ^ (p - 1)) * len F ^ p ≤
      dot B (ξ - F) := by
  have hp0 : 0 < p := by linarith
  set L := Λ + 1 with hL
  have hL0 : 0 < L := by linarith
  set M := 2 * L / ν with hM
  have hM0 : 0 < M := by positivity
  have ha := PLaplace.len_nonneg ξ
  have hy := PLaplace.len_nonneg F
  have hY := PLaplace.young_div hp ha hy hM0
  have hcs : dot B F ≤ len B * len F := (le_abs_self _).trans (PLaplace.abs_dot_le _ _)
  have h1 : len B * len F ≤ L * (len ξ ^ (p - 1) * len F) := by
    calc len B * len F ≤ Λ * len ξ ^ (p - 1) * len F :=
          mul_le_mul_of_nonneg_right hgr hy
      _ = Λ * (len ξ ^ (p - 1) * len F) := by ring
      _ ≤ L * (len ξ ^ (p - 1) * len F) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Real.rpow_nonneg ha _) hy)
  have h2 : L * (len ξ ^ (p - 1) * len F) ≤ ν / 2 * len ξ ^ p + L * M ^ (p - 1) * len F ^ p := by
    have := mul_le_mul_of_nonneg_left hY hL0.le
    have e : L * (len ξ ^ p / M) = ν / 2 * len ξ ^ p := by
      rw [hM]
      field_simp
    nlinarith [this, e]
  have h3 : len (ξ - F) ^ p / 2 ^ p - len F ^ p ≤ len ξ ^ p := by
    refine PLaplace.rpow_div_sub_le hp0 (PLaplace.len_nonneg _) hy ha ?_
    have := PLaplace.len_add_le ξ (-F)
    rwa [← sub_eq_add_neg, PLaplace.len_neg] at this
  have e : dot B (ξ - F) = dot B ξ - dot B F := (PLaplace.dot_sub_right B ξ F).symm
  have e2 : ν / (2 * 2 ^ p) * len (ξ - F) ^ p = ν / 2 * (len (ξ - F) ^ p / 2 ^ p) := by
    field_simp
  rw [e, e2]
  nlinarith [h1, h2, h3, hco, hcs]

/-- The negative-part penalty of the value defines an Lᵖ-dual field. -/
theorem memLp_pen {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp2 : 2 ≤ p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    (c : ℝ) (w : SobolevSpace B p) :
    MemLp (fun x => -c * max (-(w.value x)) 0) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (B : Set (Fin n → ℝ))) := by
  have hq : ENNReal.ofReal (p / (p - 1)) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_le_ofReal (by rw [div_le_iff₀ (by linarith)]; nlinarith)
  have h1 : MemLp (fun x => max (-(w.value x)) 0) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    (Lp.memLp w.value).norm.mono' ((Lp.aestronglyMeasurable _).neg.sup aestronglyMeasurable_const)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _))
  exact (h1.const_mul (-c)).mono_exponent hq

/-- The negative-part penalty with a nonnegative coefficient is monotone. -/
theorem pen_mono {c : ℝ} (hc : 0 ≤ c) (a d : ℝ) :
    0 ≤ (-c * max (-a) 0) * (a - d) - (-c * max (-d) 0) * (a - d) := by
  have key : 0 ≤ (max (-d) 0 - max (-a) 0) * (a - d) := by
    rcases le_total a d with h | h
    · have := max_le_max (neg_le_neg h) (le_refl (0 : ℝ))
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have := max_le_max (neg_le_neg h) (le_refl (0 : ℝ))
      exact mul_nonneg (by linarith) (by linarith)
  have e : (-c * max (-a) 0) * (a - d) - (-c * max (-d) 0) * (a - d) =
      c * ((max (-d) 0 - max (-a) 0) * (a - d)) := by ring
  rw [e]
  exact mul_nonneg hc key

/-- The flux pairing is continuous along affine lines in the zero-trace space. -/
theorem continuous_flux_integral {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp2 : 2 ≤ p) {ν Λ : ℝ} (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b) {F0 Du Dv Dz : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (mDu : MemLp Du (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (mDv : MemLp Dv (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (mDz : MemLp Dz (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))) :
    Continuous fun t : ℝ =>
      ∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x + (Du x + t • Dv x))) (Dz x) := by
  have hp1 : 1 < p := by linarith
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
    have h := hΨm.norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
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

/-- The penalty pairing is continuous along affine lines in the zero-trace space. -/
theorem continuous_pen_integral {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp2 : 2 ≤ p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))] {c : ℝ}
    (hc : 0 ≤ c) {a d e : (Fin n → ℝ) → ℝ}
    (ma : MemLp a (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (md : MemLp d (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (me : MemLp e (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))) :
    Continuous fun t : ℝ =>
      ∫ x in (B : Set (Fin n → ℝ)), (-c * max (-(a x + t * d x)) 0) * e x := by
  have hp1 : 1 < p := by linarith
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hq : ENNReal.ofReal (p / (p - 1)) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_le_ofReal (by rw [div_le_iff₀ (by linarith)]; nlinarith)
  refine continuous_iff_continuousAt.2 fun t0 => ?_
  set T : ℝ := |t0| + 1 with hT
  have hS : MemLp (fun x => c * (‖a x‖ + T * ‖d x‖)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    ((ma.norm.add (md.norm.const_mul T)).const_mul c).mono_exponent hq
  have hbound : Integrable (fun x => c * (‖a x‖ + T * ‖d x‖) * ‖e x‖)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    memLp_one_iff_integrable.1 (MemLp.of_bilin (fun a d : ℝ => a * d) 1 hS me.norm
      continuous_mul (ae_of_all _ fun x => by rw [nnNorm_mul, one_mul]))
  have hm1 : ∀ t : ℝ, AEStronglyMeasurable (fun x => a x + t * d x)
      (volume.restrict (B : Set (Fin n → ℝ))) := fun t =>
    ma.aestronglyMeasurable.add (aestronglyMeasurable_const.mul md.aestronglyMeasurable)
  refine continuousAt_of_dominated (bound := fun x => c * (‖a x‖ + T * ‖d x‖) * ‖e x‖) ?_ ?_
    hbound ?_
  · exact Eventually.of_forall fun t =>
      (aestronglyMeasurable_const.mul ((hm1 t).neg.sup aestronglyMeasurable_const)).mul
        me.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t0 one_pos] with t ht
    refine ae_of_all _ fun x => ?_
    have htT : |t| ≤ T := by
      have h1 : |t - t0| < 1 := by
        rw [← Real.dist_eq]
        exact ht
      have h2 := abs_sub_abs_le_abs_sub t t0
      rw [hT]
      linarith
    have hm : max (-(a x + t * d x)) 0 ≤ ‖a x‖ + T * ‖d x‖ := by
      refine max_le ?_ (by positivity)
      calc -(a x + t * d x) ≤ |a x + t * d x| := neg_le_abs _
        _ ≤ |a x| + |t * d x| := abs_add_le _ _
        _ = ‖a x‖ + |t| * ‖d x‖ := by rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖a x‖ + T * ‖d x‖ := by gcongr
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _), norm_neg,
      Real.norm_of_nonneg hc]
    gcongr
  · refine ae_of_all _ fun x => ?_
    exact ((continuous_const.mul ((continuous_const.add (continuous_id.mul
      continuous_const)).neg.max continuous_const)).mul continuous_const).continuousAt

/-- Pairing the negative-part penalty with the value gives its coefficient times the squared
negative part. -/
theorem pen_self (c a : ℝ) : (-c * max (-a) 0) * a = c * max (-a) 0 ^ 2 := by
  rcases le_total 0 a with h | h
  · rw [max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith)]
    ring

/-- A solution of the penalized equation satisfies the corresponding flux and penalty identity. -/
theorem penalized_eq_add {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {F0 : (Fin n → ℝ) → (Fin n → ℝ)} {c : ℝ}
    {A A0 : zeroTraceSubspace B p → StrongDual ℝ (zeroTraceSubspace B p)}
    (hA : ∀ w z : zeroTraceSubspace B p, A w z =
        (∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x))) +
        ∫ x in (B : Set (Fin n → ℝ)),
          (-c * max (-((w : SobolevSpace B p).value x)) 0) * (z : SobolevSpace B p).value x)
    (hA0 : ∀ w z : zeroTraceSubspace B p, A0 w z =
        (∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x))) +
        ∫ x in (B : Set (Fin n → ℝ)),
          (-0 * max (-((w : SobolevSpace B p).value x)) 0) * (z : SobolevSpace B p).value x)
    (w z : zeroTraceSubspace B p) :
    A w z = A0 w z + ∫ x in (B : Set (Fin n → ℝ)),
      (-c * max (-((w : SobolevSpace B p).value x)) 0) * (z : SobolevSpace B p).value x := by
  rw [hA, hA0]
  have h0 : ∫ x in (B : Set (Fin n → ℝ)),
      (-0 * max (-((w : SobolevSpace B p).value x)) 0) * (z : SobolevSpace B p).value x = 0 := by
    simp
  rw [h0, add_zero]

/-- The penalized operator pairing has a lower bound controlled by the gradient norm. -/
theorem penalized_lower {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b) {F0 : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))) {c : ℝ}
    (hc : 0 ≤ c) {A : zeroTraceSubspace B p → StrongDual ℝ (zeroTraceSubspace B p)}
    (hA : ∀ w z : zeroTraceSubspace B p, A w z =
        (∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x))) +
        ∫ x in (B : Set (Fin n → ℝ)),
          (-c * max (-((w : SobolevSpace B p).value x)) 0) * (z : SobolevSpace B p).value x)
    (u : zeroTraceSubspace B p) :
    ν / (2 * 2 ^ p) * ‖(u : SobolevSpace B p).grad‖ ^ p -
        (ν / 2 + (Λ + 1) * (2 * (Λ + 1) / ν) ^ (p - 1)) *
          ∫ x in (B : Set (Fin n → ℝ)), len (F0 x) ^ p ≤ A u u := by
  have hp1 : 1 < p := by linarith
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
  have hpen : 0 ≤ ∫ x in (B : Set (Fin n → ℝ)),
      (-c * max (-((u : SobolevSpace B p).value x)) 0) * (u : SobolevSpace B p).value x := by
    refine integral_nonneg fun x => ?_
    simp only [Pi.zero_apply]
    set a := (u : SobolevSpace B p).value x
    rcases le_total 0 a with h | h
    · rw [max_eq_right (by linarith)]
      simp
    · rw [max_eq_left (by linarith)]
      nlinarith [mul_nonneg hc (mul_self_nonneg a)]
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
    have h := coercive_pointwise hp1 hν hΛ (F := F0 x) (hx (F0 x + D x)).1 (hx (F0 x + D x)).2
    rw [add_sub_cancel_left] at h
    exact h
  rw [← PLaplace.integral_len_rpow (u : SobolevSpace B p)]
  linarith [hflux, hpen]

/-- The flux and negative-part penalty together define an operator into the continuous dual. -/
theorem exists_penalized_operator {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {ν Λ : ℝ} (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b) {F0 : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))) (c : ℝ) :
    ∃ A : zeroTraceSubspace B p → StrongDual ℝ (zeroTraceSubspace B p),
      ∀ w z : zeroTraceSubspace B p, A w z =
        (∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x))) +
        ∫ x in (B : Set (Fin n → ℝ)),
          (-c * max (-((w : SobolevSpace B p).value x)) 0) * (z : SobolevSpace B p).value x := by
  have hp1 : 1 < p := by linarith
  choose A hA using fun w : zeroTraceSubspace B p => PLaplace.exists_flux_functional hp1
    (PLaplace.memLp_shiftFlux hp1 hΛ hb hF0 (w : SobolevSpace B p))
    (memLp_pen hp2 c (w : SobolevSpace B p))
  exact ⟨A, hA⟩

/-- The penalized flux operator is monotone. -/
theorem penalized_monotone {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {ν Λ : ℝ} (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b)
    (hmono : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x η) (ξ - η))
    {F0 : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))) {c : ℝ}
    (hc : 0 ≤ c) {A : zeroTraceSubspace B p → StrongDual ℝ (zeroTraceSubspace B p)}
    (hA : ∀ w z : zeroTraceSubspace B p, A w z =
        (∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x))) +
        ∫ x in (B : Set (Fin n → ℝ)),
          (-c * max (-((w : SobolevSpace B p).value x)) 0) * (z : SobolevSpace B p).value x)
    (u v : zeroTraceSubspace B p) : 0 ≤ (A u - A v) (u - v) := by
  have hp1 : 1 < p := by linarith
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have i1 : ∀ w : zeroTraceSubspace B p, Integrable (fun x => dot (b x (F0 x +
      (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
      ((EuclideanSpace.equiv (Fin n) ℝ) (((u - v : zeroTraceSubspace B p) :
        SobolevSpace B p).grad x))) (volume.restrict (B : Set (Fin n → ℝ))) := fun w =>
    PLaplace.integrable_dot (PLaplace.memLp_shiftFlux hp1 hΛ hb hF0 (w : SobolevSpace B p))
      (PLaplace.memLp_gradField _)
  have i2 : ∀ w : zeroTraceSubspace B p, Integrable (fun x =>
      (-c * max (-((w : SobolevSpace B p).value x)) 0) *
        ((u - v : zeroTraceSubspace B p) : SobolevSpace B p).value x)
      (volume.restrict (B : Set (Fin n → ℝ))) := fun w =>
    memLp_one_iff_integrable.1 (MemLp.of_bilin (fun a d : ℝ => a * d) 1
      (memLp_pen hp2 c (w : SobolevSpace B p)) (Lp.memLp _) continuous_mul
      (ae_of_all _ fun x => by rw [nnNorm_mul, one_mul]))
  rw [sub_apply, hA u (u - v), hA v (u - v)]
  have e : ∀ a1 a2 b1 b2 : ℝ, (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2) := fun _ _ _ _ => by
    ring
  rw [e, ← integral_sub (i1 u) (i1 v), ← integral_sub (i2 u) (i2 v)]
  refine add_nonneg (integral_nonneg_of_ae ?_) (integral_nonneg_of_ae ?_)
  · filter_upwards [hmono, PLaplace.gradField_sub u v] with x hx hxd
    simp only [Pi.zero_apply]
    rw [hxd, ← PLaplace.dot_sub_left]
    have e2 : (EuclideanSpace.equiv (Fin n) ℝ) ((u : SobolevSpace B p).grad x) -
        (EuclideanSpace.equiv (Fin n) ℝ) ((v : SobolevSpace B p).grad x) =
        (F0 x + (EuclideanSpace.equiv (Fin n) ℝ) ((u : SobolevSpace B p).grad x)) -
          (F0 x + (EuclideanSpace.equiv (Fin n) ℝ) ((v : SobolevSpace B p).grad x)) := by abel
    rw [e2]
    exact hx _ _
  · filter_upwards [PLaplace.value_sub u v] with x hx
    simp only [Pi.zero_apply]
    rw [hx]
    exact pen_mono hc _ _

/-- The penalized operator is hemicontinuous. -/
theorem penalized_hemicontinuous {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {ν Λ : ℝ} (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b) {F0 : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))) {c : ℝ}
    (hc : 0 ≤ c) {A : zeroTraceSubspace B p → StrongDual ℝ (zeroTraceSubspace B p)}
    (hA : ∀ w z : zeroTraceSubspace B p, A w z =
        (∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x))) +
        ∫ x in (B : Set (Fin n → ℝ)),
          (-c * max (-((w : SobolevSpace B p).value x)) 0) * (z : SobolevSpace B p).value x)
    (u v z : zeroTraceSubspace B p) : Continuous fun t : ℝ => A (u + t • v) z := by
  have key : (fun t : ℝ => A (u + t • v) z) = fun t =>
      (∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
          ((EuclideanSpace.equiv (Fin n) ℝ) ((u : SobolevSpace B p).grad x) +
            t • (EuclideanSpace.equiv (Fin n) ℝ) ((v : SobolevSpace B p).grad x))))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x))) +
        ∫ x in (B : Set (Fin n → ℝ)), (-c * max (-((u : SobolevSpace B p).value x +
          t * (v : SobolevSpace B p).value x)) 0) * (z : SobolevSpace B p).value x := by
    funext t
    rw [hA]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [PLaplace.gradField_add_smul u v t] with x hx
      rw [hx]
    · refine integral_congr_ae ?_
      filter_upwards [PLaplace.value_add_smul u v t] with x hx
      rw [hx]
  rw [key]
  exact (continuous_flux_integral hp2 hΛ hb hF0
    (PLaplace.memLp_gradField (u : SobolevSpace B p)) (PLaplace.memLp_gradField (v :
        SobolevSpace B p))
    (PLaplace.memLp_gradField (z : SobolevSpace B p))).add
    (continuous_pen_integral hp2 hc (Lp.memLp (u : SobolevSpace B p).value)
      (Lp.memLp (v : SobolevSpace B p).value) (Lp.memLp (z : SobolevSpace B p).value))

/-- The penalized equation uniformly bounds the Sobolev norm and the weighted negative part. -/
theorem penalized_bounds {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b) {F0 : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))) {c : ℝ}
    (hc : 0 ≤ c) {A A0 : zeroTraceSubspace B p → StrongDual ℝ (zeroTraceSubspace B p)}
    (hA : ∀ w z : zeroTraceSubspace B p, A w z =
        (∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x))) +
        ∫ x in (B : Set (Fin n → ℝ)),
          (-c * max (-((w : SobolevSpace B p).value x)) 0) * (z : SobolevSpace B p).value x)
    (hA0 : ∀ w z : zeroTraceSubspace B p, A0 w z =
        (∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x))) +
        ∫ x in (B : Set (Fin n → ℝ)),
          (-0 * max (-((w : SobolevSpace B p).value x)) 0) * (z : SobolevSpace B p).value x)
    {w : zeroTraceSubspace B p} (hw : A w = 0) :
    ν / (2 * 2 ^ p) * ‖(w : SobolevSpace B p).grad‖ ^ p ≤
        (ν / 2 + (Λ + 1) * (2 * (Λ + 1) / ν) ^ (p - 1)) *
          ∫ x in (B : Set (Fin n → ℝ)), len (F0 x) ^ p ∧
      Integrable (fun x => max (-((w : SobolevSpace B p).value x)) 0 ^ 2)
        (volume.restrict (B : Set (Fin n → ℝ))) ∧
      c * (∫ x in (B : Set (Fin n → ℝ)), max (-((w : SobolevSpace B p).value x)) 0 ^ 2) ≤
        (ν / 2 + (Λ + 1) * (2 * (Λ + 1) / ν) ^ (p - 1)) *
          ∫ x in (B : Set (Fin n → ℝ)), len (F0 x) ^ p := by
  have hp1 : 1 < p := by linarith
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hww : A w w = 0 := by rw [hw]; rfl
  have hlow := penalized_lower hp2 hν hΛ hb hF0 hc hA w
  have hlow0 := penalized_lower hp2 hν hΛ hb hF0 le_rfl hA0 w
  have hg0 : 0 ≤ ν / (2 * 2 ^ p) * ‖(w : SobolevSpace B p).grad‖ ^ p := by positivity
  have hm : MemLp (fun x => max (-((w : SobolevSpace B p).value x)) 0) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    (Lp.memLp (w : SobolevSpace B p).value).norm.mono'
      ((Lp.aestronglyMeasurable _).neg.sup aestronglyMeasurable_const)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _))
  have hint : Integrable (fun x => max (-((w : SobolevSpace B p).value x)) 0 ^ 2)
      (volume.restrict (B : Set (Fin n → ℝ))) := by
    have h := memLp_one_iff_integrable.1 (MemLp.of_bilin (fun a d : ℝ => a * d) 1
      (memLp_pen hp2 (-1) (w : SobolevSpace B p)) hm continuous_mul
      (ae_of_all _ fun x => by rw [nnNorm_mul, one_mul]))
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only
    ring
  refine ⟨by linarith, hint, ?_⟩
  have hrel := penalized_eq_add hA hA0 w w
  rw [hww] at hrel
  have hpen : ∫ x in (B : Set (Fin n → ℝ)),
      (-c * max (-((w : SobolevSpace B p).value x)) 0) * (w : SobolevSpace B p).value x =
      c * ∫ x in (B : Set (Fin n → ℝ)), max (-((w : SobolevSpace B p).value x)) 0 ^ 2 := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => pen_self c _)
  rw [hpen] at hrel
  linarith

/-- The monotone coercive penalized operator has a zero. -/
theorem exists_penalized_solution {n : ℕ} (hn : 1 ≤ n) {B : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b)
    (hmono : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x η) (ξ - η))
    {F0 : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))) {c : ℝ}
    (hc : 0 ≤ c) {A : zeroTraceSubspace B p → StrongDual ℝ (zeroTraceSubspace B p)}
    (hA : ∀ w z : zeroTraceSubspace B p, A w z =
        (∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x))) +
        ∫ x in (B : Set (Fin n → ℝ)),
          (-c * max (-((w : SobolevSpace B p).value x)) 0) * (z : SobolevSpace B p).value x) :
    ∃ w : zeroTraceSubspace B p, A w = 0 := by
  have hp1 : 1 < p := by linarith
  obtain ⟨K, hK, hKn⟩ := PLaplace.norm_le_grad hn (p := p) hB
  have hcoer := coercive_of_lower (Φ := fun u => A u u)
    (g := fun u => ‖(u : SobolevSpace B p).grad‖) hp2
    (div_pos hν (by positivity)) hK
    (penalized_lower hp2 hν hΛ hb hF0 hc hA) hKn
  exact @surjective_of_monotone_hemicontinuous (zeroTraceSubspace B p) _
    (zeroTraceSubspace B p).normedSpace
    (reflexive_w1pZero B p hp1) A
    (penalized_monotone hp2 hΛ hb hmono hF0 hc hA)
    (penalized_hemicontinuous hp2 hΛ hb hF0 hc hA) hcoer 0

end PLaplace
