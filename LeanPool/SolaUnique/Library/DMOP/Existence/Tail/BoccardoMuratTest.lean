/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.StripTests
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# The Boccardo–Murat test

Subtract the limiting truncation from a cutoff approximation and test
the energy equation to bound the energy away from the carriers.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- `dot ξ (η - η') = dot ξ η - dot ξ η'`. -/
theorem DE1_dot_sub_right {n : ℕ} (ξ η η' : Fin n → ℝ) : dot ξ (η - η') = dot ξ η - dot ξ η' := by
  rw [sub_eq_add_neg, dot_add_right, DE1_dot_neg_right, ← sub_eq_add_neg]

/-- The profile `H = T_M - M (T_{L+1} - T_L)` for `0 < M ≤ L`: Lipschitz, `H(0) = 0` and
`H = h_L T_M` with the cutoff `h_L` of `DE1_hcut`. -/
theorem DE1_Hcut {L M : ℝ} (hM : 0 < M) (hML : M ≤ L) :
    (∃ Lc : NNReal, LipschitzWith Lc (fun t : ℝ => max (-M) (min t M) -
      M * (max (-(L + 1)) (min t (L + 1)) - max (-L) (min t L)))) ∧
    (max (-M) (min 0 M) - M * (max (-(L + 1)) (min 0 (L + 1)) - max (-L) (min 0 L)) = 0) ∧
    (∀ t : ℝ, max (-M) (min t M) - M * (max (-(L + 1)) (min t (L + 1)) - max (-L) (min t L)) =
      max 0 (min 1 (L + 1 - |t|)) * max (-M) (min t M)) := by
  have hL : 0 < L := lt_of_lt_of_le hM hML
  refine ⟨?_, ?_, fun t => ?_⟩
  · have h1 : LipschitzWith 1 (fun t : ℝ => max (-M) (min t M)) :=
      (LipschitzWith.id.min_const M).const_max (-M)
    have h2 : LipschitzWith (1 + 1) (fun t : ℝ => max (-(L + 1)) (min t (L + 1)) -
        max (-L) (min t L)) :=
      ((LipschitzWith.id.min_const (L + 1)).const_max (-(L + 1))).sub
        ((LipschitzWith.id.min_const L).const_max (-L))
    have h3 : LipschitzWith (Real.toNNReal M * (1 + 1)) (fun t : ℝ => M *
        (max (-(L + 1)) (min t (L + 1)) - max (-L) (min t L))) :=
      LipschitzWith.of_dist_le_mul fun s t => by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hM, NNReal.coe_mul,
          Real.coe_toNNReal _ hM.le, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hM.le
        have := h2.dist_le_mul s t
        rwa [Real.dist_eq, Real.dist_eq] at this
    exact ⟨_, h1.sub h3⟩
  · rw [min_eq_left hM.le, max_eq_right (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith), min_eq_left hL.le, max_eq_right (by linarith)]
    ring
  · rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      rcases le_total t L with h1 | h1
      · rw [min_eq_left (show t ≤ L + 1 by linarith), max_eq_right (show -(L + 1) ≤ t by linarith),
          min_eq_left h1, max_eq_right (show -L ≤ t by linarith),
          min_eq_left (show (1 : ℝ) ≤ L + 1 - t by linarith),
          max_eq_right (show (0 : ℝ) ≤ 1 by norm_num)]
        ring
      · rcases le_total t (L + 1) with h2 | h2
        · rw [min_eq_left h2, max_eq_right (show -(L + 1) ≤ t by linarith), min_eq_right h1,
            max_eq_right (show -L ≤ L by linarith), min_eq_right (show M ≤ t by linarith),
            max_eq_right (show -M ≤ M by linarith),
            min_eq_right (show L + 1 - t ≤ 1 by linarith),
            max_eq_right (show (0 : ℝ) ≤ L + 1 - t by linarith)]
          ring
        · rw [min_eq_right h2, max_eq_right (show -(L + 1) ≤ L + 1 by linarith),
            min_eq_right h1, max_eq_right (show -L ≤ L by linarith),
            min_eq_right (show M ≤ t by linarith), max_eq_right (show -M ≤ M by linarith),
            min_eq_right (show L + 1 - t ≤ 1 by linarith),
            max_eq_left (show L + 1 - t ≤ 0 by linarith)]
          ring
    · rw [abs_of_nonpos ht]
      rcases le_total (-L) t with h1 | h1
      · rw [min_eq_left (show t ≤ L + 1 by linarith), max_eq_right (show -(L + 1) ≤ t by linarith),
          min_eq_left (show t ≤ L by linarith), max_eq_right h1,
          min_eq_left (show (1 : ℝ) ≤ L + 1 - -t by linarith),
          max_eq_right (show (0 : ℝ) ≤ 1 by norm_num)]
        ring
      · rcases le_total (-(L + 1)) t with h2 | h2
        · rw [min_eq_left (show t ≤ L + 1 by linarith), max_eq_right h2,
            min_eq_left (show t ≤ L by linarith), max_eq_left h1,
            min_eq_left (show t ≤ M by linarith), max_eq_left (show t ≤ -M by linarith),
            min_eq_right (show L + 1 - -t ≤ 1 by linarith),
            max_eq_right (show (0 : ℝ) ≤ L + 1 - -t by linarith)]
          ring
        · rw [min_eq_left (show t ≤ L + 1 by linarith), max_eq_left h2,
            min_eq_left (show t ≤ L by linarith), max_eq_left h1,
            min_eq_left (show t ≤ M by linarith), max_eq_left (show t ≤ -M by linarith),
            min_eq_right (show L + 1 - -t ≤ 1 by linarith),
            max_eq_left (show L + 1 - -t ≤ 0 by linarith)]
          ring

/-- The scalar inequality behind the Boccardo–Murat step, at one point: with `Y = A_D - G_D + E`,
`0 ≤ Y`, `0 ≤ E`, `|d| ≤ 2M`, `|φ₂| ≤ M ψ̄`, `0 ≤ ψ̄ ≤ 1`, the strip term `s ∈ {0, A_D - G_D}`
(nonzero only on the strip, where `ζ' = m = 1`) and `|k'| ≤ 1` (nonzero only on the strip),
`(ρP - ρM) ψ̄ d + M ψ̄ s + φ₂ k' (A_D - G_D) ≤ 2M (ρP + ρM) ψ̄ + 2M ψ̄ ζ' Y + 2M m E`. -/
theorem DE1_bm_scalar {M ψb d φ₂ k' rP rM AD GD E ζ' m s : ℝ} (hM : 0 < M)
    (hψ0 : 0 ≤ ψb) (hψ1 : ψb ≤ 1) (hd : |d| ≤ 2 * M) (hφ : |φ₂| ≤ M * ψb) (hk : |k'| ≤ 1)
    (hrP : 0 ≤ rP) (hrM : 0 ≤ rM) (hE : 0 ≤ E) (hY : 0 ≤ AD - GD + E) (hζ0 : 0 ≤ ζ')
    (hm0 : 0 ≤ m)
    (hstrip : (s = 0 ∧ k' = 0) ∨ ((s = 0 ∨ s = AD - GD) ∧ ζ' = 1 ∧ m = 1)) :
    (rP - rM) * (ψb * d) + M * (ψb * s) + φ₂ * k' * (AD - GD) ≤
      2 * M * ((rP + rM) * ψb) + 2 * M * (ψb * ζ' * (AD - GD + E)) + 2 * M * (m * E) := by
  have h1 : (rP - rM) * (ψb * d) ≤ (rP + rM) * ψb * (2 * M) := by
    have hd' := abs_le.1 hd
    have e1 : (rP - rM) * (ψb * d) = rP * ψb * d - rM * ψb * d := by ring
    have k1 : rP * ψb * d ≤ rP * ψb * (2 * M) :=
      mul_le_mul_of_nonneg_left hd'.2 (mul_nonneg hrP hψ0)
    have k2 : -(rM * ψb * d) ≤ rM * ψb * (2 * M) := by
      have := mul_le_mul_of_nonneg_left (show -d ≤ 2 * M by linarith [hd'.1])
        (mul_nonneg hrM hψ0)
      linarith
    linarith
  have hφ' : |φ₂ * k'| ≤ M * ψb := by
    rw [abs_mul]
    calc |φ₂| * |k'| ≤ M * ψb * 1 := mul_le_mul hφ hk (abs_nonneg _) (by positivity)
      _ = M * ψb := mul_one _
  rcases hstrip with ⟨hs, hk0⟩ | ⟨hs, hζ1, hm1⟩
  · rw [hs, hk0]
    have : 0 ≤ ψb * ζ' * (AD - GD + E) := mul_nonneg (mul_nonneg hψ0 hζ0) hY
    have : 0 ≤ m * E := mul_nonneg hm0 hE
    nlinarith
  · rw [hζ1, hm1]
    have k3 : φ₂ * k' * (AD - GD) ≤ M * ψb * (AD - GD + E) + M * ψb * E := by
      have hφ'' := abs_le.1 hφ'
      rcases le_total 0 (AD - GD) with hp | hn
      · have := mul_le_mul_of_nonneg_right hφ''.2 hp
        nlinarith [mul_nonneg (mul_nonneg hM.le hψ0) hE]
      · have := mul_le_mul_of_nonpos_right hφ''.1 hn
        nlinarith [mul_nonneg (mul_nonneg hM.le hψ0) hE]
    have k4 : M * (ψb * s) ≤ M * ψb * (AD - GD + E) := by
      rcases hs with hs | hs
      · rw [hs]
        nlinarith [mul_nonneg (mul_nonneg hM.le hψ0) hY]
      · rw [hs]
        nlinarith [mul_nonneg (mul_nonneg hM.le hψ0) hE]
    have k5 : M * ψb * E ≤ M * E := by nlinarith [mul_nonneg hM.le hE]
    nlinarith

/-- The pointwise form of the Boccardo–Murat bound: the expansion of the tested equation at one
point, closed by `DE1_bm_scalar`. -/
theorem DE1_bm_point {n : ℕ} {M Ψx Hx hcx hcd Vx fjx rP rM Egx ζd mtx : ℝ}
    {Dw A gx ξw ξ DΨ P Q : Fin n → ℝ}
    (hM : 0 < M) (hΨ0 : 0 ≤ 1 - Ψx) (hΨ1 : 1 - Ψx ≤ 1) (hd : |Hx - hcx * Vx| ≤ 2 * M)
    (hφ : |(1 - Ψx) * Vx| ≤ M * (1 - Ψx)) (hk : |hcd| ≤ 1) (hrP : 0 ≤ rP) (hrM : 0 ≤ rM)
    (hE : 0 ≤ Egx) (hY : 0 ≤ dot A Dw - dot gx Dw + Egx) (hζ0 : 0 ≤ ζd) (hm0 : 0 ≤ mtx)
    (hstrip : (dot A P - dot A Q - (dot gx P - dot gx Q) = 0 ∧ hcd = 0) ∨
      ((dot A P - dot A Q - (dot gx P - dot gx Q) = 0 ∨
        dot A P - dot A Q - (dot gx P - dot gx Q) = dot A Dw - dot gx Dw) ∧
        ζd = 1 ∧ mtx = 1)) :
    (1 - Ψx) * dot A ξw ≤
      (1 - Ψx) * dot gx ξw + hcx * ((1 - Ψx) * dot (A - gx) ξ) + (Hx - hcx * Vx) * dot (A - gx) DΨ +
      fjx * ((1 - Ψx) * (Hx - hcx * Vx)) + 2 * M * ((rP + rM) * (1 - Ψx)) +
      2 * M * ((1 - Ψx) * ζd * (dot A Dw - dot gx Dw + Egx)) + 2 * M * (mtx * Egx) +
      (dot A ((Hx • -DΨ + (1 - Ψx) • (ξw - M • (P - Q))) -
          (hcx • ((1 - Ψx) • ξ + Vx • -DΨ) + ((1 - Ψx) * Vx) • (hcd • Dw))) -
        (fjx + rP - rM) * ((1 - Ψx) * (Hx - hcx * Vx)) -
        dot gx ((Hx • -DΨ + (1 - Ψx) • (ξw - M • (P - Q))) -
          (hcx • ((1 - Ψx) • ξ + Vx • -DΨ) + ((1 - Ψx) * Vx) • (hcd • Dw)))) := by
  have key := DE1_bm_scalar hM hΨ0 hΨ1 hd hφ hk hrP hrM hE hY hζ0 hm0 hstrip
  simp only [dot_add_right, DE1_dot_sub_right, dot_smul, DE1_dot_neg_right,
    dot_sub_left]
  linarith [key]

/-- The Boccardo–Murat test of one approximant away from the carriers: testing with
`(1 - Ψ) h_L(w) (T_M w - V)`, `V = T_M u`, written as `H(w) (1 - Ψ) - h_L(w) (1 - Ψ) V`,
`H = T_M - M (T_{L+1} - T_L) = h_L T_M`, gives
`∫ (1 - Ψ) a(x, Dw)·DT_M w ≤ ∫ (1 - Ψ) g·DT_M w + ∫ h_L(w) (1 - Ψ) (a(x, Dw) - g)·DV +
∫ (H(w) - h_L(w) V) (a(x, Dw) - g)·DΨ + ∫ fj (1 - Ψ) (H(w) - h_L(w) V) + 2M ∫ (ρP + ρM) (1 - Ψ) +
2M ∫ (1 - Ψ) ζ'(w) Y + 2M ∫ m̃(w) E_g` (`DE1_bm_scalar` pointwise). -/
theorem DE1_bm_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {Eg : (Fin n → ℝ) → ℝ} (hEg : Integrable Eg (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hEg0 : ∀ x, 0 ≤ Eg x)
    (hY : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      0 ≤ dot (a x z) z - dot (g x) z + Eg x)
    {fj : (Fin n → ℝ) → ℝ} (hfj : Integrable fj (volume.restrict (Ω : Set (Fin n → ℝ))))
    {ρP ρM : (Fin n → ℝ) → NNReal}
    (hρP : Integrable (fun x => (ρP x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hρM : Integrable (fun x => (ρM x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (w : SobolevSpace Ω p) (hw0 : w ∈ zeroTraceSubspace Ω p)
    (hw : ∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fj x + (ρP x : ℝ) - (ρM x : ℝ)) * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    (hT : ∀ (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (w.value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |w.value x| < k then w.grad x else 0))
    {M L : ℝ} (hM : 0 < M) (hML : M ≤ L) (hL1 : 1 ≤ L)
    (vM : SobolevSpace Ω p)
    (hvMv : vM.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc M hM (w.value x)))
    (V : SobolevSpace Ω p) (hV0 : V ∈ zeroTraceSubspace Ω p)
    (hVb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |V.value x| ≤ M)
    {Ψ : (Fin n → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    (hΨs : tsupport Ψ ⊆ (Ω : Set (Fin n → ℝ))) (hΨ01 : ∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) :
    ∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (vM.grad x)) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) * dot (g x) (WithLp.ofLp (vM.grad x))) +
      (∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (L + 1 - |w.value x|)) *
        ((1 - Ψ x) * dot (a x (WithLp.ofLp (w.grad x)) - g x) (WithLp.ofLp (V.grad x)))) +
      (∫ x in (Ω : Set (Fin n → ℝ)),
        ((max (-M) (min (w.value x) M) - M * (max (-(L + 1)) (min (w.value x) (L + 1)) -
          max (-L) (min (w.value x) L))) - max 0 (min 1 (L + 1 - |w.value x|)) * V.value x) *
          dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1))) +
      (∫ x in (Ω : Set (Fin n → ℝ)), fj x * ((1 - Ψ x) *
        ((max (-M) (min (w.value x) M) - M * (max (-(L + 1)) (min (w.value x) (L + 1)) -
          max (-L) (min (w.value x) L))) - max 0 (min 1 (L + 1 - |w.value x|)) * V.value x))) +
      2 * M * (∫ x in (Ω : Set (Fin n → ℝ)), ((ρP x : ℝ) + (ρM x : ℝ)) * (1 - Ψ x)) +
      2 * M * (∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
        deriv (fun t : ℝ => max (min (t + (1 - L)) 3) 0 + min (max (t + (L - 1)) (-3)) 0)
          (w.value x) *
        (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x)) +
      2 * M * ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (|w.value x| - L + 2)) * Eg x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hL0 : 0 < L := by linarith
  have hL1' : 0 < L + 1 := by linarith
  obtain ⟨⟨Lc, hHl⟩, hH0, hHeq⟩ := DE1_Hcut hM hML
  obtain ⟨hcl, hcb, -, hc0, hcd, hcd0⟩ := DE1_hcut L
  obtain ⟨-, -, -, -, -, hζd, hζd1, -⟩ := DE1_wcut hL1
  obtain ⟨hmc, hmb, hm1, -⟩ := DE1_mtcut
  set Hf : ℝ → ℝ := fun t => max (-M) (min t M) - M * (max (-(L + 1)) (min t (L + 1)) -
    max (-L) (min t L)) with hHfdef
  set hc : ℝ → ℝ := fun t => max 0 (min 1 (L + 1 - |t|)) with hcdef
  set ζ : ℝ → ℝ := fun t => max (min (t + (1 - L)) 3) 0 + min (max (t + (L - 1)) (-3)) 0
    with hζdef
  set mt : ℝ → ℝ := fun t => max 0 (min 1 (|t| - L + 2)) with hmtdef
  have hcb' : ∀ t, |hc t| ≤ 1 := fun t => abs_le.2 ⟨by linarith [(hcb t).1], (hcb t).2⟩
  have hHb : ∀ t, |Hf t| ≤ M := fun t => by
    have e : Hf t = hc t * max (-M) (min t M) := hHeq t
    rw [e, abs_mul]
    have h2 : |max (-M) (min t M)| ≤ M :=
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    nlinarith [abs_nonneg (hc t), abs_nonneg (max (-M) (min t M)), hcb' t]
  have hH00 : Hf 0 = 0 := hH0
  have hc00 : hc 0 = 1 := by
    change max 0 (min 1 (L + 1 - |(0 : ℝ)|)) = 1
    rw [abs_zero, min_eq_left (by linarith), max_eq_right (by norm_num)]
  have hcK : ∀ t, L + 1 ≤ t → hc t = hc (L + 1) := fun t ht => by
    rw [show hc t = 0 from hc0 t (by rw [abs_of_nonneg (by linarith)]; exact ht),
      show hc (L + 1) = 0 from hc0 (L + 1) (by rw [abs_of_nonneg (by linarith)])]
  have hck : ∀ t, t ≤ -(L + 1) → hc t = hc (-(L + 1)) := fun t ht => by
    rw [show hc t = 0 from hc0 t (by rw [abs_of_nonpos (by linarith)]; linarith),
      show hc (-(L + 1)) = 0 from hc0 _ (by rw [abs_of_nonpos (by linarith)]; linarith)]
  -- the witnesses and the jets
  obtain ⟨vL, -, hvLv, hvLg⟩ := hT L hL0
  obtain ⟨vL1, hvL10, hvL1v, hvL1g⟩ := hT (L + 1) hL1'
  obtain ⟨hmΨb, hbΨb⟩ := DE1_one_sub_mem (p := p) hΩ hΨ hΨc hΨs
  obtain ⟨hmΨ, hbΨ, -⟩ := DE1_smooth_mem (p := p) hΨ hΨc hΨs
  have hVtop : MemLp (⇑V.value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) M (hVb.mono fun x hx => by
      rwa [Real.norm_eq_abs])
  obtain ⟨hmφ, hbφ⟩ := bounded_mul_jet hp1 hmΨb (memSobolev_of_sobolevSpace V) hbΨb hVtop
  -- the first test element `H(w) (1 - Ψ)`
  obtain ⟨zA, hzA0, hzAv⟩ := DE1_comp_mul_mem_zero hΩ hp hHl hH00 hHb hmΨb hbΨb w hw0
  obtain ⟨ZA, hZAv, hZAg⟩ := DE1_comp_mul_jet hΩ hHl hHb hmΨb hbΨb w
  have hzAg := (sobolev_ofLp_grad_ae_eq (hzAv.trans hZAv.symm)).trans hZAg
  -- the second test element `h_L(w) (1 - Ψ) V`
  have hc1 : ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => 1 * ((1 - Ψ x) * V.value x)) := by
    have ht0 : trunc M hM 0 = 0 := DE1_trunc_of_abs_le hM (by rw [abs_zero]; exact hM.le)
    obtain ⟨z', hz'0, hz'v⟩ := DE1_comp_mul_mem_zero hΩ hp (DE1_lip_trunc M hM) ht0
      (fun t => (abs_trunc_le_both M hM t).2) hmΨ hbΨ V hV0
    refine ⟨V - z', sub_mem hV0 hz'0, ?_⟩
    have e : (V - z').value = V.value - z'.value := rfl
    filter_upwards [e ▸ Lp.coeFn_sub V.value z'.value, hz'v, hVb] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, DE1_trunc_of_abs_le hM h3]
    ring
  obtain ⟨zB, hzB0, hzBv⟩ := DE1_mul_mem_zero_of_const hΩ hp hmφ hbφ hc1 hL1' vL1 hvL10 hvL1v
    hcl hc00 hcK hck
  obtain ⟨ZB, hZBv, hZBg⟩ := DE1_comp_mul_jet hΩ hcl hcb' hmφ hbφ w
  have hzBg := (sobolev_ofLp_grad_ae_eq (hzBv.trans hZBv.symm)).trans hZBg
  -- the derivative of `H(w)`: `H'(w) Dw = DT_M w - M (DT_{L+1} w - DT_L w)`
  have hZHv : (vM - M • (vL1 - vL)).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => Hf (w.value x) := by
    have e : (vM - M • (vL1 - vL)).value = vM.value - M • (vL1.value - vL.value) := rfl
    filter_upwards [e ▸ Lp.coeFn_sub vM.value (M • (vL1.value - vL.value)),
      Lp.coeFn_smul M (vL1.value - vL.value), Lp.coeFn_sub vL1.value vL.value, hvMv, hvL1v,
      hvLv] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6, smul_eq_mul]
    rfl
  have hHd := DE1_grad_comp hΩ hHl hHb w _ hZHv
  have hZHg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      WithLp.ofLp ((vM - M • (vL1 - vL)).grad x) = WithLp.ofLp (vM.grad x) -
        M • (WithLp.ofLp (vL1.grad x) - WithLp.ofLp (vL.grad x)) := by
    have e : (vM - M • (vL1 - vL)).grad = vM.grad - M • (vL1.grad - vL.grad) := rfl
    filter_upwards [e ▸ Lp.coeFn_sub vM.grad (M • (vL1.grad - vL.grad)),
      Lp.coeFn_smul M (vL1.grad - vL.grad), Lp.coeFn_sub vL1.grad vL.grad] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply]
    rfl
  -- the test `Z = zA - zB` in the equation
  obtain ⟨hIZ, hEZ⟩ := hw (zA - zB) (sub_mem hzA0 hzB0)
  have hZv : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), (zA - zB).value x =
      (1 - Ψ x) * (Hf (w.value x) - hc (w.value x) * V.value x) := by
    have e : (zA - zB).value = zA.value - zB.value := rfl
    filter_upwards [e ▸ Lp.coeFn_sub zA.value zB.value, hzAv, hzBv] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    ring
  have hZg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), WithLp.ofLp ((zA - zB).grad x) =
      (Hf (w.value x) • (fun i => -fderiv ℝ Ψ x (Pi.single i 1)) +
        (1 - Ψ x) • (deriv Hf (w.value x) • WithLp.ofLp (w.grad x))) -
      (hc (w.value x) • ((1 - Ψ x) • WithLp.ofLp (V.grad x) +
          V.value x • (fun i => -fderiv ℝ Ψ x (Pi.single i 1))) +
        ((1 - Ψ x) * V.value x) • (deriv hc (w.value x) • WithLp.ofLp (w.grad x))) := by
    have e : (zA - zB).grad = zA.grad - zB.grad := rfl
    filter_upwards [e ▸ Lp.coeFn_sub zA.grad zB.grad, hzAg, hzBg] with x h1 h2 h3
    rw [h1, Pi.sub_apply, WithLp.ofLp_sub, h2, h3]
  -- integrability
  have hwm : AEStronglyMeasurable (fun x => w.value x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    Lp.aestronglyMeasurable _
  have hΨm : AEStronglyMeasurable (fun x => 1 - Ψ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (continuous_const.sub hΨ.continuous).aestronglyMeasurable
  have hΨb : ∀ x, |1 - Ψ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [hΨ01 x], by linarith [hΨ01 x]⟩
  have hdb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      |Hf (w.value x) - hc (w.value x) * V.value x| ≤ 2 * M := by
    filter_upwards [hVb] with x hx
    have h1 := hHb (w.value x)
    have h2 : |hc (w.value x) * V.value x| ≤ M := by
      rw [abs_mul]
      nlinarith [hcb' (w.value x), abs_nonneg (hc (w.value x)), abs_nonneg (V.value x)]
    calc |Hf (w.value x) - hc (w.value x) * V.value x|
        ≤ |Hf (w.value x)| + |hc (w.value x) * V.value x| := abs_sub _ _
      _ ≤ 2 * M := by linarith
  have hdm : AEStronglyMeasurable (fun x => Hf (w.value x) - hc (w.value x) * V.value x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hHl.continuous.comp_aestronglyMeasurable hwm).sub
      ((hcl.continuous.comp_aestronglyMeasurable hwm).mul (Lp.aestronglyMeasurable _))
  have hF : Integrable (fun x => fj x + (ρP x : ℝ) - (ρM x : ℝ))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := (hfj.add hρP).sub hρM
  have hFZ : Integrable (fun x => (fj x + (ρP x : ℝ) - (ρM x : ℝ)) * (zA - zB).value x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine (DE1_integrable_bdd_mul hF (Lp.aestronglyMeasurable (zA - zB).value) (C := 2 * M)
      ?_).congr (Eventually.of_forall fun x => by ring)
    filter_upwards [hZv, hdb] with x h1 h2
    rw [h1, abs_mul]
    nlinarith [hΨb x, abs_nonneg (1 - Ψ x),
      abs_nonneg (Hf (w.value x) - hc (w.value x) * V.value x)]
  have hgZ : Integrable (fun x => dot (g x) (WithLp.ofLp ((zA - zB).grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_dot hp hg (memSobolev_of_sobolevSpace (zA - zB)).2.1
  have hC' : Integrable (fun x =>
      dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp ((zA - zB).grad x)) -
        (fj x + (ρP x : ℝ) - (ρM x : ℝ)) * (zA - zB).value x -
        dot (g x) (WithLp.ofLp ((zA - zB).grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hIZ.sub hFZ).sub hgZ
  have hC'0 : ∫ x in (Ω : Set (Fin n → ℝ)),
      (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp ((zA - zB).grad x)) -
        (fj x + (ρP x : ℝ) - (ρM x : ℝ)) * (zA - zB).value x -
        dot (g x) (WithLp.ofLp ((zA - zB).grad x))) = 0 := by
    have h1 : Integrable (fun x =>
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp ((zA - zB).grad x)) -
          (fj x + (ρP x : ℝ) - (ρM x : ℝ)) * (zA - zB).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) := hIZ.sub hFZ
    rw [integral_sub h1 hgZ, integral_sub hIZ hFZ, hEZ]
    ring
  -- integrability of the pieces of the bound
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) := hpq.ennrealOfReal
  have hDw : AEStronglyMeasurable (fun x => WithLp.ofLp (w.grad x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hAm : AEStronglyMeasurable (fun x => a x (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := aestronglyMeasurable_caratheodory_comp ha hDw
  have hlen : ∀ {U : (Fin n → ℝ) → (Fin n → ℝ)},
      MemLp U (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) →
      MemLp (fun x => len (U x)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun hU => ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp'
        hU).norm.ae_eq
      (Eventually.of_forall fun x => by
        simp only
        rw [norm_ofLp_eq_len]
        rfl)
  have hdotA : ∀ {U : (Fin n → ℝ) → (Fin n → ℝ)},
      MemLp U (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (U x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := fun hU =>
    ((DE1_memLp_flux hp ha hk₀ hgrow w).integrable_mul (hlen hU)).mono'
      (continuous_dot.comp_aestronglyMeasurable (hAm.prodMk hU.aestronglyMeasurable))
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact abs_dot_le _ _)
  have hdotAG : ∀ {U : (Fin n → ℝ) → (Fin n → ℝ)},
      MemLp U (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x)) - g x) (U x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := fun hU =>
    ((hdotA hU).sub (DE1_integrable_dot hp hg hU)).congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]
      rw [dot_sub_left])
  have hξw := (memSobolev_of_sobolevSpace vM).2.1
  have hξ := (memSobolev_of_sobolevSpace V).2.1
  have hDΨ := hmΨ.2.1
  have hdot := DE1_integrable_dot_flux hp ha hk₀ hgrow w
  have hgDw : Integrable (fun x => dot (g x) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := DE1_integrable_dot hp hg
          (memSobolev_of_sobolevSpace w).2.1
  have hYi : Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
      dot (g x) (WithLp.ofLp (w.grad x)) + Eg x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((hdot.sub hgDw).add hEg).congr (Eventually.of_forall fun x => by
      simp only [Pi.add_apply, Pi.sub_apply])
  have hcm : AEStronglyMeasurable (fun x => hc (w.value x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := hcl.continuous.comp_aestronglyMeasurable hwm
  have hζdm : AEStronglyMeasurable (fun x => deriv ζ (w.value x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((measurable_deriv ζ).comp_aemeasurable hwm.aemeasurable).aestronglyMeasurable
  have jL : Integrable (fun x => (1 - Ψ x) *
      dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (vM.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul (hdotA hξw) hΨm (Eventually.of_forall hΨb)
  have j1 : Integrable (fun x => (1 - Ψ x) * dot (g x) (WithLp.ofLp (vM.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul (DE1_integrable_dot hp hg hξw) hΨm (Eventually.of_forall hΨb)
  have j2 : Integrable (fun x => hc (w.value x) *
      ((1 - Ψ x) * dot (a x (WithLp.ofLp (w.grad x)) - g x) (WithLp.ofLp (V.grad x))))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul (DE1_integrable_bdd_mul (hdotAG hξ) hΨm (Eventually.of_forall hΨb))
      hcm (Eventually.of_forall fun x => hcb' _)
  have j3 : Integrable (fun x => (Hf (w.value x) - hc (w.value x) * V.value x) *
      dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul (hdotAG hDΨ) hdm hdb
  have j4 : Integrable (fun x => fj x * ((1 - Ψ x) *
      (Hf (w.value x) - hc (w.value x) * V.value x))) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine (DE1_integrable_bdd_mul hfj (hΨm.mul hdm) (C := 2 * M) ?_).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
    filter_upwards [hdb] with x hx
    simp only [Pi.mul_apply]
    rw [abs_mul]
    nlinarith [hΨb x, abs_nonneg (1 - Ψ x),
      abs_nonneg (Hf (w.value x) - hc (w.value x) * V.value x)]
  have j5 : Integrable (fun x => ((ρP x : ℝ) + (ρM x : ℝ)) * (1 - Ψ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul (hρP.add hρM) hΨm (Eventually.of_forall hΨb)).congr
      (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
  have j6 : Integrable (fun x => (1 - Ψ x) * deriv ζ (w.value x) *
      (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
        dot (g x) (WithLp.ofLp (w.grad x)) + Eg x)) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine DE1_integrable_bdd_mul hYi (hΨm.mul hζdm) (C := 2) (Eventually.of_forall fun x => ?_)
    rw [abs_mul, abs_of_nonneg (hζd _).1]
    nlinarith [hΨb x, abs_nonneg (1 - Ψ x), hζd (w.value x)]
  have j7 : Integrable (fun x => mt (w.value x) * Eg x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hEg ((hmc L).comp_aestronglyMeasurable hwm)
      (Eventually.of_forall fun x => abs_le.2 ⟨by linarith [(hmb L (w.value x)).1],
        (hmb L (w.value x)).2⟩)
  -- the pointwise bound (`DE1_bm_scalar`)
  have hdot0 : ∀ c : Fin n → ℝ, dot c 0 = 0 := fun c => by simp [dot]
  have hpt : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (1 - Ψ x) * dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (vM.grad x)) ≤
      (1 - Ψ x) * dot (g x) (WithLp.ofLp (vM.grad x)) +
      hc (w.value x) *
        ((1 - Ψ x) * dot (a x (WithLp.ofLp (w.grad x)) - g x) (WithLp.ofLp (V.grad x))) +
      (Hf (w.value x) - hc (w.value x) * V.value x) *
        dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1)) +
      fj x * ((1 - Ψ x) * (Hf (w.value x) - hc (w.value x) * V.value x)) +
      2 * M * (((ρP x : ℝ) + (ρM x : ℝ)) * (1 - Ψ x)) +
      2 * M * ((1 - Ψ x) * deriv ζ (w.value x) *
        (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x)) +
      2 * M * (mt (w.value x) * Eg x) +
      (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp ((zA - zB).grad x)) -
        (fj x + (ρP x : ℝ) - (ρM x : ℝ)) * (zA - zB).value x -
        dot (g x) (WithLp.ofLp ((zA - zB).grad x))) := by
    filter_upwards [hZv, hZg, hHd, hZHg, hvL1g, hvLg, hVb, hY, hdb] with x hZvx hZgx hHdx hZHgx
      hvL1gx hvLgx hVbx hYx hdbx
    have hneg : (fun i => -fderiv ℝ Ψ x (Pi.single i 1)) =
        -(fun i => fderiv ℝ Ψ x (Pi.single i 1)) := rfl
    have hHd' : deriv Hf (w.value x) • WithLp.ofLp (w.grad x) = WithLp.ofLp (vM.grad x) -
        M • (WithLp.ofLp (vL1.grad x) - WithLp.ofLp (vL.grad x)) := by
      rw [← hHdx, hZHgx]
    rw [hZgx, hZvx, hHd', hneg]
    -- the strip alternative
    have hS : WithLp.ofLp (vL1.grad x) - WithLp.ofLp (vL.grad x) =
        (if |w.value x| < L + 1 then WithLp.ofLp (w.grad x) else 0) -
          (if |w.value x| < L then WithLp.ofLp (w.grad x) else 0) := by
      rw [hvL1gx, hvLgx]
      split_ifs <;> rfl
    have hstrip : (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (vL1.grad x)) -
          dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (vL.grad x)) -
          (dot (g x) (WithLp.ofLp (vL1.grad x)) - dot (g x) (WithLp.ofLp (vL.grad x))) = 0 ∧
          deriv hc (w.value x) = 0) ∨
        ((dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (vL1.grad x)) -
            dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (vL.grad x)) -
            (dot (g x) (WithLp.ofLp (vL1.grad x)) - dot (g x) (WithLp.ofLp (vL.grad x))) = 0 ∨
          dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (vL1.grad x)) -
            dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (vL.grad x)) -
            (dot (g x) (WithLp.ofLp (vL1.grad x)) - dot (g x) (WithLp.ofLp (vL.grad x))) =
          dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
            dot (g x) (WithLp.ofLp (w.grad x))) ∧
          deriv ζ (w.value x) = 1 ∧ mt (w.value x) = 1) := by
      have e : ∀ c : Fin n → ℝ, dot c (WithLp.ofLp (vL1.grad x)) - dot c (WithLp.ofLp (vL.grad x)) =
          dot c ((if |w.value x| < L + 1 then WithLp.ofLp (w.grad x) else 0) -
            (if |w.value x| < L then WithLp.ofLp (w.grad x) else 0)) := fun c => by
        rw [← hS, DE1_dot_sub_right]
      by_cases h1 : |w.value x| < L
      · have h1' : |w.value x| < L + 1 := by linarith
        have hS0 : (if |w.value x| < L + 1 then WithLp.ofLp (w.grad x) else 0) -
            (if |w.value x| < L then WithLp.ofLp (w.grad x) else 0) = 0 := by
          simp only [h1, h1', ↓reduceIte, sub_self]
        left
        refine ⟨?_, hcd0 _ (Or.inl h1)⟩
        rw [e, e, hS0, hdot0, hdot0, sub_self]
      · by_cases h2 : |w.value x| < L + 1
        · have hS1 : (if |w.value x| < L + 1 then WithLp.ofLp (w.grad x) else 0) -
              (if |w.value x| < L then WithLp.ofLp (w.grad x) else 0) = WithLp.ofLp (w.grad x) := by
            simp only [h1, h2, ↓reduceIte, sub_zero]
          right
          refine ⟨Or.inr ?_, hζd1 _ (not_lt.1 h1) h2.le, hm1 L _ (by linarith [not_lt.1 h1])⟩
          rw [e, e, hS1]
        · have hS0 : (if |w.value x| < L + 1 then WithLp.ofLp (w.grad x) else 0) -
              (if |w.value x| < L then WithLp.ofLp (w.grad x) else 0) = 0 := by
            simp only [h1, h2, ↓reduceIte, sub_self]
          by_cases h3 : |w.value x| ≤ L + 1
          · right
            refine ⟨Or.inl ?_, hζd1 _ (not_lt.1 h1) h3, hm1 L _ (by linarith [not_lt.1 h1])⟩
            rw [e, e, hS0, hdot0, hdot0, sub_self]
          · left
            refine ⟨?_, hcd0 _ (Or.inr (not_le.1 h3))⟩
            rw [e, e, hS0, hdot0, hdot0, sub_self]
    have hφ : |(1 - Ψ x) * V.value x| ≤ M * (1 - Ψ x) := by
      rw [abs_mul, abs_of_nonneg (by linarith [hΨ01 x] : (0 : ℝ) ≤ 1 - Ψ x)]
      nlinarith [hΨ01 x]
    exact DE1_bm_point hM (by linarith [hΨ01 x] : (0 : ℝ) ≤ 1 - Ψ x)
      (by linarith [hΨ01 x] : 1 - Ψ x ≤ 1) hdbx hφ (hcd (w.value x)) (ρP x).2 (ρM x).2 (hEg0 x)
      (hYx (WithLp.ofLp (w.grad x))) (hζd (w.value x)).1 (hmb L (w.value x)).1 hstrip
  -- integrate
  have s1 : Integrable (fun x => (1 - Ψ x) * dot (g x) (WithLp.ofLp (vM.grad x)) +
      hc (w.value x) *
        ((1 - Ψ x) * dot (a x (WithLp.ofLp (w.grad x)) - g x) (WithLp.ofLp (V.grad x))))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := j1.add j2
  have s2 : Integrable (fun x => (1 - Ψ x) * dot (g x) (WithLp.ofLp (vM.grad x)) +
      hc (w.value x) *
        ((1 - Ψ x) * dot (a x (WithLp.ofLp (w.grad x)) - g x) (WithLp.ofLp (V.grad x))) +
      (Hf (w.value x) - hc (w.value x) * V.value x) *
        dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := s1.add j3
  have s3 : Integrable (fun x => (1 - Ψ x) * dot (g x) (WithLp.ofLp (vM.grad x)) +
      hc (w.value x) *
        ((1 - Ψ x) * dot (a x (WithLp.ofLp (w.grad x)) - g x) (WithLp.ofLp (V.grad x))) +
      (Hf (w.value x) - hc (w.value x) * V.value x) *
        dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1)) +
      fj x * ((1 - Ψ x) * (Hf (w.value x) - hc (w.value x) * V.value x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := s2.add j4
  have s4 : Integrable (fun x => (1 - Ψ x) * dot (g x) (WithLp.ofLp (vM.grad x)) +
      hc (w.value x) *
        ((1 - Ψ x) * dot (a x (WithLp.ofLp (w.grad x)) - g x) (WithLp.ofLp (V.grad x))) +
      (Hf (w.value x) - hc (w.value x) * V.value x) *
        dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1)) +
      fj x * ((1 - Ψ x) * (Hf (w.value x) - hc (w.value x) * V.value x)) +
      2 * M * (((ρP x : ℝ) + (ρM x : ℝ)) * (1 - Ψ x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := s3.add (j5.const_mul _)
  have s5 : Integrable (fun x => (1 - Ψ x) * dot (g x) (WithLp.ofLp (vM.grad x)) +
      hc (w.value x) *
        ((1 - Ψ x) * dot (a x (WithLp.ofLp (w.grad x)) - g x) (WithLp.ofLp (V.grad x))) +
      (Hf (w.value x) - hc (w.value x) * V.value x) *
        dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1)) +
      fj x * ((1 - Ψ x) * (Hf (w.value x) - hc (w.value x) * V.value x)) +
      2 * M * (((ρP x : ℝ) + (ρM x : ℝ)) * (1 - Ψ x)) +
      2 * M * ((1 - Ψ x) * deriv ζ (w.value x) *
        (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := s4.add (j6.const_mul _)
  have s6 : Integrable (fun x => (1 - Ψ x) * dot (g x) (WithLp.ofLp (vM.grad x)) +
      hc (w.value x) *
        ((1 - Ψ x) * dot (a x (WithLp.ofLp (w.grad x)) - g x) (WithLp.ofLp (V.grad x))) +
      (Hf (w.value x) - hc (w.value x) * V.value x) *
        dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1)) +
      fj x * ((1 - Ψ x) * (Hf (w.value x) - hc (w.value x) * V.value x)) +
      2 * M * (((ρP x : ℝ) + (ρM x : ℝ)) * (1 - Ψ x)) +
      2 * M * ((1 - Ψ x) * deriv ζ (w.value x) *
        (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x)) +
      2 * M * (mt (w.value x) * Eg x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := s5.add (j7.const_mul _)
  refine (integral_mono_ae jL (s6.add hC') hpt).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add s6 hC', hC'0, add_zero, integral_add s5 (j7.const_mul _),
    integral_add s4 (j6.const_mul _), integral_add s3 (j5.const_mul _), integral_add s2 j4,
    integral_add s1 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
    integral_const_mul]

end PLaplace.DMOP

end
