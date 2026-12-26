/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.Sosilem.BallEnergy
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Paper.Prelim.Energylem.Dirichlet
public import LeanPool.SolaUnique.Paper.Prelim.Energylem
public import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure

/-! # Sosilem: Ball Domain -/

public section

open MeasureTheory Topology TopologicalSpace

namespace PLaplace.Paper

private theorem abs_len_sub_le {n : ℕ} (y z : Fin n → ℝ) :
    |len y - len z| ≤ len (y - z) := by
  simp only [← norm_toLp_eq_len, WithLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

private theorem ball_lipschitz {n : ℕ} (x₀ : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    IsLipschitzDomain (euclidBall x₀ r : Set (Fin n → ℝ)) := by
  intro x hx
  rw [frontier, (euclidBall x₀ r).isOpen.interior_eq] at hx
  have hclosed : IsClosed {z : Fin n → ℝ | len (z - x₀) ≤ r} :=
    isClosed_le (continuous_len.comp (continuous_id.sub continuous_const)) continuous_const
  have hx₀ : len (x - x₀) = r :=
    le_antisymm (closure_minimal (fun _ hz => (show len (_ - x₀) < r from hz).le)
      hclosed hx.1) (le_of_not_gt hx.2)
  let e := r⁻¹ • (x₀ - x)
  have he : len e = 1 := by
    dsimp only [e]
    rw [len_smul_of_nonneg (inv_nonneg.mpr hr.le), len_sub_comm, hx₀, inv_mul_cancel₀ hr.ne']
  have heq : r • e = x₀ - x := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let S (y : Fin n → ℝ) := Real.sqrt (r ^ 2 - len y ^ 2)
  have hS (y : Fin n → ℝ) (hy : len y < r / 2) :
      S y ^ 2 = r ^ 2 - len y ^ 2 ∧ r / 2 ≤ S y := by
    have hn := len_nonneg y
    have hsq : len y ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ hn hy.le 2
    have hs : S y ^ 2 = r ^ 2 - len y ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg r])
    exact ⟨hs, by
      have hSn : 0 ≤ S y := Real.sqrt_nonneg _
      by_contra! h
      have hh : S y ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ hSn h.le 2
      linarith [sq_pos_of_pos hr]⟩
  -- The graph is the near hemisphere, extended radially as a constant beyond radius r/2.
  let R (y : Fin n → ℝ) := min (len y) (r / 2)
  let Γ (y : Fin n → ℝ) := r - Real.sqrt (r ^ 2 - R y ^ 2)
  refine ⟨e, he, r / 2, r / 2, 1, by positivity, by positivity, zero_le_one, Γ, ?_, ?_, ?_⟩
  · simp only [Γ, R, len_zero, min_eq_left (show 0 ≤ r / 2 by positivity),
      zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, Real.sqrt_sq hr.le, sub_self]
  · intro y z _ _
    have hR (a : Fin n → ℝ) : 0 ≤ R a ∧ R a ≤ r / 2 :=
      ⟨le_min (len_nonneg a) (by positivity), min_le_right _ _⟩
    let A := Real.sqrt (r ^ 2 - R y ^ 2)
    let B := Real.sqrt (r ^ 2 - R z ^ 2)
    have hroot (a : Fin n → ℝ) :
        Real.sqrt (r ^ 2 - R a ^ 2) ^ 2 = r ^ 2 - R a ^ 2 ∧
        r / 2 ≤ Real.sqrt (r ^ 2 - R a ^ 2) := by
      have hs : R a ^ 2 ≤ (r / 2) ^ 2 := by
        exact pow_le_pow_left₀ (hR a).1 (hR a).2 2
      have hnon : 0 ≤ r ^ 2 - R a ^ 2 := by linarith [sq_nonneg r]
      refine ⟨Real.sq_sqrt hnon, (Real.le_sqrt (by positivity) hnon).2 ?_⟩
      linarith [sq_nonneg r]
    have hmin : |R y - R z| ≤ |len y - len z| := by
      dsimp only [R]
      rcases le_total (len y) (r / 2) with hy | hy <;>
        rcases le_total (len z) (r / 2) with hz | hz
      · rw [min_eq_left hy, min_eq_left hz]
      · rw [min_eq_left hy, min_eq_right hz, abs_of_nonpos (sub_nonpos.mpr hy),
          abs_of_nonpos (sub_nonpos.mpr (hy.trans hz))]
        linarith
      · rw [min_eq_right hy, min_eq_left hz, abs_of_nonneg (sub_nonneg.mpr hz),
          abs_of_nonneg (sub_nonneg.mpr (hz.trans hy))]
        linarith
      · rw [min_eq_right hy, min_eq_right hz, sub_self, abs_zero]
        exact abs_nonneg _
    have hdiff : (A - B) * (A + B) = (R z - R y) * (R z + R y) := by
      have h1 : A ^ 2 = r ^ 2 - R y ^ 2 := (hroot y).1
      have h2 : B ^ 2 = r ^ 2 - R z ^ 2 := (hroot z).1
      linear_combination h1 - h2
    have hAB : r ≤ A + B := by linarith [(hroot y).2, (hroot z).2]
    have hRsum : 0 ≤ R z + R y := add_nonneg (hR z).1 (hR y).1
    have habs : |A - B| * (A + B) = |R y - R z| * (R z + R y) := by
      have h := congrArg abs hdiff
      rw [abs_mul, abs_mul, abs_of_nonneg (hr.le.trans hAB), abs_of_nonneg hRsum,
        abs_sub_comm (R z) (R y)] at h
      exact h
    change |r - A - (r - B)| ≤ 1 * _
    rw [show r - A - (r - B) = B - A by ring, abs_sub_comm B A, one_mul]
    apply le_of_mul_le_mul_right _ hr
    calc
      |A - B| * r ≤ |A - B| * (A + B) :=
        mul_le_mul_of_nonneg_left hAB (abs_nonneg _)
      _ = |R y - R z| * (R z + R y) := habs
      _ ≤ len (y - z) * r :=
        mul_le_mul (hmin.trans (abs_len_sub_le y z)) (by linarith [(hR z).2, (hR y).2])
          hRsum (len_nonneg _)
  · intro y t hy hylen ht
    have hΓ : Γ y = r - S y := by
      dsimp only [Γ, R, S]
      rw [min_eq_left hylen.le]
    have htrans : x + y + t • e - x₀ = y + (t - r) • e := by
      rw [sub_smul, heq]
      abel
    have hsq (a : Fin n → ℝ) : len a ^ 2 = dot a a :=
      Real.sq_sqrt (dot_self_nonneg a)
    have hee : dot e e = 1 := by rw [← hsq, he, one_pow]
    have horth : dot e y = 0 := by
      simpa only [dot, mul_comm] using hy
    have hadd (a d : Fin n → ℝ) : dot (a + d) (a + d) =
        dot a a + dot a d + (dot d a + dot d d) := by
      simp only [dot, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, add_assoc]
      abel
    have hcomm (a d : Fin n → ℝ) : dot a d = dot d a :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hlen : len (y + (t - r) • e) ^ 2 = len y ^ 2 + (t - r) ^ 2 := by
      rw [hsq, hadd, dot_smul y e, hy, hcomm ((t - r) • e) y, dot_smul y e, hy,
        dot_smul ((t - r) • e) e, hcomm ((t - r) • e) e, dot_smul e e, hee, hsq]
      ring
    change len (x + y + t • e - x₀) < r ↔ Γ y < t
    rw [htrans, hΓ]
    have ht' : 0 ≤ r - t := by linarith [(abs_lt.mp ht).2]
    have hS₀ : 0 ≤ S y := Real.sqrt_nonneg _
    have hcompare : len (y + (t - r) • e) ^ 2 < r ^ 2 ↔ (r - t) ^ 2 < S y ^ 2 := by
      rw [hlen, (hS y hylen).1, show (t - r) ^ 2 = (r - t) ^ 2 by ring]
      constructor <;> intro h <;> linarith
    rw [← sq_lt_sq₀ (len_nonneg _) hr.le, hcompare, sq_lt_sq₀ ht' hS₀]
    constructor <;> intro h <;> linarith


private theorem centered_growth {n : ℕ} (B : Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure B p hp hpn ν Λ b) (hνΛ : ν < Λ + 1) :
    SatisfiesGrowth B p hp hpn ν (Λ + 1) hb.2.1 hνΛ b := by
  filter_upwards [hb.2.2.2.2] with x hx z z₁ z₂
  exact ⟨(hx z z₁ z₂).1.trans (by
    have hΛ : 0 ≤ Λ := zero_le_one.trans hb.2.2.2.1
    have hz := Real.rpow_nonneg (len_nonneg z) (p - 1)
    calc
      Λ * len z ^ (p - 1) ≤ (Λ + 1) * len z ^ (p - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hz
      _ ≤ (Λ + 1) * (1 + len z ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)), (hx z z₁ z₂).2⟩

private theorem ball_energy_existence {n : ℕ} (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure (euclidBall x₀ r) p hp hpn ν Λ b) :
    letI : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
    let B := euclidBall x₀ r
    let W := SobolevSpace B p
    let V := ↥(zeroTraceSubspace B p)
    let μ := volume.restrict (B : Set (Fin n → ℝ))
    let solves (F : V →L[ℝ] ℝ) (U : W) :=
      ∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp (U.grad x)))
          (WithLp.ofLp ((φ : W).grad x))
        Integrable f μ ∧ ∫ x, f x ∂μ = F φ
    (∀ F : V →L[ℝ] ℝ, ∃! U : W, U ∈ zeroTraceSubspace B p ∧ solves F U) := by
  let : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
  let B := euclidBall x₀ r
  let hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)
  have hc : IsConnected (B : Set (Fin n → ℝ)) :=
    ⟨⟨x₀, mem_euclidBall_self x₀ hr⟩, @PLaplace.isPreconnected_ball n x₀ r hr⟩
  have hBL := ball_lipschitz x₀ hr
  have hνΛ : ν < Λ + 1 := by linarith [hb.2.2.1, hb.2.2.2.1]
  have hg := centered_growth B p hp hpn ν Λ b hb hνΛ
  dsimp only
  intro F
  have h := (energylem.dirichlet B p hB hc hBL hp hpn ν (Λ + 1) hb.2.1 hνΛ b hb.1 hg F 0).2
  refine (existsUnique_congr ?_).mp h
  intro U
  exact and_congr (Submodule.Quotient.mk_eq_zero (zeroTraceSubspace B p)) Iff.rfl

private theorem ball_energy_stability {n : ℕ} (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure (euclidBall x₀ r) p hp hpn ν Λ b) :
    letI : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
    let B := euclidBall x₀ r
    let W := SobolevSpace B p
    let V := ↥(zeroTraceSubspace B p)
    let μ := volume.restrict (B : Set (Fin n → ℝ))
    let solves (F : V →L[ℝ] ℝ) (U : W) :=
      ∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp (U.grad x)))
          (WithLp.ofLp ((φ : W).grad x))
        Integrable f μ ∧ ∫ x, f x ∂μ = F φ
    (∃ c > 0, ∀ (F₁ F₂ : V →L[ℝ] ℝ) (U₁ U₂ : V),
      solves F₁ U₁ → solves F₂ U₂ →
      ‖(U₁ : W) - (U₂ : W)‖ ^ (p - 1) ≤ c * ‖F₁ - F₂‖) := by
  let : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
  let B := euclidBall x₀ r
  let hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)
  have hc : IsConnected (B : Set (Fin n → ℝ)) :=
    ⟨⟨x₀, mem_euclidBall_self x₀ hr⟩, @PLaplace.isPreconnected_ball n x₀ r hr⟩
  have hBL := ball_lipschitz x₀ hr
  have hνΛ : ν < Λ + 1 := by linarith [hb.2.2.1, hb.2.2.2.1]
  have hg := centered_growth B p hp hpn ν Λ b hb hνΛ
  obtain ⟨c, hc₀, h⟩ := energylem B hB hc hBL p hp hpn ν hb.2.1
  obtain ⟨_, _, h⟩ := h (Λ + 1) hνΛ
  have hs := (h b hb.1 hg).2.2.1
  refine ⟨c, hc₀, fun F₁ F₂ U₁ U₂ h₁ h₂ => ?_⟩
  have he : (Submodule.Quotient.mk (U₁ : SobolevSpace B p) : TraceSpace B hB hBL p) =
      Submodule.Quotient.mk (U₂ : SobolevSpace B p) :=
    ((Submodule.Quotient.mk_eq_zero _).2 U₁.property).trans
      ((Submodule.Quotient.mk_eq_zero _).2 U₂.property).symm
  exact hs F₁ F₂ U₁ U₂ h₁ h₂ he

private theorem ball_energy_measures {n : ℕ} (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (p : ℝ) (hp : 2 < p) (hpn : p < n) :
    letI : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
    let B := euclidBall x₀ r
    let hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)
    let W := SobolevSpace B p
    let V := ↥(zeroTraceSubspace B p)
    let μ := volume.restrict (B : Set (Fin n → ℝ))
    ∃ hBL : IsLipschitzDomain (B : Set (Fin n → ℝ)),
      ∀ κ : SignedMeasure B, IsBallEnergyMeasure x₀ r hr p κ →
        (∀ E : Set B, MeasurableSet E → IsPolar p (Subtype.val '' E) →
          κ.totalVariation E = 0) ∧
        ∀ L : V →L[ℝ] ℝ, IsEnergyPairing .dirichlet B hB hBL p κ L →
        ∀ w : V, MemLp (w : W).value ⊤ μ →
        ∀ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p .dirichlet B hB hBL (w : W) f →
          κ.Integrable (fun x => f (x : Fin n → ℝ)) ∧ L w = ∫ᵛ x, f (x : Fin n → ℝ) ∂<•κ := by
  let : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
  let B := euclidBall x₀ r
  let hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)
  have hc : IsConnected (B : Set (Fin n → ℝ)) :=
    ⟨⟨x₀, mem_euclidBall_self x₀ hr⟩, @PLaplace.isPreconnected_ball n x₀ r hr⟩
  have hBL := ball_lipschitz x₀ hr
  refine ⟨hBL, fun κ hκ => ?_⟩
  obtain ⟨hDiffuse, _, hPair⟩ := (energylem_measure B hB hc hBL p hp hpn).1 .dirichlet κ hκ
  exact ⟨hDiffuse, hPair⟩

/-- `sosilem#ball-domain`: zero-trace energy solutions on the ball
exist uniquely and satisfy dual-norm stability. Ball energy measures are diffuse, and every
energy pairing on a bounded test is integration against its quasi continuous representative. -/
theorem sosilem.ball_domain {n : ℕ} (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure (euclidBall x₀ r) p hp hpn ν Λ b) :
    letI : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
    let B := euclidBall x₀ r
    let hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)
    let W := SobolevSpace B p
    let V := ↥(zeroTraceSubspace B p)
    let μ := volume.restrict (B : Set (Fin n → ℝ))
    let solves (F : V →L[ℝ] ℝ) (U : W) :=
      ∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp (U.grad x)))
          (WithLp.ofLp ((φ : W).grad x))
        Integrable f μ ∧ ∫ x, f x ∂μ = F φ
    (∀ F : V →L[ℝ] ℝ, ∃! U : W, U ∈ zeroTraceSubspace B p ∧ solves F U) ∧
    (∃ c > 0, ∀ (F₁ F₂ : V →L[ℝ] ℝ) (U₁ U₂ : V),
      solves F₁ U₁ → solves F₂ U₂ →
      ‖(U₁ : W) - (U₂ : W)‖ ^ (p - 1) ≤ c * ‖F₁ - F₂‖) ∧
    ∃ hBL : IsLipschitzDomain (B : Set (Fin n → ℝ)),
      ∀ κ : SignedMeasure B, IsBallEnergyMeasure x₀ r hr p κ →
        (∀ E : Set B, MeasurableSet E → IsPolar p (Subtype.val '' E) →
          κ.totalVariation E = 0) ∧
        ∀ L : V →L[ℝ] ℝ, IsEnergyPairing .dirichlet B hB hBL p κ L →
        ∀ w : V, MemLp (w : W).value ⊤ μ →
        ∀ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p .dirichlet B hB hBL (w : W) f →
          κ.Integrable (fun x => f (x : Fin n → ℝ)) ∧ L w = ∫ᵛ x, f (x : Fin n → ℝ) ∂<•κ := by
  exact ⟨ball_energy_existence x₀ r hr p hp hpn ν Λ b hb,
    ball_energy_stability x₀ r hr p hp hpn ν Λ b hb, ball_energy_measures x₀ r hr p hp hpn⟩

end PLaplace.Paper

end
