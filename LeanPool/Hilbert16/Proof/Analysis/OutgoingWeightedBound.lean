/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Weighted bounds for outgoing trajectories -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16

/-- Outgoing normalized coordinate errors preserve a weighted power bound.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2 items 4–5. DAG: `G09E_OutgoingWeightedBound`.

Choose a common radius with `J*t^η < 1/2` and `(3*M/2)*t^ν_min < δ`.
Then `z=B*t^ν*(1+u)` is positive and lies in the domain of `q`. Differentiating
its explicit expression gives `t*z'=ν*z+B*t^ν*(t*u')`. Since `1+u>1/2`, this
implies `|t*z'| ≤ L*z`, where `L=|ν_max|+2*J+1`. The chain rule therefore gives
`|q(z)|+|t*(q∘z)'| ≤ (1+L)*A*z ≤ (1+L)*A*(3*M/2)*t^η`.
Here `t^ν≤t^ν_min≤t^η` on the chosen interval below one. The product rule and
`|u|,|q(z)|≤1/2` bound the final error `(1+u)*(1+q(z))-1` and its weighted
derivative by three halves of the sum of the two error bounds. All constants
precede the choice of the parameter; no parameter topology is needed.
-/
theorem outgoing_weighted_bound
    {E : Type*} (P : Set E) (ν B : E → ℝ) (ν_min ν_max M : ℝ)
    (hν_min : 0 < ν_min) (hM : 0 < M)
    (hν : ∀ p ∈ P, ν_min ≤ ν p ∧ ν p ≤ ν_max)
    (hB : ∀ p ∈ P, 0 < B p ∧ B p ≤ M)
    (ρ η J δ A : ℝ) (hρ : 0 < ρ) (hη : 0 < η) (hην : η ≤ ν_min)
    (hJ : 0 ≤ J) (hδ : 0 < δ) (hA : 0 ≤ A)
    (u q : E → ℝ → ℝ)
    (hu : ∀ p ∈ P, DifferentiableOn ℝ (u p) (Ioo 0 ρ))
    (hub : ∀ p ∈ P, ∀ t ∈ Ioo 0 ρ,
      |u p t| + |t * deriv (u p) t| ≤ J * t ^ η)
    (hq : ∀ p ∈ P, DifferentiableOn ℝ (q p) (Ioo 0 δ))
    (hqb : ∀ p ∈ P, ∀ t ∈ Ioo 0 δ,
      |q p t| + |t * deriv (q p) t| ≤ A * t ∧ |q p t| ≤ 1 / 2) :
    let z := fun p t ↦ B p * t ^ ν p * (1 + u p t)
    let ε := fun p t ↦ (1 + u p t) * (1 + q p (z p t)) - 1
    ∃ s K : ℝ, 0 < s ∧ s ≤ ρ ∧ 0 < K ∧
      (∀ p ∈ P, ∀ t ∈ Ioo 0 s, z p t ∈ Ioo 0 δ) ∧
      (∀ p ∈ P, ∀ t ∈ Ioo 0 s,
        |ε p t| + |t * deriv (ε p) t| ≤ K * t ^ η) := by
  dsimp only
  let z := fun p t ↦ B p * t ^ ν p * (1 + u p t)
  let Q := fun p t ↦ q p (z p t)
  let ε := fun p t ↦ (1 + u p t) * (1 + Q p t) - 1
  let Z : ℝ := 3 * M / 2
  let L : ℝ := |ν_max| + 2 * J + 1
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hlim₁ : Tendsto (fun t : ℝ ↦ J * t ^ η) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.rpow_const_nhds_zero hη).const_mul J
  have hlim₂ : Tendsto (fun t : ℝ ↦ Z * t ^ ν_min) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.rpow_const_nhds_zero hν_min).const_mul Z
  obtain ⟨l₁, s₁, hs₁, hb₁⟩ :=
    (hlim₁.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_Ioo_subset
  obtain ⟨l₂, s₂, hs₂, hb₂⟩ :=
    (hlim₂.eventually (gt_mem_nhds hδ)).exists_Ioo_subset
  let s := min ρ (min 1 (min s₁ s₂))
  have hs : 0 < s := lt_min hρ (lt_min zero_lt_one (lt_min hs₁.2 hs₂.2))
  have hsρ : s ≤ ρ := min_le_left _ _
  have htdata : ∀ t ∈ Ioo 0 s,
      t ∈ Ioo 0 ρ ∧ t ≤ 1 ∧ J * t ^ η < 1 / 2 ∧ Z * t ^ ν_min < δ := by
    intro t ht
    have h₁ : t < min 1 (min s₁ s₂) := ht.2.trans_le (min_le_right _ _)
    have h₂ : t < min s₁ s₂ := h₁.trans_le (min_le_right _ _)
    exact ⟨⟨ht.1, ht.2.trans_le hsρ⟩, (h₁.trans_le (min_le_left _ _)).le,
      hb₁ ⟨hs₁.1.trans ht.1, h₂.trans_le (min_le_left _ _)⟩,
      hb₂ ⟨hs₂.1.trans ht.1, h₂.trans_le (min_le_right _ _)⟩⟩
  have hdata : ∀ p ∈ P, ∀ t ∈ Ioo 0 s,
      |u p t| < 1 / 2 ∧ |t * deriv (u p) t| ≤ J ∧
      0 < z p t ∧ z p t ≤ Z * t ^ ν_min := by
    intro p hp t ht
    obtain ⟨htρ, ht1, hsmall, _⟩ := htdata t ht
    have hb := hub p hp t htρ
    have htp : 0 < t ^ ν p := Real.rpow_pos_of_pos ht.1 _
    have hue : |u p t| < 1 / 2 := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _))
      (hb.trans_lt hsmall)
    have huabs := abs_lt.mp hue
    have htη : t ^ η ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ht.1 ht1 hη.le
    have huJ : |t * deriv (u p) t| ≤ J := by nlinarith [abs_nonneg (u p t)]
    have hzpos : 0 < z p t := mul_pos (mul_pos (hB p hp).1 htp) (by linarith)
    refine ⟨hue, huJ, hzpos, ?_⟩
    have htν := Real.rpow_le_rpow_of_exponent_ge ht.1 ht1 (hν p hp).1
    calc
      z p t ≤ B p * t ^ ν p * (3 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hB p hp).1.le htp.le)
      _ ≤ M * t ^ ν_min * (3 / 2) := by gcongr; exact (hB p hp).2
      _ = Z * t ^ ν_min := by dsimp [Z]; ring
  have hdom : ∀ p ∈ P, ∀ t ∈ Ioo 0 s, z p t ∈ Ioo 0 δ := by
    intro p hp t ht
    exact ⟨(hdata p hp t ht).2.2.1,
      (hdata p hp t ht).2.2.2.trans_lt (htdata t ht).2.2.2⟩
  have hzder : ∀ p ∈ P, ∀ t ∈ Ioo 0 s,
      HasDerivAt (z p)
        (B p * (ν p * t ^ (ν p - 1)) * (1 + u p t) +
          B p * t ^ ν p * deriv (u p) t) t := by
    intro p hp t ht
    have hud := ((hu p hp) t (htdata t ht).1).differentiableAt
      (isOpen_Ioo.mem_nhds (htdata t ht).1)
    exact ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht.1))).const_mul (B p)).mul
      (hud.hasDerivAt.const_add 1)
  have hzbound : ∀ p ∈ P, ∀ t ∈ Ioo 0 s, |t * deriv (z p) t| ≤ L * z p t := by
    intro p hp t ht
    obtain ⟨huabs, huJ, hzpos, _⟩ := hdata p hp t ht
    have hbt : 0 < B p * t ^ ν p := mul_pos (hB p hp).1 (Real.rpow_pos_of_pos ht.1 _)
    have hνpos : 0 < ν p := hν_min.trans_le (hν p hp).1
    have hpw : t * t ^ (ν p - 1) = t ^ ν p := by
      conv_lhs => lhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht.1]
      congr 1
      ring
    have hid : t * deriv (z p) t = ν p * z p t +
        B p * t ^ ν p * (t * deriv (u p) t) := by
      rw [(hzder p hp t ht).deriv]
      dsimp [z]
      calc
        _ = B p * ν p * (t * t ^ (ν p - 1)) * (1 + u p t) +
            B p * t ^ ν p * (t * deriv (u p) t) := by ring
        _ = _ := by rw [hpw]; ring
    have hhalf : B p * t ^ ν p ≤ 2 * z p t := by
      dsimp [z]
      nlinarith [(abs_lt.mp huabs).1]
    rw [hid]
    calc
      _ ≤ |ν p * z p t| + |B p * t ^ ν p * (t * deriv (u p) t)| := abs_add_le _ _
      _ = ν p * z p t + (B p * t ^ ν p) * |t * deriv (u p) t| := by
        rw [abs_of_pos (mul_pos hνpos hzpos), abs_mul, abs_of_pos hbt]
      _ ≤ L * z p t := by
        have hn : ν p ≤ |ν_max| := (hν p hp).2.trans (le_abs_self _)
        dsimp [L]
        nlinarith [mul_le_mul_of_nonneg_left huJ hbt.le,
          mul_le_mul_of_nonneg_right hhalf hJ,
          mul_le_mul_of_nonneg_right hn hzpos.le]
  let Q₁ := (1 + L) * A * Z
  have hQ₁ : 0 ≤ Q₁ := by dsimp [Q₁]; positivity
  have hQder : ∀ p ∈ P, ∀ t ∈ Ioo 0 s,
      HasDerivAt (Q p) (deriv (q p) (z p t) * deriv (z p) t) t := by
    intro p hp t ht
    exact (((hq p hp) _ (hdom p hp t ht)).differentiableAt
      (isOpen_Ioo.mem_nhds (hdom p hp t ht))).hasDerivAt.comp t
      (hzder p hp t ht).differentiableAt.hasDerivAt
  have hQbound : ∀ p ∈ P, ∀ t ∈ Ioo 0 s,
      |Q p t| + |t * deriv (Q p) t| ≤ Q₁ * t ^ η ∧ |Q p t| ≤ 1 / 2 := by
    intro p hp t ht
    have hqb' := hqb p hp _ (hdom p hp t ht)
    have hzpos := (hdom p hp t ht).1
    have hd : |t * deriv (Q p) t| ≤ L * |z p t * deriv (q p) (z p t)| := by
      rw [(hQder p hp t ht).deriv]
      calc
        _ = |deriv (q p) (z p t)| * |t * deriv (z p) t| := by
          rw [← abs_mul]; congr 1; ring
        _ ≤ |deriv (q p) (z p t)| * (L * z p t) :=
          mul_le_mul_of_nonneg_left (hzbound p hp t ht) (abs_nonneg _)
        _ = _ := by rw [abs_mul, abs_of_pos hzpos]; ring
    have hzη : z p t ≤ Z * t ^ η := (hdata p hp t ht).2.2.2.trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht.1 (htdata t ht).2.1 hην) hZ.le)
    refine ⟨?_, hqb'.2⟩
    calc
      _ ≤ (1 + L) * (|q p (z p t)| + |z p t * deriv (q p) (z p t)|) := by
        dsimp [Q]
        nlinarith [mul_nonneg hL (abs_nonneg (q p (z p t))),
          abs_nonneg (z p t * deriv (q p) (z p t))]
      _ ≤ (1 + L) * (A * z p t) := mul_le_mul_of_nonneg_left hqb'.1 (by positivity)
      _ ≤ (1 + L) * (A * (Z * t ^ η)) := by gcongr
      _ = Q₁ * t ^ η := by dsimp [Q₁]; ring
  refine ⟨s, 1 + 3 / 2 * (J + Q₁), hs, hsρ, by positivity, hdom, ?_⟩
  intro p hp t ht
  have hud := ((hu p hp) t (htdata t ht).1).differentiableAt
    (isOpen_Ioo.mem_nhds (htdata t ht).1)
  have hed : HasDerivAt (ε p)
      (deriv (u p) t * (1 + Q p t) + (1 + u p t) * deriv (Q p) t) t :=
    ((hud.hasDerivAt.const_add 1).mul
      ((hQder p hp t ht).differentiableAt.hasDerivAt.const_add 1)).sub_const 1
  have hub' := hub p hp t (htdata t ht).1
  have hQb := hQbound p hp t ht
  have huabs := (hdata p hp t ht).1.le
  have hU : |1 + u p t| ≤ 3 / 2 := by
    calc
      _ ≤ |1| + |u p t| := abs_add_le _ _
      _ ≤ 3 / 2 := by norm_num; linarith
  have hQ : |1 + Q p t| ≤ 3 / 2 := by
    calc
      _ ≤ |1| + |Q p t| := abs_add_le _ _
      _ ≤ 3 / 2 := by norm_num; linarith [hQb.2]
  have heval : |ε p t| ≤ 3 / 2 * |u p t| + |Q p t| := by
    have heq : ε p t = u p t * (1 + Q p t) + Q p t := by dsimp [ε]; ring
    rw [heq]
    exact (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (u p t)])
  have heder : |t * deriv (ε p) t| ≤
      3 / 2 * (|t * deriv (u p) t| + |t * deriv (Q p) t|) := by
    rw [hed.deriv]
    calc
      _ = |(t * deriv (u p) t) * (1 + Q p t) +
          (1 + u p t) * (t * deriv (Q p) t)| := by congr 1; ring
      _ ≤ |t * deriv (u p) t| * |1 + Q p t| +
          |1 + u p t| * |t * deriv (Q p) t| := by
        simpa only [abs_mul] using abs_add_le
          ((t * deriv (u p) t) * (1 + Q p t))
          ((1 + u p t) * (t * deriv (Q p) t))
      _ ≤ _ := by nlinarith [abs_nonneg (t * deriv (u p) t),
          abs_nonneg (t * deriv (Q p) t)]
  change |ε p t| + |t * deriv (ε p) t| ≤ _
  nlinarith [abs_nonneg (Q p t), Real.rpow_pos_of_pos ht.1 η]

end Hilbert16
