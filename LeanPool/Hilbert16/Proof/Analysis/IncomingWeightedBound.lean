/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.UniformRpowNearOne

/-! # Incoming Weighted Bound -/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16

private theorem abs_mul_one_add_sub_one_le (f e errorBound factorBound : ℝ)
    (herror : |1 + e| ≤ 1 + errorBound) (hfactor : 1 ≤ factorBound) :
    |f * (1 + e) - 1| ≤ (1 + errorBound) * |f - 1| + factorBound * |e| := by
  have heq : f * (1 + e) - 1 = (f - 1) * (1 + e) + e := by ring
  rw [heq]
  calc
    _ ≤ |(f - 1) * (1 + e)| + |e| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, mul_comm (1 + errorBound) |f - 1|]
      apply add_le_add (mul_le_mul_of_nonneg_left herror (abs_nonneg _))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor (abs_nonneg e)

/-- Incoming normalized regular coordinates preserve a weighted error bound.

Source: source §2.4, lines 269–274; `coord/PROOF_ROUTE.md`, Section 2 items 4–5.
DAG: `G09E_IncomingWeightedBound`.

Set `h=a*t*(1+r)` and choose a radius below `δ,1,t₀/(3*M/2+1)`.
The Taylor half-bound implies `0<h≤(3*M/2)*t<t₀`. Differentiation gives
`t*h'=h+a*t*(t*r')`, so `|t*h'|≤(1+2*A)*h`. For `E=e∘h`, the chain rule
therefore bounds `|E|+|t*E'|` by `(2+2*A)*K*(3*M/2)^η*t^η`.
The uniform real-power lemma on `[1/2,3/2]` gives, for `F=(1+r)^ν`,
`|F-1|+|t*F'|≤D*A*t`. In particular `|F|≤1+D*A`. Now differentiate
`u=F*(1+E)-1`, expand `u=(F-1)*(1+E)+E`, and apply triangle inequalities.
Use `t≤t^η≤1` to absorb the incoming Taylor error without changing η.
Every estimate is uniform in the parameter, whose space needs no topology.
-/
theorem incoming_weighted_bound
    {E : Type*} (P : Set E) (ν a : E → ℝ) (lo hi M : ℝ) (hM : 0 < M)
    (hν : ∀ p ∈ P, ν p ∈ Icc lo hi)
    (ha : ∀ p ∈ P, 0 < a p ∧ a p ≤ M)
    (δ A t₀ η K : ℝ) (hδ : 0 < δ) (hA : 0 ≤ A) (ht₀ : 0 < t₀)
    (hη : 0 < η) (hη_one : η ≤ 1) (hK : 0 ≤ K)
    (r e : E → ℝ → ℝ)
    (hr : ∀ p ∈ P, DifferentiableOn ℝ (r p) (Ioo 0 δ))
    (hrb : ∀ p ∈ P, ∀ t ∈ Ioo 0 δ,
      |r p t| + |t * deriv (r p) t| ≤ A * t ∧ |r p t| ≤ 1 / 2)
    (he : ∀ p ∈ P, DifferentiableOn ℝ (e p) (Ioo 0 t₀))
    (heb : ∀ p ∈ P, ∀ t ∈ Ioo 0 t₀,
      |e p t| + |t * deriv (e p) t| ≤ K * t ^ η) :
    let h := fun p t ↦ a p * t * (1 + r p t)
    let u := fun p t ↦ (1 + r p t) ^ ν p * (1 + e p (h p t)) - 1
    ∃ ρ J : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ 0 ≤ J ∧
      (∀ p ∈ P, ∀ t ∈ Ioo 0 ρ, h p t ∈ Ioo 0 t₀) ∧
      (∀ p ∈ P, DifferentiableOn ℝ (u p) (Ioo 0 ρ)) ∧
      (∀ p ∈ P, ∀ t ∈ Ioo 0 ρ,
        |u p t| + |t * deriv (u p) t| ≤ J * t ^ η) := by
  dsimp only
  let h := fun p t ↦ a p * t * (1 + r p t)
  let F := fun p t ↦ (1 + r p t) ^ ν p
  let E₁ := fun p t ↦ e p (h p t)
  let u := fun p t ↦ F p t * (1 + E₁ p t) - 1
  let H : ℝ := 3 * M / 2
  let L : ℝ := 1 + 2 * A
  have hH : 0 < H := by dsimp [H]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let ρ := min δ (min 1 (t₀ / (H + 1)))
  have hρ : 0 < ρ := lt_min hδ (lt_min zero_lt_one (by positivity))
  have hρδ : ρ ≤ δ := min_le_left _ _
  have htd : ∀ t ∈ Ioo 0 ρ, t ∈ Ioo 0 δ ∧ t ≤ 1 ∧ H * t < t₀ := by
    intro t ht
    have h₁ := ht.2.trans_le (min_le_right δ (min 1 (t₀ / (H + 1))))
    have h₂ := h₁.trans_le (min_le_right 1 (t₀ / (H + 1)))
    have h₃ := (lt_div_iff₀ (by positivity : 0 < H + 1)).mp h₂
    exact ⟨⟨ht.1, ht.2.trans_le hρδ⟩, (h₁.trans_le (min_le_left _ _)).le, by nlinarith⟩
  have hdom : ∀ p ∈ P, ∀ t ∈ Ioo 0 ρ,
      h p t ∈ Ioo 0 t₀ ∧ h p t ≤ H * t := by
    intro p hp t ht
    have hrhalf := (abs_le.mp (hrb p hp t (htd t ht).1).2)
    have hpos : 0 < h p t :=
      mul_pos (mul_pos (ha p hp).1 ht.1) (by linarith)
    have hle : h p t ≤ H * t := by
      dsimp [h, H]
      have hapt : 0 ≤ a p * t := mul_nonneg (ha p hp).1.le ht.1.le
      nlinarith [mul_le_mul_of_nonneg_right (ha p hp).2 ht.1.le]
    exact ⟨⟨hpos, hle.trans_lt (htd t ht).2.2⟩, hle⟩
  have hrder : ∀ p ∈ P, ∀ t ∈ Ioo 0 ρ, HasDerivAt (r p) (deriv (r p) t) t := by
    intro p hp t ht
    exact (((hr p hp) t (htd t ht).1).differentiableAt
      (isOpen_Ioo.mem_nhds (htd t ht).1)).hasDerivAt
  have hhder : ∀ p ∈ P, ∀ t ∈ Ioo 0 ρ,
      HasDerivAt (h p) (a p * (1 + r p t) + a p * t * deriv (r p) t) t := by
    intro p hp t ht
    convert ((hasDerivAt_id t).const_mul (a p)).mul
      ((hrder p hp t ht).const_add 1) using 1 <;> first | rfl | simp only [mul_one, id_eq]
  have hhbound : ∀ p ∈ P, ∀ t ∈ Ioo 0 ρ,
      |t * deriv (h p) t| ≤ L * h p t := by
    intro p hp t ht
    have hpos := (hdom p hp t ht).1.1
    have hapt : 0 < a p * t := mul_pos (ha p hp).1 ht.1
    have hb := hrb p hp t (htd t ht).1
    have hrA : |t * deriv (r p) t| ≤ A := by
      nlinarith [abs_nonneg (r p t), (htd t ht).2.1]
    have hhalf : a p * t ≤ 2 * h p t := by
      dsimp [h]
      nlinarith [(abs_le.mp hb.2).1]
    have hid : t * deriv (h p) t = h p t + a p * t * (t * deriv (r p) t) := by
      rw [(hhder p hp t ht).deriv]
      dsimp [h]
      ring
    rw [hid]
    calc
      _ ≤ |h p t| + |a p * t * (t * deriv (r p) t)| := abs_add_le _ _
      _ = h p t + (a p * t) * |t * deriv (r p) t| := by
        rw [abs_of_pos hpos, abs_mul, abs_of_pos hapt]
      _ ≤ L * h p t := by
        dsimp [L]
        nlinarith [mul_le_mul_of_nonneg_left hrA hapt.le,
          mul_le_mul_of_nonneg_right hhalf hA]
  let E₀ := (1 + L) * K * H ^ η
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have hEder : ∀ p ∈ P, ∀ t ∈ Ioo 0 ρ,
      HasDerivAt (E₁ p) (deriv (e p) (h p t) * deriv (h p) t) t := by
    intro p hp t ht
    exact (((he p hp) _ (hdom p hp t ht).1).differentiableAt
      (isOpen_Ioo.mem_nhds (hdom p hp t ht).1)).hasDerivAt.comp t
      (hhder p hp t ht).differentiableAt.hasDerivAt
  have hEb : ∀ p ∈ P, ∀ t ∈ Ioo 0 ρ,
      |E₁ p t| + |t * deriv (E₁ p) t| ≤ E₀ * t ^ η ∧ |E₁ p t| ≤ E₀ := by
    intro p hp t ht
    have hb := heb p hp _ (hdom p hp t ht).1
    have hpos := (hdom p hp t ht).1.1
    have hd : |t * deriv (E₁ p) t| ≤ L * |h p t * deriv (e p) (h p t)| := by
      rw [(hEder p hp t ht).deriv]
      calc
        _ = |deriv (e p) (h p t)| * |t * deriv (h p) t| := by
          rw [← abs_mul]; congr 1; ring
        _ ≤ |deriv (e p) (h p t)| * (L * h p t) :=
          mul_le_mul_of_nonneg_left (hhbound p hp t ht) (abs_nonneg _)
        _ = _ := by rw [abs_mul, abs_of_pos hpos]; ring
    have hpw : (h p t) ^ η ≤ H ^ η * t ^ η := by
      rw [← Real.mul_rpow hH.le ht.1.le]
      exact Real.rpow_le_rpow hpos.le (hdom p hp t ht).2 hη.le
    have hb' : |E₁ p t| + |t * deriv (E₁ p) t| ≤ E₀ * t ^ η := by
      calc
        _ ≤ (1 + L) * (|e p (h p t)| + |h p t * deriv (e p) (h p t)|) := by
          dsimp [E₁]
          nlinarith [mul_nonneg hL (abs_nonneg (e p (h p t))),
            abs_nonneg (h p t * deriv (e p) (h p t))]
        _ ≤ (1 + L) * (K * (h p t) ^ η) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ (1 + L) * (K * (H ^ η * t ^ η)) := by gcongr
        _ = E₀ * t ^ η := by dsimp [E₀]; ring
    have htη : t ^ η ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ht.1 (htd t ht).2.1 hη.le
    exact ⟨hb', by nlinarith [abs_nonneg (t * deriv (E₁ p) t)]⟩
  obtain ⟨D, hD, hDb⟩ := uniform_rpow_near_one lo hi
  let F₁ := D * A
  let F₀ := 1 + F₁
  have hF₁ : 0 ≤ F₁ := mul_nonneg hD.le hA
  have hF₀ : 0 ≤ F₀ := by dsimp [F₀]; positivity
  have hFder : ∀ p ∈ P, ∀ t ∈ Ioo 0 ρ,
      HasDerivAt (F p) (ν p * (1 + r p t) ^ (ν p - 1) * deriv (r p) t) t := by
    intro p hp t ht
    have hbase : 0 < 1 + r p t := by
      have hh := (abs_le.mp (hrb p hp t (htd t ht).1).2).1
      linarith
    convert
      (Real.hasDerivAt_rpow_const (p := ν p) (Or.inl (ne_of_gt hbase))).comp t
        ((hrder p hp t ht).const_add 1) using 1
    rfl
  have hFb : ∀ p ∈ P, ∀ t ∈ Ioo 0 ρ,
      |F p t - 1| + |t * deriv (F p) t| ≤ F₁ * t ∧ |F p t| ≤ F₀ := by
    intro p hp t ht
    have hb := hrb p hp t (htd t ht).1
    have hbase : 1 + r p t ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
      obtain ⟨hl, hu⟩ := abs_le.mp hb.2
      constructor <;> linarith
    obtain ⟨hDb₁, hDb₂⟩ := hDb (ν p) (hν p hp) (1 + r p t) hbase
    have hv : |F p t - 1| ≤ D * |r p t| := by
      simpa only [add_sub_cancel_left] using hDb₂
    have hd : |t * deriv (F p) t| ≤ D * |t * deriv (r p) t| := by
      rw [(hFder p hp t ht).deriv]
      calc
        _ = |ν p * (1 + r p t) ^ (ν p - 1)| * |t * deriv (r p) t| := by
          rw [← abs_mul]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hDb₁ (abs_nonneg _)
    have hb' : |F p t - 1| + |t * deriv (F p) t| ≤ F₁ * t := by
      dsimp [F₁]
      nlinarith [mul_le_mul_of_nonneg_left hb.1 hD.le]
    refine ⟨hb', ?_⟩
    have htri : |F p t| ≤ |F p t - 1| + 1 := by
      simpa using abs_add_le (F p t - 1) 1
    dsimp [F₀]
    nlinarith [abs_nonneg (t * deriv (F p) t), (htd t ht).2.1]
  let J := (1 + E₀) * F₁ + F₀ * E₀
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have huder : ∀ p ∈ P, ∀ t ∈ Ioo 0 ρ,
      HasDerivAt (u p)
        (deriv (F p) t * (1 + E₁ p t) + F p t * deriv (E₁ p) t) t := by
    intro p hp t ht
    exact (((hFder p hp t ht).differentiableAt.hasDerivAt).mul
      ((hEder p hp t ht).differentiableAt.hasDerivAt.const_add 1)).sub_const 1
  refine ⟨ρ, J, hρ, hρδ, hJ, fun p hp t ht ↦ (hdom p hp t ht).1,
    fun p hp t ht ↦ (huder p hp t ht).differentiableAt.differentiableWithinAt, ?_⟩
  intro p hp t ht
  have hFb' := hFb p hp t ht
  have hEb' := hEb p hp t ht
  have hEp : |1 + E₁ p t| ≤ 1 + E₀ := by
    calc
      _ ≤ |1| + |E₁ p t| := abs_add_le _ _
      _ ≤ 1 + E₀ := by simpa using add_le_add_left hEb'.2 1
  have hv : |u p t| ≤ (1 + E₀) * |F p t - 1| + F₀ * |E₁ p t| :=
    abs_mul_one_add_sub_one_le (F p t) (E₁ p t) E₀ F₀ hEp (by dsimp [F₀]; linarith)
  have hd : |t * deriv (u p) t| ≤
      (1 + E₀) * |t * deriv (F p) t| + F₀ * |t * deriv (E₁ p) t| := by
    rw [(huder p hp t ht).deriv]
    calc
      _ = |(t * deriv (F p) t) * (1 + E₁ p t) +
          F p t * (t * deriv (E₁ p) t)| := by congr 1; ring
      _ ≤ |t * deriv (F p) t| * |1 + E₁ p t| +
          |F p t| * |t * deriv (E₁ p) t| := by
        simpa only [abs_mul] using abs_add_le
          ((t * deriv (F p) t) * (1 + E₁ p t)) (F p t * (t * deriv (E₁ p) t))
      _ ≤ _ := by nlinarith [abs_nonneg (t * deriv (F p) t),
          abs_nonneg (t * deriv (E₁ p) t)]
  have htη : t ≤ t ^ η := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht.1 (htd t ht).2.1 hη_one
  change |u p t| + |t * deriv (u p) t| ≤ J * t ^ η
  calc
    _ ≤ (1 + E₀) * (F₁ * t) + F₀ * (E₀ * t ^ η) := by
      nlinarith [mul_le_mul_of_nonneg_left hFb'.1 (by positivity : 0 ≤ 1 + E₀),
        mul_le_mul_of_nonneg_left hEb'.1 hF₀]
    _ ≤ (1 + E₀) * (F₁ * t ^ η) + F₀ * (E₀ * t ^ η) := by gcongr
    _ = _ := by dsimp [J]; ring

end Hilbert16
