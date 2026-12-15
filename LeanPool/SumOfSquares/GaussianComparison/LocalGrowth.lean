/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.GaussianComparison.GaussianMax
public import LeanPool.SumOfSquares.GaussianComparison.SudakovFernique

/-!
# Local growth of the expected maximum

**Fernique's local growth inequality** (`ProbabilityTheory.local_growth`): if `s₁, …, sₙ` lie in
the ball of radius `r` around `t₀` and are pairwise more than `4ρ` apart, then
`E max_{B(t₀, r + ρ)} G ≥ (ρ/4) √(log n) + minᵢ E max_{B(sᵢ, ρ)} G`.

**Proof.** Take independent copies `G⁽ⁱ⁾` of the process and independent standard Gaussians
`gᵢ`, and `Y_{i,t} = G⁽ⁱ⁾_t - G⁽ⁱ⁾_{sᵢ} + ρ gᵢ` for `t ∈ B(sᵢ, ρ)`; in the representation by
vectors, these are blocks of one larger standard Gaussian vector. Within a ball the increments
of `Y` and `G` agree; across balls `E (Y_{i,t} - Y_{j,u})² ≤ 4ρ² < d(t, u)²` since
`d(t, u) > 4ρ - 2ρ`. By Sudakov–Fernique, `E max_{⋃ B(sᵢ, ρ)} G ≥ E maxᵢ (Hᵢ + ρ gᵢ)` with
`Hᵢ = max_{B(sᵢ, ρ)} (G⁽ⁱ⁾ - G⁽ⁱ⁾_{sᵢ})`; conditioning on the `gᵢ`,
`E maxᵢ (Hᵢ + ρ gᵢ) ≥ minᵢ E Hᵢ + ρ E maxᵢ gᵢ ≥ minᵢ E Hᵢ + (ρ/4) √(log n)`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Finset Matrix

/-! ### Rows of a Gaussian matrix -/

section Rows

variable {K P : Type*} [Fintype K] [Fintype P]

/-- A row `u (k, ·)` of a standard Gaussian matrix `u ~ N(0, 1)^{K × P}` is standard Gaussian. -/
theorem measurePreserving_row_gaussianPi (k : K) :
    MeasurePreserving (fun u : K × P → ℝ ↦ fun p ↦ u (k, p)) (gaussianPi (K × P))
      (gaussianPi P) := by
  classical
  have hm : Measurable fun u : K × P → ℝ ↦ fun p ↦ u (k, p) :=
    measurable_pi_iff.2 fun p ↦ measurable_pi_apply (k, p)
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun A hA ↦ ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA)]
  have hpre : (fun u : K × P → ℝ ↦ fun p ↦ u (k, p)) ⁻¹' Set.univ.pi A =
      Set.univ.pi fun q : K × P ↦ if q.1 = k then A q.2 else Set.univ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
    constructor
    · intro h k' p
      split_ifs with hk
      · subst hk
        exact h p
      · trivial
    · intro h p
      simpa using h k p
  rw [hpre, gaussianPi, Measure.pi_pi, Fintype.prod_prod_type,
    Fintype.prod_eq_single k fun k' hk' ↦ by simp [hk']]
  simp

/-- The vector `(k', p) ↦ [k' = k] v p` carrying `v` in row `k`. -/
private def row [DecidableEq K] (k : K) (v : P → ℝ) (q : K × P) : ℝ := if q.1 = k then v q.2 else 0

private theorem row_dotProduct [DecidableEq K] (k : K) (v : P → ℝ) (u : K × P → ℝ) :
    row k v ⬝ᵥ u = v ⬝ᵥ fun p ↦ u (k, p) := by
  simp only [row, dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Fintype.sum_eq_single k fun k' hk' ↦ by simp [hk']]
  simp

private theorem sum_row_sub_sq [DecidableEq K] (k l : K) (v w : P → ℝ) :
    ∑ q, (row k v q - row l w q) ^ 2 =
      if k = l then ∑ p, (v p - w p) ^ 2 else ∑ p, v p ^ 2 + ∑ p, w p ^ 2 := by
  rw [Fintype.sum_prod_type]
  split_ifs with hkl
  · subst hkl
    rw [Fintype.sum_eq_single k fun k' hk' ↦ by simp [row, hk']]
    simp [row]
  · rw [Fintype.sum_eq_add k l hkl fun k' hk' ↦ by simp [row, hk'.1, hk'.2]]
    simp [row, hkl, Ne.symm hkl]

private theorem sum_ite_sub_sq [DecidableEq K] (k l : K) (ρ : ℝ) :
    ∑ k', ((if k' = k then ρ else 0) - if k' = l then ρ else 0) ^ 2 =
      if k = l then 0 else 2 * ρ ^ 2 := by
  split_ifs with hkl
  · subst hkl
    simp
  · rw [Fintype.sum_eq_add k l hkl fun k' hk' ↦ by simp [hk'.1, hk'.2]]
    simp [hkl, Ne.symm hkl]
    ring

/-- `E max_{t ∈ B} ⟨φ t - φ s, u (k, ·)⟩ = E max_B G`. -/
private theorem integral_sup'_row {T : Type*} (φ : T → P → ℝ) (k : K) (s : T)
    (B : Finset T) (hB : B.Nonempty) :
    ∫ u, B.sup' hB (fun t ↦ (φ t - φ s) ⬝ᵥ fun p ↦ u (k, p)) ∂gaussianPi (K × P) =
      expMax φ B := by
  have hS := integrable_sup' B hB (fun _ ↦ 0) φ
  simp only [zero_add] at hS
  rw [integral_comp_of_measurePreserving (measurePreserving_row_gaussianPi k)
      (g := fun g ↦ B.sup' hB fun t ↦ (φ t - φ s) ⬝ᵥ g) ?_]
  · have h : ∀ g : P → ℝ, B.sup' hB (fun t ↦ (φ t - φ s) ⬝ᵥ g) =
        B.sup' hB (fun t ↦ φ t ⬝ᵥ g) + -(φ s ⬝ᵥ g) := fun g ↦ by
      rw [sup'_add]
      simp [sub_eq_add_neg]
    have hn : Integrable (fun g : P → ℝ ↦ -(φ s ⬝ᵥ g)) (gaussianPi P) :=
      (integrable_dotProduct _).neg
    simp_rw [h]
    rw [integral_add hS hn, integral_neg, integral_dotProduct,
      neg_zero, add_zero, expMax, dite_eq_left hB]
  · have h := integrable_sup' B hB (fun _ ↦ 0) fun t ↦ φ t - φ s
    simp only [zero_add] at h
    exact h.aestronglyMeasurable

end Rows

/-! ### The comparison process -/

section Comparison

variable {T P : Type*} [Fintype T] [Fintype P] [DecidableEq T] (φ : T → P → ℝ) (ρ : ℝ)
  (S : Finset T)

/-- The index set: pairs `(s, t)` with `s ∈ S` and `t ∈ B(s, ρ)`. -/
private abbrev Idx := {p : S × T // p.2 ∈ gaussBall φ (p.1 : T) ρ}

/-- The vectors of `Y_{s,t} = ⟨φ t - φ s, u_s⟩ + ρ ξ_s` for a standard Gaussian vector
`(ξ, u)` on `S ⊕ (S × P)`. -/
private def psi (j : Idx φ ρ S) : S ⊕ (S × P) → ℝ :=
  Sum.elim (fun k ↦ if k = j.val.1 then ρ else 0) (row j.val.1 (φ j.val.2 - φ j.val.1))

private theorem psi_dotProduct (j : Idx φ ρ S) (g : S ⊕ (S × P) → ℝ) :
    psi φ ρ S j ⬝ᵥ g =
      ρ * g (Sum.inl j.val.1) + row j.val.1 (φ j.val.2 - φ j.val.1) ⬝ᵥ fun q ↦ g (Sum.inr q) := by
  simp [psi, dotProduct, Fintype.sum_sum_type, ite_mul]

/-- Within a ball the increments of `Y` are those of `G`; across balls they are at most
`4ρ² < d(t, t')²`. -/
private theorem gaussDistSq_psi_le (hρ : 0 ≤ ρ)
    (hsep : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 4 * ρ < gaussDist φ s s') (j j' : Idx φ ρ S) :
    gaussDistSq (psi φ ρ S) j j' ≤ gaussDistSq (fun j : Idx φ ρ S ↦ φ j.val.2) j j' := by
  rw [← NNReal.coe_le_coe]
  change ∑ q, (psi φ ρ S j q - psi φ ρ S j' q) ^ 2 ≤ ∑ p, (φ j.val.2 p - φ j'.val.2 p) ^ 2
  rw [Fintype.sum_sum_type]
  simp only [psi, Sum.elim_inl, Sum.elim_inr]
  rw [sum_ite_sub_sq, sum_row_sub_sq]
  split_ifs with hkl
  · rw [hkl, zero_add]
    exact le_of_eq (sum_congr rfl fun p _ ↦ by simp only [Pi.sub_apply]; ring)
  · obtain ⟨⟨k, t⟩, ht⟩ := j
    obtain ⟨⟨l, t'⟩, ht'⟩ := j'
    simp only at hkl ⊢
    have hrow : ∀ (s : S) (u : T), u ∈ gaussBall φ s ρ → ∑ p, ((φ u - φ s) p) ^ 2 ≤ ρ ^ 2 := by
      intro s u hu
      have h := pow_le_pow_left₀ (gaussDist_nonneg φ s u) (mem_gaussBall.1 hu) 2
      rw [sq_gaussDist] at h
      calc _ = ∑ p, (φ s p - φ u p) ^ 2 := sum_congr rfl fun p _ ↦ by simp only [Pi.sub_apply]; ring
        _ ≤ ρ ^ 2 := h
    have hd : 2 * ρ ≤ gaussDist φ t t' := by
      have h1 := hsep k k.property l l.property fun h ↦ hkl (Subtype.ext h)
      have h2 := gaussDist_triangle φ k t l
      have h3 := gaussDist_triangle φ t t' l
      have h4 := mem_gaussBall.1 ht
      have h5 := mem_gaussBall.1 ht'
      rw [gaussDist_comm φ t' l] at h3
      linarith
    have h4 := pow_le_pow_left₀ (by linarith) hd 2
    rw [sq_gaussDist] at h4
    change _ ≤ ∑ p, (φ t p - φ t' p) ^ 2 at h4
    linarith [hrow k t ht, hrow l t' ht']


/-- Every `t ∈ B(s, ρ)` with `s ∈ S` lies in `B(t₀, r + ρ)`, so `E max_{(s,t)} G_t` is at most
`E max_{B(t₀, r + ρ)} G`. -/
private theorem integral_sup'_le_expMax [Nonempty (Idx φ ρ S)] (t₀ : T) {r : ℝ}
    (hball : ∀ s ∈ S, gaussDist φ t₀ s ≤ r) :
    ∫ g, univ.sup' univ_nonempty (fun j : Idx φ ρ S ↦ φ j.val.2 ⬝ᵥ g) ∂gaussianPi P ≤
      expMax φ (gaussBall φ t₀ (r + ρ)) := by
  have hmem : ∀ j : Idx φ ρ S, j.val.2 ∈ gaussBall φ t₀ (r + ρ) := fun j ↦ mem_gaussBall.2
    ((gaussDist_triangle φ t₀ j.val.1 j.val.2).trans
      (add_le_add (hball _ j.val.1.property) (mem_gaussBall.1 j.property)))
  have hne : (gaussBall φ t₀ (r + ρ)).Nonempty := ⟨_, hmem (Classical.arbitrary _)⟩
  rw [expMax, dite_eq_left hne]
  have h1 := integrable_sup' univ univ_nonempty 0 fun j : Idx φ ρ S ↦ φ j.val.2
  have h2 := integrable_sup' _ hne 0 φ
  simp only [Pi.zero_apply, zero_add] at h1 h2
  refine integral_mono h1 h2 fun g ↦ ?_
  exact sup'_le _ _ fun j _ ↦ le_sup' (fun t ↦ φ t ⬝ᵥ g) (hmem j)

/-- **Conditioning on `ξ`**: for `k` maximizing `ξ`,
`E_u max_{(s,t)} (ρ ξ_s + ⟨φ t - φ s, u_s⟩) ≥ E_u max_{t ∈ B(k, ρ)} ⟨φ t - φ k, u_k⟩ + ρ ξ_k
= E max_{B(k, ρ)} G + ρ maxₛ ξₛ`. -/
private theorem inf'_add_le_integral [Nonempty S] [Nonempty (Idx φ ρ S)] (hS : S.Nonempty)
    (hρ : 0 ≤ ρ) (ξ : S → ℝ) :
    S.inf' hS (fun s ↦ expMax φ (gaussBall φ s ρ)) + ρ * univ.sup' univ_nonempty ξ ≤
      ∫ u, univ.sup' univ_nonempty (fun j : Idx φ ρ S ↦
        ρ * ξ j.val.1 + row j.val.1 (φ j.val.2 - φ j.val.1) ⬝ᵥ u) ∂gaussianPi (S × P) := by
  obtain ⟨k, -, hk⟩ := exists_max_image univ ξ univ_nonempty
  have hmax : univ.sup' univ_nonempty ξ = ξ k :=
    le_antisymm (sup'_le _ _ fun k' _ ↦ hk k' (mem_univ _)) (le_sup' ξ (mem_univ k))
  have hB : (gaussBall φ k ρ).Nonempty := ⟨k, mem_gaussBall_self φ k hρ⟩
  have h1 := integrable_sup' univ univ_nonempty (fun j : Idx φ ρ S ↦ ρ * ξ j.val.1)
    fun j ↦ row j.val.1 (φ j.val.2 - φ j.val.1)
  have h2 := integrable_sup' (gaussBall φ k ρ) hB 0 fun t ↦ row k (φ t - φ k)
  simp only [Pi.zero_apply, zero_add, row_dotProduct] at h2
  calc _ ≤ expMax φ (gaussBall φ k ρ) + ρ * ξ k := by
        rw [hmax]
        gcongr
        exact inf'_le _ k.property
    _ = ∫ u, ((gaussBall φ k ρ).sup' hB (fun t ↦ (φ t - φ k) ⬝ᵥ fun p ↦ u (k, p)) + ρ * ξ k)
          ∂gaussianPi (S × P) := by
        rw [integral_add h2 (integrable_const _), integral_sup'_row, integral_const,
          probReal_univ, one_smul]
    _ ≤ _ := integral_mono (h2.add (integrable_const _)) h1 fun u ↦ ?_
  rw [sup'_add]
  refine sup'_le _ _ fun t ht ↦ ?_
  calc _ = ρ * ξ (⟨(k, t), ht⟩ : Idx φ ρ S).val.1 +
        row (⟨(k, t), ht⟩ : Idx φ ρ S).val.1 (φ t - φ k) ⬝ᵥ u := by
        rw [row_dotProduct]
        ring
    _ ≤ _ := le_sup' (fun j : Idx φ ρ S ↦ ρ * ξ j.val.1 + row j.val.1 (φ j.val.2 - φ j.val.1) ⬝ᵥ u)
        (mem_univ _)

private theorem continuous_dotProduct' {R : Type*} [Fintype R] (v : R → ℝ) :
    Continuous fun x : R → ℝ ↦ v ⬝ᵥ x :=
  continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_apply r)

/-- **The lower bound**: `E max Y ≥ minₛ E max_{B(s, ρ)} G + ρ E maxₛ ξₛ`, by Fubini over
`(ξ, u)` and `inf'_add_le_integral`, and `E maxₛ ξₛ ≥ √(log |S|) / 4`. -/
private theorem lower_bound [Nonempty S] [Nonempty (Idx φ ρ S)] (hS : S.Nonempty) (hρ : 0 ≤ ρ) :
    ρ / 4 * √(Real.log S.card) + S.inf' hS (fun s ↦ expMax φ (gaussBall φ s ρ)) ≤
      ∫ g, univ.sup' univ_nonempty (fun j ↦ psi φ ρ S j ⬝ᵥ g) ∂gaussianPi (S ⊕ (S × P)) := by
  set m := S.inf' hS (fun s ↦ expMax φ (gaussBall φ s ρ))
  let G : (S → ℝ) × (S × P → ℝ) → ℝ := fun z ↦ univ.sup' univ_nonempty fun j : Idx φ ρ S ↦
    ρ * z.1 j.val.1 + row j.val.1 (φ j.val.2 - φ j.val.1) ⬝ᵥ z.2
  have he : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : S ⊕ (S × P) ↦ ℝ)
      (gaussianPi (S ⊕ (S × P))) ((gaussianPi S).prod (gaussianPi (S × P))) :=
    measurePreserving_sumPiEquivProdPi _
  have hGc : Continuous G := Continuous.finset_sup'_apply _ fun j _ ↦
    (continuous_const.mul ((continuous_apply _).comp continuous_fst)).add
      ((continuous_dotProduct' _).comp continuous_snd)
  have hGf : ∀ g, G (MeasurableEquiv.sumPiEquivProdPi _ g) =
      univ.sup' univ_nonempty (fun j ↦ psi φ ρ S j ⬝ᵥ g) := fun g ↦ by
    simp only [G, psi_dotProduct]
    rfl
  have hY := integrable_sup' univ univ_nonempty 0 (psi φ ρ S)
  simp only [Pi.zero_apply, zero_add] at hY
  have hGi : Integrable G ((gaussianPi S).prod (gaussianPi (S × P))) :=
    (he.integrable_comp hGc.aestronglyMeasurable).1 (hY.congr (ae_of_all _ fun g ↦ (hGf g).symm))
  have hξ : Integrable (fun ξ : S → ℝ ↦ univ.sup' univ_nonempty ξ) (gaussianPi S) := by
    classical simpa using integrable_sup' univ univ_nonempty 0 fun i : S ↦ Pi.single i 1
  have hmax := sqrt_log_card_div_four_le_integral_sup' (κ := S)
  rw [Fintype.card_coe] at hmax
  calc _ ≤ m + ρ * ∫ ξ, univ.sup' univ_nonempty ξ ∂gaussianPi S := by
        nlinarith [mul_le_mul_of_nonneg_left hmax hρ]
    _ = ∫ ξ, (m + ρ * univ.sup' univ_nonempty ξ) ∂gaussianPi S := by
        rw [integral_add (integrable_const _) (hξ.const_mul ρ), integral_const, probReal_univ,
          one_smul, integral_const_mul]
    _ ≤ ∫ ξ, ∫ u, G (ξ, u) ∂gaussianPi (S × P) ∂gaussianPi S :=
        integral_mono ((integrable_const _).add (hξ.const_mul ρ)) hGi.integral_prod_left
          fun ξ ↦ inf'_add_le_integral φ ρ S hS hρ ξ
    _ = ∫ z, G z ∂(gaussianPi S).prod (gaussianPi (S × P)) := (integral_prod G hGi).symm
    _ = _ := by
        rw [← integral_comp_of_measurePreserving he hGc.aestronglyMeasurable]
        simp_rw [hGf]

end Comparison

/-- **Fernique's local growth inequality**: `n` points of the ball of radius `r` around `t₀`,
pairwise more than `4ρ` apart, force `E max_{B(t₀, r + ρ)} G ≥ (ρ/4) √(log n) +
minᵢ E max_{B(sᵢ, ρ)} G`. -/
theorem local_growth {T P : Type*} [Fintype T] [Fintype P] (φ : T → P → ℝ) (t₀ : T) {r ρ : ℝ}
    (hρ : 0 ≤ ρ) (S : Finset T) (hS : S.Nonempty) (hball : ∀ s ∈ S, gaussDist φ t₀ s ≤ r)
    (hsep : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 4 * ρ < gaussDist φ s s') :
    ρ / 4 * √(Real.log S.card) + S.inf' hS (fun s ↦ expMax φ (gaussBall φ s ρ)) ≤
      expMax φ (gaussBall φ t₀ (r + ρ)) := by
  classical
  have : Nonempty S := hS.to_subtype
  obtain ⟨s, hs⟩ := hS
  have : Nonempty (Idx φ ρ S) := ⟨⟨(⟨s, hs⟩, s), mem_gaussBall_self φ s hρ⟩⟩
  exact (lower_bound φ ρ S ⟨s, hs⟩ hρ).trans
    ((integral_sup'_le_of_gaussDistSq_le (fun j : Idx φ ρ S ↦ φ j.val.2) (psi φ ρ S)
      (gaussDistSq_psi_le φ ρ S hρ hsep)).trans (integral_sup'_le_expMax φ ρ S t₀ hball))

end ProbabilityTheory
