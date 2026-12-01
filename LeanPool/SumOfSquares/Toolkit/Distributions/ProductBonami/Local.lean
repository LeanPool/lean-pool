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

public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Basic

/-!
# The one-coordinate certificate for the product Bonami bound

For moments `μ` with `|μ r| ≤ Γ r` for `r ≤ 2s`, a weight `θ > 0` for the odd pairs, and a
constant `c` with `diagCoeff s Γ θ k ≤ c^k` for `k ≤ s`,
`∏_j (a_j² + c b_j²) - M[∏_j (a_j + z b_j)²]` is a sum of squares in any `ℝ`-algebra
(`SoS.ProductBonami.isSumSq_prod_sub_oneExpect`).

**Proof.** `M[∏_j (a_j + z b_j)²] = ∑_{I, S} 2^p μ_r v_I v_{I ∪ S}`, `p = |S|`, `r = 2|I| + p`
(`SoS.ProductBonami.oneExpect`). For every `T ⊆ S`, `v_I v_{I ∪ S} = v_{I ∪ T} v_{I ∪ (S \ T)}`;
averaging over the `T` with `|T| = ⌊p/2⌋` and bounding each product by
`μ x y ≤ (Γ/2)(η x² + η⁻¹ y²)`, `η = 1` for even `p` and `η = θ` for odd `p`, gives squares
`v_W²` with `W = I ∪ T`, `T ⊆ W`, `S \ T ⊆ Wᶜ`. Collecting them by `W`, with
`C(|W|, |T|) C(s - |W|, |S \ T|)` choices of `(T, S \ T)`, the coefficient of `v_W²` is
`diagCoeff s Γ θ |W|`, while `∏_j (a_j² + c b_j²) = ∑_W c^{|W|} v_W²`.
-/

@[expose] public section

namespace SoS

namespace ProductBonami

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R] {s : ℕ}

/-! ### Rebalancing -/

omit [Algebra ℝ R] in
/-- `v_I v_{I ∪ S} = v_{I ∪ T} v_{I ∪ (S \ T)}` for `T ⊆ S`. -/
private theorem mixProd_mul_mixProd_union_eq (a b : Fin s → R) {I S T : Finset (Fin s)}
    (hT : T ⊆ S) :
    mixProd a b I * mixProd a b (I ∪ S) = mixProd a b (I ∪ T) * mixProd a b (I ∪ (S \ T)) := by
  simp only [mixProd, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  by_cases hI : j ∈ I
  · simp [hI]
  · by_cases hj : j ∈ S
    · by_cases hjT : j ∈ T
      · simp [hI, hj, hjT, mul_comm]
      · simp [hI, hj, hjT]
    · have hjT : j ∉ T := fun h ↦ hj (hT h)
      simp [hI, hj, hjT]

/-! ### One pair `(I, S)` -/

/-- The weights of a pair `(T, S \ T)` with `|S| = p` and `|T| = ⌊p/2⌋` dominate the product:
both are nonnegative and `(2^p μ / C(p, ⌊p/2⌋))² ≤ 4 slotWt_θ slotWt_θ⁻¹`. -/
private theorem slotWt_cond {Γ : ℕ → ℝ} {θ μ : ℝ} (hθ : 0 < θ) {i p : ℕ}
    (hμ : |μ| ≤ Γ (2 * i + p)) :
    0 ≤ slotWt Γ θ i (p / 2) (p - p / 2) ∧ 0 ≤ slotWt Γ θ⁻¹ i (p / 2) (p - p / 2) ∧
      (2 ^ p * μ / p.choose (p / 2)) ^ 2 ≤
        4 * slotWt Γ θ i (p / 2) (p - p / 2) * slotWt Γ θ⁻¹ i (p / 2) (p - p / 2) := by
  have hΓ : 0 ≤ Γ (2 * i + p) := (abs_nonneg μ).trans hμ
  have hμ2 : μ ^ 2 ≤ Γ (2 * i + p) ^ 2 := sq_le_sq' (abs_le.1 hμ).1 (abs_le.1 hμ).2
  rcases Nat.even_or_odd' p with ⟨t, rfl | rfl⟩
  · have hC : (0 : ℝ) < (2 * t).choose t := Nat.cast_pos.2 (Nat.choose_pos (by omega))
    have h4 : (2 : ℝ) ^ (2 * t) = 4 ^ t := by rw [pow_mul]; norm_num
    rw [show 2 * t / 2 = t by omega, show 2 * t - t = t by omega, slotWt, ite_eq_left rfl, slotWt,
      ite_eq_left rfl, evenWt, h4]
    have hw : 0 ≤ 4 ^ t * Γ (2 * i + 2 * t) / (2 * (2 * t).choose t) := by positivity
    refine ⟨hw, hw, ?_⟩
    calc (4 ^ t * μ / (2 * t).choose t) ^ 2 = (4 ^ t / (2 * t).choose t) ^ 2 * μ ^ 2 := by ring
      _ ≤ (4 ^ t / (2 * t).choose t) ^ 2 * Γ (2 * i + 2 * t) ^ 2 :=
          mul_le_mul_of_nonneg_left hμ2 (sq_nonneg _)
      _ = _ := by ring
  · have hC : (0 : ℝ) < (2 * t + 1).choose t := Nat.cast_pos.2 (Nat.choose_pos (by omega))
    have h4 : (2 : ℝ) ^ (2 * t + 1) = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
    have he : 2 * i + (2 * t + 1) = 2 * i + 2 * t + 1 := by ring
    rw [he] at hΓ hμ2
    rw [show (2 * t + 1) / 2 = t by omega, show 2 * t + 1 - t = t + 1 by omega, slotWt,
      ite_eq_right (by omega), ite_eq_left rfl, slotWt, ite_eq_right (by omega), ite_eq_left rfl,
      oddWt, h4]
    have hw : 0 ≤ 4 ^ t * Γ (2 * i + 2 * t + 1) / (2 * t + 1).choose t := by positivity
    refine ⟨mul_nonneg hθ.le hw, mul_nonneg (inv_nonneg.2 hθ.le) hw, ?_⟩
    have hθθ : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ.ne'
    calc (2 * 4 ^ t * μ / (2 * t + 1).choose t) ^ 2 =
          4 * (4 ^ t / (2 * t + 1).choose t) ^ 2 * μ ^ 2 := by ring
      _ ≤ 4 * (4 ^ t / (2 * t + 1).choose t) ^ 2 * Γ (2 * i + 2 * t + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hμ2 (by positivity)
      _ = 4 * (θ * θ⁻¹) * (4 ^ t / (2 * t + 1).choose t) ^ 2 * Γ (2 * i + 2 * t + 1) ^ 2 := by
          rw [hθθ, mul_one]
      _ = _ := by ring

/-- **One pair `(I, S)`**: for `p = |S|` and `|μ| ≤ Γ (2|I| + p)`, averaging
`v_I v_{I ∪ S} = v_{I ∪ T} v_{I ∪ (S \ T)}` over the `T ⊆ S` with `|T| = ⌊p/2⌋`,
`2^p μ v_I v_{I ∪ S}` is at most
`∑_{T ⊆ S} (slotWt_θ v_{I ∪ T}² + slotWt_{θ⁻¹} v_{I ∪ (S \ T)}²)`, with the weights at
`(|I|, |T|, |S \ T|)`. -/
private theorem isSumSq_sum_slotWt_sub {Γ : ℕ → ℝ} {θ μ : ℝ} (hθ : 0 < θ) (a b : Fin s → R)
    {I S : Finset (Fin s)} (hμ : |μ| ≤ Γ (2 * #I + #S)) :
    IsSumSq (∑ T ∈ S.powerset, (slotWt Γ θ #I #T #(S \ T) • mixProd a b (I ∪ T) ^ 2 +
        slotWt Γ θ⁻¹ #I #T #(S \ T) • mixProd a b (I ∪ (S \ T)) ^ 2) -
      (2 ^ #S * μ) • (mixProd a b I * mixProd a b (I ∪ S))) := by
  set p := #S with hp
  have hcard : ∀ T ∈ S.powerset, #(S \ T) = p - #T := fun T hT ↦
    card_sdiff_of_subset (mem_powerset.1 hT)
  have hzero : ∀ T ∈ S.powerset, #T ≠ p / 2 → ∀ η, slotWt Γ η #I #T #(S \ T) = 0 :=
    fun T hT hne η ↦ by
      have := hcard T hT
      have hTp : #T ≤ p := card_le_card (mem_powerset.1 hT)
      rw [slotWt, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [← sum_filter_of_ne (p := fun T ↦ #T = p / 2) fun T hT hne ↦ by
      by_contra h
      rw [hzero T hT h, hzero T hT h, zero_smul, zero_smul, add_zero] at hne
      exact hne rfl, ← powersetCard_eq_filter]
  have hC : (0 : ℝ) < p.choose (p / 2) := Nat.cast_pos.2 (Nat.choose_pos (Nat.div_le_self p 2))
  have e : (2 ^ p * μ) • (mixProd a b I * mixProd a b (I ∪ S)) =
      ∑ T ∈ powersetCard (p / 2) S, (2 ^ p * μ / p.choose (p / 2)) •
        (mixProd a b (I ∪ T) * mixProd a b (I ∪ (S \ T))) := by
    rw [sum_congr rfl fun T hT ↦ by
      rw [← mixProd_mul_mixProd_union_eq a b (mem_powersetCard.1 hT).1], sum_const,
      card_powersetCard, ← hp, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hC.ne']
  rw [e, ← sum_sub_distrib]
  refine IsSumSq.sum fun T hT ↦ ?_
  obtain ⟨hTS, hTc⟩ := mem_powersetCard.1 hT
  rw [hTc, hcard T (mem_powerset.2 hTS), hTc]
  obtain ⟨h1, h2, h3⟩ := slotWt_cond hθ hμ
  rw [sub_eq_add_neg, ← neg_smul]
  exact isSumSq_smul_sq_add_smul_sq_add_smul_mul h1 h2 (by rwa [neg_sq]) _ _

/-! ### The diagonal -/

omit [Algebra ℝ R] in
/-- `v_W² = ∏_{j ∈ W} b_j² ∏_{j ∉ W} a_j²`. -/
private theorem mixProd_sq (a b : Fin s → R) (W : Finset (Fin s)) :
    mixProd a b W ^ 2 = (∏ j ∈ W, b j ^ 2) * ∏ j ∈ Wᶜ, a j ^ 2 := by
  rw [mixProd, ← prod_pow]
  simp_rw [ite_pow]
  rw [prod_ite]
  congr 2 <;> ext j <;> simp

/-- **The diagonal**: `∏_j (a_j² + c b_j²) = ∑_W c^{|W|} v_W²`. -/
private theorem prod_sq_add_smul_sq (c : ℝ) (a b : Fin s → R) :
    ∏ j, (a j ^ 2 + c • b j ^ 2) = ∑ W : Finset (Fin s), c ^ #W • mixProd a b W ^ 2 := by
  simp_rw [add_comm (a _ ^ 2), Fintype.prod_add, mixProd_sq, Algebra.smul_def, prod_mul_distrib,
    prod_const, map_pow, mul_assoc]

/-- The coefficient of `v_W²`: `∑_{T ⊆ W} ∑_{T' ⊆ Wᶜ} pairWt (|W| - |T|) |T| |T'|` is
`diagCoeff s Γ θ |W|`. -/
private theorem sum_powerset_sum_powerset_pairWt (Γ : ℕ → ℝ) (θ : ℝ) (W : Finset (Fin s)) :
    ∑ T ∈ W.powerset, ∑ T' ∈ Wᶜ.powerset, pairWt Γ θ (#W - #T) #T #T' = diagCoeff s Γ θ #W := by
  have hc : #Wᶜ = s - #W := by rw [card_compl, Fintype.card_fin]
  have h1 := sum_powerset_apply_card (fun t ↦ ∑ T' ∈ Wᶜ.powerset, pairWt Γ θ (#W - t) t #T')
    (x := W)
  rw [h1, diagCoeff]
  refine sum_congr rfl fun t _ ↦ ?_
  have h2 := sum_powerset_apply_card (fun t' ↦ pairWt Γ θ (#W - t) t t') (x := Wᶜ)
  rw [h2, hc, nsmul_eq_mul, mul_sum]
  refine sum_congr rfl fun t' _ ↦ ?_
  rw [nsmul_eq_mul]
  ring

/-- **Collecting the squares**: the bounds of all pairs `(I, S)` sum to `∑_W diagCoeff |W| v_W²`. -/
private theorem sum_diagCoeff_smul_eq (Γ : ℕ → ℝ) (θ : ℝ) (a b : Fin s → R) :
    ∑ W : Finset (Fin s), diagCoeff s Γ θ #W • mixProd a b W ^ 2 =
      ∑ I : Finset (Fin s), ∑ S ∈ Iᶜ.powerset, ∑ T ∈ S.powerset,
        (slotWt Γ θ #I #T #(S \ T) • mixProd a b (I ∪ T) ^ 2 +
          slotWt Γ θ⁻¹ #I #T #(S \ T) • mixProd a b (I ∪ (S \ T)) ^ 2) := by
  have h1 : ∀ I S : Finset (Fin s), ∑ T ∈ S.powerset,
      (slotWt Γ θ #I #T #(S \ T) • mixProd a b (I ∪ T) ^ 2 +
        slotWt Γ θ⁻¹ #I #T #(S \ T) • mixProd a b (I ∪ (S \ T)) ^ 2) =
      ∑ T ∈ S.powerset, pairWt Γ θ #I #T #(S \ T) • mixProd a b (I ∪ T) ^ 2 := fun I S ↦ by
    rw [sum_add_distrib, sum_powerset_sdiff S
      (fun T T' ↦ slotWt Γ θ⁻¹ #I #T #T' • mixProd a b (I ∪ T') ^ 2), ← sum_add_distrib]
    exact sum_congr rfl fun T _ ↦ by rw [pairWt, add_smul]
  simp_rw [h1]
  set G : Finset (Fin s) → Finset (Fin s) → Finset (Fin s) → R :=
    fun W T T' ↦ pairWt Γ θ (#W - #T) #T #T' • mixProd a b W ^ 2
  calc ∑ W : Finset (Fin s), diagCoeff s Γ θ #W • mixProd a b W ^ 2 =
        ∑ W : Finset (Fin s), ∑ T ∈ W.powerset, ∑ T' ∈ Wᶜ.powerset, G W T T' :=
        sum_congr rfl fun W _ ↦ by
          rw [← sum_powerset_sum_powerset_pairWt, sum_smul]
          exact sum_congr rfl fun T _ ↦ sum_smul
    _ = ∑ I : Finset (Fin s), ∑ S ∈ Iᶜ.powerset, ∑ T ∈ S.powerset, G (I ∪ T) T (S \ T) :=
        (sum_powerset_powerset_reindex G).symm
    _ = _ := sum_congr rfl fun I _ ↦ sum_congr rfl fun S hS ↦ sum_congr rfl fun T hT ↦ by
        have hIT : Disjoint I T := disjoint_left.2 fun j hI hT' ↦
          mem_compl.1 (mem_powerset.1 hS (mem_powerset.1 hT hT')) hI
        simp only [G, card_union_of_disjoint hIT, Nat.add_sub_cancel]

/-- **The one-coordinate certificate**: if `|μ r| ≤ Γ r` for `r ≤ 2s`, `θ > 0`, and
`diagCoeff s Γ θ k ≤ c^k` for `k ≤ s`, then `∏_j (a_j² + c b_j²) - M[∏_j (a_j + z b_j)²]` is a
sum of squares, for the moments `M[z^r] = μ r`. -/
theorem isSumSq_prod_sub_oneExpect {μ Γ : ℕ → ℝ} {θ c : ℝ} (hθ : 0 < θ)
    (hμ : ∀ r ≤ 2 * s, |μ r| ≤ Γ r) (hD : ∀ k ≤ s, diagCoeff s Γ θ k ≤ c ^ k)
    (a b : Fin s → R) :
    IsSumSq (∏ j, (a j ^ 2 + c • b j ^ 2) - oneExpect μ a b) := by
  have e : ∏ j, (a j ^ 2 + c • b j ^ 2) - oneExpect μ a b =
      ∑ W : Finset (Fin s), (c ^ #W - diagCoeff s Γ θ #W) • mixProd a b W ^ 2 +
        ∑ I : Finset (Fin s), ∑ S ∈ Iᶜ.powerset,
          (∑ T ∈ S.powerset, (slotWt Γ θ #I #T #(S \ T) • mixProd a b (I ∪ T) ^ 2 +
            slotWt Γ θ⁻¹ #I #T #(S \ T) • mixProd a b (I ∪ (S \ T)) ^ 2) -
          (2 ^ #S * μ (2 * #I + #S)) • (mixProd a b I * mixProd a b (I ∪ S))) := by
    simp only [prod_sq_add_smul_sq, oneExpect, sub_smul, sum_sub_distrib,
      sum_diagCoeff_smul_eq]
    abel
  rw [e]
  refine (IsSumSq.sum fun W _ ↦ (Real.isSquare_iff.2 (sub_nonneg.2 (hD _ ?_))).isSumSq.smul
    (IsSumSq.sq _)).add (IsSumSq.sum fun I _ ↦ IsSumSq.sum fun S hS ↦
      isSumSq_sum_slotWt_sub hθ a b (hμ _ ?_))
  · simpa using card_le_univ W
  · have h1 := card_le_card (mem_powerset.1 hS)
    rw [card_compl, Fintype.card_fin] at h1
    have h2 : #I ≤ s := by simpa using card_le_univ I
    omega

end ProductBonami

end SoS
