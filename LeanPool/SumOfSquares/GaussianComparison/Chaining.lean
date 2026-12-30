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

public import LeanPool.SumOfSquares.GaussianComparison.LocalGrowth

/-!
# Chaining for transitive Gaussian processes

* **The maximum of subgaussian variables** (`ProbabilityTheory.integral_sup'_le_sqrt_log`):
  `E maxᵢ Zᵢ ≤ √(2 c log q)` for `q` variables with subgaussian moment generating functions of
  variance proxy `c`.
* **Comparison for transitive processes** (`ProbabilityTheory.integral_sup'_le_of_transitive`):
  if a group of symmetries of the Gaussian process `G` acts transitively on `T`, then every
  centered process `X` whose increments are subgaussian for the canonical distance of `G` has
  `E max_T X ≤ 384 E max_T G`.

**Proof of the comparison.** Fix `t₀`, a radius `D` with `T ⊆ B(t₀, D)`, and `rⱼ = D 2^{-j}`.
Choose a maximal subset `Sⱼ` of `B(t₀, rⱼ)` with pairwise distances `> rⱼ/2`, of size `nⱼ`; its
balls of radius `rⱼ₊₁` cover `B(t₀, rⱼ)`, and by transitivity every ball of radius `rⱼ` has such
a cover with `nⱼ` centers. Local growth at `ρ = rⱼ/8` gives
`rⱼ √(log nⱼ) ≤ 32 (ψ(2rⱼ) - ψ(rⱼ/8))` for `ψ(r) = E max_{B(t₀, r)} G`, which telescopes to
`∑ⱼ rⱼ √(log nⱼ) ≤ 128 E max_T G`. The covers form a tree with `∏_{i ≤ j} nᵢ` edges at level
`j`, each an increment of variance proxy `rⱼ²`; chaining down to depth `L` gives
`E max_T X ≤ √2 ∑_{j < L} rⱼ √(∑_{i ≤ j} log nᵢ) + r_L √(2 log |T|)
≤ 2√2 ∑ᵢ rᵢ √(log nᵢ) + r_L √(2 log |T|) ≤ 384 E max_T G + r_L √(2 log |T|)`, and `r_L → 0`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Finset
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- If `λ m ≤ ℓ + v λ² / 2` for every `λ > 0`, then `m ≤ √(2 v ℓ)`. -/
private lemma le_sqrt_of_forall_mul_le {m v ℓ : ℝ} (hv : 0 ≤ v)
    (h : ∀ l : ℝ, 0 < l → l * m ≤ ℓ + v * l ^ 2 / 2) : m ≤ √(2 * v * ℓ) := by
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (Real.sqrt_nonneg _)
  rcases hv.eq_or_lt with rfl | hv
  · have h1 := h 1 one_pos
    simp only [one_mul, zero_mul, zero_div, add_zero] at h1
    have := h ((ℓ + 1) / m) (div_pos (by linarith) hm)
    rw [div_mul_cancel₀ _ hm.ne'] at this
    linarith
  have h1 := h (m / v) (div_pos hm hv)
  have h2 : m ^ 2 / (2 * v) ≤ ℓ := by
    have e1 : m / v * m = 2 * (m ^ 2 / (2 * v)) := by field_simp
    have e2 : v * (m / v) ^ 2 / 2 = m ^ 2 / (2 * v) := by field_simp
    linarith
  rw [div_le_iff₀ (by linarith)] at h2
  exact (Real.le_sqrt hm.le (by nlinarith [sq_nonneg m])).2 (by linarith)

/-- `E max_{i ∈ S} Zᵢ ≤ √(2 v log |S|)` for subgaussian `Zᵢ` with variance proxies at most
`v`. -/
private lemma integral_finset_sup'_le_sqrt_log {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (Z : ι → Ω → ℝ) (c : ι → ℝ≥0) {v : ℝ} (h : ∀ i ∈ S, HasSubgaussianMGF (Z i) (c i) μ)
    (hv : ∀ i ∈ S, (c i : ℝ) ≤ v) :
    ∫ ω, S.sup' hS (fun i ↦ Z i ω) ∂μ ≤ √(2 * v * Real.log S.card) := by
  set M := fun ω ↦ S.sup' hS fun i ↦ Z i ω
  have hMi : Integrable M μ := integrable_finset_sup' hS fun i hi ↦ (h i hi).integrable
  set m := ∫ ω, M ω ∂μ
  obtain ⟨i₀, hi₀⟩ := hS
  have hv0 : 0 ≤ v := (c i₀).val_nonneg.trans (hv i₀ hi₀)
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨i₀, hi₀⟩
  refine le_sqrt_of_forall_mul_le hv0 fun l hl ↦ ?_
  have hpt : ∀ ω, Real.exp (l * m) * (1 - l * m) + Real.exp (l * m) * l * M ω ≤
      ∑ i ∈ S, Real.exp (l * Z i ω) := by
    intro ω
    obtain ⟨i, hi, hM⟩ := S.exists_mem_eq_sup' ⟨i₀, hi₀⟩ (fun i ↦ Z i ω)
    have h1 := Real.add_one_le_exp (l * M ω - l * m)
    have h2 : Real.exp (l * m) * Real.exp (l * M ω - l * m) = Real.exp (l * Z i ω) := by
      rw [← Real.exp_add, show M ω = Z i ω from hM]
      ring_nf
    calc Real.exp (l * m) * (1 - l * m) + Real.exp (l * m) * l * M ω
        = Real.exp (l * m) * (l * M ω - l * m + 1) := by ring
      _ ≤ Real.exp (l * m) * Real.exp (l * M ω - l * m) := by gcongr
      _ = Real.exp (l * Z i ω) := h2
      _ ≤ ∑ i ∈ S, Real.exp (l * Z i ω) :=
        single_le_sum (f := fun i ↦ Real.exp (l * Z i ω)) (fun _ _ ↦ (Real.exp_pos _).le) hi
  have hint : ∫ ω, (Real.exp (l * m) * (1 - l * m) + Real.exp (l * m) * l * M ω) ∂μ ≤
      ∫ ω, ∑ i ∈ S, Real.exp (l * Z i ω) ∂μ :=
    integral_mono ((integrable_const _).add (hMi.const_mul _))
      (integrable_finsetSum S fun i hi ↦ (h i hi).integrable_exp_mul l) hpt
  rw [integral_add (integrable_const _) (hMi.const_mul _),
    integral_const_mul (Real.exp (l * m) * l),
    integral_finsetSum S fun i hi ↦ (h i hi).integrable_exp_mul l] at hint
  simp only [integral_const, probReal_univ, one_smul] at hint
  have hexp : Real.exp (l * m) ≤ S.card * Real.exp (v * l ^ 2 / 2) := by
    calc Real.exp (l * m) = Real.exp (l * m) * (1 - l * m) + Real.exp (l * m) * l * m := by ring
      _ ≤ ∑ i ∈ S, ∫ ω, Real.exp (l * Z i ω) ∂μ := hint
      _ ≤ ∑ i ∈ S, Real.exp (v * l ^ 2 / 2) := by
        refine sum_le_sum fun i hi ↦ ((h i hi).mgf_le l).trans ?_
        gcongr
        exact hv i hi
      _ = S.card * Real.exp (v * l ^ 2 / 2) := by rw [sum_const, nsmul_eq_mul]
  have := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp, Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp] at this

/-- **The expected maximum of subgaussian variables**: `E maxᵢ Zᵢ ≤ √(2 c log q)` for `q`
variables with subgaussian moment generating functions of variance proxy `c`. -/
theorem integral_sup'_le_sqrt_log {κ : Type*} [Fintype κ] [Nonempty κ] (Z : κ → Ω → ℝ)
    {c : ℝ≥0} (h : ∀ i, HasSubgaussianMGF (Z i) c μ) :
    ∫ ω, univ.sup' univ_nonempty (fun i ↦ Z i ω) ∂μ ≤ √(2 * c * Real.log (Fintype.card κ)) := by
  rw [← Finset.card_univ]
  exact integral_finset_sup'_le_sqrt_log _ _ Z (fun _ ↦ c) (fun i _ ↦ h i) fun _ _ ↦ le_rfl

/-! ### Covers and the chaining tree -/

section Tree

variable {T P : Type*} [Fintype P]

/-- A maximal `δ`-separated subset `S` of `B`: its points are pairwise more than `δ` apart, and
every point of `B` is within `δ` of `S`. -/
private lemma exists_separated_cover (φ : T → P → ℝ) (B : Finset T) {δ : ℝ}
    (hδ : 0 ≤ δ) : ∃ S ⊆ B, (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → δ < gaussDist φ s s') ∧
      ∀ x ∈ B, ∃ s ∈ S, gaussDist φ s x ≤ δ := by
  have := Classical.decEq T
  set F := B.powerset.filter fun S ↦ ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → δ < gaussDist φ s s'
  obtain ⟨S, hSF, hmax⟩ := F.exists_max_image Finset.card ⟨∅, by simp [F]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hSF
  refine ⟨S, hSF.1, hSF.2, fun x hx ↦ ?_⟩
  by_contra hne
  simp only [not_exists, not_and, not_le] at hne
  have hxS : x ∉ S := fun hxS ↦ by
    have := hne x hxS
    rw [gaussDist_self] at this
    linarith
  have hins : insert x S ∈ F := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hx hSF.1, fun s hs s' hs' hss' ↦ ?_⟩
    rw [Finset.mem_insert] at hs hs'
    rcases hs with rfl | hs <;> rcases hs' with rfl | hs'
    · exact absurd rfl hss'
    · rw [gaussDist_comm]
      exact hne _ hs'
    · exact hne _ hs
    · exact hSF.2 s hs s' hs' hss'
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem hxS] at this
  omega

/-- A bijection preserving the canonical distance maps balls to balls. -/
private lemma map_gaussBall [Fintype T] (φ : T → P → ℝ) (e : T ≃ T)
    (he : ∀ u v, gaussDist φ (e u) (e v) = gaussDist φ u v) (t : T) (r : ℝ) :
    (gaussBall φ t r).map e.toEmbedding = gaussBall φ (e t) r := by
  ext u
  rw [Finset.mem_map_equiv, mem_gaussBall, mem_gaussBall, ← he, Equiv.apply_symm_apply]

/-- The chain of centers of a covering tree: `π 0 t = t₀`, `π j t` is within `r j` of `t`, and
`π (j + 1) t` is one of the children `C j (π j t)` of `π j t`. -/
private lemma exists_chain (d : T → T → ℝ) (r : ℕ → ℝ) (C : ℕ → T → Finset T)
    (hC : ∀ j c t, d c t ≤ r j → ∃ s ∈ C j c, d s t ≤ r (j + 1)) (t₀ : T)
    (h₀ : ∀ t, d t₀ t ≤ r 0) :
    ∃ π : ℕ → T → T, (∀ t, π 0 t = t₀) ∧ (∀ j t, d (π j t) t ≤ r j) ∧
      ∀ j t, π (j + 1) t ∈ C j (π j t) := by
  have hC' : ∀ j c t, ∃ s, d c t ≤ r j → s ∈ C j c ∧ d s t ≤ r (j + 1) := by
    intro j c t
    by_cases h : d c t ≤ r j
    · obtain ⟨s, hs, hst⟩ := hC j c t h
      exact ⟨s, fun _ ↦ ⟨hs, hst⟩⟩
    · exact ⟨t₀, fun h' ↦ absurd h' h⟩
  choose next hnext using hC'
  let π : ℕ → T → T := fun j t ↦ Nat.rec (motive := fun _ ↦ T) t₀ (fun j c ↦ next j c t) j
  have hπ : ∀ j t, d (π j t) t ≤ r j := by
    intro j t
    induction j with
    | zero => exact h₀ t
    | succ j ih => exact (hnext j (π j t) t ih).2
  exact ⟨π, fun _ ↦ rfl, hπ, fun j t ↦ (hnext j (π j t) t (hπ j t)).1⟩

variable [Fintype T] [DecidableEq T] (C : ℕ → T → Finset T) (n : ℕ → ℕ)
  (hn : ∀ j c, (C j c).card ≤ n j) (π : ℕ → T → T) (t₀ : T) (h0 : ∀ t, π 0 t = t₀)
  (hπ : ∀ j t, π (j + 1) t ∈ C j (π j t))
include hn h0 hπ

/-- A covering tree with at most `nᵢ` children per node at depth `i` has at most
`∏_{i < j} nᵢ` nodes at depth `j`. -/
private lemma card_image_chain_le (j : ℕ) :
    (univ.image (π j)).card ≤ ∏ i ∈ range j, n i := by
  induction j with
  | zero =>
    rw [Finset.prod_range_zero, Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_image, Finset.mem_univ, true_and, h0] at ha hb
    obtain ⟨_, rfl⟩ := ha
    obtain ⟨_, rfl⟩ := hb
    rfl
  | succ j ih =>
    rw [Finset.prod_range_succ]
    calc (univ.image (π (j + 1))).card ≤ ((univ.image (π j)).biUnion (C j)).card := by
          refine Finset.card_le_card fun x hx ↦ ?_
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx
          exact Finset.mem_biUnion.2 ⟨π j t, Finset.mem_image_of_mem _ (mem_univ t), hπ j t⟩
      _ ≤ (univ.image (π j)).card * n j :=
          Finset.card_biUnion_le_card_mul _ _ _ fun c _ ↦ hn j c
      _ ≤ _ := Nat.mul_le_mul_right _ ih

/-- A covering tree with at most `nᵢ` children per node at depth `i` has at most
`∏_{i ≤ j} nᵢ` edges from depth `j` to depth `j + 1`. -/
private lemma card_image_chain_pair_le (j : ℕ) :
    (univ.image fun t ↦ (π j t, π (j + 1) t)).card ≤ ∏ i ∈ range (j + 1), n i := by
  rw [Finset.prod_range_succ]
  calc _ ≤ ((univ.image (π j)).biUnion fun c ↦ (C j c).image (Prod.mk c)).card := by
        refine Finset.card_le_card fun x hx ↦ ?_
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_biUnion.2 ⟨π j t, Finset.mem_image_of_mem _ (mem_univ t),
          Finset.mem_image_of_mem _ (hπ j t)⟩
    _ ≤ (univ.image (π j)).card * n j :=
        Finset.card_biUnion_le_card_mul _ _ _ fun c _ ↦ Finset.card_image_le.trans (hn j c)
    _ ≤ _ := Nat.mul_le_mul_right _ (card_image_chain_le C n hn π t₀ h0 hπ j)

end Tree

/-! ### The chaining sums -/

/-- `∑_{j < L} rⱼ ∑_{i ≤ j} aᵢ + 2 r_L ∑_{i < L} aᵢ = 2 ∑_{i < L} rᵢ aᵢ` when
`rⱼ = 2 rⱼ₊₁`. -/
private lemma sum_mul_sum_range_add (r a : ℕ → ℝ) (hr : ∀ j, r j = 2 * r (j + 1)) (L : ℕ) :
    ∑ j ∈ range L, r j * ∑ i ∈ range (j + 1), a i + 2 * r L * ∑ i ∈ range L, a i =
      2 * ∑ i ∈ range L, r i * a i := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, sum_range_succ a L, sum_range_succ (fun i ↦ r i * a i)]
    linear_combination ih - (∑ i ∈ range L, a i + a L) * hr L

/-- `∑_{i < L} (gᵢ - gᵢ₊₄) ≤ 4 W` for `0 ≤ g ≤ W`. -/
private lemma sum_range_sub_shift_le (g : ℕ → ℝ) {W : ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hgW : ∀ i, g i ≤ W) (L : ℕ) : ∑ i ∈ range L, (g i - g (i + 4)) ≤ 4 * W := by
  have key : ∀ L, ∑ i ∈ range L, (g i - g (i + 4)) + (g L + g (L + 1) + g (L + 2) + g (L + 3)) =
      g 0 + g 1 + g 2 + g 3 := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ]
      have e1 : L + 1 + 1 = L + 2 := rfl
      have e2 : L + 1 + 2 = L + 3 := rfl
      have e3 : L + 1 + 3 = L + 4 := rfl
      rw [e1, e2, e3]
      linarith
  have := key L
  linarith [hg0 L, hg0 (L + 1), hg0 (L + 2), hg0 (L + 3), hgW 0, hgW 1, hgW 2, hgW 3]

/-- `√(2 x² y) ≤ √2 x ∑ᵢ √fᵢ` when `y ≤ ∑ᵢ fᵢ`. -/
private lemma sqrt_two_mul_sq_mul_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ ∑ i ∈ s, f i) :
    √(2 * x ^ 2 * y) ≤ √2 * (x * ∑ i ∈ s, √(f i)) := by
  have hS : ∑ i ∈ s, f i ≤ (∑ i ∈ s, √(f i)) ^ 2 := by
    calc ∑ i ∈ s, f i = ∑ i ∈ s, √(f i) ^ 2 :=
          sum_congr rfl fun i hi ↦ (Real.sq_sqrt (hf i hi)).symm
      _ ≤ _ := sum_sq_le_sq_sum_of_nonneg fun i _ ↦ Real.sqrt_nonneg _
  rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg hx (sum_nonneg fun i _ ↦ Real.sqrt_nonneg _)))]
  calc 2 * x ^ 2 * y ≤ 2 * x ^ 2 * (∑ i ∈ s, √(f i)) ^ 2 := by
        gcongr
        exact hy.trans hS
    _ = (√2 * (x * ∑ i ∈ s, √(f i))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        ring

/-- **Chaining along a tree**: for every depth `L`, `E max_T X` is at most the sum over the
levels `j < L` of the subgaussian bounds for the increments along the edges at level `j`, plus
that for the increments from the points to their ancestors at depth `L`. -/
private lemma integral_sup'_le_chain {T : Type*} [Fintype T] [Nonempty T] [DecidableEq T]
    (X : T → Ω → ℝ) (c : T → T → ℝ≥0)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (c s t) μ)
    (hXi : ∀ t, Integrable (X t) μ) (t₀ : T) (hX0 : ∫ ω, X t₀ ω ∂μ = 0)
    (π : ℕ → T → T) (h0 : ∀ t, π 0 t = t₀) (r : ℕ → ℝ)
    (hr : ∀ j t, (c (π (j + 1) t) (π j t) : ℝ) ≤ r j ^ 2) (L : ℕ)
    (hL : ∀ t, (c t (π L t) : ℝ) ≤ r L ^ 2) :
    ∫ ω, univ.sup' univ_nonempty (fun t ↦ X t ω) ∂μ ≤
      ∑ j ∈ range L,
          √(2 * r j ^ 2 * Real.log (univ.image fun t ↦ (π j t, π (j + 1) t)).card) +
        √(2 * r L ^ 2 * Real.log (Fintype.card T)) := by
  set E : ℕ → Finset (T × T) := fun j ↦ univ.image fun t ↦ (π j t, π (j + 1) t)
  have hE : ∀ j, (E j).Nonempty := fun j ↦ univ_nonempty.image _
  set Y : ℕ → Ω → ℝ := fun j ω ↦ (E j).sup' (hE j) fun e ↦ X e.2 ω - X e.1 ω
  set R : Ω → ℝ := fun ω ↦ univ.sup' univ_nonempty fun t ↦ X t ω - X (π L t) ω
  have hYi : ∀ j, Integrable (Y j) μ := fun j ↦
    integrable_finset_sup' _ fun e _ ↦ (hXi e.2).sub (hXi e.1)
  have hRi : Integrable R μ := integrable_finset_sup' _ fun t _ ↦ (hXi t).sub (hXi _)
  have hSi : Integrable (fun ω ↦ ∑ j ∈ range L, Y j ω) μ :=
    integrable_finsetSum _ fun j _ ↦ hYi j
  have hpt : ∀ ω, univ.sup' univ_nonempty (fun t ↦ X t ω) ≤
      X t₀ ω + ∑ j ∈ range L, Y j ω + R ω := by
    intro ω
    refine Finset.sup'_le _ _ fun t _ ↦ ?_
    have htel := Finset.sum_range_sub (fun j ↦ X (π j t) ω) L
    simp only [h0] at htel
    have hY : ∀ j ∈ range L, X (π (j + 1) t) ω - X (π j t) ω ≤ Y j ω := fun j _ ↦
      Finset.le_sup' (fun e : T × T ↦ X e.2 ω - X e.1 ω)
        (Finset.mem_image_of_mem (fun t ↦ (π j t, π (j + 1) t)) (mem_univ t))
    have hR : X t ω - X (π L t) ω ≤ R ω :=
      Finset.le_sup' (fun t ↦ X t ω - X (π L t) ω) (mem_univ t)
    linarith [Finset.sum_le_sum hY]
  calc ∫ ω, univ.sup' univ_nonempty (fun t ↦ X t ω) ∂μ
      ≤ ∫ ω, (X t₀ ω + ∑ j ∈ range L, Y j ω + R ω) ∂μ :=
        integral_mono (integrable_finset_sup' _ fun t _ ↦ hXi t)
          (((hXi t₀).add hSi).add hRi) hpt
    _ = ∑ j ∈ range L, ∫ ω, Y j ω ∂μ + ∫ ω, R ω ∂μ := by
        rw [integral_add (f := fun ω ↦ X t₀ ω + ∑ j ∈ range L, Y j ω) ((hXi t₀).add hSi) hRi,
          integral_add (f := X t₀) (hXi t₀) hSi, hX0, zero_add,
          integral_finsetSum _ fun j _ ↦ hYi j]
    _ ≤ _ := by
        refine add_le_add (sum_le_sum fun j _ ↦ ?_) ?_
        · refine integral_finset_sup'_le_sqrt_log _ _ _ (fun e ↦ c e.2 e.1)
            (fun e _ ↦ hX e.2 e.1) fun e he ↦ ?_
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 he
          exact hr j t
        · rw [← Finset.card_univ]
          exact integral_finset_sup'_le_sqrt_log _ _ _ (fun t ↦ c t (π L t))
            (fun t _ ↦ hX t (π L t)) fun t _ ↦ hL t

/-- **The final chaining sum**: with `mⱼ ≤ ∏_{i ≤ j} nᵢ` edges at level `j`, `rⱼ = 2 rⱼ₊₁`, and
`∑ᵢ rᵢ √(log nᵢ) ≤ 128 W`, the subgaussian bounds `√(2 rⱼ² log mⱼ)` of the levels sum to at most
`2√2 ∑ᵢ rᵢ √(log nᵢ) ≤ 384 W`. -/
private lemma sum_sqrt_log_card_le (r : ℕ → ℝ) (hr0 : ∀ j, 0 ≤ r j)
    (hr2 : ∀ j, r j = 2 * r (j + 1)) (n : ℕ → ℕ) (hn : ∀ i, 0 < n i) {m : ℕ → ℕ}
    (hm : ∀ j, 0 < m j) (hmn : ∀ j, m j ≤ ∏ i ∈ range (j + 1), n i) {W : ℝ} (hW : 0 ≤ W)
    (L : ℕ) (hsum : ∑ i ∈ range L, r i * √(Real.log (n i)) ≤ 128 * W) :
    ∑ j ∈ range L, √(2 * r j ^ 2 * Real.log (m j)) ≤ 384 * W := by
  set a : ℕ → ℝ := fun i ↦ √(Real.log (n i))
  have hlevel : ∀ j, √(2 * r j ^ 2 * Real.log (m j)) ≤
      √2 * (r j * ∑ i ∈ range (j + 1), a i) := by
    intro j
    refine sqrt_two_mul_sq_mul_le _ (fun i ↦ Real.log (n i))
      (fun i _ ↦ Real.log_natCast_nonneg _) (hr0 j) ?_
    calc Real.log (m j) ≤ Real.log (∏ i ∈ range (j + 1), (n i : ℝ)) :=
          Real.log_le_log (Nat.cast_pos.2 (hm j)) (by exact_mod_cast hmn j)
      _ = _ := Real.log_prod fun i _ ↦ Nat.cast_ne_zero.2 (hn i).ne'
  have hid := sum_mul_sum_range_add r a hr2 L
  have ha : 0 ≤ 2 * r L * ∑ i ∈ range L, a i :=
    mul_nonneg (mul_nonneg two_pos.le (hr0 L)) (sum_nonneg fun i _ ↦ Real.sqrt_nonneg _)
  have hs2 : √2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have h1 : ∑ j ∈ range L, r j * ∑ i ∈ range (j + 1), a i ≤ 256 * W := by linarith
  calc ∑ j ∈ range L, √(2 * r j ^ 2 * Real.log (m j))
      ≤ √2 * ∑ j ∈ range L, r j * ∑ i ∈ range (j + 1), a i := by
        rw [mul_sum]
        exact sum_le_sum fun j _ ↦ hlevel j
    _ ≤ √2 * (256 * W) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ ≤ 384 * W := by nlinarith

/-! ### The comparison for transitive processes -/

section Transitive

variable {T P : Type*} [Fintype T] [Fintype P]

/-- **One level of the chaining sum**: if `S ⊆ B(t₀, r)` is `r/2`-separated and all balls of
the same radius have the same expected maximum, local growth at `ρ = r/8` gives
`r √(log |S|) ≤ 32 (ψ(2r) - ψ(r/8))` for `ψ(ρ) = E max_{B(t₀, ρ)} G`. -/
private lemma mul_sqrt_log_card_le (φ : T → P → ℝ) (t₀ : T)
    (hψ : ∀ c ρ, expMax φ (gaussBall φ c ρ) = expMax φ (gaussBall φ t₀ ρ)) {r : ℝ}
    (hr : 0 ≤ r) (S : Finset T) (hS : S.Nonempty) (hSB : S ⊆ gaussBall φ t₀ r)
    (hsep : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → r / 2 < gaussDist φ s s') :
    r * √(Real.log S.card) ≤
      32 * (expMax φ (gaussBall φ t₀ (2 * r)) - expMax φ (gaussBall φ t₀ (r / 8))) := by
  have hlg := local_growth φ t₀ (r := r) (ρ := r / 8) (by linarith) S hS
    (fun s hs ↦ mem_gaussBall.1 (hSB hs)) fun s hs s' hs' hss' ↦ by
      have := hsep s hs s' hs' hss'
      linarith
  have hinf : (S.inf' hS fun s ↦ expMax φ (gaussBall φ s (r / 8))) =
      expMax φ (gaussBall φ t₀ (r / 8)) := by
    rw [show (fun s ↦ expMax φ (gaussBall φ s (r / 8))) =
      fun _ ↦ expMax φ (gaussBall φ t₀ (r / 8)) from funext fun s ↦ hψ s _]
    exact Finset.inf'_const hS _
  have hmono : expMax φ (gaussBall φ t₀ (r + r / 8)) ≤ expMax φ (gaussBall φ t₀ (2 * r)) :=
    expMax_mono φ ⟨t₀, mem_gaussBall_self φ t₀ (by linarith)⟩ fun x hx ↦
      mem_gaussBall.2 ((mem_gaussBall.1 hx).trans (by linarith))
  rw [hinf] at hlg
  linarith

/-- **The covering tree**: if distance-preserving bijections `e c` with `e c t₀ = c` exist and
`rⱼ = 2 rⱼ₊₁` with `T ⊆ B(t₀, r₀)`, there are maximal `rⱼ/2`-separated subsets `Sⱼ` of
`B(t₀, rⱼ)` and chains `π j t` of centers, with `π j t` within `rⱼ` of `t` and of `π (j + 1) t`,
and at most `∏_{i ≤ j} |Sᵢ|` edges from depth `j` to depth `j + 1`. -/
private lemma exists_tree [DecidableEq T] (φ : T → P → ℝ) (t₀ : T) (e : T → T ≃ T)
    (he : ∀ c, e c t₀ = c) (hd : ∀ c u v, gaussDist φ (e c u) (e c v) = gaussDist φ u v)
    (r : ℕ → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hr2 : ∀ j, r j = 2 * r (j + 1))
    (h₀ : ∀ t, gaussDist φ t₀ t ≤ r 0) :
    ∃ (S : ℕ → Finset T) (π : ℕ → T → T), (∀ j, (S j).Nonempty ∧ S j ⊆ gaussBall φ t₀ (r j) ∧
      ∀ s ∈ S j, ∀ s' ∈ S j, s ≠ s' → r j / 2 < gaussDist φ s s') ∧ (∀ t, π 0 t = t₀) ∧
      (∀ j t, gaussDist φ (π j t) t ≤ r j) ∧ (∀ j t, gaussDist φ (π j t) (π (j + 1) t) ≤ r j) ∧
      ∀ j, (univ.image fun t ↦ (π j t, π (j + 1) t)).card ≤ ∏ i ∈ range (j + 1), (S i).card := by
  choose S hSB hSsep hScov using fun j ↦
    exists_separated_cover φ (gaussBall φ t₀ (r j)) (δ := r j / 2) (by linarith [hr0 j])
  set C : ℕ → T → Finset T := fun j c ↦ (S j).map (e c).toEmbedding
  have hC : ∀ j c t, gaussDist φ c t ≤ r j → ∃ s ∈ C j c, gaussDist φ s t ≤ r (j + 1) := by
    intro j c t hct
    have hx : (e c).symm t ∈ gaussBall φ t₀ (r j) := by
      rw [mem_gaussBall]
      calc gaussDist φ t₀ ((e c).symm t) = gaussDist φ (e c t₀) (e c ((e c).symm t)) :=
            (hd c _ _).symm
        _ = gaussDist φ c t := by rw [he, Equiv.apply_symm_apply]
        _ ≤ r j := hct
    obtain ⟨s, hs, hsx⟩ := hScov j _ hx
    refine ⟨e c s, Finset.mem_map_of_mem _ hs, ?_⟩
    calc gaussDist φ (e c s) t = gaussDist φ (e c s) (e c ((e c).symm t)) := by
          rw [Equiv.apply_symm_apply]
      _ = gaussDist φ s ((e c).symm t) := hd c _ _
      _ ≤ r j / 2 := hsx
      _ = r (j + 1) := by linarith [hr2 j]
  have hCd : ∀ j c s, s ∈ C j c → gaussDist φ c s ≤ r j := by
    intro j c s hs
    rw [Finset.mem_map_equiv] at hs
    calc gaussDist φ c s = gaussDist φ (e c t₀) (e c ((e c).symm s)) := by
          rw [he, Equiv.apply_symm_apply]
      _ = gaussDist φ t₀ ((e c).symm s) := hd c _ _
      _ ≤ r j := mem_gaussBall.1 (hSB j hs)
  obtain ⟨π, h0, hπd, hπC⟩ := exists_chain (gaussDist φ) r C hC t₀ h₀
  refine ⟨S, π, fun j ↦ ⟨?_, hSB j, hSsep j⟩, h0, hπd, fun j t ↦ hCd j _ _ (hπC j t),
    fun j ↦ card_image_chain_pair_le C (fun i ↦ (S i).card) (fun j c ↦ (Finset.card_map _).le)
      π t₀ h0 hπC j⟩
  obtain ⟨s, hs, -⟩ := hScov j t₀ (mem_gaussBall_self φ t₀ (hr0 j))
  exact ⟨s, hs⟩

end Transitive

/-- **Subgaussian comparison for transitive Gaussian processes**: if the symmetries of the
Gaussian process `G_t = ⟨φ t, g⟩` (bijections of `T` preserving its canonical distance and the
expected maxima) act transitively on `T`, then a centered process `X` whose increments
`X_s - X_t` are subgaussian with variance proxy `E (G_s - G_t)²` has
`E max_T X ≤ 384 E max_T G`. -/
theorem integral_sup'_le_of_transitive {T P : Type*} [Fintype T] [Nonempty T] [Fintype P]
    (φ : T → P → ℝ)
    (htrans : ∀ s t : T, ∃ e : T ≃ T, e s = t ∧
      (∀ u v, gaussDist φ (e u) (e v) = gaussDist φ u v) ∧
      ∀ S : Finset T, expMax φ (S.map e.toEmbedding) = expMax φ S)
    (X : T → Ω → ℝ) (hXi : ∀ t, Integrable (X t) μ) (hX0 : ∀ t, ∫ ω, X t ω ∂μ = 0)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (gaussDistSq φ s t) μ) :
    ∫ ω, univ.sup' univ_nonempty (fun t ↦ X t ω) ∂μ ≤ 384 * expMax φ univ := by
  classical
  obtain ⟨t₀⟩ := ‹Nonempty T›
  choose e he hd hexp using htrans t₀
  set W := expMax φ univ
  have hW : 0 ≤ W := expMax_nonneg φ univ
  set ψ : ℝ → ℝ := fun ρ ↦ expMax φ (gaussBall φ t₀ ρ)
  have hψ : ∀ c ρ, expMax φ (gaussBall φ c ρ) = ψ ρ := fun c ρ ↦ by
    rw [← he c, ← map_gaussBall φ (e c) (hd c), hexp]
  set D := ∑ t, gaussDist φ t₀ t
  have hD : 0 ≤ D := sum_nonneg fun t _ ↦ gaussDist_nonneg φ t₀ t
  set r : ℕ → ℝ := fun j ↦ D / 2 ^ j
  have hr0 : ∀ j, 0 ≤ r j := fun j ↦ div_nonneg hD (by positivity)
  have hr2 : ∀ j, r j = 2 * r (j + 1) := fun j ↦ by
    simp only [r, pow_succ]
    field_simp
  obtain ⟨S, π, hS, h0, hπd, hπe, hcard⟩ := exists_tree φ t₀ e he hd r hr0 hr2 fun t ↦ by
    simp only [r, pow_zero, div_one]
    exact single_le_sum (fun t _ ↦ gaussDist_nonneg φ t₀ t) (mem_univ t)
  set a : ℕ → ℝ := fun i ↦ √(Real.log (S i).card)
  -- the telescoped local growth bounds
  have hsum : ∀ L, ∑ i ∈ range L, r i * a i ≤ 128 * W := by
    intro L
    set g : ℕ → ℝ := fun i ↦ ψ (2 * r i)
    have hlg : ∀ i, r i * a i ≤ 32 * (g i - g (i + 4)) := by
      intro i
      have h8 : r i / 8 = 2 * r (i + 4) := by
        linarith [hr2 i, hr2 (i + 1), hr2 (i + 2), hr2 (i + 3)]
      have := mul_sqrt_log_card_le φ t₀ hψ (hr0 i) (S i) (hS i).1 (hS i).2.1 (hS i).2.2
      rw [h8] at this
      exact this
    calc ∑ i ∈ range L, r i * a i ≤ ∑ i ∈ range L, 32 * (g i - g (i + 4)) :=
          sum_le_sum fun i _ ↦ hlg i
      _ = 32 * ∑ i ∈ range L, (g i - g (i + 4)) := (mul_sum ..).symm
      _ ≤ 32 * (4 * W) := by
          gcongr
          exact sum_range_sub_shift_le g (fun i ↦ expMax_nonneg _ _) (fun i ↦ expMax_mono φ
            ⟨t₀, mem_gaussBall_self φ t₀ (by linarith [hr0 i])⟩ (subset_univ _)) L
      _ = 128 * W := by ring
  -- the chaining bound at depth `L`
  have hchain : ∀ L, ∫ ω, univ.sup' univ_nonempty (fun t ↦ X t ω) ∂μ ≤
      384 * W + r L * √(2 * Real.log (Fintype.card T)) := by
    intro L
    have h := integral_sup'_le_chain X (gaussDistSq φ) hX hXi t₀ (hX0 t₀) π h0 r
      (fun j t ↦ by
        rw [← sq_gaussDist, gaussDist_comm]
        exact pow_le_pow_left₀ (gaussDist_nonneg _ _ _) (hπe j t) 2) L
      (fun t ↦ by
        rw [← sq_gaussDist, gaussDist_comm]
        exact pow_le_pow_left₀ (gaussDist_nonneg _ _ _) (hπd L t) 2)
    have hlast : √(2 * r L ^ 2 * Real.log (Fintype.card T)) =
        r L * √(2 * Real.log (Fintype.card T)) := by
      rw [show 2 * r L ^ 2 * Real.log (Fintype.card T) =
        r L ^ 2 * (2 * Real.log (Fintype.card T)) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (hr0 L)]
    have hlev := sum_sqrt_log_card_le r hr0 hr2 (fun i ↦ (S i).card) (fun i ↦ (hS i).1.card_pos)
      (fun j ↦ Finset.card_pos.2 (univ_nonempty.image _)) hcard hW L (hsum L)
    linarith
  -- let the depth tend to infinity
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set K := √(2 * Real.log (Fintype.card T))
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (D * K / ε) one_lt_two
  have hrL : r L * K < ε := by
    rw [div_lt_iff₀ hε] at hL
    simp only [r]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  linarith [hchain L]

end ProbabilityTheory
