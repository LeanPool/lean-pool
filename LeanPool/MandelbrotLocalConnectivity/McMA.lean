/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.HybridCharts

/-!
# Nested quadratic-like restrictions, 1: the two-constants argument

Towards [McM94, Theorem 5.11] (`HC.McM511`): two quadratic-like restrictions `g : U' → U`, `g : V'
→ V` with `V' ⊆ U'` have the same filled Julia set. The proof is not McMullen's (density of
backward orbits). It has no cases and no hypotheses.

`two_const`: let `K₁ ⊆ K₂` be the filled Julia sets, `a ∉ K₂` and `u(z) = 1/(z - a)`. Then `|u|`
has the same maximum on `K₂` as on `K₁`. Let `χ : U → 𝔻` be the Riemann map with `χ(g 0) = 0`. The
function `u^m / (χ ∘ gⁿ)` is
holomorphic on `{r < |χ ∘ gⁿ| < R}`. On `|χ ∘ gⁿ| = r` the points lie in `g⁻ⁿ(V)`, which shrinks
to `K₁`; on `|χ ∘ gⁿ| = R` they lie in `g⁻ⁿ(U)`, which shrinks to `K₂`. By the maximum principle
`|u|^m ≤ (ρ/R) q^m max_{K₂} |u|^m`
on `K₂`, where `ρ = max |χ|` on `U'`, `q → 1` as `n → ∞`, and `m` is so large that the bound at
`|χ ∘ gⁿ| = r` is the smaller one. This is false at the maximum point, as `ρ < R`.
-/

@[expose] public section

open Set Filter Topology Metric

noncomputable section
namespace MLC.McM
open MLC.HC

variable {g : ℂ → ℂ} {U' U V' V : Set ℂ}

/-- the points of `U'` with `n` iterates in `U'`, the last value in `C` -/
def P (g : ℂ → ℂ) (U' : Set ℂ) (n : ℕ) (C : Set ℂ) : Set ℂ :=
  {z | (∀ k < n, g^[k] z ∈ U') ∧ g^[n] z ∈ C}

lemma P_zero (C : Set ℂ) : P g U' 0 C = C := by ext z; simp [P]

lemma P_succ (n : ℕ) (C : Set ℂ) : P g U' (n + 1) C = {z | z ∈ U' ∧ g z ∈ P g U' n C} :=
  by
  ext z
  simp only [P, mem_ofPred_eq, Function.iterate_succ_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact
      ⟨h1 0 (by omega), fun k hk => by have := h1 (k + 1) (by omega); rwa
          [Function.iterate_succ_apply] at this, h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun k hk => ?_, h2⟩
    rcases k with _ | k
    · exact h0
    · rw [Function.iterate_succ_apply]; exact h1 k (by omega)

/-- a quadratic-like map is proper -/
lemma proper (h : QL g U' U) {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ U) :
    IsCompact {z | z ∈ U' ∧ g z ∈ C} :=
  by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h2.exists_inv
  have hS : IsCompact (χ '' C) := hC.image_of_continuousOn (hχ.continuousOn.mono hCU)
  have hSb : ∀ t : ℂ, t ^ 2 ∈ χ '' C → t ∈ ball (0 : ℂ) 1 :=
    by
    rintro t ⟨w, hw, e⟩
    have h4 := mem_ball_zero_iff.1 (hm (hCU hw))
    rw [e, norm_pow] at h4
    rw [mem_ball_zero_iff]
    by_contra h5
    exact absurd h4 (not_lt.2 (one_le_pow₀ (not_lt.1 h5)))
  have hT : IsCompact {t : ℂ | t ^ 2 ∈ χ '' C} :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hS.isClosed.preimage (continuous_pow 2)) fun t ht =>
      ball_subset_closedBall (hSb t ht)
  have e : {z | z ∈ U' ∧ g z ∈ C} = ψ '' {t : ℂ | t ^ 2 ∈ χ '' C} :=
    by
    ext z; constructor
    · rintro ⟨hz, hg⟩
      rw [← h1.image] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      refine ⟨t, ⟨g (ψ t), hg, ?_⟩, rfl⟩
      rw [h3 t ht, hl _ (sq_mem_ball ht)]
    · rintro ⟨t, ht, rfl⟩
      have hb := hSb t ht
      obtain ⟨w, hw, e⟩ := ht
      refine ⟨by rw [← h1.image]; exact mem_image_of_mem _ hb, ?_⟩
      rw [h3 t hb, ← e, hr w (hCU hw)]; exact hw
  rw [e]
  exact hT.image_of_continuousOn (h1.diff.continuousOn.mono fun t ht => hSb t ht)

lemma P_compact (h : QL g U' U) {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ U) (n : ℕ) :
    IsCompact (P g U' n C) ∧ P g U' n C ⊆ U := by
  induction n with
  | zero => rw [P_zero]; exact ⟨hC, hCU⟩
  | succ n ih => rw [P_succ]; exact ⟨proper h ih.1 ih.2, fun z hz => h.subset hz.1⟩

/-- the preimages `g⁻ⁿ(U)` shrink to the filled Julia set -/
lemma nest (h : QL g U' U) {N : Set ℂ} (hN : IsOpen N) (hK : Kf g U' ⊆ N) :
    ∃ n₀, ∀ n, n₀ < n → ∀ z, (∀ k < n, g^[k] z ∈ U') → z ∈ N :=
  by
  have hc := fun n => (P_compact h h.2.1 h.2.2 n).1
  have hanti : Antitone fun n => P g U' n (closure U') :=
    antitone_nat_of_succ_le fun n z hz =>
      ⟨fun k hk => hz.1 k (by omega), subset_closure (hz.1 n (by omega))⟩
  obtain ⟨n, hn⟩ :=
    exists_subset_nhds_of_isCompact (V := fun n => P g U' n (closure U')) hanti.directed_ge
      hc (U := N)
      (mem_nhdsSet_iff_forall.2 fun z hz =>
        hN.mem_nhds (hK fun k => (mem_iInter.1 hz (k + 1)).1 k (by omega)))
  exact ⟨n, fun m hm z hz => hn ⟨fun k hk => hz k (by omega), subset_closure (hz n hm)⟩⟩

lemma diff_iter (h : QL g U' U) {n : ℕ} {z : ℂ} (hz : ∀ k < n, g^[k] z ∈ U') :
    DifferentiableAt ℂ g^[n] z := by
  induction n with
  | zero => exact differentiableAt_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact
      (h.diff.differentiableAt (h.isOpen.mem_nhds (hz n (by omega)))).comp z
        (ih fun k hk => hz k (by omega))

lemma image_V (h' : QL g V' V) :
    ∀ w ∈ V, ∃ r ∈ V', ∃ s ∈ V', g r = w ∧ g s = w ∧ (r = s → r = 0) :=
  by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h'
  intro w hw
  rw [← h2.image] at hw
  obtain ⟨x, hx, rfl⟩ := hw
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq x (n := 2) (by norm_num)
  have htb : t ∈ ball (0 : ℂ) 1 :=
    by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [← ht, norm_pow] at hx
    by_contra h5
    exact absurd hx (not_lt.2 (one_le_pow₀ (not_lt.1 h5)))
  have htb' : -t ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
  refine
    ⟨ψ t, h1.image ▸ mem_image_of_mem _ htb, ψ (-t), h1.image ▸ mem_image_of_mem _ htb', by
      rw [h3 t htb, ht], by rw [h3 _ htb', neg_sq, ht], fun e => ?_⟩
  have h4 := h1.inj htb htb' e
  rw [self_eq_neg.1 h4, h1.zero]

/-- both maps have degree two, so `g⁻¹(V) = V'` in `U'` -/
lemma pull (h : QL g U' U) (h' : QL g V' V) (hs : V' ⊆ U') {p : ℂ} (hp : p ∈ U') (hg : g p ∈ V)
    : p ∈ V' := by
  obtain ⟨r, hr, s, hs', e1, e2, e3⟩ := image_V h' _ hg
  have h0 : (0 : ℂ) ∈ V' := h'.zero_mem
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  -- points with the same value have the coordinates `t`, `-t`
  have key : ∀ q ∈ U', g q = g p → ∃ t ∈ ball (0 : ℂ) 1, ∃ x ∈ ball (0 : ℂ) 1, ψ t = p ∧ ψ x =
      q ∧ (x = t ∨ x = -t) := fun q hq e => by
    rw [← h1.image] at hq hp
    obtain ⟨t, ht, rfl⟩ := hp; obtain ⟨x, hx, rfl⟩ := hq
    rw [h3 t ht, h3 x hx] at e
    exact ⟨t, ht, x, hx, rfl, rfl, sq_eq_sq_iff_eq_or_eq_neg.1 (h2.inj (sq_mem_ball hx)
        (sq_mem_ball ht) e)⟩
  obtain ⟨t, ht, x, hx, a1, a2, a3⟩ := key r (hs hr) e1
  obtain ⟨t', ht', y, hy, b1, b2, b3⟩ := key s (hs hs') e2
  obtain rfl : t = t' := h1.inj ht ht' (a1.trans b1.symm)
  rcases a3 with rfl | a3
  · rw [← a1, a2]; exact hr
  rcases b3 with rfl | b3
  · rw [← b1, b2]; exact hs'
  have h4 : r = s := by rw [← a2, ← b2, a3, b3]
  have h5 : x = 0 := h1.inj hx (mem_ball_self one_pos) (by rw [a2, e3 h4, h1.zero])
  have h6 : t = x := by rw [h5] at a3 ⊢; exact neg_eq_zero.1 a3.symm
  rw [← a1, h6, a2]; exact hr

lemma pull_iter (h : QL g U' U) (h' : QL g V' V) (hs : V' ⊆ U') (n : ℕ) :
    ∀ z, (∀ k < n, g^[k] z ∈ U') → g^[n] z ∈ V → ∀ k < n, g^[k] z ∈ V' := by
  induction n with
  | zero => exact fun z _ _ k hk => absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro z hz hV
    have h1 :=
      ih (g z)
        (fun k hk => by have := hz (k + 1) (by omega); rwa [Function.iterate_succ_apply] at this)
        (by rwa [Function.iterate_succ_apply] at hV)
    have h2 : g z ∈ V := by
      rcases n with _ | n
      · exact hV
      · exact h'.subset (h1 0 (by omega))
    intro k hk
    rcases k with _ | k
    · exact pull h h' hs (hz 0 (by omega)) h2
    · rw [Function.iterate_succ_apply]; exact h1 k (by omega)

/-- **the two-constants argument**: `|1/(z - a)|` cannot be larger at a point of the large filled
Julia set than on the small one -/
theorem two_const (h : QL g U' U) (h' : QL g V' V) (hs : V' ⊆ U') {a z₁ : ℂ} {A B : ℝ}
    (hB0 : 0 < B) (hBA : B < A) (ha : a ∉ Kf g U') (hA : ∀ z ∈ Kf g U', ‖(z - a)⁻¹‖ ≤ A)
    (hz₁ : z₁ ∈ Kf g U') (hz₁A : ‖(z₁ - a)⁻¹‖ = A) (hB : ∀ z ∈ Kf g V', ‖(z - a)⁻¹‖ < B)
        : False := by
  have hA0 : 0 < A := hB0.trans hBA
  have hKK : Kf g V' ⊆ Kf g U' := fun z hz k => hs (hz k)
  have hne : ∀ z ∈ Kf g U', 0 < ‖z - a‖ := fun z hz => norm_pos_iff.2 (sub_ne_zero.2 fun e => ha
      (e ▸ hz))
  have hN : ∀ {c : ℝ} {z : ℂ}, 0 < c → (1 < c * ‖z - a‖ ↔ 0 < ‖z - a‖ ∧ ‖(z - a)⁻¹‖ < c) :=
      fun {c z} hc => by
    constructor
    · intro h1
      have h2 : 0 < ‖z - a‖ := by by_contra h3; nlinarith [norm_nonneg (z - a)]
      refine ⟨h2, ?_⟩
      rw [norm_inv, inv_lt_iff_one_lt_mul₀ h2]; exact h1
    · rintro ⟨h2, h3⟩
      rwa [norm_inv, inv_lt_iff_one_lt_mul₀ h2] at h3
  have hNo : ∀ c : ℝ, IsOpen {z : ℂ | 1 < c * ‖z - a‖} := fun c => isOpen_lt continuous_const (by
      fun_prop)
  have hg0 : g 0 ∈ V := h'.mapsTo h'.zero_mem
  have hU'o := h.isOpen
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, h4, h5⟩ := id h
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h2.exists_inv
  have hUo : IsOpen U := isOpen_unif h2
  have hVo : IsOpen V := by obtain ⟨⟨ψ', φ', -, h2', -⟩, -⟩ := h'; exact isOpen_unif h2'
  -- the constants
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ z ∈ U', ‖χ z‖ ≤ ρ := by
    obtain ⟨z, hz, hmax⟩ := h4.exists_isMaxOn ⟨0, subset_closure h.zero_mem⟩
        ((hχ.continuousOn.mono h5).norm)
    exact ⟨‖χ z‖, norm_nonneg _, mem_ball_zero_iff.1 (hm (h5 hz)), fun w hw => isMaxOn_iff.1 hmax
        w (subset_closure hw)⟩
  obtain ⟨R, hR1, hR2⟩ := exists_between hρ1
  have hR0 : 0 < R := hρ0.trans_lt hR1
  obtain ⟨r, hr0, hrV⟩ : ∃ r > 0, ∀ t : ℂ, ‖t‖ ≤ r → φ t ∈ V := by
    have h6 : ContinuousAt φ 0 := (h2.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self
        one_pos))).continuousAt
    obtain ⟨r, hr0, h7⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h6 (hVo.mem_nhds (by
        rw [h2.zero]; exact hg0)))
    exact ⟨r, hr0, fun t ht => h7 (mem_closedBall_zero_iff.2 ht)⟩
  obtain ⟨m, hm1⟩ := exists_pow_lt_of_lt_one (div_pos hr0 hR0) ((div_lt_one hA0).2 hBA)
  have hm2 : B ^ m / r ≤ A ^ m / R := by
    rw [div_pow, div_lt_div_iff₀ (pow_pos hA0 m) hR0] at hm1
    rw [div_le_div_iff₀ hr0 hR0]; linarith
  obtain ⟨q, hq2, hq1⟩ : ∃ q : ℝ, q ^ m * ρ < R ∧ 1 < q := by
    have h6 : Tendsto (fun q : ℝ => q ^ m * ρ) (𝓝[>] 1) (𝓝 (1 ^ m * ρ)) := (Continuous.tendsto (by
        fun_prop) 1).mono_left nhdsWithin_le_nhds
    rw [one_pow, one_mul] at h6
    exact ((h6.eventually (gt_mem_nhds hR1)).and self_mem_nhdsWithin).exists
  have hqA : A < q * A := by nlinarith
  obtain ⟨n₁, hn₁⟩ := nest h' (hNo B) fun z hz => (hN hB0).2 ⟨hne z (hKK hz), hB z hz⟩
  obtain ⟨n₂, hn₂⟩ := nest h (hNo (q * A)) fun z hz => (hN (hA0.trans hqA)).2 ⟨hne z hz,
      (hA z hz).trans_lt hqA⟩
  set n := n₁ + n₂ + 1 with hn
  have hnU : ∀ z, (∀ k < n, g^[k] z ∈ U') → g^[n] z ∈ U := fun z hz => by
    rw [hn, Function.iterate_succ_apply']; exact h.mapsTo (hz _ (by omega))
  have hsmall : ∀ z, (∀ k < n, g^[k] z ∈ U') → ‖χ (g^[n] z)‖ ≤ r → ‖(z - a)⁻¹‖ < B :=
      fun z hz hle => by
    have h6 := hrV _ hle
    rw [hr _ (hnU z hz)] at h6
    exact ((hN hB0).1 (hn₁ n (by omega) z (pull_iter h h' hs n z hz h6))).2
  -- the region
  set Ω : Set ℂ := {z | (∀ k < n, g^[k] z ∈ U') ∧ r < ‖χ (g^[n] z)‖ ∧ ‖χ (g^[n] z)‖ < R} with hΩ
  set C : Set ℂ := φ '' {t | r ≤ ‖t‖ ∧ ‖t‖ ≤ R} with hC
  have hCb : {t : ℂ | r ≤ ‖t‖ ∧ ‖t‖ ≤ R} ⊆ ball 0 1 := fun t ht => mem_ball_zero_iff.2
      (ht.2.trans_lt hR2)
  have hCc : IsCompact C := by
    refine IsCompact.image_of_continuousOn ?_ (h2.diff.continuousOn.mono hCb)
    exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset ((isClosed_le continuous_const
        continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun t ht =>
        mem_closedBall_zero_iff.2 ht.2
  have hCU : C ⊆ U := by rw [← h2.image]; exact image_mono hCb
  have hcl : ∀ z ∈ closure Ω, (∀ k < n, g^[k] z ∈ U') ∧ r ≤ ‖χ (g^[n] z)‖ ∧ ‖χ (g^[n] z)‖ ≤ R :=
      fun z hz => by
    have h6 : z ∈ P g U' n C := closure_minimal (show Ω ⊆ P g U' n C from fun z hz => ⟨hz.1,
        χ (g^[n] z), ⟨hz.2.1.le, hz.2.2.le⟩, hr _ (hnU z hz.1)⟩) (P_compact h hCc hCU
        n).1.isClosed hz
    obtain ⟨h7, t, ht, e⟩ := h6
    refine ⟨h7, ?_⟩
    rw [← e, hl t (hCb ht)]; exact ht
  have hdχ : ∀ z, (∀ k < n, g^[k] z ∈ U') → DifferentiableAt ℂ (fun z => χ (g^[n] z)) z :=
      fun z hz =>
    (hχ.differentiableAt (hUo.mem_nhds (hnU z hz))).comp z (diff_iter h hz)
  have hΩo : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨h6, h7, h8⟩
    have h9 := (hdχ z h6).continuousAt.norm
    have h10 : ∀ᶠ w in 𝓝 z, ∀ k ∈ Finset.range n, g^[k] w ∈ U' := (Finset.range
        n).eventually_all.2 fun k hk =>
      (diff_iter h fun j hj => h6 j (hj.trans (Finset.mem_range.1 hk))).continuousAt
          (hU'o.mem_nhds (h6 k (Finset.mem_range.1 hk)))
    filter_upwards [h10, h9.eventually (lt_mem_nhds h7), h9.eventually (gt_mem_nhds h8)]
        with w a1 a2 a3 using ⟨fun k hk => a1 k (Finset.mem_range.2 hk), a2, a3⟩
  have hΩb : Bornology.IsBounded Ω := h4.isBounded.subset fun z hz => subset_closure (hz.1 0 (by
      omega))
  set F : ℂ → ℂ := fun z => ((z - a)⁻¹) ^ m / χ (g^[n] z) with hF
  have hbig : ∀ z, (∀ k < n, g^[k] z ∈ U') → 0 < ‖z - a‖ ∧ ‖(z - a)⁻¹‖ < q * A :=
      fun z hz => (hN (hA0.trans hqA)).1 (hn₂ n (by omega) z hz)
  have hFd : DiffContOnCl ℂ F Ω := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    obtain ⟨h6, h7, -⟩ := hcl z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.div (((differentiableAt_id.sub_const a).inv (norm_pos_iff.1 (hbig z
        h6).1)).pow m) (hdχ z h6) (norm_pos_iff.1 (hr0.trans_le h7))
  have hFn : ∀ z, ‖F z‖ = ‖(z - a)⁻¹‖ ^ m / ‖χ (g^[n] z)‖ := fun z => by rw [hF]; simp only
      [norm_div, norm_pow]
  have hAq : A ^ m ≤ (q * A) ^ m := pow_le_pow_left₀ hA0.le hqA.le m
  have hfr : ∀ z ∈ frontier Ω, ‖F z‖ ≤ (q * A) ^ m / R := fun z hz => by
    obtain ⟨h6, h7, h8⟩ := hcl z (frontier_subset_closure hz)
    have h9 : z ∉ Ω := by rw [hΩo.frontier_eq] at hz; exact hz.2
    rw [hFn]
    rcases h7.eq_or_lt with e | h7'
    · rw [← e]
      calc ‖(z - a)⁻¹‖ ^ m / r ≤ B ^ m / r := by gcongr; exact (hsmall z h6 e.ge).le
        _ ≤ A ^ m / R := hm2
        _ ≤ _ := by gcongr
    · have e : ‖χ (g^[n] z)‖ = R := le_antisymm h8 (not_lt.1 fun h10 => h9 ⟨h6, h7', h10⟩)
      rw [e]; gcongr; exact (hbig z h6).2.le
  -- the maximum point
  have k1 : ∀ k < n, g^[k] z₁ ∈ U' := fun k _ => hz₁ k
  have k2 : ‖χ (g^[n] z₁)‖ ≤ ρ := hρ _ (hz₁ n)
  rcases le_or_gt ‖χ (g^[n] z₁)‖ r with k3 | k3
  · have := hsmall z₁ k1 k3; rw [hz₁A] at this; exact absurd this (not_lt.2 hBA.le)
  · have k4 := Complex.norm_le_of_forall_mem_frontier_norm_le hΩb hFd hfr (subset_closure (show z₁
      ∈ Ω from ⟨k1, k3, k2.trans_lt hR1⟩))
    rw [hFn, hz₁A, div_le_div_iff₀ (hr0.trans k3) hR0, mul_pow] at k4
    have hAm := pow_pos hA0 m
    have hqm : 0 ≤ q ^ m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left k2 (mul_nonneg hqm hAm.le), mul_lt_mul_of_pos_right hq2
        hAm]

end MLC.McM
