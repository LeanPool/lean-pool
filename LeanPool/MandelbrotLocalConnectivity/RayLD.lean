/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RayLC

/-!
# Backward orbits of rays

* `ld_pre`: if the ray `2^l θ` lands at `x`, the ray `θ` lands at a point of `f^{-l}(x)`;
* `back`: a ray that lands at a fixed point `x` of `f^l` is the image under `f^l` of a ray that
  lands at `x`; `back_seq`: the backward orbit;
* `separated`: along the backward orbit of a ray that is not periodic, the distances of the angles
  `b k` and `b (k + s)` are bounded below, for each `s`. (Otherwise the orbit makes arbitrarily
  many steps in one turn, and since `f` keeps the cyclic
  order of the rays at `x`, it is monotone; but it is expanding.)
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.RayL
open MLC.StarRot MLC.FinOrb MLC.ArcOrder MLC.CoverFacts MLC.HypJ

variable {c : ℂ} {Φ : ℂ → ℂ}

/-! ## 1. Preimages -/

/-- every point outside `K` is on a ray -/
lemma exists_ray (hΦ : Boettcher c Φ) {z : ℂ} (hz : 0 < Gr c z) :
    ∃ θ, z = Crossing.rayG Φ θ (Gr c z) :=
  by
  obtain ⟨w, hw, rfl⟩ := boettcher_onto hΦ hz
  have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
  refine ⟨arg w / (2 * π), ?_⟩
  rw [Gr_boettcher hΦ hw, Crossing.rayG]
  congr 1
  conv_lhs => rw [← exp_log hw0]
  congr 1
  rw [log]; push_cast; field_simp

lemma finite_pre (c : ℂ) (n : ℕ) {T : Set ℂ} (hT : T.Finite) : ((f c)^[n] ⁻¹' T).Finite := by
  induction n generalizing T with
  | zero => simpa using hT
  | succ n ih =>
    rw [Function.iterate_succ, preimage_comp]
    refine (ih hT).preimage' fun b _ => ?_
    by_cases h : (f c ⁻¹' {b}).Nonempty
    · obtain ⟨u, hu⟩ := h
      refine (toFinite {u, -u}).subset fun z hz => ?_
      have : f c z = f c u := (show f c z = b from hz).trans (show f c u = b from hu).symm
      exact f_eq_iff.1 this
    · rw [not_nonempty_iff_eq_empty.1 h]; exact finite_empty

lemma ld_int {θ : ℝ} {x : ℂ} (hΦ : Boettcher c Φ) (h : Ld (Crossing.rayG Φ) θ x) (m : ℤ) :
    Ld (Crossing.rayG Φ) (θ + m) x :=
  (boe_dyn hΦ).ld_add m h

/-- **A preimage of a landing ray lands**, at a preimage of the landing point. -/
theorem ld_pre (hΦ : Boettcher c Φ) {l : ℕ} {θ : ℝ} {x : ℂ}
    (h : Ld (Crossing.rayG Φ) (2 ^ l * θ) x) :
    ∃ z, (f c)^[l] z = x ∧ Ld (Crossing.rayG Φ) θ z :=
  by
  have hc : Continuous fun z => ‖(f c)^[l] z - x‖ :=
    (((f_cont c).iterate l).sub continuous_const).norm
  have hfin : {z | (f c)^[l] z = x}.Finite := finite_pre c l (finite_singleton x)
  refine
    (tendsto_of_finite (psi_cont hΦ θ) hfin fun ε hε => ?_).imp fun x h =>
      ⟨h.1, ld_iff.2 h.2⟩
  let D : Set ℂ := {z | Gr c z ≤ 1} ∩ {z | ∀ y ∈ {z | (f c)^[l] z = x}, ε ≤ ‖z - y‖}
  have hD : IsCompact D :=
    by
    refine
      Metric.isCompact_of_isClosed_isBounded
        ((isClosed_le (Delay.Gr_continuous c) continuous_const).inter ?_) ?_
    · simp only [ofPred_forall]
      exact
        isClosed_iInter fun y =>
          isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
    · exact
        (isBounded_iff_forall_norm_le.2
              ⟨_, fun z (hz : Gr c z ≤ 1) =>
                (norm_le_exp_Lp z).trans
                  (Real.exp_le_exp.2 ((Lp_le c z).trans (add_le_add_left hz _)))⟩).subset
          inter_subset_left
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ z ∈ D, δ ≤ ‖(f c)^[l] z - x‖ :=
    by
    rcases D.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => absurd (h ▸ hz : z ∈ (∅ : Set ℂ)) (notMem_empty z)⟩
    · obtain ⟨z₀, h1, h2⟩ := hD.exists_isMinOn h hc.continuousOn
      refine ⟨_, norm_pos_iff.2 fun h => ?_, h2⟩
      have := h1.2 z₀ (sub_eq_zero.1 h); rw [sub_self, norm_zero] at this; linarith
  have h2 : Tendsto (fun s : ℝ => (f c)^[l] (psi Φ θ s)) atBot (𝓝 x) :=
    by
    refine
      Tendsto.congr (fun s => ?_)
        ((ld_iff.1 h).comp
          (tendsto_atBot_add_const_right atBot (l * Real.log 2) tendsto_id))
    rw [psi_step hΦ l θ (real_str s)]; simp only [Function.comp, id]; push_cast; rfl
  filter_upwards [(Metric.tendsto_nhds.1 h2) δ hδ, eventually_le_atBot 0] with s h3 h4
  by_contra! h5
  refine absurd (h1 (psi Φ θ s) ⟨?_, h5⟩) (not_le.2 (by rwa [dist_eq_norm] at h3))
  change Gr c _ ≤ 1
  rw [psi_Gr hΦ θ (real_str s), ← ofReal_exp, ofReal_re]
  exact Real.exp_le_one_iff.2 h4

/-- **Every ray at a fixed point `x` of `f^l` is the image of a ray at `x`.** -/
theorem back (hΦ : Boettcher c Φ) {l : ℕ} {x : ℂ} (hx : (f c)^[l] x = x) {θ : ℝ}
    (h : Ld (Crossing.rayG Φ) θ x) :
    ∃ θ', (∃ m : ℤ, 2 ^ l * θ' = θ + m) ∧ Ld (Crossing.rayG Φ) θ' x :=
  by
  have X := boe_dyn hΦ
  have hN : (0 : ℝ) < 2 ^ l := by positivity
  let J := Finset.range (2 ^ l)
  have h1 : ∀ j : ℕ, ∃ z, (f c)^[l] z = x ∧ Ld (Crossing.rayG Φ) ((θ + j) / 2 ^ l) z :=
    fun j => by
    refine ld_pre hΦ ?_
    rw [mul_div_cancel₀ _ hN.ne']; exact ld_int hΦ h j
  choose z hz1 hz2 using h1
  by_contra! hcon
  have hne : ∀ j, z j ≠ x := fun j e =>
    hcon ((θ + j) / 2 ^ l) ⟨j, by rw [mul_div_cancel₀ _ hN.ne']; push_cast; rfl⟩
      (e ▸ hz2 j)
        -- a neighbourhood that the preimages of the ray do not meet
  have h2 :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ j ∈ J, 0 < t ∧ ‖Crossing.rayG Φ ((θ + j) / 2 ^ l) t - z j‖ < ‖z j - x‖ / 2 :=
    by
    refine (Filter.eventually_all_finset _).2 fun j _ => ?_
    have h3 : 0 < ‖z j - x‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 (hne j)))
    have h4 :=
      (Metric.tendsto_nhds.1
          (show Tendsto (Crossing.rayG Φ ((θ + j) / 2 ^ l)) (𝓝[>] 0) (𝓝 (z j)) from hz2 j))
        _ h3
    filter_upwards [h4, self_mem_nhdsWithin] with t h5 h6
    exact ⟨h6, by rwa [dist_eq_norm] at h5⟩
  obtain ⟨τ, hτ, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  obtain ⟨ε, hε, h4⟩ : ∃ ε > 0, ∀ j ∈ J, ε < ‖z j - x‖ / 2 :=
    by
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j ∈ J, ε < ‖z j - x‖ / 2 :=
      (Filter.eventually_all_finset _).2 fun j _ =>
        nhdsWithin_le_nhds (gt_mem_nhds (half_pos (norm_pos_iff.2 (sub_ne_zero.2 (hne j)))))
    obtain ⟨ε, h5, h6⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, h6, h5⟩
  have hopen : IsOpenMap (f c)^[l] := HC.isOpenMap_iter c l
  have h5 : (f c)^[l] '' ball x ε ∈ 𝓝 x := by
    have := hopen.image_mem_nhds (ball_mem_nhds x hε); rwa [hx] at this
  obtain ⟨t, ⟨⟨q, hq, h6⟩, h7⟩, h8⟩ :=
    (((show Tendsto (Crossing.rayG Φ θ) (𝓝[>] 0) (𝓝 x) from h).eventually h5).and
            (nhdsWithin_le_nhds
              (gt_mem_nhds (show (0 : ℝ) < 2 ^ l * τ from mul_pos hN hτ)))).and
        self_mem_nhdsWithin |>.exists
  have ht : 0 < t := h8
  have hGq : 2 ^ l * Gr c q = t := by rw [← Gr_iter, h6, X.gr θ t ht]
  have hGq0 : 0 < Gr c q := by by_contra! h; nlinarith
  obtain ⟨φ, hφ⟩ := exists_ray hΦ hGq0
  set u := Gr c q with hu
  have h9 : Crossing.rayG Φ (2 ^ l * φ) (2 ^ l * u) = Crossing.rayG Φ θ t := by
    rw [← X.step_iter l φ u hGq0, ← hφ, h6]
  obtain ⟨-, n, hn⟩ := (X.inj _ _ _ _ (mul_pos hN hGq0) ht).1 h9
  obtain ⟨m, hm'⟩ : ∃ m : ℤ, 2 ^ l * φ = θ + m := ⟨-n, by push_cast; linarith⟩
  have hNz : (0 : ℤ) < 2 ^ l := by positivity
  let j := (m % 2 ^ l).toNat
  have hj : (j : ℤ) = m % 2 ^ l := Int.toNat_of_nonneg (Int.emod_nonneg _ hNz.ne')
  have hjJ : j ∈ J := by
    have := Int.emod_lt_of_pos m hNz
    rw [Finset.mem_range]; zify; rw [hj]; exact this
  have h10 : φ = (θ + j) / 2 ^ l + (m / 2 ^ l : ℤ) :=
    by
    have e1 : (m : ℝ) = j + 2 ^ l * ((m / 2 ^ l : ℤ) : ℝ) :=
      by
      have := Int.emod_add_mul_ediv m (2 ^ l)
      rw [← hj] at this; exact_mod_cast this.symm
    rw [eq_comm, div_add' _ _ _ hN.ne', div_eq_iff hN.ne']; linear_combination -hm' - e1
  have h11 : q = Crossing.rayG Φ ((θ + j) / 2 ^ l) u := by rw [hφ, h10]; exact X.add _ _ hGq0
  have h12 := (h3 ⟨hGq0, lt_of_mul_lt_mul_left (by rw [hGq]; exact h7) hN.le⟩ j hjJ).2
  rw [← h11] at h12
  have h13 := h4 j hjJ
  rw [mem_ball_iff_norm] at hq
  have h14 := norm_sub_le (q - x) (q - z j)
  rw [sub_sub_sub_cancel_left] at h14
  linarith

/-- **The backward orbit** of a ray at a fixed point of `f^l`, in rays at this point -/
theorem back_seq (hΦ : Boettcher c Φ) {l : ℕ} {x : ℂ} (hx : (f c)^[l] x = x) {θ : ℝ}
    (h : Ld (Crossing.rayG Φ) θ x) :
    ∃ b : ℕ → ℝ,
      b 0 = θ ∧
        (∀ k, ∃ m : ℤ, 2 ^ l * b (k + 1) = b k + m) ∧ ∀ k, Ld (Crossing.rayG Φ) (b k) x :=
  by
  choose g hg1 hg2 using fun u : { θ : ℝ // Ld (Crossing.rayG Φ) θ x } => back hΦ hx u.property
  let s : ℕ → { θ : ℝ // Ld (Crossing.rayG Φ) θ x } := fun k =>
    Nat.rec ⟨θ, h⟩ (fun _ u => ⟨g u, hg2 u⟩) k
  exact ⟨fun k => (s k).val, rfl, fun k => hg1 (s k), fun k => (s k).property⟩

lemma back_iter {l : ℕ} {b : ℕ → ℝ} (hb : ∀ k, ∃ m : ℤ, 2 ^ l * b (k + 1) = b k + m)
    (j k : ℕ) : ∃ m : ℤ, (2 ^ l) ^ j * b (k + j) = b k + m := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨m, hm⟩ := ih; obtain ⟨m', hm'⟩ := hb (k + j)
    refine ⟨m + (2 ^ l) ^ j * m', ?_⟩
    rw [pow_succ, mul_assoc, ← add_assoc, hm']
    push_cast
    linear_combination hm

/-! ## 2. Separation -/

/--
**The orbit of an angle under multiplication by an integer `N ≥ 2` is not monotone** in the turn
that starts at the angle.
-/
theorem not_mono {N : ℕ} (hN : 1 < N) (θ : ℝ) :
    (¬∀ i : ℕ,
          Int.fract ((N : ℝ) ^ (i + 1) * θ - θ) <
            Int.fract ((N : ℝ) ^ (i + 1 + 1) * θ - θ)) ∧
      ¬∀ i : ℕ,
          Int.fract ((N : ℝ) ^ (i + 1 + 1) * θ - θ) <
            Int.fract ((N : ℝ) ^ (i + 1) * θ - θ) :=
  by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  let y : ℕ → ℝ := fun i => Int.fract ((N : ℝ) ^ i * θ - θ)
  let κ := (N * θ - θ) / (N - 1)
  have hκ : κ * (N - 1) = N * θ - θ := div_mul_cancel₀ _ (by linarith)
  have hstep : ∀ j, ∃ a : ℤ, y (j + 1 + 1) + κ = N * (y (j + 1) + κ) + a := fun j =>
    by
    refine ⟨N * ⌊(N : ℝ) ^ (j + 1) * θ - θ⌋ - ⌊(N : ℝ) ^ (j + 1 + 1) * θ - θ⌋, ?_⟩
    simp only [y, Int.fract]; push_cast; linear_combination -hκ
  have hb1 : ∀ i, 0 ≤ y i ∧ y i < 1 := fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  constructor
  · intro h2
    have h2 : ∀ i, y (i + 1) < y (i + 1 + 1) := h2
    have hlim :=
      (tendsto_atTop_ciSup (monotone_nat_of_le_succ fun i => (h2 i).le)
            ⟨1, by rintro _ ⟨i, rfl⟩; exact (hb1 _).2.le⟩).add_const
        κ
    obtain ⟨J, hJ'⟩ := no_mono hN1 hlim hstep
    exact absurd (add_right_cancel hJ') (h2 J).ne'
  · intro h2
    have h2 : ∀ i, y (i + 1 + 1) < y (i + 1) := h2
    have hlim :=
      (tendsto_atTop_ciInf (f := fun i => y (i + 1))
            (antitone_nat_of_succ_le fun i => (h2 i).le)
            ⟨0, by rintro _ ⟨i, rfl⟩; exact (hb1 _).1⟩).add_const
        κ
    obtain ⟨J, hJ'⟩ := no_mono hN1 hlim hstep
    exact absurd (add_right_cancel hJ') (h2 J).ne

/-- **Separation along a backward orbit.** -/
theorem separated (hΦ : Boettcher c Φ) (hJ : Fib.Janiszewski) {l : ℕ} (hl : 0 < l) {x : ℂ}
    (h0 : ∀ j, (f c)^[j] x ≠ 0) {b : ℕ → ℝ} (hb : ∀ k, ∃ m : ℤ, 2 ^ l * b (k + 1) = b k + m)
    (hbl : ∀ k, Ld (Crossing.rayG Φ) (b k) x) (hx : (f c)^[l] x = x) (hper : ∀ p : ℕ,
        0 < p → ∀ a : ℤ, (2 ^ l) ^ p * b 0 ≠ b 0 + a) {s : ℕ} (hs : 0 < s) : ∃ δ > 0, ∀ k,
        ∀ m : ℤ, δ ≤ |b k - b (k + s) - m| := by
  have X := boe_dyn hΦ
  have hxK : x ∈ {z | Gr c z = 0} := ld_mem hΦ (hbl 0)
  by_contra! hcon
  set N : ℝ := (2 ^ l) ^ s with hN
  have hN1 : 1 < N := one_lt_pow₀ (one_lt_pow₀ one_lt_two hl.ne') hs.ne'
  let y : ℕ → ℝ := fun i => Int.fract (N ^ i * b 0 - b 0)
  let E : ℕ → ℝ := fun i => ∑ j ∈ Finset.range i, N ^ j
  have E0 : ∀ i, 0 ≤ E i := fun i => Finset.sum_nonneg fun j _ => by positivity
  have Es : ∀ i, E (i + 1) = 1 + N * E i := fun i => by
    simp only [E]; rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]; congr 1; exact
        Finset.sum_congr rfl fun j _ => pow_succ' _ _
  have Em : StrictMono E := strictMono_nat_of_lt_succ fun i =>
    by simp only [E]; rw [Finset.sum_range_succ]; linarith [show 0 < N ^ i by positivity]
  have hldN : ∀ θ, Ld (Crossing.rayG Φ) θ x → ∀ i, Ld (Crossing.rayG Φ) (N ^ i * θ) x :=
      fun θ h i => by
    have h1 := X.ld_iter h (l * (s * i))
    rw [Function.iterate_mul, Function.iterate_fixed hx] at h1
    rwa [hN, ← pow_mul, ← pow_mul]
  -- the first steps are monotone
  have key : ∀ I : ℕ, (∀ i i', i < i' → i' ≤ I → y i < y i') ∨ ∀ i i', 0 < i → i < i' → i' ≤ I → y
      i' < y i := fun I => by
    obtain ⟨k, m, hkm⟩ := hcon (1 / (E I + 1)) (by have := E0 I; positivity)
    set e := b k - b (k + s) - m with he
    set β := b (k + s) with hβ
    obtain ⟨m₁, hm₁⟩ := back_iter hb s k
    obtain ⟨m₂, hm₂⟩ := back_iter hb (k + s) 0
    rw [zero_add] at hm₂
    have hE : ∀ i, ∃ a : ℤ, N ^ i * β - β = e * E i + a := fun i => by
      induction i with
      | zero => exact ⟨0, by simp [E]⟩
      | succ i ih =>
        obtain ⟨a, ha⟩ := ih
        refine ⟨m₁ + m + (2 ^ l) ^ s * a, ?_⟩
        have h1 : N * β = b k + m₁ := hm₁
        rw [Es, pow_succ']; push_cast; rw [← hN]; linear_combination N * ha + h1 - he
    have hy : ∀ i, Int.fract ((2 ^ (l * (k + s))) * (N ^ i * β) - 2 ^ (l * (k + s)) * β) = y i :=
        fun i => by
      refine fr_congr ⟨(2 ^ l) ^ (s * i) * m₂ - m₂, ?_⟩
      have h1 : (2 : ℝ) ^ (l * (k + s)) * β = b 0 + m₂ := by rw [pow_mul]; exact hm₂
      have h2 : N ^ i = (2 ^ l) ^ (s * i) := by rw [hN, ← pow_mul]
      push_cast; rw [← h2]; linear_combination (N ^ i - 1) * h1
    have hEI : ∀ i ≤ I, |e| * E i < 1 := fun i hi => by
      have h1 := Em.monotone hi; have h2 := E0 I
      rw [lt_div_iff₀ (by positivity)] at hkm
      nlinarith [abs_nonneg e]
    have ord : ∀ i i', Int.fract (N ^ i * β - β) < Int.fract (N ^ i' * β - β) → y i < y i' :=
        fun i i' h => by
      rw [← hy, ← hy]; exact X.order_iter hJ hxK (fun j _ => h0 j) (hbl _) (hldN _ (hbl _) i)
          (hldN _ (hbl _) i') h
    rcases lt_trichotomy e 0 with h | h | h
    · right
      have fr : ∀ i, 0 < i → i ≤ I → Int.fract (N ^ i * β - β) = 1 + e * E i := fun i h1 h2 => by
        obtain ⟨a, ha⟩ := hE i
        have h3 := hEI i h2; rw [abs_of_neg h] at h3
        have h4 : 0 < E i := (E0 0).trans_lt (Em h1)
        rw [ha, show e * E i + a = 1 + e * E i + ((a - 1 : ℤ) : ℝ) by push_cast; ring,
            Int.fract_add_intCast]
        exact Int.fract_eq_self.2 ⟨by linarith, by nlinarith⟩
      intro i i' h1 h2 h3
      refine ord i' i ?_
      rw [fr i h1 (by omega), fr i' (by omega) h3]; nlinarith [Em h2]
    · exfalso
      obtain ⟨a, ha⟩ := hE 1
      rw [h, zero_mul, zero_add, pow_one] at ha
      refine hper s hs (2 ^ (l * (k + s)) * a + m₂ - (2 ^ l) ^ s * m₂) ?_
      have h1 : (2 : ℝ) ^ (l * (k + s)) * β = b 0 + m₂ := by rw [pow_mul]; exact hm₂
      push_cast; rw [← hN]; linear_combination (2 : ℝ) ^ (l * (k + s)) * ha - (N - 1) * h1
    · left
      have fr : ∀ i ≤ I, Int.fract (N ^ i * β - β) = e * E i := fun i h2 => by
        obtain ⟨a, ha⟩ := hE i
        have h3 := hEI i h2; rw [abs_of_pos h] at h3
        rw [ha, Int.fract_add_intCast]; exact Int.fract_eq_self.2 ⟨mul_nonneg h.le (E0 i), h3⟩
      intro i i' h2 h3
      refine ord i i' ?_
      rw [fr i (by omega), fr i' h3]; exact mul_lt_mul_of_pos_left (Em h2) h
  -- the orbit is expanding
  have hN2 : 1 < (2 ^ l) ^ s := Nat.one_lt_pow hs.ne' (Nat.one_lt_pow hl.ne' one_lt_two)
  have nm := not_mono hN2 (b 0)
  push_cast at nm
  rcases lt_or_ge (y 1) (y 2) with h | h
  · refine nm.1 fun i => ?_
    rcases key (i + 2) with h1 | h1
    · exact h1 _ _ (by omega) (by omega)
    · exact absurd (h1 1 2 one_pos (by omega) (by omega)) (not_lt.2 h.le)
  · refine nm.2 fun i => ?_
    rcases key (i + 2) with h1 | h1
    · exact absurd (h1 1 2 (by omega) (by omega)) (not_lt.2 h)
    · exact h1 _ _ (by omega) (by omega) (by omega)

end MLC.RayL
