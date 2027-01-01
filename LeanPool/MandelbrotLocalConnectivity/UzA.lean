/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
public import TauCeti.Analysis.Complex.Conformal.Hurwitz
public import TauCeti.Analysis.Complex.Conformal.SquareRoots
public import TauCeti.Analysis.Convex.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style

/-!
# Coverings of plane domains by the disk, I: Koebe's iteration

`DCov V P Y`: `P : V → Y` is a *disk covering*: holomorphic on `V`, without critical points, and
holomorphic maps of the unit disk to `Y` lift to `V`, with a prescribed value at one point.
* `DCov.comp`: compositions;
* `koebe_step`: for `U ⊂ 𝔻` and `a ∈ 𝔻 \ U` the double covering of `𝔻` branched over `a`,
  restricted to the preimage of `U`;
* **`bounded`**: an open set `Y ⊂ 𝔻` with `0 ∈ Y` has a disk covering `P : 𝔻 → Y`, `P 0 = 0`
  (Koebe; for coverings Fisher-Hubbard-Wittner, *A proof of the uniformization theorem for
  arbitrary plane domains*, 1988).
No surfaces are used. Only Mathlib and Tau Ceti are imported. The paper proof is in
`notes-review/Uniformization-plan.md`.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace MLC.Uz

/-- `P : V → Y` is a **disk covering** -/
structure DCov (V : Set ℂ) (P : ℂ → ℂ) (Y : Set ℂ) : Prop where
  diff : DifferentiableOn ℂ P V
  maps : MapsTo P V Y
  der : ∀ z ∈ V, deriv P z ≠ 0
  lift :
    ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball 0 1) →
        MapsTo f (ball 0 1) Y →
          ∀ a ∈ ball (0 : ℂ) 1,
            ∀ b ∈ V,
              P b = f a →
                ∃ F : ℂ → ℂ,
                  DifferentiableOn ℂ F (ball 0 1) ∧
                    MapsTo F (ball 0 1) V ∧ (∀ z ∈ ball (0 : ℂ) 1, P (F z) = f z) ∧ F a = b

lemma DCov.comp {V W Y : Set ℂ} {P Q : ℂ → ℂ} (hV : IsOpen V) (hW : IsOpen W)
    (h : DCov V P Y) (h' : DCov W Q V) : DCov W (P ∘ Q) Y
    where
  diff := h.diff.comp h'.diff h'.maps
  maps := h.maps.comp h'.maps
  der z
    hz :=
    by
    rw [deriv_comp z (h.diff.differentiableAt (hV.mem_nhds (h'.maps hz)))
        (h'.diff.differentiableAt (hW.mem_nhds hz))]
    exact mul_ne_zero (h.der _ (h'.maps hz)) (h'.der z hz)
  lift f hf hm a ha b hb
    e := by
    obtain ⟨F, h1, h2, h3, h4⟩ := h.lift f hf hm a ha (Q b) (h'.maps hb) e
    obtain ⟨G, k1, k2, k3, k4⟩ := h'.lift F h1 h2 a ha b hb h4.symm
    exact ⟨G, k1, k2, fun z hz => by rw [comp_apply, k3 z hz, h3 z hz], k4⟩

lemma DCov.id {V : Set ℂ} : DCov V id V where
  diff := differentiableOn_id
  maps := mapsTo_id V
  der z _ := by rw [deriv_id]; exact one_ne_zero
  lift f hf hm a _ b _ e := ⟨f, hf, hm, fun _ _ => rfl, e.symm⟩

/-- a smaller target -/
lemma DCov.restr {V Y Y' : Set ℂ} {P : ℂ → ℂ} (h : DCov V P Y) (hY : Y' ⊆ Y) :
    DCov (V ∩ P ⁻¹' Y') P Y'
    where
  diff := h.diff.mono inter_subset_left
  maps _ hz := hz.2
  der z hz := h.der z hz.1
  lift f hf hm a ha b hb
    e := by
    obtain ⟨F, h1, h2, h3, h4⟩ := h.lift f hf (hm.mono_right hY) a ha b hb.1 e
    exact ⟨F, h1, fun z hz => ⟨h2 hz, by rw [mem_preimage, h3 z hz]; exact hm hz⟩, h3, h4⟩

/-! ## 1. The involutions of the disk -/

/-- the involution of the disk that exchanges `0` and `a` -/
noncomputable def T (a z : ℂ) : ℂ := (a - z) / (1 - (starRingEnd ℂ) a * z)

variable {a z : ℂ}

lemma T_den (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 - (starRingEnd ℂ) a * z ≠ 0 := fun h => by
  have h1 : ‖(starRingEnd ℂ) a * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

lemma T_sq (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖T a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 :=
  by
  have h := T_den ha hz
  have h1 : ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h)
  rw [T, norm_div, div_pow, eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1, one_mul]
  have e : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * (starRingEnd ℂ) w := fun w => by
    rw [mul_conj, normSq_eq_norm_sq]
  apply ofReal_injective
  push_cast only [ofReal_sub, ofReal_mul, ofReal_one]
  rw [e, e, e, e]
  simp only [map_sub, map_one, map_mul, conj_conj]; ring

lemma T_mem (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖T a z‖ < 1 := by
  have h := T_sq ha hz
  have h1 : 0 < ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := pow_pos (norm_pos_iff.2 (T_den ha hz)) 2
  have h2 : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 :=
    div_pos (mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])) h1
  rw [← h] at h2
  by_contra! h3
  nlinarith

lemma T_T (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : T a (T a z) = z := by
  have h := T_den ha hz
  have h1 := T_den ha (T_mem ha hz)
  have h2 : (a - T a z) = z * (1 - (starRingEnd ℂ) a * T a z) := by
    have h3 : (1 - (starRingEnd ℂ) a * z) * T a z = a - z := mul_div_cancel₀ _ h
    refine mul_left_cancel₀ h ?_
    linear_combination (z * (starRingEnd ℂ) a - 1) * h3
  rw [T, h2, mul_div_cancel_right₀ _ h1]

lemma T_zero (a : ℂ) : T a 0 = a := by simp [T]
lemma T_self (a : ℂ) : T a a = 0 := by simp [T]

lemma T_eq_zero (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (h : T a z = 0) : z = a := by
  rw [← T_T ha hz, h, T_zero]

lemma T_deriv (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (T a) (-(1 - (‖a‖ : ℂ) ^ 2) / (1 - (starRingEnd ℂ) a * z) ^ 2) z :=
  by
  have h1 : HasDerivAt (fun z => a - z) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub a
  have h2 : HasDerivAt (fun z => 1 - (starRingEnd ℂ) a * z) (-(starRingEnd ℂ) a) z := by
    simpa using ((hasDerivAt_id z).const_mul ((starRingEnd ℂ) a)).const_sub 1
  refine (h1.div h2 (T_den ha hz)).congr_deriv ?_
  have e : (‖a‖ : ℂ) ^ 2 = a * (starRingEnd ℂ) a := by
    rw [mul_conj, normSq_eq_norm_sq]
    push_cast; rfl
  rw [e]; congr 1; ring

lemma T_diff (ha : ‖a‖ < 1) : DifferentiableOn ℂ (T a) (ball 0 1) := fun _ hz =>
  (T_deriv ha (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt

lemma T_der_ne (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : deriv (T a) z ≠ 0 := by
  rw [(T_deriv ha hz).deriv]
  refine div_ne_zero (neg_ne_zero.2 fun h => ?_) (pow_ne_zero _ (T_den ha hz))
  have h1 : (1 : ℝ) - ‖a‖ ^ 2 = 0 := by exact_mod_cast h
  nlinarith [norm_nonneg a]

/-! ## 2. The double covering branched over one point -/

/-- **Koebe's step.** -/
theorem koebe_step {U : Set ℂ} (hU : U ⊆ ball 0 1) (ha : ‖a‖ < 1) (haU : a ∉ U) :
    ∃ q : ℂ → ℂ,
      DifferentiableOn ℂ q (ball 0 1) ∧
        MapsTo q (ball 0 1) (ball 0 1) ∧
          q 0 = 0 ∧ ‖deriv q 0‖ = 2 * √‖a‖ / (1 + ‖a‖) ∧ DCov (ball 0 1 ∩ q ⁻¹' U) q U :=
  by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = a := IsAlgClosed.exists_pow_nat_eq a two_pos
  have hs2 : ‖s‖ ^ 2 = ‖a‖ := by rw [← norm_pow, hs]
  have hs1 : ‖s‖ < 1 := by nlinarith [norm_nonneg s]
  have sq1 : ∀ {w : ℂ}, ‖w‖ < 1 → ‖w ^ 2‖ < 1 := fun h => by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h two_ne_zero
  set q : ℂ → ℂ := fun z => T a (T s z ^ 2)
  have hqd :
    ∀ {z : ℂ},
      ‖z‖ < 1 → HasDerivAt q (deriv (T a) (T s z ^ 2) * (2 * T s z * deriv (T s) z)) z :=
    fun {z} hz => by
    have h1 := (T_deriv hs1 hz).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun z => T s z ^ 2) (2 * T s z * deriv (T s) z) z := by
      have h3 := h1.fun_pow 2;
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h3; exact h3
    exact (T_deriv ha (sq1 (T_mem hs1 hz))).differentiableAt.hasDerivAt.comp z h2
  have hq : DifferentiableOn ℂ q (ball 0 1) := fun z hz =>
    (hqd (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt
  have hqm : MapsTo q (ball 0 1) (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 (T_mem ha (sq1 (T_mem hs1 (mem_ball_zero_iff.1 hz))))
  refine
    ⟨q, hq, hqm, by change T a (T s 0 ^ 2) = 0; rw [T_zero, hs, T_self], ?_,
      hq.mono inter_subset_left, fun z hz => hz.2, fun z ⟨hz, hzU⟩ => ?_,
      fun f hf hm x hx b ⟨hb, hbU⟩ e => ?_⟩
  · rw [(hqd (by rw [norm_zero]; exact one_pos)).deriv, T_zero, hs, (T_deriv ha ha).deriv,
      (T_deriv hs1 (z := 0) (by rw [norm_zero]; exact one_pos)).deriv]
    have e1 : (starRingEnd ℂ) a * a = (‖a‖ : ℂ) ^ 2 := by
      rw [mul_comm, mul_conj, normSq_eq_norm_sq]; push_cast; rfl
    have h1 : (1 : ℝ) - ‖a‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a]
    have h1' : (1 : ℂ) - (‖a‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1
    rw [e1]
    have e2 :
      -(1 - (‖a‖ : ℂ) ^ 2) / (1 - (‖a‖ : ℂ) ^ 2) ^ 2 *
          (2 * s * (-(1 - (‖s‖ : ℂ) ^ 2) / (1 - (starRingEnd ℂ) s * 0) ^ 2)) =
        2 * s / ((1 + ‖a‖ : ℝ) : ℂ) :=
      by
      have h2 : (1 : ℂ) - ‖a‖ ≠ 0 :=
        by
        have : (1 : ℝ) - ‖a‖ ≠ 0 := by linarith
        exact_mod_cast this
      have h3 : (1 : ℂ) + ‖a‖ ≠ 0 :=
        by
        have : (1 : ℝ) + ‖a‖ ≠ 0 := by linarith [norm_nonneg a]
        exact_mod_cast this
      have e3 : (‖s‖ : ℂ) ^ 2 = ‖a‖ := by exact_mod_cast hs2
      rw [e3, mul_zero, sub_zero, one_pow, div_one,
        show (1 : ℂ) - (‖a‖ : ℂ) ^ 2 = (1 - ‖a‖) * (1 + ‖a‖) by ring];
      push_cast; field_simp
    rw [e2, norm_div, norm_mul, norm_real,
      Real.norm_of_nonneg (by linarith [norm_nonneg a] : 0 ≤ 1 + ‖a‖), ← hs2,
      Real.sqrt_sq (norm_nonneg s)];
    norm_num
  · have hz := mem_ball_zero_iff.1 hz
    rw [(hqd hz).deriv]
    refine
      mul_ne_zero (T_der_ne ha (sq1 (T_mem hs1 hz)))
        (mul_ne_zero (mul_ne_zero two_ne_zero fun h => haU ?_) (T_der_ne hs1 hz))
    have h1 : q z = a := by change T a (T s z ^ 2) = a; rw [h, zero_pow two_ne_zero, T_zero]
    rw [← h1]; exact hzU
  · -- lifting by a square root
    have hb := mem_ball_zero_iff.1 hb
    have hf1 : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1 := fun z hz =>
      mem_ball_zero_iff.1 (hU (hm hz))
    · have hh : DifferentiableOn ℂ (fun z => T a (f z)) (ball 0 1) :=
        (T_diff ha).comp hf fun z hz => mem_ball_zero_iff.2 (hf1 z hz)
      have hsr : TauCeti.HasHolomorphicSquareRoots (ball (0 : ℂ) 1) :=
        IsSimplyConnected.hasHolomorphicSquareRoots
          (Convex.isSimplyConnected (convex_ball (0 : ℂ) 1) ⟨0, mem_ball_self one_pos⟩)
          isOpen_ball
      obtain ⟨k, hk, hk2⟩ :=
        hsr.exists_differentiableOn_sq_eq hh
          (by rintro ⟨z, hz, h⟩; exact haU (T_eq_zero ha (hf1 z hz) h ▸ hm hz))
      have hk2 : ∀ z ∈ ball (0 : ℂ) 1, k z ^ 2 = T a (f z) := fun z hz => hk2 hz
      obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℂ, σ ^ 2 = 1 ∧ σ * k x = T s b :=
        by
        have h1 : k x ^ 2 = T s b ^ 2 := by
          rw [hk2 x hx, ← e]
          exact T_T ha (sq1 (T_mem hs1 hb))
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
        · exact ⟨1, by norm_num, by rw [one_mul, h]⟩
        · exact ⟨-1, by norm_num, by rw [h]; ring⟩
      have h3 : ∀ z ∈ ball (0 : ℂ) 1, (σ * k z) ^ 2 = T a (f z) := fun z hz => by
        rw [mul_pow, hσ, one_mul, hk2 z hz]
      have h4 : ∀ z ∈ ball (0 : ℂ) 1, ‖σ * k z‖ < 1 := fun z hz =>
        by
        have h5 := T_mem ha (hf1 z hz)
        rw [← h3 z hz, norm_pow] at h5
        nlinarith [norm_nonneg (σ * k z)]
      have h5 : ∀ z ∈ ball (0 : ℂ) 1, q (T s (σ * k z)) = f z := fun z hz =>
        by
        change T a (T s (T s (σ * k z)) ^ 2) = f z
        rw [T_T hs1 (h4 z hz), h3 z hz, T_T ha (hf1 z hz)]
      exact
        ⟨fun z => T s (σ * k z),
          (T_diff hs1).comp (hk.const_mul σ) fun z hz => mem_ball_zero_iff.2 (h4 z hz),
          (fun z hz => ⟨mem_ball_zero_iff.2 (T_mem hs1 (h4 z hz)), by
            rw [mem_preimage, h5 z hz]
            exact hm hz⟩),
          h5, by beta_reduce; rw [hσ2, T_T hs1 hb]⟩

/-! ## 3. The limit -/

lemma lb_one {F : ℕ → ℂ → ℂ} (h : ∀ n, MapsTo (F n) (ball 0 1) (ball 0 1)) :
    TauCeti.IsLocallyBoundedOn F (ball (0 : ℂ) 1) :=
  TauCeti.isLocallyBoundedOn_def.2 fun _ hK _ =>
    ⟨1, fun i _ hz => (mem_ball_zero_iff.1 (h i (hK hz))).le⟩

lemma tlu_comp {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {x : ℕ → ℂ} {y : ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (h : TendstoLocallyUniformlyOn F g atTop (ball 0 1)) (hx : Tendsto x atTop (𝓝 y))
    (hy : y ∈ ball (0 : ℂ) 1) : Tendsto (fun n => F n (x n)) atTop (𝓝 (g y)) :=
  h.tendsto_comp (hg.continuousOn y hy) hy
    (tendsto_nhdsWithin_iff.2 ⟨hx, hx.eventually (isOpen_ball.mem_nhds hy)⟩)

/--
**A limit of disk coverings is a disk covering**, if the domains `U n ⊂ 𝔻` exhaust `𝔻` and the
derivatives at `0` do not tend to `0`.
-/
theorem limit {Y : Set ℂ} {P : ℕ → ℂ → ℂ} {U : ℕ → Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ n, DifferentiableOn ℂ (P n) (ball 0 1))
    (hm : ∀ n, MapsTo (P n) (ball 0 1) (ball 0 1)) (h0 : ∀ n, P n 0 = 0)
    (hU : ∀ n, U n ⊆ ball 0 1) (hc : ∀ n, DCov (U n) (P n) Y)
    (hex : ∀ ρ < 1, ∀ᶠ n in atTop, ball (0 : ℂ) ρ ⊆ U n) (hder : ∀ n, δ ≤ ‖deriv (P n) 0‖) :
    ∃ Q : ℂ → ℂ, Q 0 = 0 ∧ DCov (ball 0 1) Q Y :=
  by
  have h01 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨φ, Q, hφ, hQ, hlim⟩ := TauCeti.montel isOpen_ball hd (lb_one hm)
  have hφ' := hφ.tendsto_atTop
  have hQ0 : Q 0 = 0 :=
    tendsto_nhds_unique (hlim.tendsto_at h01) (by simp only [h0]; exact tendsto_const_nhds)
  have hlimd :
    TendstoLocallyUniformlyOn (fun n => deriv (P (φ n))) (deriv Q) atTop (ball 0 1) :=
    hlim.deriv (Eventually.of_forall fun n => hd _) isOpen_ball
  have hQd : deriv Q 0 ≠ 0 :=
    by
    have h1 : δ ≤ ‖deriv Q 0‖ := ge_of_tendsto' (hlimd.tendsto_at h01).norm fun n => hder _
    exact norm_pos_iff.1 (hδ.trans_le h1)
  have hnc : ∀ ρ > 0, ∀ v, ¬∀ z ∈ ball (0 : ℂ) ρ, Q z = v := fun ρ hρ v h =>
    by
    refine hQd ?_
    have h1 : Q =ᶠ[𝓝 0] fun _ => v := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz using h z hz
    rw [h1.deriv_eq, deriv_const]
      -- a radius beyond a given point
  have hrad : ∀ z ∈ ball (0 : ℂ) 1, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ z ∈ ball (0 : ℂ) ρ :=
    fun z hz => by
    have h1 := mem_ball_zero_iff.1 hz
    exact
      ⟨(1 + ‖z‖) / 2, by linarith [norm_nonneg z], by linarith,
        mem_ball_zero_iff.2 (by linarith)⟩
  have hexφ : ∀ ρ < 1, ∀ᶠ n in atTop, ball (0 : ℂ) ρ ⊆ U (φ n) := fun ρ hρ =>
    hφ'.eventually (hex ρ hρ)
  refine ⟨Q, hQ0, hQ, fun z hz => ?_, fun z hz => ?_, fun f hf hfm a ha b hb hab => ?_⟩
  · by_contra hzY
    obtain ⟨ρ, hρ, hρ1, hzρ⟩ := hrad z hz
    have hsub := ball_subset_ball (x := (0 : ℂ)) hρ1.le
    refine
      TauCeti.hurwitz_forall_ne isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected
        (Eventually.of_forall fun n => (hd (φ n)).mono hsub) (hlim.mono hsub) (v := Q z) ?_
        (hnc ρ hρ _) z hzρ rfl
    exact
      ((hexφ ρ hρ1).mono fun n hn u hu (e : P (φ n) u = Q z) =>
          hzY (by rw [← e]; exact (hc _).maps (hn hu))).frequently
  · obtain ⟨ρ, hρ, hρ1, hzρ⟩ := hrad z hz
    have hsub := ball_subset_ball (x := (0 : ℂ)) hρ1.le
    refine
      TauCeti.hurwitz_forall_ne isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected
        (Eventually.of_forall fun n => ((hd (φ n)).deriv isOpen_ball).mono hsub)
        (hlimd.mono hsub) (v := 0) ?_ (fun h => hQd (h 0 (mem_ball_self hρ))) z hzρ
    exact ((hexφ ρ hρ1).mono fun n hn u hu => (hc _).der u (hn hu)).frequently
  · -- the lifts of `f` through `P n`
    obtain ⟨ρ, hρ, hρ1, hbρ⟩ := hrad b hb
    have h1 :
      ∀ k : ℕ,
        ∀ᶠ n in atTop, ∃ z ∈ ball b (1 / ((k : ℝ) + 1)), z ∈ U (φ n) ∧ P (φ n) z = f a :=
      fun k => by
      obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 isOpen_ball b hbρ
      filter_upwards [TauCeti.hurwitz_eventually_exists_eq isOpen_ball
          (convex_ball (0 : ℂ) 1).isPreconnected (Eventually.of_forall fun n => hd (φ n))
          hlim hb hab (hnc 1 one_pos _)
          (show 0 < min ε (1 / ((k : ℝ) + 1)) from lt_min hε (by positivity)),
        hexφ ρ hρ1] with n ⟨z, hz, h3⟩ h4
      exact
        ⟨z, ball_subset_ball (min_le_right _ _) hz.2,
          h4 (h2 (ball_subset_ball (min_le_left _ _) hz.2)), h3⟩
    obtain ⟨ψ, hψ, h2⟩ := extraction_forall_of_eventually h1
    choose β hβ hβU hβP using h2
    have hβl : Tendsto β atTop (𝓝 b) := by
      refine
        tendsto_iff_dist_tendsto_zero.2
          (squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (hβ n)).le)
            tendsto_one_div_add_atTop_nhds_zero_nat)
    choose g hg hgU hgP hga using fun n =>
      (hc (φ (ψ n))).lift f hf hfm a ha (β n) (hβU n) (hβP n)
    obtain ⟨χ, G, hχ, hG, hGl⟩ :=
      TauCeti.montel isOpen_ball hg (lb_one fun n => (hgU n).mono_right (hU _))
    have hGa : G a = b :=
      tendsto_nhds_unique (hGl.tendsto_at ha)
        (by simp only [hga]; exact hβl.comp hχ.tendsto_atTop)
    have hG1 : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := fun z hz =>
      le_of_tendsto' (hGl.tendsto_at hz).norm fun n =>
        (mem_ball_zero_iff.1 (hU _ (hgU _ hz))).le
    have hGm : MapsTo G (ball 0 1) (ball 0 1) := fun z hz =>
      by
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (hG1 z hz) fun h3 => ?_
      have h4 :=
        Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
          (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hG hz
          (fun u hu => by change ‖G u‖ ≤ ‖G z‖; rw [h3]; exact hG1 u hu) ha
      rw [hGa] at h4
      have h5 := mem_ball_zero_iff.1 hb
      rw [h4, const_apply, h3] at h5; exact lt_irrefl _ h5
    refine ⟨G, hG, hGm, fun z hz => ?_, hGa⟩
    have h3 : TendstoLocallyUniformlyOn (fun n => P (φ (ψ (χ n)))) Q atTop (ball 0 1) :=
      fun u hu x hx => by
      obtain ⟨t, ht, h4⟩ := hlim u hu x hx
      exact ⟨t, ht, (hψ.tendsto_atTop.comp hχ.tendsto_atTop).eventually h4⟩
    have h4 := tlu_comp hQ h3 (hGl.tendsto_at hz) (hGm hz)
    exact tendsto_nhds_unique h4 (by simp only [hgP _ z hz]; exact tendsto_const_nhds)

/-! ## 4. The iteration -/

/-- a state of Koebe's iteration -/
structure St (Y U : Set ℂ) (P : ℂ → ℂ) : Prop where
  op : IsOpen U
  sub : U ⊆ ball 0 1
  zero : (0 : ℂ) ∈ U
  diff : DifferentiableOn ℂ P (ball 0 1)
  maps : MapsTo P (ball 0 1) (ball 0 1)
  P0 : P 0 = 0
  cov : DCov U P Y

lemma St.next {Y U : Set ℂ} {P : ℂ → ℂ} (h : St Y U P) (hne : U ≠ ball 0 1) :
    ∃ (r : ℝ) (U' : Set ℂ) (P' : ℂ → ℂ),
      0 ≤ r ∧
        r < 1 ∧
          ball 0 r ⊆ U ∧ St Y U' P' ∧ ‖deriv P' 0‖ = ‖deriv P 0‖ * (2 * √r / (1 + r)) :=
  by
  have h01 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨a₀, ha₀, haU₀⟩ : ∃ a ∈ ball (0 : ℂ) 1, a ∉ U := by
    by_contra! h1
    exact hne (Subset.antisymm h.sub h1)
  obtain ⟨a, ⟨ha, haU⟩, hmin⟩ :=
    ((isCompact_closedBall (0 : ℂ) ‖a₀‖).diff h.op).exists_isMinOn
      ⟨a₀, mem_closedBall_zero_iff.2 le_rfl, haU₀⟩ continuous_norm.continuousOn
  have ha' := mem_closedBall_zero_iff.1 ha
  have ha1 : ‖a‖ < 1 := ha'.trans_lt (mem_ball_zero_iff.1 ha₀)
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := koebe_step h.sub ha1 haU
  have hop : IsOpen (ball (0 : ℂ) 1 ∩ q ⁻¹' U) :=
    h1.continuousOn.isOpen_inter_preimage isOpen_ball h.op
  refine
    ⟨‖a‖, ball 0 1 ∩ q ⁻¹' U, P ∘ q, norm_nonneg a, ha1, fun z hz => ?_,
      ⟨hop, inter_subset_left, ⟨h01, by rw [mem_preimage, h3]; exact h.zero⟩,
        h.diff.comp h1 h2, h.maps.comp h2, by rw [comp_apply, h3, h.P0],
        h.cov.comp h.op hop h5⟩,
      ?_⟩
  · by_contra hzU
    have hz := mem_ball_zero_iff.1 hz
    exact
      absurd
        (hmin
          (show z ∈ closedBall (0 : ℂ) ‖a₀‖ \ U from
            ⟨mem_closedBall_zero_iff.2 (hz.le.trans ha'), hzU⟩))
        (not_le.2 hz)
  · rw [deriv_comp 0 (by rw [h3]; exact h.diff.differentiableAt (isOpen_ball.mem_nhds h01))
        (h1.differentiableAt (isOpen_ball.mem_nhds h01)),
      h3, norm_mul, h4]

lemma St.lower {Y U : Set ℂ} {P : ℂ → ℂ} (h : St Y U P) {δ : ℝ} (hδ : 0 < δ)
    (hY : ball 0 δ ⊆ Y) : δ ≤ ‖deriv P 0‖ :=
  by
  have h01 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨F, h1, h2, h3, h4⟩ :=
    h.cov.lift (fun z => (δ : ℂ) * z) (by fun_prop)
      (fun z hz =>
        hY
          (by
            rw [mem_ball_zero_iff] at hz ⊢
            rw [norm_mul, norm_real, Real.norm_of_nonneg hδ.le]
            nlinarith))
      0 h01 0 h.zero (by rw [h.P0, mul_zero])
  have k1 := (h1.differentiableAt (isOpen_ball.mem_nhds h01)).hasDerivAt
  have k2 : HasDerivAt P (deriv P 0) (F 0) := by
    rw [h4]
    exact (h.diff.differentiableAt (isOpen_ball.mem_nhds h01)).hasDerivAt
  have k3 : HasDerivAt (fun z => (δ : ℂ) * z) (deriv P 0 * deriv F 0) 0 :=
    (k2.comp 0 k1).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ball.mem_nhds h01] with z hz using (h3 z hz).symm)
  have k4 : HasDerivAt (fun z => (δ : ℂ) * z) (δ : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (δ : ℂ)
  have k5 : ‖deriv F 0‖ ≤ 1 :=
    norm_deriv_le_one_of_mapsTo_ball h1
      (by rw [h4]; exact fun z hz => ball_subset_closedBall (h.sub (h2 hz))) one_pos
  have k6 := congrArg norm (k4.unique k3)
  rw [norm_real, Real.norm_of_nonneg hδ.le, norm_mul] at k6
  rw [k6]; exact mul_le_of_le_one_right (norm_nonneg _) k5

lemma fac_le {r ρ : ℝ} (h0 : 0 ≤ r) (h : r ≤ ρ) (h1 : ρ ≤ 1) :
    2 * √r / (1 + r) ≤ 1 - (1 - √ρ) ^ 2 / 2 :=
  by
  have h2 := Real.sq_sqrt h0
  have h3 := Real.sqrt_le_sqrt h
  have h4 : √ρ ≤ 1 := Real.sqrt_le_one.2 h1
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.sqrt_nonneg r, sq_nonneg (1 - √ρ),
    mul_nonneg (sq_nonneg (1 - √ρ)) (sub_nonneg.2 (h.trans h1)),
    mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4)]

/-- **An open subset of the disk has a disk covering by the disk.** -/
theorem bounded {Y : Set ℂ} (hY : IsOpen Y) (hY1 : Y ⊆ ball 0 1) (h0 : (0 : ℂ) ∈ Y) :
    ∃ P : ℂ → ℂ, P 0 = 0 ∧ DCov (ball 0 1) P Y :=
  by
  by_cases hdone : ∃ P, St Y (ball 0 1) P
  · obtain ⟨P, h⟩ := hdone; exact ⟨P, h.P0, h.cov⟩
  obtain ⟨δ, hδ, hδY⟩ := Metric.isOpen_iff.1 hY 0 h0
  have hne : ∀ x : { x : Set ℂ × (ℂ → ℂ) // St Y x.1 x.2 }, x.val.1 ≠ ball 0 1 := fun x h =>
    hdone ⟨x.val.2, h ▸ x.property⟩
  choose r U' P' r0 r1 hr hst hdr using fun x : { x : Set ℂ × (ℂ → ℂ) // St Y x.1 x.2 } =>
    x.property.next (hne x)
  let nx :
    { x : Set ℂ × (ℂ → ℂ) // St Y x.1 x.2 } → { x : Set ℂ × (ℂ → ℂ) // St Y x.1 x.2 } :=
    fun x => ⟨(U' x, P' x), hst x⟩
  let u : ℕ → { x : Set ℂ × (ℂ → ℂ) // St Y x.1 x.2 } := fun n =>
    nx^[n] ⟨(Y, id), ⟨hY, hY1, h0, differentiableOn_id, mapsTo_id _, rfl, DCov.id⟩⟩
  have hu : ∀ n, u (n + 1) = nx (u n) := fun n => iterate_succ_apply' _ _ _
  set d : ℕ → ℝ := fun n => ‖deriv (u n).val.2 0‖ with hdd
  have hlow : ∀ n, δ ≤ d n := fun n => (u n).property.lower hδ hδY
  have hstep : ∀ n, d (n + 1) = d n * (2 * √(r (u n)) / (1 + r (u n))) := fun n => by
    change ‖deriv (u (n + 1)).val.2 0‖ = _; rw [hu]; exact hdr (u n)
  have hanti : Antitone d :=
    antitone_nat_of_succ_le fun n => by
      rw [hstep]
      refine
        mul_le_of_le_one_right (norm_nonneg _) ((fac_le (r0 _) (r1 _).le le_rfl).trans ?_)
      linarith [sq_nonneg (1 - √(1 : ℝ))]
  have hlim : Tendsto d atTop (𝓝 (⨅ n, d n)) :=
    tendsto_atTop_ciInf hanti ⟨δ, by rintro _ ⟨n, rfl⟩; exact hlow n⟩
  set L := ⨅ n, d n
  have hL : 0 < L := hδ.trans_le (ge_of_tendsto' hlim hlow)
  refine
    limit hδ (P := fun n => (u n).val.2) (U := fun n => (u n).val.1) (fun n => (u n).property.diff)
      (fun n => (u n).property.maps) (fun n => (u n).property.P0) (fun n => (u n).property.sub)
      (fun n => (u n).property.cov) (fun ρ hρ => ?_) hlow
  rcases le_or_gt ρ 0 with h1 | h1
  · exact Eventually.of_forall fun n => by rw [ball_eq_empty.2 h1]; exact empty_subset _
  have hs : √ρ < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have hκ : 1 - (1 - √ρ) ^ 2 / 2 < 1 := by have := pow_pos (sub_pos.2 hs) 2; linarith
  have h2 :
    Tendsto (fun n => d (n + 1) - d n * (1 - (1 - √ρ) ^ 2 / 2)) atTop
      (𝓝 (L - L * (1 - (1 - √ρ) ^ 2 / 2))) :=
    (hlim.comp (tendsto_add_atTop_nat 1)).sub (hlim.mul_const _)
  filter_upwards [h2.eventually
      (lt_mem_nhds (show 0 < L - L * (1 - (1 - √ρ) ^ 2 / 2) by nlinarith))] with
    n hn
  refine (ball_subset_ball ?_).trans (hr (u n))
  by_contra! h3
  rw [hstep] at hn
  have :=
    mul_le_mul_of_nonneg_left (fac_le (r0 _) h3.le hρ.le) (norm_nonneg (deriv (u n).val.2 0))
  change d n * _ ≤ d n * _ at this
  linarith

end MLC.Uz
