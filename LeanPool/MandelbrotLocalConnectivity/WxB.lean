/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Data.Int.CardIntervalMod
public import LeanPool.MandelbrotLocalConnectivity.WxA
public import LeanPool.MandelbrotLocalConnectivity.PtW

/-!
# Degrees near the components of a preimage, and the heights of a covering of annuli

`notes-review/WaveBd-blueprint.md`, section 3, for the packages D1–D3. Nothing here is about towers.

* `near_deg`: near a component `X` of `f^{-M}(Lit)` the map `f^M` is at most `2^{M/q}` to one, if
  `q` divides `M` and the period of the bushes: only the times `k` with `0 ∈ f^k(X)` give a factor
  `2`, and they lie in one class mod `q`.
* `LiftC.deg_le`, `LiftC.height_le`: **for a covering of filled annuli of degree `|d|`: `1 / h₁ ≤
  |d| · 1 / h`**, and `|d|` is at most the number of preimages near the core.
* `filled_in`: the filled annular cover at a component of a compact set inside the disk of a
  filled cover.
* `cover_uniq`: the height of an annular cover is unique.
-/

public section

open Set Filter Topology Metric Complex Function

namespace MLC.Wv
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Delay MLC.FinOrb MLC.Rg MLC.PBw MLC.Fl MLC.Wd

/-! ## 1. The degree of `f^M` near a component -/

/-- `f` is at most two to one -/
lemma encard_two (c : ℂ) (s : Set ℂ) : s.encard ≤ 2 * (f c '' s).encard := by
  set u := invFunOn (f c) s
  have h : s ⊆ u '' (f c '' s) ∪ (fun w => -u w) '' (f c '' s) := fun x hx => by
    have h1 := invFunOn_eq (⟨x, hx, rfl⟩ : ∃ a ∈ s, f c a = f c x)
    rcases f_sq.1 h1 with h2 | h2
    · exact .inl ⟨_, mem_image_of_mem _ hx, h2⟩
    · exact .inr ⟨_, mem_image_of_mem _ hx, by simp only [u, h2, neg_neg]⟩
  refine (encard_le_encard h).trans ((encard_union_le _ _).trans ?_)
  rw [two_mul]; exact add_le_add (encard_image_le _ _) (encard_image_le _ _)

/-- the degree near a compact set: a factor `2` for every passage through `0` -/
lemma near_count (c : ℂ) (M : ℕ) : ∀ X : Set ℂ, IsCompact X → (∀ k < M, (0 : ℂ) ∉ (f c)^[k]
    '' X → InjOn (f c) ((f c)^[k] '' X)) →
    ∀ q : ℕ → Prop, ∀ [DecidablePred q], (∀ k < M, (0 : ℂ) ∈ (f c)^[k] '' X → q k) → ∃ O,
        IsOpen O ∧ X ⊆ O ∧ ∀ w, {z ∈ O | (f c)^[M] z = w}.encard ≤ ((2 ^ Nat.count q M : ℕ) : ℕ∞)
        := by
  have hf := (differentiable_f c).continuous
  induction M with
  | zero => exact fun X _ _ q _ _ => ⟨univ, isOpen_univ, subset_univ _, fun w => by simp⟩
  | succ M ih =>
    intro X hX hi q _ hq
    have e : ∀ k, (f c)^[k] '' (f c '' X) = (f c)^[k + 1] '' X := fun k => by rw [← image_comp,
        ← iterate_succ]
    obtain ⟨O, o1, o2, o3⟩ := ih (f c '' X) (hX.image hf) (fun k hk => by rw [e]; exact hi _ (by
        omega)) (fun k => q (k + 1)) (fun k hk => by rw [e]; exact hq _ (by omega))
    have him : ∀ (V : Set ℂ) w, f c '' {z ∈ V ∩ f c ⁻¹' O | (f c)^[M + 1] z = w} ⊆ {z ∈ O | (f
        c)^[M] z = w} := by
      rintro V w _ ⟨z, ⟨hz, hz'⟩, rfl⟩; exact ⟨hz.2, by rwa [iterate_succ_apply] at hz'⟩
    rw [Nat.count_succ']
    by_cases h0 : (0 : ℂ) ∈ X
    · refine ⟨univ ∩ f c ⁻¹' O, isOpen_univ.inter (o1.preimage hf), fun x hx => ⟨trivial,
        o2 (mem_image_of_mem _ hx)⟩, fun w => (encard_two c _).trans ?_⟩
      rw [ite_eq_left (hq 0 (by omega) (by simpa using h0)), pow_succ, mul_comm (2 ^ _),
          Nat.cast_mul]
      exact mul_le_mul_right ((encard_le_encard (him _ w)).trans (o3 w)) _
    · obtain ⟨V, v1, v2, v3⟩ := nhd_inj (differentiable_f c)
        hX (by simpa using hi 0 (by omega) (by simpa using h0)) fun z hz h => h0 (by
        rw [(hasDerivAt_f c z).deriv] at h; have : z = 0 := by simpa using h
        exact this ▸ hz)
      refine ⟨V ∩ f c ⁻¹' O, v1.inter (o1.preimage hf), fun x hx => ⟨v2 hx, o2 (mem_image_of_mem _
          hx)⟩, fun w => ?_⟩
      rw [← (v3.mono fun z hz => hz.1.1 : InjOn (f c) {z ∈ V ∩ f c ⁻¹' O | (f c)^[M + 1] z =
          w}).encard_image]
      refine ((encard_le_encard (him _ w)).trans (o3 w)).trans ?_
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)

/-- a full component of a symmetric set that does not contain `0` is not symmetric -/
lemma inj_comp {c : ℂ} {Z : Set ℂ} (hZ : ∀ z ∈ Z, -z ∈ Z) {x : ℂ}
    (hc : IsCompact (connectedComponentIn Z x))
    (hf : IsPreconnected (connectedComponentIn Z x)ᶜ)
    (h0 : (0 : ℂ) ∉ connectedComponentIn Z x) : InjOn (f c) (connectedComponentIn Z x) :=
  by
  set X := connectedComponentIn Z x with hX
  intro a ha b hb e
  by_contra hab
  have hba : a = -b := (f_sq.1 e).resolve_left hab
  have hs : ∀ z ∈ X, -z ∈ X := fun z hz =>
    by
    have h1 : IsPreconnected (Neg.neg '' X) :=
      isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn
    have h2 : Neg.neg '' X ⊆ connectedComponentIn Z a :=
      h1.subset_connectedComponentIn ⟨b, hb, hba.symm⟩
        (by rintro _ ⟨u, hu, rfl⟩; exact hZ u (connectedComponentIn_subset _ _ hu))
    rw [← connectedComponentIn_eq ha] at h2
    exact h2 (mem_image_of_mem _ hz)
  obtain ⟨l, l1, l2⟩ :=
    Tn.log_of_full hc hf (g := id) continuousOn_id fun z hz h =>
      h0
        ((show z = 0 from h) ▸ hz)
          -- `l (-z) - l z` is constant and an odd multiple of `π i`
  have hd : ContinuousOn (fun z => (l (-z) - l z) / (2 * Real.pi * I)) X :=
    ((l1.comp continuous_neg.continuousOn hs).sub l1).div_const _
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h3 : ∀ z ∈ X, ∃ n : ℤ, (l (-z) - l z) / (2 * Real.pi * I) = n + 1 / 2 := fun z hz =>
    by
    have h4 : exp (l (-z)) = exp (l z + Real.pi * I) := by
      rw [exp_add, exp_pi_mul_I, l2 _ (hs z hz), l2 z hz]; simp
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h4
    exact ⟨n, by rw [hn]; field_simp; ring⟩
  obtain ⟨n, hn⟩ := h3 a ha
  have hcon :
    (l (-a) - l a) / (2 * Real.pi * I) = (l (-(-a)) - l (-a)) / (2 * Real.pi * I) :=
    by
    by_contra hne
    have h5 : IsPreconnected ((fun z => (l (-z) - l z) / (2 * Real.pi * I)) '' X) :=
      isPreconnected_connectedComponentIn.image _ hd
    have h6 : ((fun z => (l (-z) - l z) / (2 * Real.pi * I)) '' X).Countable :=
      (countable_range fun n : ℤ => (n + 1 / 2 : ℂ)).mono
        (by rintro _ ⟨z, hz, rfl⟩; obtain ⟨n, hn⟩ := h3 z hz; exact ⟨n, hn.symm⟩)
    exact hne (h6.isTotallyDisconnected _ Subset.rfl h5 ⟨a, ha, rfl⟩ ⟨-a, hs a ha, rfl⟩)
  rw [neg_neg, hn] at hcon
  have h7 : (l a - l (-a)) / (2 * Real.pi * I) = -(n + 1 / 2 : ℂ) := by rw [← hn]; ring
  rw [h7] at hcon
  have h8 : ((2 * n + 1 : ℤ) : ℂ) = 0 := by push_cast; linear_combination hcon
  have h9 : 2 * n + 1 = 0 := by exact_mod_cast h8
  omega

section
open MLC.Nc (Chain)
variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- what a component of `f^{-M}(Lit)` is mapped to -/
lemma comp_img (C : Chain c N n t t' ρ y) {M e : ℕ} {x : ℂ}
    (he : (f c)^[M] x ∈ Bsh c (n (N - 1)) (n N) e) :
    (f c)^[M] '' connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n N)) x =
      Bsh c (n (N - 1)) (n N) e :=
  by
  rw [comp_onto (Pseudo.isOpenMap_iter c M) (Pb.proper_iter c M) (Pt.lit_cpt C)
      (Pt.bsh_lit C _ he),
    bsh_comp C he]

/-- **the degree of `f^M` near a component of `f^{-M}(Lit)`** is at most `2^{M/q}` -/
theorem near_deg (C : Chain c N n t t' ρ y) {M q e : ℕ} (hq0 : 0 < q) (hq : q ∣ n (N - 1))
    (hqM : q ∣ M) {x : ℂ} (he : (f c)^[M] x ∈ Bsh c (n (N - 1)) (n N) e) :
    ∃ O,
      IsOpen O ∧
        connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n N)) x ⊆ O ∧
          ∀ w, {z ∈ O | (f c)^[M] z = w}.encard ≤ ((2 ^ (M / q) : ℕ) : ℕ∞) :=
  by
  have : NeZero (n (N - 1)) := ⟨(lvl_facts C).1.ne'⟩
  obtain ⟨D, G⟩ := cage_chain C
  have hL := lit_iUnion C
  have hx : x ∈ (f c)^[M] ⁻¹' Lit c (n N) := Pt.bsh_lit C _ he
  have hcs : ∀ s, IsCompact ((f c)^[s] ⁻¹' Lit c (n N)) := fun s => by
    rw [hL]
    exact G.cpt_s s
  have hcc : ∀ s u, IsCompact (connectedComponentIn ((f c)^[s] ⁻¹' Lit c (n N)) u) :=
    fun s u =>
    (hcs s).of_isClosed_subset (Bd.closed_comp (hcs s).isClosed)
      (connectedComponentIn_subset _ _)
  have hstep :
    ∀ k ≤ M,
      (f c)^[k] '' connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n N)) x =
        connectedComponentIn ((f c)^[M - k] ⁻¹' Lit c (n N)) ((f c)^[k] x) :=
    fun k hk =>
    by
    have e1 : (f c)^[M] ⁻¹' Lit c (n N) = (f c)^[k] ⁻¹' ((f c)^[M - k] ⁻¹' Lit c (n N)) :=
      by rw [← preimage_comp, ← iterate_add, Nat.sub_add_cancel hk]
    rw [e1] at hx ⊢
    exact comp_onto (Pseudo.isOpenMap_iter c k) (Pb.proper_iter c k) (hcs _) hx
  have hinj :
    ∀ k < M,
      (0 : ℂ) ∉ (f c)^[k] '' connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n N)) x →
        InjOn (f c) ((f c)^[k] '' connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n N)) x) :=
    fun k hk h0 => by
    rw [hstep k hk.le] at h0 ⊢
    refine
      inj_comp (fun z hz => ?_) (hcc _ _)
        (by rw [hL]; exact comp_full (G.cpt_s _) (G.full_s _) _) h0
    obtain ⟨r, hr⟩ : ∃ r, M - k = r + 1 := ⟨M - k - 1, by omega⟩
    rw [hr, mem_preimage, iterate_succ_apply] at hz ⊢; rwa [f_neg]
  have hcls :
    ∀ k < M,
      (0 : ℂ) ∈ (f c)^[k] '' connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n N)) x →
        k ≡ q - e % q [MOD q] :=
    fun k hk h0 => by
    obtain ⟨z, hz, h1⟩ := h0
    have h2 : (f c)^[M] z ∈ Bsh c (n (N - 1)) (n N) e :=
      comp_img C he ▸ mem_image_of_mem _ hz
    have h3 : (f c)^[M] z ∈ Bsh c (n (N - 1)) (n N) (0 + (M - k)) :=
      by
      rw [← bsh_iter C]
      refine ⟨0, (bsh_zero C 0).2 (Nat.zero_mod _), ?_⟩
      rw [← h1, ← iterate_add_apply, Nat.sub_add_cancel hk.le]
    have h4 : M - k ≡ e [MOD q] := by
      by_contra h5
      refine disjoint_left.1 (bsh_disj C (i := 0 + (M - k)) (j := e) fun h6 => h5 ?_) h3 h2
      rw [zero_add] at h6; exact Nat.ModEq.of_dvd hq h6
    have h6 : M ≡ k + e [MOD q] := by have := h4.add_left k; rwa [Nat.add_sub_cancel' hk.le] at this
    have h7 : k + e ≡ (q - e % q) + e [MOD q] :=
      by
      refine
        h6.symm.trans
          (((Nat.modEq_zero_iff_dvd.2 hqM)).trans (Nat.modEq_zero_iff_dvd.2 ?_).symm)
      have h8 := Nat.div_add_mod e q; have h9 := (Nat.mod_lt e hq0).le
      exact ⟨1 + e / q, by rw [mul_add, mul_one]; omega⟩
    exact Nat.ModEq.add_right_cancel' e h7
  obtain ⟨O, o1, o2, o3⟩ :=
    near_count c M _ (hcc M x) hinj (fun k => k ≡ q - e % q [MOD q]) hcls
  refine ⟨O, o1, o2, fun w => (o3 w).trans ?_⟩
  rw [Nat.count_modEq_card _ hq0, Nat.mod_eq_zero_of_dvd hqM]; simp
end

/-! ## 2. Heights of a covering of filled annuli -/

section
variable {U 𝒦 K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {ρ E : ℂ → ℂ} {U₁ 𝒦₁ K₁ : Set ℂ}
  {h₁ : ℝ} {P₁ : ℂ → ℂ} {D₁ K₁' : Set ℂ} {ρ₁ E₁ G Gl T : ℂ → ℂ} {d : ℤ}

/-- **`1 / h₁ ≤ |d| / h`** for a covering of degree `|d|` -/
theorem _root_.MLC.Fl.LiftC.height_le
    (H : LiftC U 𝒦 K h P D K' ρ E U₁ 𝒦₁ K₁ h₁ P₁ D₁ K₁' ρ₁ E₁ G Gl T d) :
    1 / h₁ ≤ |(d : ℝ)| * (1 / h) :=
  by
  obtain ⟨R, r1, r2, r3, r4⟩ := H.strip_inv
  have hh := H.F.ac.h_pos; have hh₁ := H.F₁.ac.h_pos
  have hd := H.d_ne r2 r3 r4
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hdp : 0 < |(d : ℝ)| := abs_pos.2 hdr
  have hTi : InjOn T (S h₁) := fun z hz w hw e => by rw [← r4 z hz, e, r4 w hw]
  have hR : DifferentiableOn ℂ R (S h) :=
    Harnack.differentiableOn_of_lift (isOpen_S h) differentiableOn_id r1 r3 fun s hs =>
      ⟨deriv T (R s), Koebe.deriv_ne_zero_of_injOn (isOpen_S h₁) H.t_diff hTi (r2 hs),
        (H.t_diff.analyticAt ((isOpen_S h₁).mem_nhds (r2 hs))).hasStrictDerivAt⟩
  have hm : MapsTo (fun z : ℂ => ((|(d : ℝ)| : ℝ) : ℂ) * z) (S (h / |(d : ℝ)|)) (S h) :=
    fun z hz =>
    by
    have e : (((|(d : ℝ)| : ℝ) : ℂ) * z).im = |(d : ℝ)| * z.im := by simp
    exact ⟨by rw [e]; exact mul_pos hdp hz.1, by rw [e]; have := (lt_div_iff₀ hdp).1 hz.2; linarith⟩
  obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℤ, σ ≠ 0 ∧ |σ| = 1 ∧ ((|(d : ℝ)| : ℝ) : ℂ) = σ * d :=
    by
    rcases lt_or_gt_of_ne hdr with h1 | h1
    · exact ⟨-1, by norm_num, by norm_num, by rw [abs_of_neg h1]; push_cast; ring⟩
    · exact ⟨1, by norm_num, by norm_num, by rw [abs_of_pos h1]; push_cast; ring⟩
  have key :=
    schwarzAnn_deg (T := fun z => R (((|(d : ℝ)| : ℝ) : ℂ) * z)) hσ (div_pos hh hdp) hh₁
      (hR.comp (by fun_prop) hm) (fun z hz => r2 (hm hz)) fun z hz => by
      simp only [mul_add, mul_one];
      rw [hσd.2, ←
        H.inv_add r2 r3 r4 (by have := hm hz; simp only [hσd.2] at this; exact this)]
  rw [hσd.1] at key
  rw [mul_one_div, one_div, inv_eq_one_div, div_le_div_iff₀ hh₁ hh, one_mul]
  have := (div_le_iff₀ hdp).1 (by simpa using key)
  linarith

/-- **the degree** is at most the number of preimages near the core -/
theorem _root_.MLC.Fl.LiftC.deg_le
    (H : LiftC U 𝒦 K h P D K' ρ E U₁ 𝒦₁ K₁ h₁ P₁ D₁ K₁' ρ₁ E₁ G Gl T d) {N : Set ℂ}
    (hN : IsOpen N) (hKN : K₁' ⊆ N) {m : ℕ}
    (h2 : ∀ w, {z ∈ N | Gl z = w}.encard ≤ (m : ℕ∞)) : |(d : ℝ)| ≤ m :=
  by
  obtain ⟨R, r1, r2, r3, r4⟩ := H.strip_inv
  have hh := H.F.ac.h_pos; have hh₁ := H.F₁.ac.h_pos
  obtain ⟨ε, e1, e2⟩ := H.F₁.e_low N hN hKN
  obtain ⟨μ, m1, m2⟩ :=
    H.inv_low r1 r3 r4 (e := min ε (h₁ / 2)) (lt_min e1 (by linarith))
      ((min_le_right _ _).trans_lt (by linarith))
  set ω : ℂ := ((min μ h / 2 : ℝ) : ℂ) * I with hω
  have hpos : 0 < min μ h := lt_min m1 hh
  have hj : ∀ j : ℤ, ω + j ∈ S h ∧ (ω + j).im < μ := fun j =>
    by
    have k1 := min_le_left μ h; have k2 := min_le_right μ h
    have k3 : (ω + j).im = min μ h / 2 := by
      rw [add_im, intCast_im, add_zero, hω, im_ofReal_mul, I_im, mul_one]
    exact ⟨⟨by rw [k3]; positivity, by rw [k3]; linarith⟩, by rw [k3]; linarith⟩
  have hz : ∀ j : ℤ, E₁ (R (ω + j)) ∈ {z ∈ N | Gl z = E ω} := fun j =>
    ⟨e2 _ (r2 (hj j).1) ((m2 _ (hj j).1 (hj j).2).trans_le (min_le_left _ _)), by
      rw [H.t_lift _ (r2 (hj j).1), r3 _ (hj j).1];
      exact H.F.e_int (by simpa using (hj 0).1) j⟩
  have hne : ∀ i j : ℤ, E₁ (R (ω + i)) = E₁ (R (ω + j)) → d ∣ i - j := fun i j e =>
    by
    obtain ⟨n, hn⟩ := H.F₁.e_inj _ (r2 (hj j).1) _ (r2 (hj i).1) e.symm
    have h3 := congrArg T hn
    rw [r3 _ (hj i).1, H.t_int (r2 (hj j).1), r3 _ (hj j).1] at h3
    have h4 : ((i - j : ℤ) : ℂ) = ((n * d : ℤ) : ℂ) := by push_cast; linear_combination h3
    exact ⟨n, by rw [mul_comm]; exact_mod_cast h4⟩
  by_contra! hcon
  have hcon' : (m : ℤ) < |d| := by exact_mod_cast hcon
  have hi : InjOn (fun j : ℕ => E₁ (R (ω + (j : ℤ)))) (Finset.range (m + 1) : Set ℕ) :=
    fun i hi j hj' e => by
    have h3 := hne i j e
    simp only [Finset.coe_range, mem_Iio] at hi hj'
    by_contra hij
    have :=
      Int.le_of_dvd (abs_pos.2 (show (i : ℤ) - j ≠ 0 by omega)) ((abs_dvd_abs d _).2 h3)
    rcases abs_cases ((i : ℤ) - j) with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have h5 :=
    (encard_le_encard
          (show
            (fun j : ℕ => E₁ (R (ω + (j : ℤ)))) '' (Finset.range (m + 1) : Set ℕ) ⊆
              {z ∈ N | Gl z = E ω}
            by rintro _ ⟨j, -, rfl⟩; exact hz j)).trans
      (h2 _)
  rw [hi.encard_image, encard_coe_eq_coe_finsetCard, Finset.card_range] at h5
  have : m + 1 ≤ m := by exact_mod_cast h5
  omega
end

/-! ## 3. Filled covers inside a filled cover -/

/-- the height of an annular cover is unique -/
lemma cover_uniq {U 𝒦 K : Set ℂ} {h h' : ℝ} {P P' : ℂ → ℂ} (hK : K ⊆ 𝒦)
    (A : Height.AnnularCover U 𝒦 K h P) (A' : Height.AnnularCover U 𝒦 K h' P') : h ≤ h' :=
  by
  have Y := ac_img A
  obtain ⟨hm, -⟩ := A.cover
  exact collar_le A' hK A.pos A.holo hm A.period Y.low Y.inj Y.onto

/--
**The filled annular cover at a component of `A` inside `K`**, seen in the disk `D` of a filled
cover at `K`.
-/
theorem filled_in {U 𝒦 K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {ρ E : ℂ → ℂ}
    (F : Filled U 𝒦 K h P D K' ρ E) {A : Set ℂ} (hA : IsCompact A)
    (hfin : (connectedComponentIn A '' A).Finite)
    (hfull : ∀ x ∈ A, IsPreconnected (connectedComponentIn A x)ᶜ)
    (hnt : ∀ x ∈ A, (connectedComponentIn A x).Nontrivial)
    (hK : ∀ x ∈ A, x ∈ K → connectedComponentIn A x ⊆ K) {x : ℂ} (hx : x ∈ A)
    (hxK : x ∈ K) :
    ∃ h₁ P₁,
      Height.AnnularCover D (K' ∩ ρ ⁻¹' A) (K' ∩ ρ ⁻¹' connectedComponentIn A x) h₁ P₁ ∧
        ∃ D₁ K₁ r E₁,
          Filled D (K' ∩ ρ ⁻¹' A) (K' ∩ ρ ⁻¹' connectedComponentIn A x) h₁ P₁ D₁ K₁ r E₁ :=
  by
  set ι := { C : Set ℂ // C ∈ connectedComponentIn A '' A ∧ C ⊆ K }
  have : Finite ι :=
    (hfin.subset
        (show {C : Set ℂ | C ∈ connectedComponentIn A '' A ∧ C ⊆ K} ⊆ _ from fun C hC =>
          hC.1)).to_subtype
  have hc := fun i : ι =>
    F.copy i.property.2 (by
      obtain ⟨u, -, e⟩ := i.property.1
      rw [← e]
      exact hA.of_isClosed_subset (Bd.closed_comp hA.isClosed) (connectedComponentIn_subset _ _))
      (by
        obtain ⟨u, hu, e⟩ := i.property.1
        rw [← e]
        exact isConnected_connectedComponentIn_iff.2 hu)
      (by obtain ⟨u, hu, e⟩ := i.property.1; rw [← e]; exact hfull u hu)
      (by obtain ⟨u, hu, e⟩ := i.property.1; rw [← e]; exact hnt u hu)
  have hU : ⋃ i : ι, K' ∩ ρ ⁻¹' (i : Set ℂ) = K' ∩ ρ ⁻¹' A :=
    by
    refine
      Subset.antisymm
        (iUnion_subset fun i =>
          inter_subset_inter_right _
            (preimage_mono
              (by
                obtain ⟨u, -, e⟩ := i.property.1
                rw [← e]
                exact connectedComponentIn_subset _ _)))
        fun z hz => ?_
    exact
      mem_iUnion.2
        ⟨⟨_, ⟨ρ z, hz.2, rfl⟩, hK _ hz.2 (F.img ▸ mem_image_of_mem ρ hz.1)⟩, hz.1,
          mem_connectedComponentIn hz.2⟩
  have hd : ∀ i j : ι, i ≠ j → Disjoint (K' ∩ ρ ⁻¹' (i : Set ℂ)) (K' ∩ ρ ⁻¹' (j : Set ℂ)) :=
    fun i j hij =>
    disjoint_left.2 fun z hz hz' =>
      hij
        (Subtype.ext
          (by
            obtain ⟨u, -, e⟩ := i.property.1; obtain ⟨v, -, e'⟩ := j.property.1
            rw [← e, ← e',
              connectedComponentIn_eq (e ▸ hz.2 : ρ z ∈ connectedComponentIn A u),
              connectedComponentIn_eq (e' ▸ hz'.2 : ρ z ∈ connectedComponentIn A v)]))
  set i₀ : ι := ⟨_, ⟨x, hx, rfl⟩, hK x hx hxK⟩
  have hsub : ∀ i : ι, K' ∩ ρ ⁻¹' (i : Set ℂ) ⊆ D := fun i => inter_subset_left.trans F.sub
  obtain ⟨h₁, P₁, A₁, A₂⟩ :=
    Pw.exists_annular_family F.d_open F.d_conn F.bdd (K := fun i : ι =>
      K' ∩ ρ ⁻¹' (i : Set ℂ)) (fun i => (hc i).1) (fun i => (hc i).2.1)
      (fun i => (hc i).2.2.1) (fun i => (hc i).2.2.2.1) hd hsub i₀
  have hcl : IsClosed ((⋃ i : ι, K' ∩ ρ ⁻¹' (i : Set ℂ)) \ (K' ∩ ρ ⁻¹' (i₀ : Set ℂ))) :=
    by
    have e :
      (⋃ i : ι, K' ∩ ρ ⁻¹' (i : Set ℂ)) \ (K' ∩ ρ ⁻¹' (i₀ : Set ℂ)) =
        ⋃ i ∈ {i : ι | i ≠ i₀}, K' ∩ ρ ⁻¹' (i : Set ℂ) :=
      by
      ext z; simp only [Set.mem_sdiff, mem_iUnion, exists_prop, mem_ofPred_eq]; constructor
      · rintro ⟨⟨i, hi⟩, h'⟩; exact ⟨i, fun e => h' (e ▸ hi), hi⟩
      · rintro ⟨i, hi, hz⟩; exact ⟨⟨i, hz⟩, disjoint_left.1 (hd i i₀ hi) hz⟩
    rw [e]; exact (toFinite _).isClosed_biUnion fun i _ => (hc i).1.isClosed
  have H :=
    fillExists _ _ _ h₁ P₁ F.d_open F.d_conn F.bdd (isCompact_iUnion fun i => (hc i).1)
      (iUnion_subset hsub) (subset_iUnion (fun i : ι => K' ∩ ρ ⁻¹' (i : Set ℂ)) i₀)
      (hc i₀).1 (hc i₀).2.1 (hc i₀).2.2.1 (hc i₀).2.2.2.1 hcl A₁ A₂
  rw [hU] at A₁ H
  exact ⟨h₁, P₁, A₁, H⟩

end MLC.Wv
