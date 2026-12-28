/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SatAll
public import LeanPool.MandelbrotLocalConnectivity.Collars

/-! # The vertices near the root, for an actual component

`exists_vert`: the structure `Near.Cyc.Vert` ([Jas26b, Lemma 15.1]) is constructed. Its field
`fix` says that at the root exactly `k + 1` fixed points of the
return meet at a vertex; the proof divides them out of the polynomial `F(z) - z` (`dvd_of_roots`).
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.SatAll
open MLC.Vertex MLC.FinOrb MLC.SatRoot MLC.Near Polynomial

lemma eval_tendsto {ι : Type*} {L : Filter ι} {P : ι → ℂ[X]} {P₀ : ℂ[X]} {N : ℕ}
    (hN : ∀ x, (P x).natDegree ≤ N) (hN₀ : P₀.natDegree ≤ N)
    (h : ∀ i, Tendsto (fun x => (P x).coeff i) L (𝓝 (P₀.coeff i))) {r : ι → ℂ} {a : ℂ}
    (hr : Tendsto r L (𝓝 a)) : Tendsto (fun x => (P x).eval (r x)) L (𝓝 (P₀.eval a)) :=
  by
  have e :
    ∀ (Q : ℂ[X]) (z : ℂ),
      Q.natDegree ≤ N → Q.eval z = ∑ i ∈ Finset.range (N + 1), Q.coeff i * z ^ i :=
    fun Q z hQ => Polynomial.eval_eq_sum_range' (by omega) z
  simp only [e _ _ (hN _), e _ _ hN₀]
  exact tendsto_finsetSum _ fun i _ => (h i).mul (hr.pow i)

/--
`m` distinct roots with the same limit give a root of multiplicity at least `m` in the limit
-/
theorem dvd_of_roots {ι : Type*} {L : Filter ι} [L.NeBot] {N : ℕ} {a : ℂ} :
    ∀ (m : ℕ) (P : ι → ℂ[X]) (P₀ : ℂ[X]) (r : ℕ → ι → ℂ),
      (∀ x, (P x).natDegree ≤ N) →
        P₀.natDegree ≤ N →
          (∀ i, Tendsto (fun x => (P x).coeff i) L (𝓝 (P₀.coeff i))) →
            (∀ j < m, Tendsto (r j) L (𝓝 a)) →
              (∀ j < m, ∀ᶠ x in L, (P x).eval (r j x) = 0) →
                (∀ i < m, ∀ j < i, ∀ᶠ x in L, r j x ≠ r i x) → (X - C a) ^ m ∣ P₀
  | 0, _, _, _, _, _, _, _, _, _ => by simp
  | m + 1, P, P₀, r, hN, hN₀, hc, hr, h0, hne =>
    by
    have ea : P₀.eval a = 0 :=
      tendsto_nhds_unique (eval_tendsto hN hN₀ hc (hr m (lt_add_one m)))
        (tendsto_const_nhds.congr' ((h0 m (lt_add_one m)).mono fun x hx => hx.symm))
    have cf :
      ∀ (Q : ℂ[X]) (b : ℂ) (n : ℕ),
        Q.natDegree ≤ N →
          (Q /ₘ (X - C b)).coeff n =
            ∑ i ∈ Finset.Icc (n + 1) N, b ^ (i - (n + 1)) * Q.coeff i :=
      fun Q b n hQ => by
      rw [Polynomial.coeff_divByMonic_X_sub_C]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hQ) fun i hi hi' => ?_
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (by simp only [Finset.mem_Icc] at hi hi'; omega),
        mul_zero]
    have hd : ∀ (Q : ℂ[X]) (b : ℂ), Q.natDegree ≤ N → (Q /ₘ (X - C b)).natDegree ≤ N :=
      fun Q b hQ => by rw [Polynomial.natDegree_divByMonic _ (monic_X_sub_C b)]; omega
    have ih :=
      dvd_of_roots m (fun x => P x /ₘ (X - C (r m x))) (P₀ /ₘ (X - C a)) r
        (fun x => hd _ _ (hN x)) (hd _ _ hN₀)
        (fun i => by
          simp only [cf _ _ _ (hN _), cf _ _ _ hN₀]
          exact tendsto_finsetSum _ fun j _ => ((hr m (lt_add_one m)).pow _).mul (hc j))
        (fun j hj => hr j (by omega))
        (fun j hj =>
          by
          filter_upwards [h0 j (by omega), h0 m (lt_add_one m),
            hne m (lt_add_one m) j hj] with x h1 h2 h3
          have h4 :=
            congrArg (Polynomial.eval (r j x))
              (mul_divByMonic_eq_iff_isRoot.2 (show (P x).IsRoot (r m x) from h2))
          rw [Polynomial.eval_mul, h1] at h4
          refine (mul_eq_zero.1 h4).resolve_left ?_
          simpa using sub_ne_zero.2 h3)
        fun i hi j hj => hne i (by omega) j hj
    rw [← mul_divByMonic_eq_iff_isRoot.2 (show P₀.IsRoot a from ea), pow_succ']
    exact mul_dvd_mul_left _ ih

variable {κ C₀ ε Cδ : ℝ}

private lemma fixed_points_near_vertex (Co : Component κ C₀ ε)
    (Z : Near.Cyc Cδ (Real.log ε)) (hn : Z.n = Co.D.k * Co.D.nm)
    (hw : Z.w = Co.D.w) (hc : Z.c = fun s => Co.D.c (1 + exp s)) (hε : 0 < ε)
    {i i₀ : ℤ} {α : ℂ → ℂ}
    (hi₀ : ∀ j, Tendsto (Co.D.w j) (comap re atBot) (𝓝 (Co.D.α (j + i₀) 1)))
    (lim_α : Tendsto α (comap re atBot) (𝓝 (Co.D.α (i + i₀) 1)))
    (α_ne : ∀ j s, s.re < Real.log ε → α s ≠ Z.w j s)
    (hαfix : ∀ s, s.re < Real.log ε → (f (Co.D.c (1 + exp s)))^[Co.D.nm] (α s) = α s) :
    ∃ δ > 0, ∀ᶠ s in comap re atBot, ∀ z ∈ ball (Co.D.α (i + i₀) 1) δ,
      (f (Z.c s))^[Z.n] z = z → z = α s ∨ ∃ j, z = Z.w j s := by
  set D := Co.D
  have hnm := D.nm_pos
  have ev_lt : ∀ᶠ s : ℂ in comap re atBot, s.re < Real.log ε :=
    tendsto_comap.eventually (eventually_lt_atBot _)
  set a := D.α (i + i₀) 1 with ha
  suffices H :
    ∀ᶠ p : ℂ × ℂ in (comap re atBot) ×ˢ 𝓝 a,
      (f (Z.c p.1))^[Z.n] p.2 = p.2 → p.2 = α p.1 ∨ ∃ j, p.2 = Z.w j p.1
    by
    obtain ⟨S, hS, T, hT, hST⟩ := mem_prod_iff.1 H
    obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.1 hT
    exact
      ⟨δ, hδ, by
        filter_upwards [hS] with s hs z hz using
          hST (show (s, z) ∈ S ×ˢ T from ⟨hs, hδT hz⟩)⟩
  by_contra hcon
  set L :=
    ((comap re atBot) ×ˢ 𝓝 a) ⊓
      𝓟
        {p : ℂ × ℂ |
          ¬((f (Z.c p.1))^[Z.n] p.2 = p.2 → p.2 = α p.1 ∨ ∃ j, p.2 = Z.w j p.1)} with
    hL
  have : L.NeBot := by rw [hL]; exact frequently_iff_neBot.1 (not_eventually.1 hcon)
  have L1 : Tendsto Prod.fst L (comap re atBot) := tendsto_fst.mono_left inf_le_left
  have L2 : Tendsto Prod.snd L (𝓝 a) := tendsto_snd.mono_left inf_le_left
  have L3 :
    ∀ᶠ p in L, (f (Z.c p.1))^[Z.n] p.2 = p.2 ∧ p.2 ≠ α p.1 ∧ ∀ j, p.2 ≠ Z.w j p.1 :=
    by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp
    simp only [not_forall, not_or, not_exists] at hp
    obtain ⟨h1, h2, h3⟩ := hp; exact ⟨h1, h2, h3⟩
  have L4 : ∀ᶠ p in L, p.1.re < Real.log ε := L1.eventually ev_lt
  set n := D.k * D.nm with hnd
  have hn' : Z.n = n := hn
  let R : ℕ → ℂ × ℂ → ℂ := fun j p =>
    (if j < D.k then Z.w (i + j * D.nm) p.1 else if j = D.k then α p.1 else p.2) - a
  have hR1 : ∀ j < D.k, R j = fun p => Z.w (i + j * D.nm) p.1 - a := fun j hj => by
    funext p; simp only [R]; simp [hj]
  have hR2 : R D.k = fun p => α p.1 - a := by funext p; simp [R]
  have hR3 : R (D.k + 1) = fun p => p.2 - a := by funext p; simp [R]
  have hwa : ∀ j : ℕ, D.α (i + j * D.nm + i₀) 1 = a := fun j => by
    rw [ha, show i + j * (D.nm : ℤ) + i₀ = i + i₀ + j * D.nm by ring, Near.per_mul D.α_per]
  have hdeg : ∀ c, (Q c a n - X - C a).natDegree ≤ 2 ^ n + 1 := fun c =>
    by
    refine
      (natDegree_sub_C (a := a)).le.trans
        ((natDegree_sub_le _ _).trans (max_le ((Q_deg _ _ _).trans (Nat.le_succ _)) ?_))
    rw [natDegree_X]; exact Nat.le_add_left 1 _
  have key :=
    dvd_of_roots (L := L) (N := 2 ^ n + 1) (a := 0) (D.k + 2)
      (fun p => Q (D.c (1 + exp p.1)) a n - X - C a) (Q (D.c 1) a n - X - C a) R
      (fun p => ?_) ?_ (fun j => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj l hl => ?_)
  · obtain ⟨q, hq⟩ := key
    apply D.nonflat (i + i₀)
    rw [coef, hq, C_0, sub_zero, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]
  · exact hdeg _
  · exact hdeg _
  · simp only [Polynomial.coeff_sub]
    exact
      (((Q_an D.c_an analyticAt_const n j).continuousAt.tendsto.comp
                (Near.one_exp_left.comp L1)).sub_const
            _).sub_const
        _
  · rw [← sub_self a]
    rcases lt_trichotomy j D.k with h | h | h
    · rw [hR1 j h, hw]
      have := (hi₀ (i + j * D.nm)).comp L1
      rw [hwa] at this; exact this.sub_const a
    · rw [h, hR2]; exact (lim_α.comp L1).sub_const a
    · rw [show j = D.k + 1 by omega, hR3]; exact L2.sub_const a
  · have ev : ∀ (c z : ℂ), (f c)^[n] z = z → (Q c a n - X - C a).eval (z - a) = 0 :=
      fun c z h => by
      simp only [Polynomial.eval_sub, Q_eval, Polynomial.eval_X, Polynomial.eval_C];
      rw [add_sub_cancel, h]; ring
    rcases lt_trichotomy j D.k with h | h | h
    · filter_upwards [L4] with p hp
      rw [hR1 j h]
      refine ev _ _ ?_
      have hp' : p.1.re < Real.log (2 * ε) := hp.trans (Real.log_lt_log hε (by linarith))
      rw [hw, D.iter_w hp', D.w_per]
    · filter_upwards [L4] with p hp
      rw [h, hR2]
      refine ev _ _ ?_
      rw [hnd, mul_comm D.k D.nm, iterate_mul]
      exact iterate_fixed (hαfix _ hp) _
    · filter_upwards [L3] with p hp
      rw [show j = D.k + 1 by omega, hR3]
      refine ev _ _ ?_
      have := hp.1; rw [hn', hc] at this; exact this
  · filter_upwards [L3, L4] with p hp hp1
    have hp' : p.1.re < Real.log (2 * ε) := hp1.trans (Real.log_lt_log hε (by linarith))
    rcases lt_trichotomy j D.k with h | h | h
    · rw [hR1 j h, hR1 l (by omega)]
      refine fun he =>
        D.ne (i + j * D.nm) (i + l * D.nm) p.1 hp' (fun hd => ?_)
          (by rw [← hw]; exact sub_left_injective he)
      obtain ⟨b, hb⟩ := hd
      have h5 : (D.nm : ℤ) * (l - j) = D.nm * (D.k * b) := by
        push_cast at hb
        linear_combination hb
      have h6 := mul_left_cancel₀ (by exact_mod_cast hnm.ne') h5
      have h7 : (D.k : ℤ) ∣ j - l := ⟨-b, by linear_combination -h6⟩
      have h8 := Int.le_of_dvd (by omega) h7
      omega
    · rw [h, hR2, hR1 l (by omega)]
      exact fun he => α_ne _ p.1 hp1 (sub_left_injective he).symm
    · rw [show j = D.k + 1 by omega, hR3]
      rcases lt_trichotomy l D.k with h' | h' | h'
      · rw [hR1 l h']; exact fun he => hp.2.2 _ (sub_left_injective he).symm
      · rw [h', hR2]; exact fun he => hp.2.1 (sub_left_injective he).symm
      · omega

/--
**The vertices near the root**, [Jas26b, Lemma 15.1]. `G` is the extension of the cycle of
vertices of Lemma 5.3(a).
-/
theorem exists_vert (Co : Component κ C₀ ε) (Z : Near.Cyc Cδ (Real.log ε))
    (_hk : Z.k = Co.D.k) (hn : Z.n = Co.D.k * Co.D.nm) (hh : Z.h = Co.D.h)
    (hw : Z.w = Co.D.w) (hc : Z.c = fun s => Co.D.c (1 + exp s)) (hε : 0 < ε) {cV : ℝ}
    (hcV : ε ≤ cV) {G : ℂ → ℂ} (hψ : DifferentiableOn ℂ Co.D.c (ball 0 (1 + cV)))
    (hG : Branch Co.D.c Co.D.nm (ball 0 (1 + cV)) G)
    (hG1 : m Co.D.nm (Co.D.c 1) (G 1) = Co.D.ξ) :
    ∃ (A : Near.Cyc.Vert Z) (t : ℤ),
      (∀ i s, A.α i s = lab (Co.D.c (1 + exp s)) Co.D.nm (G (1 + exp s)) (i + t)) ∧
        ∀ i j, Z.Same i j ↔ (Co.D.nm : ℤ) ∣ j - i :=
  by
  set D := Co.D with hD
  have hnm := D.nm_pos
  have hk2 := D.two_le
  have hcV0 : 0 < cV := hε.trans_le hcV
  have hmem : ∀ {s : ℂ}, s.re < Real.log ε → 1 + exp s ∈ ball (0 : ℂ) (1 + cV) :=
    fun {s} hs =>
    by
    have h1 : ‖exp s‖ < ε := by rw [norm_exp]; exact (Real.lt_log_iff_exp_lt hε).1 hs
    have := norm_add_le (1 : ℂ) (exp s)
    rw [norm_one] at this
    rw [mem_ball_zero_iff]; linarith
  have h1m : (1 : ℂ) ∈ ball (0 : ℂ) (1 + cV) := by rw [mem_ball_zero_iff, norm_one]; linarith
  have hcyc :
    ∀ μ ∈ ball (0 : ℂ) (1 + cV), IsCycle (D.c μ) D.nm (G μ) (m D.nm (D.c μ) (G μ)) :=
    fun μ hμ => ⟨hnm, hG.per μ hμ, rfl⟩
  have hdiff :
    ∀ i, DifferentiableOn ℂ (fun μ => lab (D.c μ) D.nm (G μ) i) (ball 0 (1 + cV)) :=
    fun i =>
    AMap.differentiableOn_iter hψ hG.diff
      _
        -- the labels at the root
  obtain ⟨i₀, hi₀⟩ := D.exists_shift
  have hG1c := hcyc 1 h1m
  obtain ⟨j₀, hj₀⟩ : ∃ j, G 1 = D.α j 1 :=
    by
    have h2 : IsCycle (D.c 1) D.nm (G 1) D.ξ := by rw [← hG1]; exact hG1c
    have h3 : (f (D.c 1))^[D.nm] (G 1) = G 1 := h2.fix
    have h4 : HasDerivAt (f (D.c 1))^[D.nm] D.ξ (G 1) :=
      h2.hasDerivAt (D.prim.ne_zero (by omega)) (h2.mem 0)
    refine D.only _ ?_ ?_
    · have h5 : (f (D.c 1))^[D.nm * D.k] (G 1) = G 1 := by
        rw [iterate_mul]
        exact iterate_fixed h3 _
      rwa [mul_comm D.nm D.k] at h5
    · have h5 := HasDerivAt.iterate _ h4 h3 D.k
      rw [D.prim.pow_eq_one, ← iterate_mul] at h5
      have h6 := mul_comm D.nm D.k
      exact h6 ▸ h5
  have hαlab : ∀ i, D.α i 1 = lab (D.c 1) D.nm (G 1) (i - j₀) := fun i =>
    by
    have h2 :=
      RootCont.eq_lab (c := D.c 1) (w := fun i => D.α (i + j₀) 1) hnm
        (fun i => by rw [show i + (D.nm : ℤ) + j₀ = i + j₀ + D.nm by ring, D.α_per])
        (fun i => by
          rw [show i + 1 + j₀ = i + j₀ + 1 by ring]
          exact (D.α_dyn (i + j₀)).self_of_nhds)
        (i - j₀)
    simp only [sub_add_cancel, zero_add] at h2
    rw [h2, hj₀]
  set t : ℤ := i₀ - j₀ with ht
  have hα₁ : ∀ i, D.α (i + i₀) 1 = lab (D.c 1) D.nm (G 1) (i + t) := fun i => by
    rw [hαlab, ht, add_sub_assoc]
  obtain ⟨ν, hν⟩ := exists_inv hk2 D.prim D.hν
  have hsame : ∀ i j, Z.Same i j ↔ (D.nm : ℤ) ∣ j - i := fun i j =>
    by
    rw [Near.Cyc.Same, hn, hh, RootData.h]
    constructor
    · rintro ⟨l, hl⟩
      have h2 : (D.nm : ℤ) ∣ ((D.k * D.nm : ℕ) : ℤ) := ⟨D.k, by push_cast; ring⟩
      have h3 :=
        (h2.trans hl).add
          (show (D.nm : ℤ) ∣ l * ((D.ν' * D.nm : ℕ) : ℤ) from
            ⟨l * D.ν', by push_cast; ring⟩)
      rwa [show j - (i + l * ((D.ν' * D.nm : ℕ) : ℤ)) + l * ((D.ν' * D.nm : ℕ) : ℤ) = j - i
          by ring] at
        h3
    · rintro ⟨l, hl⟩
      obtain ⟨b, hb⟩ := hν
      refine ⟨l * ν, -(l * b), ?_⟩
      push_cast
      linear_combination hl - (D.nm : ℤ) * l * hb
  set α : ℤ → ℂ → ℂ := fun i s => lab (D.c (1 + exp s)) D.nm (G (1 + exp s)) (i + t) with hα
  have α_same : ∀ i j, (D.nm : ℤ) ∣ j - i → α j = α i := fun i j hij =>
    by
    obtain ⟨l, hl⟩ := hij
    funext s
    have :=
      Near.per_mul (F := fun i s => lab (D.c (1 + exp s)) D.nm (G (1 + exp s)) i) (n :=
        D.nm) (fun i => funext fun s => lab_per _ _ _ _) (i + t) l
    simp only [hα]
    rw [show j + t = i + t + l * D.nm by linear_combination hl]; exact congrFun this s
  have α_ne : ∀ i j, ∀ s : ℂ, s.re < Real.log ε → α i s ≠ Z.w j s := fun i j s hs he =>
    by
    have h2 : (f (D.c (1 + exp s)))^[D.nm] (α i s) = α i s :=
      (lab_isCycle (hcyc _ (hmem hs)) (i + t)).fix
    have hs' : s.re < Real.log (2 * ε) := hs.trans (Real.log_lt_log hε (by linarith))
    rw [he, hw, D.iter_w hs'] at h2
    by_contra
    refine D.ne j (j + D.nm) s hs' (fun h3 => ?_) h2
    rw [add_sub_cancel_left] at h3
    have h4 := Nat.le_of_dvd hnm (by exact_mod_cast h3)
    nlinarith
  have lim_α : ∀ i, Tendsto (α i) (comap re atBot) (𝓝 (D.α (i + i₀) 1)) := fun i =>
    by
    rw [hα₁]
    exact
      ((hdiff (i + t)).differentiableAt
            (isOpen_ball.mem_nhds h1m)).continuousAt.tendsto.comp
        Near.one_exp_left
  refine
    ⟨{  α := α
        α₀ := fun i => D.α (i + i₀) 1
        same := fun i j h => α_same i j ((hsame i j).1 h)
        cont := fun i s hs =>
          ((hdiff (i + t)).differentiableAt
                (isOpen_ball.mem_nhds (hmem hs))).continuousAt.comp
            (f := fun s => 1 + exp s) (by fun_prop)
        dyn := fun i s hs => by
          simp only [hc, hα]
          rw [show i + 1 + t = i + t + 1 by ring]
          exact lab_step hnm (hcyc _ (hmem hs)).fix _
        ne_w := α_ne
        lim_w := fun i => by rw [hw]; exact hi₀ i
        lim_α := lim_α
        ne₀ := fun i j hij he =>
          hij
            ((hsame i j).2
              (by have := D.α_inj _ _ he.symm; rwa [add_sub_add_right_eq_sub] at this))
        fix := fun i => ?_ }, t, fun i s => rfl, hsame⟩
      -- the fixed points near a vertex
  exact fixed_points_near_vertex Co Z hn hw hc hε hi₀ (lim_α i) (α_ne i)
    (fun s hs => (lab_isCycle (hcyc _ (hmem hs)) (i + t)).fix)

end MLC.SatAll
