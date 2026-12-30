/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NearRoot

/-! # The cycle at the root, [Jas26b, Lemma 15.1]

One fixed satellite component. As in `MLC/NearRoot.lean` the variable is `s = log (μ - 1)`, so `ς
= exp (s/k)`.
The proof differs from the paper: the return is a polynomial in `u` whose coefficients are
analytic in `μ`, so `Θ` is an
explicit finite sum, and strict differentiability replaces Rouché's theorem. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Near

/-- `Re s → -∞` -/
abbrev left : Filter ℂ := comap re atBot

instance : NeBot left := atBot_neBot.comap_of_surj re_surjective

lemma left_lt (T : ℝ) : ∀ᶠ s in left, s.re < T := tendsto_comap.eventually (eventually_lt_atBot T)

lemma left_basis {p : ℂ → Prop} (h : ∀ᶠ s in left, p s) : ∃ T : ℝ, ∀ s : ℂ, s.re ≤ T → p s := by
  obtain ⟨t, ht, h⟩ := mem_comap.1 h
  obtain ⟨T, hT⟩ := mem_atBot_sets.1 ht
  exact ⟨T, fun s hs => h (hT _ hs)⟩

/--
A bounded continuous function on a left half plane, all of whose limit points lie in a finite set,
converges.
-/
lemma exists_limit {g : ℂ → ℂ} {Λ R : ℝ} (hg : ∀ s : ℂ, s.re < Λ → ContinuousAt g s)
    (hb : ∀ᶠ s in left, ‖g s‖ ≤ R) {S : Set ℂ} (hS : S.Finite)
    (h : ∀ (U : Ultrafilter ℂ) (z : ℂ), (U : Filter ℂ) ≤ left → Tendsto g U (𝓝 z) → z ∈ S) :
    ∃ a ∈ S, Tendsto g left (𝓝 a) := by
  -- `g` is eventually close to `S`
  have h1 : ∀ ε > 0, ∀ᶠ s in left, ∃ a ∈ S, ‖g s - a‖ < ε :=
    by
    intro ε hε
    by_contra hc
    have hc' : ∃ᶠ s in left, ¬∃ a ∈ S, ‖g s - a‖ < ε := by
      simpa only [not_eventually] using hc
    have : NeBot (left ⊓ 𝓟 {s | ¬∃ a ∈ S, ‖g s - a‖ < ε}) := frequently_mem_iff_neBot.1 hc'
    set U := Ultrafilter.of (left ⊓ 𝓟 {s | ¬∃ a ∈ S, ‖g s - a‖ < ε})
    have hU := Ultrafilter.of_le (left ⊓ 𝓟 {s | ¬∃ a ∈ S, ‖g s - a‖ < ε})
    have hU1 : (U : Filter ℂ) ≤ left := hU.trans inf_le_left
    have hU2 : ∀ᶠ s in (U : Filter ℂ), ¬∃ a ∈ S, ‖g s - a‖ < ε :=
      hU.trans inf_le_right (mem_principal_self _)
    obtain ⟨z, -, hz⟩ :=
      (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds (U.map g)
        (by
          rw [le_principal_iff]
          change ∀ᶠ s in (U : Filter ℂ), g s ∈ closedBall 0 R
          filter_upwards [hU1 hb] with s hs using by simpa using hs)
    have hz' : Tendsto g U (𝓝 z) := hz
    obtain ⟨s, hs1, hs2⟩ := (hU2.and (hz'.eventually (ball_mem_nhds z hε))).exists
    exact
      hs1
        ⟨z, h U z hU1 hz', by simpa [dist_eq_norm] using hs2⟩
          -- the points of `S` are separated
  obtain ⟨r, hr, hsep⟩ : ∃ r > 0, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * r ≤ ‖a - b‖ :=
    by
    have hf : (S ×ˢ S ∩ {p | p.1 ≠ p.2}).Finite := (hS.prod hS).inter_of_left _
    rcases (S ×ˢ S ∩ {p : ℂ × ℂ | p.1 ≠ p.2}).eq_empty_or_nonempty with h0 | h0
    · exact
        ⟨1, one_pos, fun a ha b hb hab =>
          absurd (⟨⟨ha, hb⟩, hab⟩ : (a, b) ∈ S ×ˢ S ∩ {p : ℂ × ℂ | p.1 ≠ p.2})
            (fun h => (Set.eq_empty_iff_forall_notMem.1 h0 (a, b)) h)⟩
    · obtain ⟨p, hp, hm⟩ := hf.exists_minimalFor (fun p : ℂ × ℂ => ‖p.1 - p.2‖) _ h0
      refine
        ⟨‖p.1 - p.2‖ / 2, by have := norm_pos_iff.2 (sub_ne_zero.2 hp.2); positivity,
          fun a ha b hb hab => ?_⟩
      have h2 : (a, b) ∈ S ×ˢ S ∩ {p : ℂ × ℂ | p.1 ≠ p.2} := ⟨⟨ha, hb⟩, hab⟩
      rcases le_total ‖p.1 - p.2‖ ‖a - b‖ with h3 | h3
      · linarith
      · have := hm h2 h3; simp only at this; linarith
  obtain ⟨T, hT⟩ := left_basis ((h1 r hr).and (left_lt Λ))
  have hH : IsPreconnected (g '' {s : ℂ | s.re ≤ T}) :=
    (convex_halfSpace_re_le T).isPreconnected.image g fun s hs =>
      (hg s (hT s hs).2).continuousWithinAt
  obtain ⟨a, ha, haT⟩ := (hT (T : ℂ) (by simp)).1
  have hsub : g '' {s : ℂ | s.re ≤ T} ⊆ ball a r :=
    by
    refine
      IsPreconnected.subset_left_of_subset_union isOpen_ball (v :=
        ⋃ b ∈ S \ { a }, ball b r) (isOpen_biUnion fun _ _ => isOpen_ball) ?_ ?_
        ⟨g T, ⟨T, by simp, rfl⟩, by simpa [dist_eq_norm] using haT⟩ hH
    · rw [disjoint_iUnion₂_right]
      intro b hb
      refine ball_disjoint_ball ?_
      rw [dist_eq_norm]
      linarith [hsep a ha b hb.1 fun h => hb.2 h.symm]
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨b, hb, hbs⟩ := (hT s hs).1
      by_cases hba : b = a
      · left; rw [← hba]; simpa [dist_eq_norm] using hbs
      · right;
        exact mem_biUnion (⟨hb, hba⟩ : b ∈ S \ { a }) (by simpa [dist_eq_norm] using hbs)
  refine ⟨a, ha, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [h1 (min ε r) (lt_min hε hr),
    left_basis (left_lt T) |>.choose_spec |> fun _ => left_lt T] with s hs hsT
  obtain ⟨b, hb, hbs⟩ := hs
  have h3 : ‖g s - a‖ < r := by simpa [dist_eq_norm] using hsub ⟨s, hsT.le, rfl⟩
  have h4 : b = a := by
    by_contra hba
    have := hsep b hb a ha hba
    have h5 : ‖b - a‖ ≤ ‖g s - b‖ + ‖g s - a‖ := by
      rw [show b - a = (g s - a) - (g s - b) by ring];
      linarith [norm_sub_le (g s - a) (g s - b)]
    linarith [hbs.trans_le (min_le_right _ _)]
  rw [dist_eq_norm, ← h4]; exact hbs.trans_le (min_le_left _ _)

/-! ## The return as a polynomial in `u` -/

/-- `f^l (α + u)` as a polynomial in `u` -/
noncomputable def Q (c α : ℂ) : ℕ → Polynomial ℂ
  | 0 => Polynomial.X + Polynomial.C α
  | l + 1 => Q c α l ^ 2 + Polynomial.C c

lemma Q_eval (c α u : ℂ) (l : ℕ) : (Q c α l).eval u = (f c)^[l] (α + u) := by
  induction l with
  | zero => simp [Q, add_comm]
  | succ l ih => rw [Function.iterate_succ_apply', ← ih]; simp [Q, f]

lemma Q_deg (c α : ℂ) (l : ℕ) : (Q c α l).natDegree ≤ 2 ^ l := by
  induction l with
  | zero => simp [Q]
  | succ l ih =>
    simp only [Q, Polynomial.natDegree_add_C]
    exact Polynomial.natDegree_pow_le.trans (by rw [pow_succ]; omega)

lemma Q_an {c α : ℂ → ℂ} {μ : ℂ} (hc : AnalyticAt ℂ c μ) (hα : AnalyticAt ℂ α μ) (l m : ℕ) :
    AnalyticAt ℂ (fun μ => (Q (c μ) (α μ) l).coeff m) μ := by
  induction l generalizing m with
  | zero =>
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C]
    split_ifs
    · exact analyticAt_const.fun_add hα
    · exact analyticAt_const.fun_add analyticAt_const
  | succ l ih =>
    simp only [Q, Polynomial.coeff_add, sq, Polynomial.coeff_mul, Polynomial.coeff_C]
    refine AnalyticAt.fun_add (Finset.analyticAt_fun_sum _ fun p _ => (ih _).fun_mul (ih _)) ?_
    split_ifs
    · exact hc
    · exact analyticAt_const

/-- the coefficients of `Φ (μ, u) = (F (α + u) - α - u) / u` -/
noncomputable def coef (c α : ℂ) (n m : ℕ) : ℂ :=
  (Q c α n - Polynomial.X - Polynomial.C α).coeff (m + 1)

lemma coef_an {c α : ℂ → ℂ} {μ : ℂ} (hc : AnalyticAt ℂ c μ) (hα : AnalyticAt ℂ α μ) (n m : ℕ) :
    AnalyticAt ℂ (fun μ => coef (c μ) (α μ) n m) μ := by
  simp only [coef, Polynomial.coeff_sub, Polynomial.coeff_C, Nat.succ_ne_zero, ite_false, sub_zero]
  exact (Q_an hc hα n _).fun_sub analyticAt_const

lemma sum_coef {c α : ℂ} {n N : ℕ} (hα : (f c)^[n] α = α) (hN : 2 ^ n ≤ N) (u : ℂ) :
    (f c)^[n] (α + u) - α - u = u * ∑ m ∈ Finset.range N, coef c α n m * u ^ m :=
  by
  set P := Q c α n - Polynomial.X - Polynomial.C α with hP
  have h1 : P.eval u = (f c)^[n] (α + u) - α - u := by simp [hP, Q_eval]; ring
  have h0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp [hP, Q_eval, hα]
  have hd : P.natDegree < N + 1 :=
    by
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h3 : P.natDegree ≤ max (max (Q c α n).natDegree 1) 0 :=
      by
      refine
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le_max ((Polynomial.natDegree_sub_le _ _).trans ?_) (by simp))
      exact max_le_max le_rfl Polynomial.natDegree_X_le
    have h4 := Q_deg c α n
    have : max (max (Q c α n).natDegree 1) 0 ≤ 2 ^ n := by simp [h4, h2]
    omega
  rw [← h1, Polynomial.eval_eq_sum_range' hd, Finset.sum_range_succ', h0, zero_mul,
    add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by simp only [coef, ← hP]; ring

/-! ## The function `Θ` -/

/-- `Θ (ς, d) = ς^{-k} Φ (1 + ς^k, ς d)`, for coefficients `a m` with `a m 1 = 0` if `m < k` -/
noncomputable def Th (a : ℕ → ℂ → ℂ) (k N : ℕ) (p : ℂ × ℂ) : ℂ :=
  ∑ m ∈ Finset.range N, if m < k then dslope (a m) 1 (1 + p.1 ^ k) * p.1 ^ m * p.2 ^ m
    else a m (1 + p.1 ^ k) * p.1 ^ (m - k) * p.2 ^ m

lemma Th_mul {a : ℕ → ℂ → ℂ} {k : ℕ} (N : ℕ) (h0 : ∀ m < k, a m 1 = 0) (ς d : ℂ) :
    ς ^ k * Th a k N (ς, d) = ∑ m ∈ Finset.range N, a m (1 + ς ^ k) * (ς * d) ^ m := by
  rw [Th, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · have h1 := sub_smul_dslope (a m) 1 (1 + ς ^ k)
    rw [h0 m h, sub_zero, smul_eq_mul, add_sub_cancel_left] at h1
    rw [← h1, mul_pow]; ring
  · have h1 : ς ^ m = ς ^ k * ς ^ (m - k) := by rw [← pow_add]; congr 1; omega
    rw [mul_pow, h1]; ring

lemma Th_zero {a : ℕ → ℂ → ℂ} {k N : ℕ} (hk : 0 < k) (hN : k < N) (d : ℂ) :
    Th a k N (0, d) = deriv (a 0) 1 + a k 1 * d ^ k := by
  rw [Th, Finset.sum_eq_add_of_mem 0 k (by simp; omega) (by simpa using hN) hk.ne]
  · simp [hk, hk.ne']
  · rintro m - ⟨h1, h2⟩
    split_ifs with h
    · simp [h1]
    · have : m - k ≠ 0 := by omega
      simp [this]

lemma Th_an {a : ℕ → ℂ → ℂ} {k : ℕ} (hk : 0 < k) (N : ℕ) (ha : ∀ m, AnalyticAt ℂ (a m) 1)
    (d : ℂ) : AnalyticAt ℂ (Th a k N) (0, d) :=
  by
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => 1 + p.1 ^ k) (0, d) :=
    analyticAt_const.fun_add (analyticAt_fst.fun_pow k)
  have h2 : (fun p : ℂ × ℂ => 1 + p.1 ^ k) (0, d) = 1 := by simp [hk.ne']
  have h3 :
    ∀ g : ℂ → ℂ,
      AnalyticAt ℂ g 1 → AnalyticAt ℂ (fun p : ℂ × ℂ => g (1 + p.1 ^ k)) (0, d) :=
    fun g hg =>
    AnalyticAt.comp (x := ((0 : ℂ), d)) (g := g) (f := fun p : ℂ × ℂ => 1 + p.1 ^ k)
      (by
        have h2' : (1 : ℂ) + ((0 : ℂ), d).1 ^ k = 1 := h2
        rw [h2']; exact hg)
      h1
  refine Finset.analyticAt_fun_sum _ fun m _ => ?_
  split_ifs
  · refine ((h3 _ ?_).fun_mul (analyticAt_fst.fun_pow m)).fun_mul (analyticAt_snd.fun_pow m)
    obtain ⟨p, hp⟩ := ha m
    exact ⟨_, hp.dslope_fslope⟩
  · exact
      ((h3 _ (ha m)).fun_mul (analyticAt_fst.fun_pow _)).fun_mul (analyticAt_snd.fun_pow m)

/-! ## The cycle -/

lemma iter_cont (l : ℕ) : Continuous fun p : ℂ × ℂ => (f p.1)^[l] p.2 := by
  induction l with
  | zero => exact continuous_snd
  | succ l ih => simp only [Function.iterate_succ_apply', f]; exact (ih.pow 2).add continuous_fst

lemma iter_hasDerivAt (c z : ℂ) (l : ℕ) :
    HasDerivAt (f c)^[l] (∏ j ∈ Finset.range l, 2 * (f c)^[j] z) z := by
  induction l with
  | zero => simpa using hasDerivAt_id z
  | succ l ih =>
    have h1 := (ih.fun_pow 2).add_const c
    rw [Finset.prod_range_succ, Function.iterate_succ']
    have h2 :
      (∏ j ∈ Finset.range l, 2 * (f c)^[j] z) * (2 * (f c)^[l] z) =
        (2 : ℕ) * (f c)^[l] z ^ (2 - 1) * ∏ j ∈ Finset.range l, 2 * (f c)^[j] z :=
      by push_cast; ring
    rw [h2]; exact h1

/--
One satellite component near its root. `c = ψ_H`, `α i` the vertices, `w i` the points of `W` as
functions of
`s = log (μ - 1)`, `h = ν' n₋`, `n = k n₋`. -/
structure RootData (Λ : ℝ) where
  /-- The satellite denominator. -/
  k : ℕ
  /-- The period of the parent cycle. -/
  nm : ℕ
  /-- The inverse rotation numerator modulo the satellite denominator. -/
  ν' : ℕ
  /-- The parameter chart as a function of the multiplier. -/
  c : ℂ → ℂ
  /-- The labeled vertices in logarithmic coordinates near the root. -/
  α : ℤ → ℂ → ℂ
  /-- The parent multiplier at the root. -/
  ξ : ℂ
  /-- The labeled satellite orbit in logarithmic coordinates near the root. -/
  w : ℤ → ℂ → ℂ
  two_le : 2 ≤ k
  nm_pos : 0 < nm
  /-- `ξ = e(ν/k)`, `ν ν' = 1` mod `k` -/
  prim : IsPrimitiveRoot ξ k
  hν : ξ ^ ν' = exp (2 * π * I / k)
  /-- the chart `ψ_H` is holomorphic at `1`: [Jas26b, Theorem 2.1], NEW -/
  c_an : AnalyticAt ℂ c 1
  /--
  the vertices continue holomorphically (they are repelling or have multiplier `ξ ≠ 1` for the
  period `n₋`)
  -/
  α_an : ∀ i, AnalyticAt ℂ (α i) 1
  α_per : ∀ i, α (i + nm) = α i
  α_dyn : ∀ i, ∀ᶠ μ in 𝓝 1, f (c μ) (α i μ) = α (i + 1) μ
  α_inj : ∀ i j, α j 1 = α i 1 → (nm : ℤ) ∣ j - i
  /-- the multiplier of the vertices at the root is `ξ` -/
  α_mult : ∀ i, 1 + coef (c 1) (α i 1) nm 0 = ξ
  /--
  `μ₋^k - 1` has derivative `-1/k` at the root: [Jas26b, (2.2)] (Guckenheimer-McGehee), ACCEPTED
  -/
  dmult : ∀ i, deriv (fun μ => coef (c μ) (α i μ) (k * nm) 0) 1 = -1 / k
  /--
  at the root `F - id` vanishes at a vertex to the order `k + 1`: Milnor 1990, 7.6 and 7.10,
  ACCEPTED
  -/
  flat : ∀ i, ∀ m < k, coef (c 1) (α i 1) (k * nm) m = 0
  nonflat : ∀ i, coef (c 1) (α i 1) (k * nm) k ≠ 0
  /--
  the vertices are the only parabolic cycle at the root: Milnor 1990, 10.4 (a polynomial of degree
  `d` has at most `d - 1`
    attracting or parabolic cycles), ACCEPTED -/
  only : ∀ z, (f (c 1))^[k * nm] z = z → HasDerivAt (f (c 1))^[k * nm] 1 z → ∃ i, z = α i 1
  /-- the cycle `W`, continued: [Jas26b, Lemma 4.1(c)] -/
  w_per : ∀ i, w (i + (k * nm : ℕ)) = w i
  w_diff : ∀ i, ∀ s : ℂ, s.re < Λ → DifferentiableAt ℂ (w i) s
  dyn : ∀ i, ∀ s : ℂ, s.re < Λ → f (c (1 + exp s)) (w i s) = w (i + 1) s
  mult :
    ∀ i, ∀ s : ℂ, s.re < Λ → HasDerivAt (f (c (1 + exp s)))^[k * nm] (1 + exp s) (w i s)
  ne : ∀ i j, ∀ s : ℂ, s.re < Λ → ¬((k * nm : ℕ) : ℤ) ∣ j - i → w j s ≠ w i s
  /-- `W` depends on `μ` only, as a set -/
  set : ∀ i, ∀ s : ℂ, s.re < Λ → ∃ j, w i (s + 2 * π * I) = w j s

lemma per_mul {F : ℤ → ℂ → ℂ} {n : ℕ} (h : ∀ i, F (i + n) = F i) (i m : ℤ) :
    F (i + m * n) = F i := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [← ih, ← h (i + m * n)]; ring_nf
  | pred m ih => rw [← ih, ← h (i + (-(m : ℤ) - 1) * n)]; ring_nf

lemma per_congr {F : ℤ → ℂ → ℂ} {n : ℕ} (h : ∀ i, F (i + n) = F i) {i j : ℤ}
    (hij : (n : ℤ) ∣ j - i) : F j = F i :=
  by
  obtain ⟨m, hm⟩ := hij
  rw [show j = i + m * n by rw [mul_comm]; omega, per_mul h]

lemma exp_left : Tendsto (fun s : ℂ => exp s) left (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [norm_exp]
  exact Real.tendsto_exp_atBot.comp tendsto_comap

lemma one_exp_left : Tendsto (fun s : ℂ => 1 + exp s) left (𝓝 1) := by
  simpa using exp_left.const_add 1

lemma limit_fix {U : Ultrafilter ℂ} {C W : ℂ → ℂ} {c z : ℂ} {n : ℕ}
    (hU : (U : Filter ℂ) ≤ left) (hC : Tendsto C U (𝓝 c)) (hW : Tendsto W U (𝓝 z))
    (h1 : ∀ᶠ s in (U : Filter ℂ), (f (C s))^[n] (W s) = W s)
    (h2 : ∀ᶠ s in (U : Filter ℂ), HasDerivAt (f (C s))^[n] (1 + exp s) (W s)) :
    (f c)^[n] z = z ∧ HasDerivAt (f c)^[n] 1 z :=
  by
  have h3 : ∀ l : ℕ, Tendsto (fun s => (f (C s))^[l] (W s)) U (𝓝 ((f c)^[l] z)) := fun l =>
    ((iter_cont l).tendsto (c, z)).comp (hC.prodMk_nhds hW)
  refine ⟨tendsto_nhds_unique (h3 n) (hW.congr' (h1.mono fun s hs => hs.symm)), ?_⟩
  have h4 :
    Tendsto (fun s => ∏ j ∈ Finset.range n, 2 * (f (C s))^[j] (W s)) U
      (𝓝 (∏ j ∈ Finset.range n, 2 * (f c)^[j] z)) :=
    tendsto_finsetProd _ fun j _ => (h3 j).const_mul 2
  have h5 : ∏ j ∈ Finset.range n, 2 * (f c)^[j] z = 1 :=
    by
    refine tendsto_nhds_unique h4 ((one_exp_left.mono_left hU).congr' ?_)
    exact h2.mono fun s hs => hs.unique (iter_hasDerivAt _ _ _)
  have h6 := iter_hasDerivAt c z n
  rwa [h5] at h6

namespace RootData
variable {Λ : ℝ} (D : RootData Λ)

lemma nm_dvd {i j : ℤ} (h : ((D.k * D.nm : ℕ) : ℤ) ∣ j - i) : (D.nm : ℤ) ∣ j - i :=
  (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans h

lemma n_pos : 0 < D.k * D.nm := Nat.mul_pos (by have := D.two_le; omega) D.nm_pos

variable {D} {s : ℂ}

lemma iter_w (hs : s.re < Λ) (i : ℤ) (l : ℕ) :
    (f (D.c (1 + exp s)))^[l] (D.w i s) = D.w (i + l) s := by
  induction l with
  | zero => simp
  | succ l ih => rw [Function.iterate_succ_apply', ih, D.dyn _ s hs]; push_cast; ring_nf

lemma iter_α (i : ℤ) (l : ℕ) : ∀ᶠ μ in 𝓝 1, (f (D.c μ))^[l] (D.α i μ) = D.α (i + l) μ := by
  induction l with
  | zero => simp
  | succ l ih =>
    filter_upwards [ih, D.α_dyn (i + l)] with μ h1 h2
    rw [Function.iterate_succ_apply', h1, h2]; push_cast; ring_nf

lemma c_left : Tendsto (fun s => D.c (1 + exp s)) left (𝓝 (D.c 1)) :=
  D.c_an.continuousAt.tendsto.comp one_exp_left

/-- a periodic point lies in `|z| ≤ 2 + |c|` -/
lemma w_bound (hs : s.re < Λ) (i : ℤ) : ‖D.w i s‖ ≤ 2 + ‖D.c (1 + exp s)‖ := by
  by_contra! hc
  have h1 : ∀ l : ℕ, ‖D.w i s‖ + l ≤ ‖D.w (i + l) s‖ := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      have h2 := D.dyn (i + l) s hs
      have h3 : ‖D.w (i + l) s‖ ^ 2 ≤ ‖D.w (i + l + 1) s‖ + ‖D.c (1 + exp s)‖ := by
        rw [← norm_pow, ← h2, f]
        have := norm_sub_le (D.w (i + l) s ^ 2 + D.c (1 + exp s)) (D.c (1 + exp s))
        rwa [add_sub_cancel_right] at this
      have h4 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have h5 := norm_nonneg (D.c (1 + exp s))
      push_cast
      rw [← add_assoc i]
      nlinarith
  have h2 := h1 (D.k * D.nm)
  rw [D.w_per] at h2
  have h3 : (0 : ℝ) < (D.k * D.nm : ℕ) := by exact_mod_cast D.n_pos
  linarith

/-- the labels of the vertices agree with those of `W` -/
def Lab (D : RootData Λ) : Prop := ∀ i, Tendsto (D.w i) left (𝓝 (D.α i 1))

lemma vert_fin (D : RootData Λ) : (range fun i : ℤ => D.α i 1).Finite := by
  refine ((finite_Ico (0 : ℤ) D.nm).image fun i => D.α i 1).subset ?_
  rintro _ ⟨i, rfl⟩
  have h0 : (0 : ℤ) < D.nm := by exact_mod_cast D.nm_pos
  refine ⟨i % D.nm, ⟨Int.emod_nonneg _ h0.ne', Int.emod_lt_of_pos _ h0⟩, ?_⟩
  have h1 : (D.nm : ℤ) ∣ i % D.nm - i :=
    ⟨-(i / D.nm), by have := Int.emod_add_mul_ediv i D.nm; linear_combination this⟩
  exact congrFun (per_congr D.α_per h1) 1

lemma limit_point (D : RootData Λ) (U : Ultrafilter ℂ) (z : ℂ) (hU : (U : Filter ℂ) ≤ left)
    (hz : Tendsto (D.w 0) U (𝓝 z)) : z ∈ range fun i : ℤ => D.α i 1 := by
  have h3 : ∀ᶠ s in (U : Filter ℂ), s.re < Λ := hU (left_lt Λ)
  obtain ⟨e1, e2⟩ := limit_fix (n := D.k * D.nm) hU ((c_left (D := D)).mono_left hU) hz
    (h3.mono fun s hs => by rw [iter_w hs, D.w_per]) (h3.mono fun s hs => D.mult 0 s hs)
  obtain ⟨i, hi⟩ := D.only z e1 e2
  exact ⟨i, hi.symm⟩

theorem exists_shift (D : RootData Λ) :
    ∃ i₀ : ℤ, ∀ i, Tendsto (D.w i) left (𝓝 (D.α (i + i₀) 1)) :=
  by
  have hbd : ∀ᶠ s in left, ‖D.w 0 s‖ ≤ 2 + (‖D.c 1‖ + 1) :=
    by
    filter_upwards [left_lt Λ,
      ((c_left (D := D)).norm).eventually (gt_mem_nhds (lt_add_one _))] with s h1 h2
    linarith [w_bound (D := D) h1 0]
  obtain ⟨_, ⟨i₀, rfl⟩, h0⟩ :=
    exists_limit (g := D.w 0) (Λ := Λ) (fun s hs => (D.w_diff 0 s hs).continuousAt) hbd
      D.vert_fin D.limit_point
  have h1 : ∀ l : ℕ, Tendsto (D.w l) left (𝓝 (D.α (l + i₀) 1)) :=
    by
    intro l
    induction l with
    | zero => simpa using h0
    | succ l ih =>
      have h2 := (D.α_dyn (l + i₀)).self_of_nhds
      have h3 :
        Tendsto (fun s => D.w l s ^ 2 + D.c (1 + exp s)) left
          (𝓝 (D.α (l + i₀) 1 ^ 2 + D.c 1)) :=
        (ih.pow 2).add (c_left (D := D))
      rw [show ((l + 1 : ℕ) : ℤ) + i₀ = l + i₀ + 1 by push_cast; ring, ← h2]
      refine h3.congr' ?_
      filter_upwards [left_lt Λ] with s hs
      rw [show ((l + 1 : ℕ) : ℤ) = l + 1 by push_cast; ring, ← D.dyn _ s hs, f]
  refine ⟨i₀, fun i => ?_⟩
  have h0 : (0 : ℤ) < (D.k * D.nm : ℕ) := by exact_mod_cast D.n_pos
  have h2 : ((D.k * D.nm : ℕ) : ℤ) ∣ i - (i % (D.k * D.nm : ℕ)).toNat :=
    by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')]
    exact ⟨i / (D.k * D.nm : ℕ), by
      have := Int.emod_add_mul_ediv i (D.k * D.nm : ℕ)
      linear_combination -this⟩
  rw [per_congr D.w_per h2,
    per_congr D.α_per (i := (i % (D.k * D.nm : ℕ)).toNat + i₀) (j := i + i₀)
      (by have := D.nm_dvd h2; rwa [add_sub_add_right_eq_sub])]
  exact h1 _

/-- `d_i = (w_i - α_i) / ς` -/
noncomputable def d (D : RootData Λ) (i : ℤ) (s : ℂ) : ℂ :=
  (D.w i s - D.α i (1 + exp s)) * exp (-(s / D.k))

lemma d_spec (i : ℤ) (s : ℂ) : D.w i s - D.α i (1 + exp s) = exp (s / D.k) * D.d i s := by
  rw [d, mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]

lemma ς_pow (D : RootData Λ) (s : ℂ) : exp (s / D.k) ^ D.k = exp s := by
  have : (D.k : ℂ) ≠ 0 := by have := D.two_le; exact_mod_cast (by omega : D.k ≠ 0)
  rw [← exp_natCast_mul, mul_div_cancel₀ _ this]

lemma α_left (i : ℤ) : Tendsto (fun s => D.α i (1 + exp s)) left (𝓝 (D.α i 1)) :=
  (D.α_an i).continuousAt.tendsto.comp one_exp_left

lemma u_left (hD : D.Lab) (i : ℤ) : Tendsto (fun s => D.w i s - D.α i (1 + exp s)) left (𝓝 0) := by
  simpa using (hD i).sub (α_left (D := D) i)

/-- the coefficients of the return at the vertex `i` -/
noncomputable def a (D : RootData Λ) (i : ℤ) (m : ℕ) (μ : ℂ) : ℂ :=
  coef (D.c μ) (D.α i μ) (D.k * D.nm) m

lemma a_an (i : ℤ) (m : ℕ) : AnalyticAt ℂ (D.a i m) 1 := coef_an D.c_an (D.α_an i) _ _

/-- the number of terms -/
def N (D : RootData Λ) : ℕ := 2 ^ (D.k * D.nm) + D.k + 1

/-- the return in the variable `ς` -/
lemma ret_eq (i : ℤ) : ∀ᶠ s in left, ∀ y : ℂ, (f (D.c (1 + exp s)))^[D.k * D.nm]
    (D.α i (1 + exp s) + exp (s / D.k) * y) - (D.α i (1 + exp s) + exp (s / D.k) * y) =
      exp (s / D.k) * y * (exp s * Th (D.a i) D.k D.N (exp (s / D.k), y)) := by
  filter_upwards [one_exp_left.eventually (D.iter_α i (D.k * D.nm))] with s hs y
  rw [per_congr D.α_per (i := i) (j := i + (D.k * D.nm : ℕ)) (by simp)] at hs
  rw [← sub_sub, sum_coef hs (show 2 ^ (D.k * D.nm) ≤ D.N by unfold N; omega), ← D.ς_pow s,
    Th_mul D.N (fun m hm => D.flat i m hm)]
  rfl

lemma ne_vertex (hs : s.re < Λ) (i : ℤ)
    (h : (f (D.c (1 + exp s)))^[D.nm] (D.α i (1 + exp s)) = D.α i (1 + exp s)) :
    D.w i s ≠ D.α i (1 + exp s) := by
  intro h1
  rw [← h1, iter_w hs] at h
  refine D.ne i (i + D.nm) s hs ?_ h
  rw [add_sub_cancel_left, Int.natCast_dvd_natCast]
  intro h2
  have := Nat.le_of_dvd D.nm_pos h2
  have h3 := D.two_le
  have h4 := D.nm_pos
  nlinarith

/-- the leading coefficients -/
theorem exists_ω (hD : D.Lab) (i : ℤ) : ∃ ω : ℂ, D.a i D.k 1 * ω ^ D.k = 1 / D.k ∧ Tendsto (D.d i)
    left (𝓝 ω) := by
  have hk0 : 0 < D.k := by have := D.two_le; omega
  have hkC : (D.k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hβ : D.a i D.k 1 ≠ 0 := D.nonflat i
  set u := fun s => D.w i s - D.α i (1 + exp s) with hu
  have hu0 : Tendsto u left (𝓝 0) := u_left hD i
  have hkN : D.k < D.N := by
    have : 0 < 2 ^ (D.k * D.nm) := by positivity
    unfold N; omega
  -- the two parts of `Θ`
  set G := fun s => ∑ m ∈ Finset.range D.N, if m < D.k then (0 : ℂ) else D.a i m (1 + exp s)
      * u s ^ (m - D.k)
  set H := fun s => ∑ m ∈ Finset.range D.N, if m < D.k then dslope (D.a i m) 1 (1 + exp s)
      * u s ^ m else (0 : ℂ)
  have hG : Tendsto G left (𝓝 (D.a i D.k 1)) := by
    have h1 : D.a i D.k 1 = ∑ m ∈ Finset.range D.N, if m < D.k then (0 : ℂ) else D.a i m 1 * 0 ^
        (m - D.k) := by
      rw [Finset.sum_eq_single D.k]
      · simp
      · intro m _ hm
        split_ifs with h
        · rfl
        · rw [zero_pow (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.2 hkN) h
    rw [h1]
    refine tendsto_finsetSum _ fun m _ => ?_
    split_ifs
    · exact tendsto_const_nhds
    · exact ((D.a_an i m).continuousAt.tendsto.comp one_exp_left).mul (hu0.pow _)
  have hH : Tendsto H left (𝓝 (-1 / D.k)) := by
    have h1 : (-1 / D.k : ℂ) = ∑ m ∈ Finset.range D.N, if m < D.k then dslope (D.a i m)
        1 1 * 0 ^ m else (0 : ℂ) := by
      rw [Finset.sum_eq_single 0]
      · simp only [hk0, ite_true, pow_zero, mul_one, dslope_same]; exact (D.dmult i).symm
      · intro m _ hm
        split_ifs with h
        · rw [zero_pow hm, mul_zero]
        · rfl
      · intro h; exact absurd (Finset.mem_range.2 (hk0.trans hkN)) h
    rw [h1]
    refine tendsto_finsetSum _ fun m _ => ?_
    split_ifs
    · refine Tendsto.mul (ContinuousAt.tendsto (f := dslope (D.a i m) 1) ?_ |>.comp one_exp_left)
        (hu0.pow _)
      exact continuousAt_dslope_same.2 (D.a_an i m).differentiableAt
    · exact tendsto_const_nhds
  have hpow : Tendsto (fun s => D.d i s ^ D.k) left (𝓝 (1 / D.k / D.a i D.k 1)) := by
    have h1 : Tendsto (fun s => -H s / G s) left (𝓝 (1 / D.k / D.a i D.k 1)) := by
      have := hH.neg.div hG hβ
      rwa [show -(-1 / D.k : ℂ) = 1 / D.k by ring] at this
    refine h1.congr' ?_
    filter_upwards [left_lt Λ, ret_eq i, one_exp_left.eventually (D.iter_α i D.nm),
        hG.eventually_ne hβ] with s hs h2 h3 h4
    rw [per_congr D.α_per (i := i) (j := i + D.nm) (by simp)] at h3
    have h5 := h2 (D.d i s)
    rw [← d_spec, add_sub_cancel, iter_w hs, D.w_per, sub_self] at h5
    have h6 : exp s * Th (D.a i) D.k D.N (exp (s / D.k), D.d i s) = 0 :=
      (mul_eq_zero.1 h5.symm).resolve_left (sub_ne_zero.2 (ne_vertex hs i h3))
    have h7 : D.d i s ^ D.k * G s + H s = 0 := by
      have h8 : Th (D.a i) D.k D.N (exp (s / D.k), D.d i s) = 0 := (mul_eq_zero.1 h6).resolve_left
          (exp_ne_zero _)
      rw [← h8, Th, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hu, D.ς_pow, d_spec]
      split_ifs with h
      · rw [mul_pow]; ring
      · have h9 : D.d i s ^ m = D.d i s ^ D.k * D.d i s ^ (m - D.k) :=
          by rw [← pow_add]; congr 1; omega
        rw [mul_pow, h9]; ring
    rw [div_eq_iff h4]; linear_combination -h7
  have hS : {z : ℂ | z ^ D.k = 1 / D.k / D.a i D.k 1}.Finite := by
    refine (Polynomial.nthRoots D.k (1 / D.k / D.a i D.k 1)).toFinset.finite_toSet.subset fun z hz
        => ?_
    simpa [Polynomial.mem_nthRoots hk0] using hz
  -- continuity of `d` far to the left
  obtain ⟨T, hT⟩ := left_basis ((left_lt Λ).and (one_exp_left.eventually (D.α_an
      i).eventually_analyticAt))
  obtain ⟨ω, hω, h⟩ := exists_limit (g := D.d i) (Λ := T) (R := ‖1 / D.k / D.a i D.k 1‖ + 2)
      (fun s hs => by
      obtain ⟨h1, h2⟩ := hT s hs.le
      refine ((D.w_diff i s h1).continuousAt.sub ?_).mul (by fun_prop)
      exact ContinuousAt.comp (f := fun s : ℂ => 1 + exp s) (g := D.α i) h2.continuousAt (by
          fun_prop)) (by
      filter_upwards [hpow.norm.eventually (gt_mem_nhds (lt_add_one _))] with s hs
      rw [norm_pow] at hs
      rcases le_total ‖D.d i s‖ 1 with h1 | h1
      · linarith [norm_nonneg (1 / D.k / D.a i D.k 1)]
      · linarith [le_self_pow₀ h1 hk0.ne']) hS
      (fun U z hU hz => tendsto_nhds_unique (hz.pow _) (hpow.mono_left hU))
  refine ⟨ω, ?_, h⟩
  have h1 : ω ^ D.k = 1 / D.k / D.a i D.k 1 := hω
  rw [h1, mul_div_cancel₀ _ hβ]

/-- the leading coefficient `d_i(0)` -/
noncomputable def ω (D : RootData Λ) (hD : D.Lab) (i : ℤ) : ℂ := (exists_ω hD i).choose

lemma ω_spec (hD : D.Lab) (i : ℤ) : D.a i D.k 1 * D.ω hD i ^ D.k = 1 / D.k :=
  (exists_ω hD i).choose_spec.1

lemma d_left (hD : D.Lab) (i : ℤ) : Tendsto (D.d i) left (𝓝 (D.ω hD i)) :=
  (exists_ω hD i).choose_spec.2

lemma k_ne (D : RootData Λ) : (D.k : ℂ) ≠ 0 := by have := D.two_le; exact_mod_cast (by omega : D.k
    ≠ 0)

lemma ω_ne (hD : D.Lab) (i : ℤ) : D.ω hD i ≠ 0 := by
  intro h
  have h1 := ω_spec hD i
  rw [h, zero_pow (by have := D.two_le; omega), mul_zero] at h1
  exact one_div_ne_zero D.k_ne h1.symm

/-- `F₋` acts on the leading coefficients by `ξ` -/
lemma ω_nm (hD : D.Lab) (i : ℤ) : D.ω hD (i + D.nm) = D.ξ * D.ω hD i :=
  by
  set b := fun (m : ℕ) (μ : ℂ) => coef (D.c μ) (D.α i μ) D.nm m with hb
  have hban : ∀ m, AnalyticAt ℂ (b m) 1 := fun m => coef_an D.c_an (D.α_an i) _ _
  set u := fun s => D.w i s - D.α i (1 + exp s) with hu
  have h1 :
    Tendsto
      (fun s => D.d i s * (1 + ∑ m ∈ Finset.range (2 ^ D.nm), b m (1 + exp s) * u s ^ m))
      left (𝓝 (D.ω hD i * (1 + b 0 1))) :=
    by
    refine (d_left hD i).mul (tendsto_const_nhds.add ?_)
    have h2 : b 0 1 = ∑ m ∈ Finset.range (2 ^ D.nm), b m 1 * 0 ^ m :=
      by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm; rw [zero_pow hm, mul_zero]
      · intro h; exact absurd (Finset.mem_range.2 (by positivity)) h
    rw [h2]
    exact
      tendsto_finsetSum _ fun m _ =>
        ((hban m).continuousAt.tendsto.comp one_exp_left).mul ((u_left hD i).pow _)
  have h3 : 1 + b 0 1 = D.ξ := D.α_mult i
  rw [h3, mul_comm] at h1
  refine tendsto_nhds_unique ((d_left hD (i + D.nm)).congr' ?_) h1
  filter_upwards [left_lt Λ, one_exp_left.eventually (D.iter_α i D.nm)] with s hs h4
  rw [per_congr D.α_per (i := i) (j := i + D.nm) (by simp)] at h4
  have h5 := sum_coef h4 le_rfl (u s)
  simp only [hu, add_sub_cancel] at h5
  rw [iter_w hs] at h5
  rw [d, per_congr D.α_per (i := i) (j := i + D.nm) (by simp), d]
  simp only [hb, hu]
  linear_combination exp (-(s / D.k)) * h5

lemma ω_mul (hD : D.Lab) (i : ℤ) (r : ℕ) : D.ω hD (i + r * D.nm) = D.ξ ^ r * D.ω hD i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show i + ((r + 1 : ℕ) : ℤ) * D.nm = i + r * D.nm + D.nm by push_cast; ring, ω_nm,
      ih, pow_succ];
    ring

/-- the shift `h` -/
def h (D : RootData Λ) : ℕ := D.ν' * D.nm

/-- `d_{i+h}(0) = ζ_k d_i(0)`, Lemma 15.1(c) -/
lemma ω_h (hD : D.Lab) (i : ℤ) : D.ω hD (i + D.h) = exp (2 * π * I / D.k) * D.ω hD i := by
  rw [← D.hν, ← ω_mul, h]; push_cast; rfl

lemma d_congr {i j : ℤ} (hij : ((D.k * D.nm : ℕ) : ℤ) ∣ j - i) : D.d j = D.d i := by
  funext s; rw [d, d, per_congr D.w_per hij, per_congr D.α_per (D.nm_dvd hij)]

lemma ω_congr (hD : D.Lab) {i j : ℤ} (hij : ((D.k * D.nm : ℕ) : ℤ) ∣ j - i) : D.ω hD j = D.ω hD i :=
  tendsto_nhds_unique (d_left hD j) (by rw [d_congr hij]; exact d_left hD i)

/-- different points at one vertex have different leading coefficients -/
lemma ω_inj (hD : D.Lab) {i j : ℤ} (hij : (D.nm : ℤ) ∣ j - i) (he : D.ω hD j = D.ω hD i) :
    ((D.k * D.nm : ℕ) : ℤ) ∣ j - i := by
  obtain ⟨m, hm⟩ := hij
  have hk : (0 : ℤ) < D.k := by have := D.two_le; exact_mod_cast (by omega : 0 < D.k)
  set r := (m % D.k).toNat with hr
  have hr' : (r : ℤ) = m % D.k := Int.toNat_of_nonneg (Int.emod_nonneg _ hk.ne')
  have h2 := Int.emod_add_mul_ediv m D.k
  have h1 : ((D.k * D.nm : ℕ) : ℤ) ∣ j - (i + r * D.nm) :=
    ⟨m / D.k, by push_cast; rw [hr']; linear_combination hm - (D.nm : ℤ) * h2⟩
  rw [ω_congr hD h1, ω_mul] at he
  have h3 : D.ξ ^ r = 1 := mul_right_cancel₀ (ω_ne hD i) (by rw [he, one_mul])
  have h4 : r < D.k := by have := Int.emod_lt_of_pos m hk; omega
  have h5 : r = 0 := by
    by_contra h0
    exact D.prim.pow_ne_one_of_pos_of_lt h0 h4 h3
  rw [h5] at h1; simpa using h1

lemma turn_left : Tendsto (fun s : ℂ => s + 2 * π * I) left left := by
  refine tendsto_comap_iff.2 ?_
  have : (re ∘ fun s : ℂ => s + 2 * π * I) = re := by funext s; simp
  rw [this]; exact tendsto_comap

lemma exp_turn (s : ℂ) : exp (s + 2 * π * I) = exp s := by rw [exp_add, exp_two_pi_mul_I, mul_one]

/-- far to the left, one turn takes `w_i` to `w_{i+h}` -/
lemma turn_far (hD : D.Lab) (i : ℤ) :
    ∀ᶠ s in left, D.w i (s + 2 * π * I) = D.w (i + D.h) s :=
  by
  have key :
    ∀ j : ℤ,
      ¬((D.k * D.nm : ℕ) : ℤ) ∣ j - (i + D.h) →
        ∀ᶠ s in left, D.w i (s + 2 * π * I) ≠ D.w j s :=
    by
    intro j hj
    by_contra hc
    have hc' : ∃ᶠ s in left, D.w i (s + 2 * π * I) = D.w j s := by
      simpa only [not_eventually, not_not] using hc
    have hne : NeBot (left ⊓ 𝓟 {s | D.w i (s + 2 * π * I) = D.w j s}) :=
      frequently_mem_iff_neBot.1 hc'
    have hle : left ⊓ 𝓟 {s | D.w i (s + 2 * π * I) = D.w j s} ≤ left := inf_le_left
    have heq :
      ∀ᶠ s in left ⊓ 𝓟 {s | D.w i (s + 2 * π * I) = D.w j s},
        D.w i (s + 2 * π * I) = D.w j s :=
      inf_le_right (a := left) (mem_principal_self _)
    have h1 : D.α j 1 = D.α i 1 :=
      tendsto_nhds_unique ((hD j).mono_left hle)
        ((((hD i).comp turn_left).mono_left hle).congr' heq)
    have h2 := D.α_inj i j h1
    have h3 :
      Tendsto (fun s => D.d i (s + 2 * π * I) * exp (2 * π * I / D.k)) left
        (𝓝 (D.ω hD i * exp (2 * π * I / D.k))) :=
      ((d_left hD i).comp turn_left).mul_const _
    have h4 : D.ω hD j = D.ω hD (i + D.h) :=
      by
      rw [ω_h, mul_comm]
      refine
        tendsto_nhds_unique ((d_left hD j).mono_left hle) ((h3.mono_left hle).congr' ?_)
      filter_upwards [heq] with s hs
      rw [d, d, hs, exp_turn, per_congr D.α_per h2, mul_assoc, ← exp_add]
      congr 2; ring
    refine hj (ω_inj hD ?_ h4)
    have h5 : (D.nm : ℤ) ∣ D.h := ⟨D.ν', by rw [h]; push_cast; ring⟩
    have := dvd_sub h2 h5
    rwa [sub_sub] at this
  have hall :
    ∀ᶠ s in left,
      ∀ r ∈ Finset.range (D.k * D.nm),
        ¬((D.k * D.nm : ℕ) : ℤ) ∣ (r : ℤ) - (i + D.h) → D.w i (s + 2 * π * I) ≠ D.w r s :=
    by
    rw [Filter.eventually_all_finset]
    intro r _
    by_cases hr : ((D.k * D.nm : ℕ) : ℤ) ∣ (r : ℤ) - (i + D.h)
    · exact Eventually.of_forall fun s h => absurd hr h
    · filter_upwards [key r hr] with s hs _ using hs
  filter_upwards [hall, left_lt Λ] with s h1 h2
  obtain ⟨j, hj⟩ := D.set i s h2
  have h0 : (0 : ℤ) < (D.k * D.nm : ℕ) := by exact_mod_cast D.n_pos
  have h3 : ((D.k * D.nm : ℕ) : ℤ) ∣ j - (j % (D.k * D.nm : ℕ)).toNat :=
    by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')]
    exact ⟨j / (D.k * D.nm : ℕ), by
      have := Int.emod_add_mul_ediv j (D.k * D.nm : ℕ)
      linear_combination -this⟩
  rw [per_congr D.w_per h3] at hj
  by_contra h4
  refine h1 (j % (D.k * D.nm : ℕ)).toNat (Finset.mem_range.2 ?_) (fun h5 => h4 ?_) hj
  · have := Int.emod_lt_of_pos j h0; omega
  · rw [hj, per_congr D.w_per h5]

/-- **[Jas26b, Lemma 15.1(b)]** -/
theorem turn (hD : D.Lab) (i : ℤ) {s : ℂ} (hs : s.re < Λ) :
    D.w i (s + 2 * π * I) = D.w (i + D.h) s :=
  by
  have hop : IsOpen {s : ℂ | s.re < Λ} := isOpen_lt continuous_re continuous_const
  have h1 : DifferentiableOn ℂ (fun s => D.w i (s + 2 * π * I)) {s : ℂ | s.re < Λ} :=
    fun s hs =>
    (DifferentiableAt.comp (f := fun s : ℂ => s + 2 * π * I) s
        (D.w_diff i _ (by simpa using hs)) (by fun_prop)).differentiableWithinAt
  have h2 : DifferentiableOn ℂ (D.w (i + D.h)) {s : ℂ | s.re < Λ} := fun s hs =>
    (D.w_diff _ s hs).differentiableWithinAt
  obtain ⟨T, hT⟩ := left_basis ((turn_far hD i).and (left_lt Λ))
  have h3 : ((T - 1 : ℝ) : ℂ).re < T := by simp
  refine
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (h1.analyticOnNhd hop)
      (h2.analyticOnNhd hop) (convex_halfSpace_re_lt Λ).isPreconnected (z₀ :=
      ((T - 1 : ℝ) : ℂ)) (hT _ h3.le).2 ?_ hs
  filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h3] with s hs using
    (hT s (le_of_lt hs)).1

lemma δ_eq (i : ℤ) (s : ℂ) :
    D.w (i + D.h) s - D.w i s = exp (s / D.k) * (D.d (i + D.h) s - D.d i s) :=
  by
  have h1 : D.α (i + D.h) = D.α i := per_congr D.α_per (by simp [h])
  rw [mul_sub, ← d_spec, ← d_spec, h1]; ring

lemma zeta_ne (D : RootData Λ) : exp (2 * π * I / D.k) - 1 ≠ 0 :=
  by
  rw [← D.hν, sub_ne_zero]
  intro h1
  have h2 :=
    (Complex.isPrimitiveRoot_exp D.k (by have := D.two_le; omega)).pow_ne_one_of_pos_of_lt
      one_ne_zero (by have := D.two_le; omega)
  rw [pow_one, ← D.hν] at h2; exact h2 h1

/-- **[Jas26b, Lemma 15.1(d)]** in the form of the field `root` of `Cyc` -/
theorem root (hD : D.Lab) (i : ℤ) (x : ℂ) :
    Tendsto
      (fun s =>
        (((f (D.c (1 + exp s)))^[D.k * D.nm] (D.w i s + (D.w (i + D.h) s - D.w i s) * x) -
                D.w i s) /
              (D.w (i + D.h) s - D.w i s) -
            x) /
          exp s)
      left (𝓝 (Pk D.k x)) :=
  by
  have hk0 : 0 < D.k := by have := D.two_le; omega
  have hkN : D.k < D.N :=
    by
    have : 0 < 2 ^ (D.k * D.nm) := by positivity
    unfold N; omega
  set ζ := exp (2 * π * I / D.k) with hζ
  set y := fun s => D.d i s + (D.d (i + D.h) s - D.d i s) * x with hy
  have hy0 : Tendsto y left (𝓝 (D.ω hD i * (1 + (ζ - 1) * x))) :=
    by
    have := (d_left hD i).add (((d_left hD (i + D.h)).sub (d_left hD i)).mul_const x)
    rw [ω_h hD] at this
    convert this using 2; ring
  have hς : Tendsto (fun s : ℂ => exp (s / D.k)) left (𝓝 0) :=
    by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_exp]
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 : (fun s : ℂ => (s / D.k).re) = fun s : ℂ => s.re / D.k := by
      funext s; rw [← ofReal_natCast, div_ofReal_re]
    rw [h1]
    exact tendsto_comap.atBot_div_const (by exact_mod_cast hk0)
  have hTh :=
    ((Th_an hk0 D.N (fun m => a_an (D := D) i m)
            (D.ω hD i * (1 + (ζ - 1) * x))).continuousAt.tendsto).comp
      (hς.prodMk_nhds hy0)
  rw [Th_zero hk0 hkN] at hTh
  have hδ : Tendsto (fun s => D.d (i + D.h) s - D.d i s) left (𝓝 ((ζ - 1) * D.ω hD i)) :=
    by
    have := (d_left hD (i + D.h)).sub (d_left hD i)
    rw [ω_h hD] at this
    convert this using 2; ring
  have hne : (ζ - 1) * D.ω hD i ≠ 0 := mul_ne_zero D.zeta_ne (ω_ne hD i)
  have hlim := (hy0.mul hTh).div hδ hne
  have hval :
    D.ω hD i * (1 + (ζ - 1) * x) *
          (deriv (D.a i 0) 1 + D.a i D.k 1 * (D.ω hD i * (1 + (ζ - 1) * x)) ^ D.k) /
        ((ζ - 1) * D.ω hD i) =
      Pk D.k x :=
    by
    have h1 : deriv (D.a i 0) 1 = -1 / D.k := D.dmult i
    have h2 :
      D.a i D.k 1 * (D.ω hD i * (1 + (ζ - 1) * x)) ^ D.k =
        1 / D.k * (1 + (ζ - 1) * x) ^ D.k :=
      by rw [mul_pow, ← mul_assoc, ω_spec]
    have h3 := D.k_ne
    have h4 := D.zeta_ne
    have h5 := ω_ne hD i
    rw [h1, h2, Pk, ← hζ, pow_succ]
    rw [← hζ] at h4
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [ret_eq (D := D) i, hδ.eventually_ne hne] with s h1 h2
  have h3 := h1 (y s)
  have h4 :
    D.α i (1 + exp s) + exp (s / D.k) * y s = D.w i s + (D.w (i + D.h) s - D.w i s) * x :=
    by rw [δ_eq, hy]; simp only []; linear_combination -(d_spec (D := D) i s)
  rw [h4] at h3
  have h5 := exp_ne_zero (s / D.k)
  have h6 := exp_ne_zero s
  have h7 : D.w (i + D.h) s - D.w i s ≠ 0 := by rw [δ_eq]; exact mul_ne_zero h5 h2
  simp only [Pi.div_apply, Function.comp_apply]
  rw [div_sub' h7, show ∀ F w δ : ℂ, F - w - δ * x = F - (w + δ * x) by intros; ring, h3,
    δ_eq]
  field_simp

/-- **[Jas26b, Lemma 15.1(c)]** in the form used in Proposition 15.3 -/
theorem ratio_limit (hD : D.Lab) (i j : ℤ) (hij : ¬((D.k * D.nm : ℕ) : ℤ) ∣ j - i) :
    ∃ l, Tendsto (fun s => (D.w (i + D.h) s - D.w i s) / (D.w j s - D.w i s)) left (𝓝 l) :=
  by
  by_cases h1 : (D.nm : ℤ) ∣ j - i
  · have h2 : D.ω hD j - D.ω hD i ≠ 0 := sub_ne_zero.2 fun h => hij (ω_inj hD h1 h)
    refine
      ⟨_,
        (((d_left hD (i + D.h)).sub (d_left hD i)).div ((d_left hD j).sub (d_left hD i))
              h2).congr
          fun s => ?_⟩
    have h3 : D.w j s - D.w i s = exp (s / D.k) * (D.d j s - D.d i s) := by
      rw [mul_sub, ← d_spec, ← d_spec, per_congr D.α_per h1]; ring
    rw [δ_eq, h3, mul_div_mul_left _ _ (exp_ne_zero _)]; rfl
  · have h2 : D.α j 1 - D.α i 1 ≠ 0 := sub_ne_zero.2 fun h => h1 (D.α_inj i j h)
    exact ⟨_, ((hD (i + D.h)).sub (hD i)).div ((hD j).sub (hD i)) h2⟩

/--
**The setting of Section 15 for an actual component.** `near` is Proposition 15.3
(`MLC/NearRatio.lean`, from Lemma 15.2),
`free` is Corollary 4.2(b), `hc` is the chart theorem. All other fields of `Cyc` are proved.
-/
noncomputable def toCyc {C : ℝ} (D : RootData Λ) (hD : D.Lab)
    (hc : ∀ s : ℂ, s.re < Λ → DifferentiableAt ℂ D.c (1 + exp s))
    (near :
      ∀ i j,
        ∀ s : ℂ,
          s.re < Λ →
            ¬((D.k * D.nm : ℕ) : ℤ) ∣ j - i →
              ‖D.w (i + D.h) s - D.w i s‖ ≤ C * ‖D.w j s - D.w i s‖)
    (free :
      ∀ M : ℕ,
        ∀ s : ℂ,
          s.re < Λ - Real.log (M + 3) →
            ∀ l ≤ (M + 1) * (D.k * D.nm), ∀ i, (f (D.c (1 + exp s)))^[l] 0 ≠ D.w i s) :
    Cyc C Λ where
  n := D.k * D.nm
  k := D.k
  h := D.h
  c := fun s => D.c (1 + exp s)
  w := D.w
  n_pos := D.n_pos
  two_le := D.two_le
  kh := ⟨D.ν', by rw [h]; push_cast; ring⟩
  ord := fun r hr0 hrk hd =>
    by
    have h1 : D.k ∣ r * D.ν' :=
      by
      have h2 : D.k * D.nm ∣ (r * D.ν') * D.nm := by
        rw [mul_assoc]
        rw [h] at hd
        exact_mod_cast hd
      exact Nat.dvd_of_mul_dvd_mul_right D.nm_pos h2
    have h3 : exp (2 * π * I / D.k) ^ r = 1 := by
      rw [← D.hν, ← pow_mul, mul_comm]; exact (D.prim.pow_eq_one_iff_dvd _).2 h1
    exact
      (Complex.isPrimitiveRoot_exp D.k (by omega)).pow_ne_one_of_pos_of_lt (by omega) hrk h3
  per := D.w_per
  c_diff := fun s hs =>
    DifferentiableAt.comp (f := fun s : ℂ => 1 + exp s) (g := D.c) s (hc s hs) (by fun_prop)
  c_turn := fun s _ => by simp only [exp_turn]
  w_diff := D.w_diff
  w_turn := fun i s hs => turn hD i hs
  dyn := D.dyn
  mult := D.mult
  ne := D.ne
  near := near
  free := free
  root := root hD

end RootData

end MLC.Near
