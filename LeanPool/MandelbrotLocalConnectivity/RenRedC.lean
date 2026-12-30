/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RenRedB
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # Every pair of periodic parameter rays with a common landing point bounds a wake

[Mil00b, Section 5]: a count. The polynomial `f_c^n(0)` in `c` has `2^(n-1)` simple zeros
(Gleason), so there are `2^(n-1) - 1` centers `≠ 0` of period dividing `n`. Each is the center of
a word `u`; the root `T.root u` is parabolic, and the two parameter rays of its critical
value sector land there. The roots are distinct, so these are `2^n - 2` different angles in `(0,
1)`, fixed by multiplication by `2^n` modulo `1`. There are no other such angles. Hence
`rootConv`: a pair of periodic parameter rays landing at one point is the pair of the
critical value sector of the parabolic orbit at this point ([Mil00b, Theorem 1.5, Corollaries 5.4,
5.5]); it need not be assumed. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot MLC.ParamFacts
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.FinOrb (IsCycle)

/-! ## Gleason's lemma -/

/-- `f_c^n(0)` as a polynomial in `c` over `ℤ` -/
def Zz : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 => Zz n ^ 2 + Polynomial.X

lemma Zz_eval (n : ℕ) (c : ℂ) : Polynomial.aeval c (Zz n) = (f c)^[n] 0 := by
  induction n with
  | zero => simp [Zz]
  | succ n ih =>
    rw [Zz, map_add, map_pow, ih, Polynomial.aeval_X, Function.iterate_succ_apply']; rfl

lemma Zz_deg (n : ℕ) : (Zz (n + 1)).Monic ∧ (Zz (n + 1)).natDegree = 2 ^ n := by
  induction n with
  | zero => simp [Zz, Polynomial.monic_X]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : (Zz (n + 1) ^ 2).Monic := h1.pow 2
    have h4 : (Zz (n + 1) ^ 2).natDegree = 2 ^ (n + 1) := by
      rw [h1.natDegree_pow, h2, pow_succ, mul_comm]
    have h5 : (Polynomial.X : Polynomial ℤ).degree < (Zz (n + 1) ^ 2).degree :=
      by
      rw [Polynomial.degree_eq_natDegree h3.ne_zero, h4, Polynomial.degree_X]
      exact_mod_cast Nat.one_lt_two_pow (Nat.succ_ne_zero n)
    refine ⟨h3.add_of_left h5, ?_⟩
    rw [Zz, Polynomial.natDegree_add_eq_left_of_degree_lt h5, h4]

lemma half_not_integral : ¬ IsIntegral ℤ (-(1 / 2) : ℂ) := fun h => by
  have h1 : IsIntegral ℤ (-(1 / 2) : ℚ) := by
    have h0 : IsIntegral ℤ (algebraMap ℚ ℂ (-(1 / 2))) := by simpa using h
    exact isIntegral_algebraMap_iff.1 h0
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  have h2 : (m : ℚ) = -(1 / 2) := by simpa using hm
  have h3 : ((2 * m + 1 : ℤ) : ℚ) = 0 := by push_cast; linarith
  have h4 : 2 * m + 1 = 0 := by exact_mod_cast h3
  omega

/-- **Gleason**: `c ↦ f_c^n(0)` has `2^(n-1)` different zeros. -/
theorem centers_ncard (n : ℕ) :
    {c : ℂ | (f c)^[n + 1] 0 = 0}.Finite ∧ {c : ℂ | (f c)^[n + 1] 0 = 0}.ncard = 2 ^ n := by
  classical
  obtain ⟨h1, h2⟩ := Zz_deg n
  set S : Polynomial ℂ := (Zz (n + 1)).map (algebraMap ℤ ℂ) with hS
  have hS0 : S ≠ 0 := (h1.map _).ne_zero
  have hSd : S.natDegree = 2 ^ n := by rw [hS, h1.natDegree_map, h2]
  have hr : ∀ c, S.IsRoot c ↔ (f c)^[n + 1] 0 = 0 := fun c => by
    rw [Polynomial.IsRoot.def, hS, Polynomial.eval_map_algebraMap, Zz_eval]
  have hnd : S.roots.Nodup :=
    by
    rw [Multiset.nodup_iff_count_le_one]
    intro c
    rw [Polynomial.count_roots]
    by_contra! h3
    obtain ⟨h4, h5⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hS0).1 h3
    have hc : IsIntegral ℤ c :=
      ⟨Zz (n + 1), h1, by rw [← Polynomial.aeval_def, Zz_eval]; exact (hr c).1 h4⟩
    have h6 : Polynomial.aeval c (Polynomial.derivative (Zz (n + 1))) = 0 := by
      rw [← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map]; exact h5
    have h7 :
      Polynomial.derivative (Zz (n + 1)) = 2 * (Zz n * Polynomial.derivative (Zz n)) + 1 :=
      by
      rw [Zz, Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_sq];
      simp; ring
    rw [h7, map_add, map_mul, map_one, map_ofNat] at h6
    have h8 : Polynomial.aeval c (Zz n * Polynomial.derivative (Zz n)) = -(1 / 2) := by
      linear_combination (1 / 2 : ℂ) * h6
    have h9 : IsIntegral ℤ (Polynomial.aeval c (Zz n * Polynomial.derivative (Zz n))) :=
      by
      rw [Polynomial.aeval_eq_sum_range]
      exact IsIntegral.sum _ fun i _ => (hc.pow i).smul _
    rw [h8] at h9
    exact half_not_integral h9
  have hset : {c : ℂ | (f c)^[n + 1] 0 = 0} = (S.roots.toFinset : Set ℂ) := by
    ext c; simp only [mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hS0, hr]
  rw [hset]
  exact
    ⟨Finset.finite_toSet _, by
      rw [ncard_coe_finset, Multiset.toFinset_card_of_nodup hnd,
        IsAlgClosed.card_roots_eq_natDegree, hSd]⟩

/-! ## The angles -/

/-- the angles in `(0, 1)` fixed by `θ ↦ 2^n θ` modulo `1` -/
def Fx (n : ℕ) : Set ℝ := {θ | 0 < θ ∧ θ < 1 ∧ ∃ m : ℤ, 2 ^ n * θ = θ + m}

lemma Fx_card {n : ℕ} (hn : 1 ≤ n) : (Fx n).Finite ∧ (Fx n).ncard ≤ 2 ^ n - 2 := by
  classical
  have h2 : (2 : ℝ) ≤ 2 ^ n := by
    calc
      (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h2' : 2 ≤ 2 ^ n := by exact_mod_cast h2
  have hsub :
    Fx n ⊆
      ((Finset.Ioo 0 (2 ^ n - 1)).image fun k : ℕ => (k : ℝ) / (2 ^ n - 1) : Finset ℝ) :=
    by
    rintro θ ⟨h0, h1, m, hm⟩
    obtain ⟨A, hA⟩ := exists_num hn h0 ⟨m, hm⟩
    have h3 : (0 : ℝ) < 2 ^ n - 1 := by linarith
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨A, Finset.mem_Ioo.2 ⟨?_, ?_⟩, hA.symm⟩)
    · rw [hA] at h0; exact_mod_cast (div_pos_iff_of_pos_right h3).1 h0
    · rw [hA, div_lt_one h3] at h1
      have h4 : ((A + 1 : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by push_cast; linarith
      have h5 : A + 1 < 2 ^ n := by exact_mod_cast h4
      omega
  refine
    ⟨(Finset.finite_toSet _).subset hsub,
      (ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [ncard_coe_finset]
  refine Finset.card_image_le.trans ?_
  rw [Nat.card_Ioo]; omega

/-! ## The pair of rays at the root of a word -/

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {T : TuningData}

/--
`(t, t')` bounds the critical value sector of the parabolic orbit at `r`, with ray period `n`, and
the parameter rays land at `r`
-/
def RootPair (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) (n : ℕ) (t t' : ℝ) (r : ℂ) : Prop :=
  Portrait Φ n t t' r ∧ ∃ y, Crit (R r) (fill r) (f r) n r y t t' ∧ deriv (f r)^[n] y = 1

lemma two_le_word {u : List T.P} (hu : u ≠ []) : 2 ≤ T.wordPeriod u := by
  obtain ⟨i, s, rfl⟩ := List.exists_cons_of_ne_nil hu
  have h1 := T.two_le_period i; have h2 := T.one_le_wordPeriod s
  have h3 : T.wordPeriod (i :: s) = T.period i * T.wordPeriod s := by simp [TuningData.wordPeriod]
  rw [h3]; nlinarith

/-- **Every root of a word has its pair of rays.** -/
theorem Hyps.rootPair (H : Hyps Φ Y R) (W : Words T) {u : List T.P} (hu : u ≠ []) : ∃ t t',
    RootPair Φ R (T.wordPeriod u) t t' (T.root u) := by
  have hrM : T.root u ∈ M := (T.comp u _).property
  have hn2 := two_le_word hu
  obtain ⟨p, q, y, l, C, hq, hl, hn⟩ := W.par_of_word u
  set r := T.root u
  set n := T.wordPeriod u
  have hl0 : l ≠ 0 := hl.ne_zero hq.ne'
  have hyp : (f r)^[p] y = y := C.fix
  -- two rays of period `n` at `y`
  obtain ⟨θ, θ', a0, a1, a2, a3⟩ : ∃ θ θ' : ℝ, PerAng n θ ∧ Lands R r θ y ∧ Lands R r θ' y ∧ ∀ m :
      ℤ, θ' ≠ θ + m := by
    rcases (show q = 1 ∨ 2 ≤ q by omega) with rfl | hq2
    · rw [mul_one] at hn
      have hl1 : l = 1 := by simpa using hl.pow_eq_one
      have hd : deriv (f r)^[n] y = 1 := by rw [hn, C.mult, hl1]
      have hper : Function.minimalPeriod (f r) y = n := by rw [hn]; exact C.per
      obtain ⟨θ, θ', b1, b2, b3⟩ := H.port.nontrivial r hrM n y hn2 hper hd
      exact ⟨θ, θ', H.port.rayPeriod r hrM n y (by omega) hper hd θ b1, b1, b2, b3⟩
    · obtain ⟨a, S⟩ : ∃ a, SatPar r p q y a := by
        obtain ⟨a, ha, hc, he⟩ := (Complex.isPrimitiveRoot_iff _ _ hq.ne').1 hl
        refine ⟨a, ?_, hc, ha, hq2⟩
        have : Chart.e ((a : ℝ) / q) = l := by rw [← he, Chart.e]; push_cast; rfl
        rw [this]; exact C
      obtain ⟨s, h1, h2, h3, -⟩ := H.mil.rotation S
      have h01 := h2 0 1 one_pos (by omega)
      have b0 := h1 0 (by omega); have b1 := h1 1 (by omega)
      have c0 := (h3 (s 0) b0.1 b0.2).2 ⟨0, by omega, rfl⟩
      have c1 := (h3 (s 1) b1.1 b1.2).2 ⟨1, by omega, rfl⟩
      refine ⟨s 0, s 1, by rw [hn]; exact H.mil.period S 0 _ c0, c0, c1, fun m hm => ?_⟩
      have d1 : (0 : ℝ) < m := by linarith
      have d2 : (m : ℝ) < 1 := by linarith [b0.1, b1.2]
      have d1 : 0 < m := by exact_mod_cast d1
      have d2 : m < 1 := by exact_mod_cast d2
      omega
  obtain ⟨j, t, t', D⟩ := H.port.sector r hrM y n p θ θ' (by omega) C.pos hyp a0 a1 a2 a3
  have h1 : deriv (f r)^[n] ((f r)^[j] y) = 1 := by
    have := (C.hasDerivAt_mul hl0 (C.mem j) q).2
    rw [Nat.mul_comm, ← hn, hl.pow_eq_one] at this; exact this.deriv
  exact ⟨t, t', H.port.root r hrM n _ t t' D h1, _, D, h1⟩

/-! ## The count -/

lemma perAng_unique {m n : ℕ} {θ : ℝ} (hm : 0 < m) (hn : 0 < n) (h : PerAng m θ)
    (h' : PerAng n θ) : m = n :=
  Nat.dvd_antisymm (h.dvd hm h'.1) (h'.dvd hn h.1)

lemma super_cycle {c : ℂ} {n : ℕ} (hn : 0 < n) (h : (f c)^[n] 0 = 0) :
    ∃ d, d ∣ n ∧ IsCycle c d 0 0 :=
  by
  have h1 : Function.IsPeriodicPt (f c) n 0 := h
  have h2 := h1.minimalPeriod_pos hn
  refine ⟨_, h1.minimalPeriod_dvd, h2, rfl, ?_⟩
  rw [← NoSize.mult_eq, MLC.mult]
  exact Finset.prod_eq_zero (Finset.mem_range.2 h2) (by simp)

theorem Words.exhaust (W : Words T) {a b : List T.P → ℝ}
    (hab : ∀ u, u ≠ [] → RootPair Φ R (T.wordPeriod u) (a u) (b u) (T.root u)) {n : ℕ}
    (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Fx n) : ∃ u, u ≠ [] ∧ (θ = a u ∨ θ = b u) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set n := k + 1
  obtain ⟨g1, g2⟩ := centers_ncard k
  set G : Set ℂ := {c : ℂ | (f c)^[k + 1] 0 = 0} \ {0} with hG
  have hGf : G.Finite := g1.sdiff
  have hGc : G.ncard = 2 ^ k - 1 :=
    by
    rw [hG, ncard_sdiff_singleton_of_mem, g2]
    change (f 0)^[k + 1] 0 = 0
    exact Function.iterate_fixed (by simp [f]) _
  have hw : ∀ c ∈ G, ∃ u : List T.P, T.center u = c ∧ u ≠ [] ∧ T.wordPeriod u ∣ n :=
    fun c hc => by
    obtain ⟨u, hu⟩ := W.all c n (by omega) hc.1
    have hu0 : u ≠ [] := fun h => hc.2 (by rw [← hu, h]; rfl)
    obtain ⟨d, hd, D⟩ := super_cycle (by omega) hc.1
    obtain ⟨ζ, hζ⟩ := W.cyc u 0 (by simp) ⟨0, zero_mem_M⟩ (by simp [Chart.cardioid])
    have hζ' : IsCycle c (T.wordPeriod u) ζ 0 := by rw [← hu]; exact hζ
    have e := attP_unique (c := c) ⟨ζ, 0, hζ', by simp⟩ ⟨0, 0, D, by simp⟩
    exact ⟨u, hu, hu0, by rw [e]; exact hd⟩
  choose! w w1 w2 w3 using hw
  have hF : ∀ u : List T.P, u ≠ [] → T.wordPeriod u ∣ n → a u ∈ Fx n ∧ b u ∈ Fx n :=
    fun u hu ⟨e, he⟩ => by
    obtain ⟨P, -⟩ := hab u hu
    have p1 := P.pos; have p2 := P.lt; have p3 := P.lt_one
    exact ⟨⟨p1, by linarith, he ▸ fix_mul P.per e⟩, by linarith, p3, he ▸ fix_mul P.per' e⟩
  have inj :
    ∀ u v : List T.P,
      u ≠ [] → v ≠ [] → ∀ x, PLands Φ x (T.root u) → PLands Φ x (T.root v) → u = v :=
    fun u v _ _ x h1 h2 => W.root_inj (tendsto_nhds_unique h1 h2)
  have hla : ∀ u, u ≠ [] → PLands Φ (a u) (T.root u) := fun u hu => (hab u hu).1.lands
  have hlb : ∀ u, u ≠ [] → PLands Φ (b u) (T.root u) := fun u hu => (hab u hu).1.lands'
  have winj : InjOn w G := fun c hc c' hc' h => by rw [← w1 c hc, ← w1 c' hc', h]
  have i1 : InjOn (fun c => a (w c)) G := fun c hc c' hc' h =>
    winj hc hc'
      (inj _ _ (w2 c hc) (w2 c' hc') _ (hla _ (w2 c hc))
        (by have := hla _ (w2 c' hc'); rwa [← show a (w c) = a (w c') from h] at this))
  have i2 : InjOn (fun c => b (w c)) G := fun c hc c' hc' h =>
    winj hc hc'
      (inj _ _ (w2 c hc) (w2 c' hc') _ (hlb _ (w2 c hc))
        (by have := hlb _ (w2 c' hc'); rwa [← show b (w c) = b (w c') from h] at this))
  have hdis : Disjoint ((fun c => a (w c)) '' G) ((fun c => b (w c)) '' G) :=
    by
    rw [Set.disjoint_left]
    rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', h⟩
    have h : b (w c') = a (w c) := h
    have h1 := inj _ _ (w2 c hc) (w2 c' hc') _ (hla _ (w2 c hc)) (h ▸ hlb _ (w2 c' hc'))
    rw [← h1] at h
    exact (hab _ (w2 c hc)).1.lt.ne' h
  have hsub : (fun c => a (w c)) '' G ∪ (fun c => b (w c)) '' G ⊆ Fx n :=
    by
    rintro _ (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    exacts [(hF _ (w2 c hc) (w3 c hc)).1, (hF _ (w2 c hc) (w3 c hc)).2]
  obtain ⟨f1, f2⟩ := Fx_card hn
  have hcard : (Fx n).ncard ≤ ((fun c => a (w c)) '' G ∪ (fun c => b (w c)) '' G).ncard :=
    by
    rw [ncard_union_eq hdis (hGf.image _) (hGf.image _), i1.ncard_image, i2.ncard_image,
      hGc]
    refine f2.trans ?_
    have : 2 ^ n = 2 * 2 ^ k := by rw [show n = k + 1 from rfl, pow_succ, mul_comm]
    omega
  rw [← eq_of_subset_of_ncard_le hsub hcard f1] at hθ
  rcases hθ with ⟨c, hc, h⟩ | ⟨c, hc, h⟩
  exacts [⟨w c, w2 c hc, Or.inl h.symm⟩, ⟨w c, w2 c hc, Or.inr h.symm⟩]

/--
**[Mil00b, Theorem 1.5 with 1.2, Corollaries 5.4, 5.5]**: two periodic parameter rays that land at
one point `r` are the two rays of the critical value sector of the parabolic orbit of `f_r`; and
`r` is the root of a word `u`, which determines the pair.
-/
theorem Hyps.rootConv (H : Hyps Φ Y R) (W : Words T) :
    ∃ a b : List T.P → ℝ,
      ∀ {n : ℕ} {t t' : ℝ} {r : ℂ},
        Portrait Φ n t t' r →
          ∃ u : List T.P,
            u ≠ [] ∧
              T.wordPeriod u = n ∧
                T.root u = r ∧
                  t = a u ∧
                    t' = b u ∧
                      ∃ y, Crit (R r) (fill r) (f r) n r y t t' ∧ deriv (f r)^[n] y = 1 :=
  by
  classical
  have hex :
    ∀ u : List T.P, ∃ t t', u ≠ [] → RootPair Φ R (T.wordPeriod u) t t' (T.root u) :=
    fun u => by
    by_cases hu : u = []
    · exact ⟨0, 0, fun h => absurd hu h⟩
    · obtain ⟨t, t', h⟩ := H.rootPair W hu; exact ⟨t, t', fun _ => h⟩
  choose a b hab using hex
  refine ⟨a, b, fun {n t t' r} P => ?_⟩
  have hn := P.two_le
  have p1 := P.pos; have p2 := P.lt; have p3 := P.lt_one
  obtain ⟨u, hu, h1⟩ :=
    W.exhaust hab (by omega) (show t ∈ Fx n from ⟨p1, by linarith, P.per⟩)
  obtain ⟨v, hv, h2⟩ :=
    W.exhaust hab (by omega) (show t' ∈ Fx n from ⟨by linarith, p3, P.per'⟩)
  have key :
    ∀ (w : List T.P) (x : ℝ), w ≠ [] → (x = a w ∨ x = b w) → PLands Φ x r → T.root w = r :=
    fun w x hw h hl => by
    rcases h with rfl | rfl
    · exact tendsto_nhds_unique (hab w hw).1.lands hl
    · exact tendsto_nhds_unique (hab w hw).1.lands' hl
  have r1 := key u t hu h1 P.lands
  have r2 := key v t' hv h2 P.lands'
  obtain rfl : u = v := W.root_inj (r1.trans r2.symm)
  obtain ⟨Q, y, C, hd⟩ := hab u hu
  have q2 := Q.lt
  have e1 : t = a u := h1.resolve_right fun h => by rcases h2 with h2 | h2 <;> linarith
  have e2 : t' = b u := h2.resolve_left fun h => by linarith
  subst r1
  have e3 : T.wordPeriod u = n :=
    perAng_unique C.hn (by omega) (e1 ▸ ⟨C.per, C.exact⟩) ⟨P.per, P.exact⟩
  rw [← e1, ← e2, e3] at C
  rw [e3] at hd
  exact ⟨u, hu, e3, rfl, e1, e2, y, C, hd⟩

end MLC.LitRen
