/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnIB
public import LeanPool.MandelbrotLocalConnectivity.TnMA
public import LeanPool.MandelbrotLocalConnectivity.PbQ
public import LeanPool.MandelbrotLocalConnectivity.FbrF
public import LeanPool.MandelbrotLocalConnectivity.TnMB

/-!
# Tuned angles: the parabolic parameters, and the copy

Paper proof: `notes-review/TunRays-proof.md`, section I.
* `exists_pr`: a parameter `c ∈ M` with a point `w`, `f^L w = w` of multiplier `1`, at which the
  ray of an angle in `(0, 1)` lands: the characteristic angles `s < s'` of the cycle of `w`, their
  portrait at `c`, the base point `f^j w`, to which the critical value converges;
* `last_digit`: the shortest pair of angles has different last digits;
* `adj`: two different pairs of neighbours at a periodic point do not both have different last
  digits (the rays at the points `p`, `-p` above it would be linked);
* **`mem_co`**: the landing point of the parameter ray of a tuned angle is in the copy.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.TnI
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.FinOrb MLC.Centers MLC.MilS MLC.ParamFacts
open MLC.Tun (Po Co)
open MLC.Prim (fill)
open MLC.Btt (Rb Phi)
open MLC.Tn (hyps cuspU)

variable {n m L μ : ℕ} {t t' s s' θ : ℝ} {r c w : ℂ} {a b : ℕ → ℕ} {A A' B : ℕ}

/-! ## 1. The parabolic data -/

/-- the characteristic data of a parabolic cycle, with base point `v` -/
structure Pr (c v : ℂ) (N : ℕ) (s s' : ℝ) : Prop where
  pos : 0 < N
  po : Po N s s' c
  crit : Crit (Rb c) (fill c) (f c) N c v s s'
  lim : Tendsto (fun k => (f c)^[N * k] c) atTop (𝓝 v)
  bas : ∃ D, Tn.Basin c v N s s' D
  short :
    ∀ j a b,
      0 ≤ a →
        a < b →
          b < 1 → Ld (Rb c) a ((f c)^[j] v) → Ld (Rb c) b ((f c)^[j] v) → s' - s ≤ b - a
  only :
    ∀ x : ℝ,
      (∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, 2 ^ n * x = x + m) →
        PLands Phi x c → ∃ m : ℤ, x = s + m ∨ x = s' + m

lemma exists_pr (hL : 0 < L) (hf : (f c)^[L] w = w) (hd : deriv (f c)^[L] w = 1)
    (h0 : 0 < θ) (h1 : θ < 1) (hl : Ld (Rb c) θ w) :
    ∃ N j s s', Pr c ((f c)^[j] w) N s s' :=
  by
  have I := itf
  obtain ⟨p, q, l, D, hq, hlq⟩ := cyc_of_one hL hf hd
  have h2 : 2 ≤ p * q := by
    by_contra h
    have h3 := Nat.mul_pos D.pos hq
    obtain ⟨⟨k, hk⟩, -⟩ := I.period D hlq hq hl
    rw [show p * q = 1 by omega, pow_one] at hk
    have h4 : θ = k := by linarith
    rw [h4] at h0 h1
    have h0 : (0 : ℤ) < k := by exact_mod_cast h0
    have h1 : k < (1 : ℤ) := by exact_mod_cast h1
    omega
  have hc : c ∈ M := mem_M I.flower D hlq hq
  obtain ⟨s, s', C⟩ := I.arc D hlq hq h2
  obtain ⟨j, K, hK⟩ := I.crit D hlq hq C
  obtain ⟨E, hE⟩ := Tn.exists_basin' hc (SatRoot.isCycle_shift D j) hq hlq rfl hK K
  refine
    ⟨p * q, j, s, s', by omega, I.portrait D hlq hq C, K, hE.lim, ⟨E, hE⟩,
      fun i a b h3 h4 h5 h6 h7 => ?_, fun x ⟨n, hn, m, (hm : (2 : ℝ) ^ n * x = x + m)⟩ hx =>
      ?_⟩
  · rw [← Function.iterate_add_apply] at h6 h7
    exact (C.short (i + j) a b h3 h4 h5 h6 h7).1
  · exact
      I.only_rat cuspU (Near.schottky Uz.planeUnif) D hlq hq C (x := x)
        ⟨0, n, hn, m, by rw [zero_add, pow_zero, one_mul]; exact hm⟩ hx

/-! ## 2. Last digits -/

lemma T_same {μ' : ℕ} (E : Ends n A B t t') (h : Dg a μ) (h' : Dg a μ') :
    T n A B a μ = T n A B a μ' :=
  by
  have key :
    ∀ i,
      T n A B (sh a i) μ - T n A B (sh a i) μ' =
        2 ^ (n * i) * (T n A B a μ - T n A B a μ') :=
    fun i => by
    induction i with
    | zero => simp [sh_zero]
    | succ i ih =>
      have h1 := T_step (A := A) (B := B) E.hn (h.sh i)
      have h2 := T_step (A := A) (B := B) E.hn (h'.sh i)
      rw [sh_sh] at h1 h2
      rw [show n * (i + 1) = n + n * i by ring, pow_add]
      linear_combination h2 - h1 + 2 ^ n * ih
  have h1 := key μ
  rw [h.sh_M] at h1
  have h3 : (2 ^ (n * μ) - 1) * (T n A B a μ - T n A B a μ') = 0 := by
    linear_combination -h1
  have := (mul_eq_zero.1 h3).resolve_left (sub_pos.2 (one_lt_Q E.hn h.pos)).ne'
  linarith

lemma Dg.mul (h : Dg a μ) {k : ℕ} (hk : 0 < k) : Dg a (μ * k) :=
  ⟨Nat.mul_pos h.pos hk, h.bit, fun i => by
    induction k with
    | zero => exact absurd hk (lt_irrefl _)
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · simpa using h.per i
      · rw [mul_add, mul_one, ← add_assoc, h.per, ih hk']⟩

/-- the angle of the word that begins with the last digit -/
lemma last_eq (E : Ends n A B t t') (h : Dg a μ) :
    2 ^ n * T n A B (sh a (μ - 1)) μ =
      (if a (μ - 1) = 0 then (A : ℝ) else B) + T n A B a μ :=
  by
  have h1 := T_step (A := A) (B := B) E.hn (h.sh (μ - 1))
  rw [sh_sh, show μ - 1 + 1 = μ by have := h.pos; omega, h.sh_M,
    show sh a (μ - 1) 0 = a (μ - 1) by simp [sh]] at h1
  exact h1

/-- the ray of the shifted word lands at the point of the orbit -/
lemma land_sh (hc : c ∈ M) (E : Ends n A B t t') (h : Dg a μ) {v : ℂ}
    (hl : Ld (Rb c) (T n A B a μ) v) (i : ℕ) :
    Ld (Rb c) (T n A B (sh a i) μ) ((f c)^[n * i] v) :=
  by
  obtain ⟨k, hk⟩ := T_iter E h i
  rw [← hk]
  exact (itf.dyn hc).ld_add k ((itf.dyn hc).ld_iter hl (n * i))

/-- **The shortest pair has different last digits.** -/
theorem last_digit {v : ℂ} {N : ℕ} (R : Pr c v N s s') (hc : c ∈ M) (E : Ends n A B t t')
    (h0 : 0 ≤ t) (h1 : t' ≤ 1) (ha : Dg a μ) (hb : Dg b μ) (hb1 : ¬∀ i, b i = 1)
    (ea : s = T n A B a μ) (eb : s' = T n A B b μ) : a (μ - 1) ≠ b (μ - 1) := fun e =>
  by
  have la := last_eq E ha; have lb := last_eq E hb
  rw [← ea] at la; rw [← eb, ← e] at lb
  have p : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two E.hn.ne'
  have hs := R.crit.lt
  have ka := land_sh hc E ha (v := v) (by rw [← ea]; exact R.crit.land) (μ - 1)
  have kb := land_sh hc E hb (v := v) (by rw [← eb]; exact R.crit.land') (μ - 1)
  have ba := T_bd E (ha.sh (μ - 1)); have bb := T_bd E (hb.sh (μ - 1))
  have hlt : T n A B (sh b (μ - 1)) μ < 1 :=
    lt_of_lt_of_le (bb.2.lt_of_ne fun h => sh_not hb hb1 _ (T_eq_right E (hb.sh _) h)) h1
  have h2 := R.short _ _ _ (h0.trans ba.1) (by nlinarith) hlt ka kb
  nlinarith

/-! ## 3. Neighbours with different last digits -/

lemma fr_small {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : Int.fract x = x :=
  Int.fract_eq_self.2 ⟨h0.le, h1⟩

/-- the case where the first ray is `α/2` at `p` -/
lemma adj_aux (hc : c ∈ M) {p : ℂ} (hp : p ∈ fill c) (hp0 : p ≠ 0) {α α' β β' : ℝ}
    (h1 : α < α') (h2 : α' ≤ β) (h3 : β < β') (h4 : β' < α + 1) (a1 : Ld (Rb c) (α / 2) p)
    (a2 : Ld (Rb c) (α' / 2) (-p))
    (b1 :
      (Ld (Rb c) (β / 2) p ∧ Ld (Rb c) (β' / 2) (-p)) ∨
        (Ld (Rb c) (β / 2) (-p) ∧ Ld (Rb c) (β' / 2) p)) :
    False := by
  have X := itf.dyn hc
  have hne : -p ≠ p := fun h =>
    hp0
      (by
        have : (2 : ℂ) * p = 0 := by linear_combination -h
        simpa using this)
  have hp' : -p ∈ fill c := X.nK p hp
  rcases b1 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · have h5 : α' < β := h2.lt_of_ne fun e => hne (Dyn.ld_unique a2 (by rw [e]; exact b1))
    have h6 :=
      X.unlink RayL.janiszewski hp hp' hne a1 b1 a2 b2 (by rw [fr_small] <;> linarith)
        (by rw [fr_small, fr_small] <;> linarith)
    rw [fr_small, fr_small] at h6 <;> linarith [h6.2]
  · have a3 := X.ld_neg a1
    have h6 :=
      X.unlink RayL.janiszewski hp hp' hne a1 b2 a2 a3 (by rw [fr_small] <;> linarith)
        (by rw [fr_small, fr_small] <;> linarith)
    rw [show α / 2 + 1 / 2 - α / 2 = (1 / 2 : ℝ) by ring,
        fr_small (by norm_num) (by norm_num), fr_small] at h6 <;>
      linarith [h6.2]

/--
**Two pairs of neighbours with different last digits.** `d` is the last digit: `(α + d)/2` is the
angle at the point `p` above.
-/
theorem adj (hc : c ∈ M) {p : ℂ} (hp : p ∈ fill c) (hp0 : p ≠ 0) {α α' β β' : ℝ}
    {d d' e e' : ℕ} (h1 : α < α') (h2 : α' ≤ β) (h3 : β < β') (h4 : β' < α + 1)
    (hd : d = 0 ∨ d = 1) (hd' : d' = 0 ∨ d' = 1) (he : e = 0 ∨ e = 1)
    (he' : e' = 0 ∨ e' = 1) (hdd : d ≠ d') (hee : e ≠ e') (a1 : Ld (Rb c) ((α + d) / 2) p)
    (a2 : Ld (Rb c) ((α' + d') / 2) p) (b1 : Ld (Rb c) ((β + e) / 2) p)
    (b2 : Ld (Rb c) ((β' + e') / 2) p) : False :=
  by
  have X := itf.dyn hc
  have key : ∀ {x : ℝ}, Ld (Rb c) ((x + (1 : ℕ)) / 2) p → Ld (Rb c) (x / 2) (-p) :=
    fun {x} h => by
    have := X.ld_add (-1) (X.ld_neg h)
    rwa [show (x + ((1 : ℕ) : ℝ)) / 2 + 1 / 2 + ((-1 : ℤ) : ℝ) = x / 2 by push_cast; ring] at
      this
  have key0 : ∀ {x : ℝ}, Ld (Rb c) ((x + (0 : ℕ)) / 2) p → Ld (Rb c) (x / 2) p :=
    fun {x} h => by simpa using h
  have hp' : -p ∈ fill c := X.nK p hp
  rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;> rcases he with rfl | rfl <;>
      rcases he' with rfl | rfl <;>
    try first
      | exact hdd rfl
      | exact hee rfl
  · exact adj_aux hc hp hp0 h1 h2 h3 h4 (key0 a1) (key a2) (Or.inl ⟨key0 b1, key b2⟩)
  · exact adj_aux hc hp hp0 h1 h2 h3 h4 (key0 a1) (key a2) (Or.inr ⟨key b1, key0 b2⟩)
  · exact
      adj_aux hc hp' (neg_ne_zero.2 hp0) h1 h2 h3 h4 (key a1)
        (by rw [neg_neg]; exact key0 a2) (Or.inr ⟨by rw [neg_neg]; exact key0 b1, key b2⟩)
  · exact
      adj_aux hc hp' (neg_ne_zero.2 hp0) h1 h2 h3 h4 (key a1)
        (by rw [neg_neg]; exact key0 a2) (Or.inl ⟨key b1, by rw [neg_neg]; exact key0 b2⟩)

/-! ## 4. The landing point is in the copy -/

lemma ends_of (P : Po n t t' r) (eA : (A : ℝ) = (2 ^ n - 1) * t)
    (eB : (B : ℝ) = (2 ^ n - 1) * t') : Ends n A B t t' :=
  ⟨Tn.npos P, P.lt, by linarith [P.pos, P.lt_one], eA, eB⟩

/--
a tuned angle of a sequence that is not constant is in the open interval of its first digit
-/
lemma T_ioo (E : Ends n A B t t') (h : Dg a μ) (h0 : ¬∀ i, a i = 0) (h1 : ¬∀ i, a i = 1) :
    T n A B a μ ∈ Ioo t (t + (t' - t) / 2 ^ n) ∨
      T n A B a μ ∈ Ioo (t' - (t' - t) / 2 ^ n) t' :=
  by
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have st := T_step (A := A) (B := B) E.hn h
  have g1 : T n A B (sh a 1) μ < t' :=
    (T_bd E (h.sh 1)).2.lt_of_ne fun e => sh_not h h1 1 (T_eq_right E (h.sh 1) e)
  have g0 : t < T n A B (sh a 1) μ :=
    (T_bd E (h.sh 1)).1.lt_of_ne fun e => sh_not h h0 1 (T_eq_left E (h.sh 1) e.symm)
  have b0 : t < T n A B a μ := (T_bd E h).1.lt_of_ne fun e => h0 (T_eq_left E h e.symm)
  have b1 : T n A B a μ < t' := (T_bd E h).2.lt_of_ne fun e => h1 (T_eq_right E h e)
  have eA := E.A_eq; have eB := E.B_eq
  rcases h.bit 0 with h2 | h2
  · refine Or.inl ⟨b0, lt_of_mul_lt_mul_left ?_ p.le⟩
    rw [ite_eq_left h2, eA] at st
    rw [st, mul_add, mul_div_cancel₀ _ p.ne']; linarith
  · refine Or.inr ⟨lt_of_mul_lt_mul_left ?_ p.le, b1⟩
    rw [ite_eq_right (by omega), eB] at st
    rw [st, mul_sub, mul_div_cancel₀ _ p.ne']; linarith

/-- the parts of `closure Sec'` -/
lemma sec'_of {y y' : ℂ} (A : Pb.SD c n y t t' y') {z : ℂ}
    (h : z ∈ closure (Sec' (Rb c) n y y' t t')) (hz : z ∈ fill c) (h1 : z ≠ y)
    (h2 : z ≠ y') : z ∈ Sec' (Rb c) n y y' t t' :=
  by
  have hF :
    z ∉
      ry (Rb c) y t ∪ ry (Rb c) y t' ∪
        (ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n)) :=
    by
    rintro ((h | h) | (h | h))
    · exact h1 (A.X.mem_K_ry hz h)
    · exact h1 (A.X.mem_K_ry hz h)
    · exact h2 (A.X.mem_K_ry hz h)
    · exact h2 (A.X.mem_K_ry hz h)
  have h3 :=
    mem_connectedComponentIn (F :=
      (ry (Rb c) y t ∪ ry (Rb c) y t' ∪
          (ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n)))ᶜ)
      hF
  obtain ⟨v, hv, hv'⟩ :=
    mem_closure_iff.1 h _ (A.four_closed.isOpen_compl.connectedComponentIn (x := z)) h3
  exact
    comp_sub A.mid_mem isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      hv hv' h3

/-- a neutral periodic point does not reach a repelling one -/
lemma never {y w : ℂ} (hy : (f c)^[n] y = y) (hrep : 1 < ‖deriv (f c)^[n] y‖) (hμ : 0 < μ)
    (hw : (f c)^[n * μ] w = w) (hd : deriv (f c)^[n * μ] w = 1) (k : ℕ) :
    (f c)^[n * k] w ≠ y := fun h =>
  by
  have h1 : ∀ j, (f c)^[n * (k + j)] w = y := fun j =>
    by
    rw [show n * (k + j) = n * j + n * k by ring, Function.iterate_add_apply, h,
      Function.iterate_mul]
    exact Function.iterate_fixed hy j
  have h2 : (f c)^[n * (μ * k)] w = w := by
    rw [← mul_assoc, Function.iterate_mul]
    exact Function.iterate_fixed hw k
  have h3 : k ≤ μ * k := Nat.le_mul_of_pos_left k hμ
  have h4 : w = y := by rw [← h2, show μ * k = k + (μ * k - k) by omega]; exact h1 _
  rw [h4, RootP.mult_pow hy] at hd
  have h5 := one_lt_pow₀ hrep hμ.ne'
  rw [← norm_pow, hd, norm_one] at h5
  exact lt_irrefl _ h5

/--
**The component of the critical value, with the parabolic point at its boundary, stays in `Sec'`
under `f_c^n`**, if the parabolic point does.
-/
theorem stay (hc : c ∈ M) {y y' : ℂ} (A : Pb.SD c n y t t' y') {N : ℕ} {D : Set ℂ}
    (B : Tn.Basin c w N s s' D) (hwK : w ∈ fill c) (hy' : (f c)^[n] y' = y)
    (hne : ∀ k, (f c)^[n * k] w ≠ y)
    (hin : ∀ k, (f c)^[n * k] w ∈ closure (Sec' (Rb c) n y y' t t')) (k : ℕ) :
    MapsTo (f c)^[n * k] (insert w D) (Sec' (Rb c) n y y' t t') :=
  by
  have X := A.X
  have hne' : ∀ k, (f c)^[n * k] w ≠ y' := fun k h =>
    hne (k + 1)
      (by rw [show n * (k + 1) = n + n * k by ring, Function.iterate_add_apply, h, hy'])
  have h1 : IsPreconnected (insert w D) :=
    B.conn.subset_closure (subset_insert _ _) (insert_subset B.clos subset_closure)
  have hint : ∀ (j : ℕ) z, z ∈ intK c → (f c)^[j] z ∈ intK c := fun j z hz => by
    induction j with
    | zero => exact hz
    | succ j ih => rw [Function.iterate_succ_apply']; exact f_intK ih
  have h2 :
    ∀ z ∈ insert w D,
      (f c)^[n * k] z ∈ fill c ∧ (f c)^[n * k] z ≠ y ∧ (f c)^[n * k] z ≠ y' :=
    by
    rintro z (rfl | hz)
    · exact ⟨X.mem_iter hwK _, hne k, hne' k⟩
    · have h3 := hint (n * k) z (B.int hz)
      exact
        ⟨Tn.int_fill h3, fun h => Tn.not_int hc A.C.land (h ▸ h3), fun h =>
          Tn.not_int hc A.l₃ (h ▸ h3)⟩
  have h3 := sec'_of A (hin k) (h2 w (mem_insert _ _)).1 (hne k) (hne' k)
  refine fun z hz =>
    (?_ : (f c)^[n * k] '' insert w D ⊆ Sec' (Rb c) n y y' t t') (mem_image_of_mem _ hz)
  refine
    comp_sub A.mid_mem (h1.image _ (Pseudo.f_iter_diff c _).continuous.continuousOn) ?_
      (mem_image_of_mem _ (mem_insert _ _)) h3
  rintro _ ⟨z, hz, rfl⟩ h
  obtain ⟨g1, g2, g3⟩ := h2 z hz
  rcases h with (h | h) | (h | h)
  · exact g2 (X.mem_K_ry g1 h)
  · exact g2 (X.mem_K_ry g1 h)
  · exact g3 (X.mem_K_ry g1 h)
  · exact g3 (X.mem_K_ry g1 h)

/-- the rays of the tuned angles are in `Sec'` -/
lemma ray_in {y y' : ℂ} (A : Pb.SD c n y t t' y') (E : Ends n A' B t t') (ha : Dg a μ)
    (h0 : ¬∀ i, a i = 0) (h1 : ¬∀ i, a i = 1) {u : ℝ} (hu : 0 < u) :
    Rb c (T n A' B a μ) u ∈ Sec' (Rb c) n y y' t t' :=
  by
  rcases T_ioo E ha h0 h1 with h | h
  · exact A.mem_sec' h hu
  · exact Pb.up A h hu

/-- the orbit of the landing point is in the closure of `Sec'` -/
lemma orb_in (hc : c ∈ M) {y y' : ℂ} (A : Pb.SD c n y t t' y') (E : Ends n A' B t t')
    (ha : Dg a μ) (h0 : ¬∀ i, a i = 0) (h1 : ¬∀ i, a i = 1)
    (hl : Ld (Rb c) (T n A' B a μ) w) (k : ℕ) :
    (f c)^[n * k] w ∈ closure (Sec' (Rb c) n y y' t t') :=
  mem_closure_of_tendsto (land_sh hc E ha hl k)
    (by
      filter_upwards [self_mem_nhdsWithin] with u hu using
        ray_in A E (ha.sh k) (sh_not ha h0 k) (sh_not ha h1 k) hu)

/-- the data of the landing point of a tuned parameter ray -/
theorem mem_co (P : Po n t t' r) (E : Ends n A B t t') (ha : Dg a μ) (h0 : ¬ ∀ i, a i = 0)
    (h1 : ¬ ∀ i, a i = 1) :
    ∃ c w N s s', PLands Phi (T n A B a μ) c ∧ c ∈ Co n t t' r ∧ c ≠ r ∧ Pr c w N s s' ∧ (T n A B
        a μ = s ∨ T n A B a μ = s') ∧ (f c)^[n * μ] w = w ∧ deriv (f c)^[n * μ] w = 1 ∧ Ld (Rb c)
        (T n A B a μ) w := by
  have I := itf
  have p1 := P.pos; have p2 := P.lt; have p3 := P.lt_one
  have hL : 0 < n * μ := Nat.mul_pos E.hn ha.pos
  have hlen : 0 < (t' - t) / 2 ^ n := div_pos (by linarith) (by positivity)
  have hlen2 : (t' - t) / 2 ^ n < t' - t := div_lt_self (by linarith) (one_lt_pow₀ one_lt_two
      E.hn.ne')
  set θ := T n A B a μ with hθ
  have hθI : θ ∈ Ioo t t' := by rcases T_ioo E ha h0 h1 with h | h <;> constructor <;> linarith
      [h.1, h.2]
  have hper := T_per E ha
  obtain ⟨c, hc, hPl, w, w1, w2, w3⟩   := DynR.param_lands I.ext I.boe I.dh hL hper
  have hw : Ld (Rb c) θ w := (DynR.lands_M I.boe I.eq hc).1 w1
  obtain ⟨N, j, s, s', R⟩ := exists_pr hL w2 w3 (by linarith [hθI.1]) (by linarith [hθI.2]) hw
  have X := I.dyn hc
  -- `θ` is one of the two characteristic angles
  have q1 := R.crit.pos; have q2 := R.crit.lt; have q3 := R.crit.lt_one
  have huq : ∀ {x : ℝ} {k : ℤ}, 0 < x → x < 1 → θ = x + k → θ = x := fun {x k} h2 h3 h4 => by
    have h5 : (-1 : ℝ) < k := by linarith [hθI.1]
    have h6 : (k : ℝ) < 1 := by linarith [hθI.2]
    rw [h4, Pb.int_abs h5 h6]; simp
  have hθs : θ = s ∨ θ = s' := by
    obtain ⟨k, h | h⟩ := R.only θ ⟨_, hL, hper⟩ hPl
    · exact Or.inl (huq q1 (by linarith) h)
    · exact Or.inr (huq (by linarith) q3 h)
  have hjw : (f c)^[j] w = w := by
    rcases hθs with h | h
    · exact Dyn.ld_unique R.crit.land (h ▸ hw)
    · exact Dyn.ld_unique R.crit.land' (h ▸ hw)
  rw [hjw] at R
  -- not the root
  have hr : c ≠ r := fun e => by
    obtain ⟨p, q, y, l, D, hlq, hq, epq, C, hd⟩ := Tn.root_data P
    have hCA : CharArc Rb r y t t' := by
      obtain ⟨x, x', C'⟩ := I.arc D hlq hq (by rw [epq]; exact P.two_le)
      obtain ⟨-, e2, e3⟩ := Tn.root_same P (epq ▸ I.portrait D hlq hq C')
      rw [e2, e3]; exact C'
    obtain ⟨k, h | h⟩ := I.only_rat cuspU (Near.schottky Uz.planeUnif) D hlq hq hCA (x := θ) ⟨0,
        n * μ, hL, by simpa using hper⟩ (e ▸ hPl)
    · exact hθI.1.ne' (huq p1 (by linarith) h)
    · exact hθI.2.ne (huq (by linarith) p3 h)
  -- in the wake
  have hW : c ∈ WP Phi t t' r := Tn.wake_lim P hc hr (mem_closure_of_tendsto hPl (by
    filter_upwards [self_mem_nhdsWithin] with g hg using ray_WP I.ext P.root_mem p2 (by linarith)
        hθI hg))
  obtain ⟨y, y', α, U', U, e, D, -⟩ := Tn.data4 P hc hW
  obtain ⟨y₂, C, hrep⟩ := Tn.sector P hc hW
  obtain rfl := Dyn.ld_unique C.land D.crit.land
  have hA : Pb.SD c n _ t t' y' := MLC.Fbr.dat_of I hc D.crit D.pull
  have hne := never D.crit.fix hrep ha.pos w2 w3
  obtain ⟨O, hO⟩ := R.bas
  have hS := stay hc hA hO R.crit.mem D.pull.map' hne (orb_in hc hA E ha h0 h1 hw)
  refine ⟨c, w, N, s, s', hPl, (Tn.co_iff P hc hr).2 ⟨hW, fun k => ?_⟩, hr, R, hθs, w2, w3, hw⟩
  rw [(Tn.s4_eq D).1]
  have h5 := hS k (mem_insert_of_mem _ hO.mem)
  have h6 : MLC.Thurston.z c (k * n + 1) = (f c)^[n * k] c := by
    rw [MLC.Thurston.z, Function.iterate_succ_apply, mul_comm]; simp [f]
  rw [h6]; exact subset_closure h5

end MLC.TnI
