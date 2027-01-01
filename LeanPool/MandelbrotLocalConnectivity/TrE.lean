/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzItf
public import LeanPool.MandelbrotLocalConnectivity.TnCC
public import LeanPool.MandelbrotLocalConnectivity.YzM

/-! # From `d` to `τ(d)`, V: landing of preperiodic parameter rays in a wake

Paper proof: `notes-review/Trans-proof.md`, Lemma 2.
* `away`: the parameter ray `φ` stays away from `c₀ ∈ M`, if the dynamic ray `2^q φ` lands stably
  at a point other than `f^q(c₀)`;
* `arc_of_WP`: a parameter ray in a wake has its angle in the arc;
* **`land2`**: if `t < φ < t'` and `2^m φ` is in the orbit of `t` modulo `1`, the parameter ray
  `φ` lands at a `v ∈ M` in the wake, and the dynamic ray `φ` of `f_v` lands at `v`.
-/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tr
open MLC.StarRot MLC.FinOrb MLC.Fib MLC.MilS MLC.Tn MLC.DynR
open MLC.ParamFacts (WP)
open MLC.Tun (Po Co)
open MLC.Thurston (z)
open MLC.Pseudo (Lands)
open MLC.Crossing (rayG cut isClosed_cut)
open MLC.Btt (Phi Rb Yb)

variable {c c₀ y r u v : ℂ} {n m : ℕ} {t t' φ : ℝ}

lemma iter_z (c : ℂ) (q : ℕ) : (f c)^[q] c = z c (q + 1) := by
  change _ = (f c)^[q + 1] 0
  rw [Function.iterate_succ_apply]; simp [f]

/-- a parameter on its parameter ray, `q` steps -/
lemma own_iter {g : ℝ} (hg : 0 < g) (q : ℕ) :
    (f (rayG Phi φ g))^[q] (rayG Phi φ g) = dyr Yb (rayG Phi φ g) (2 ^ q * φ) (2 ^ q * g) :=
  by
  have h1 : Gr (rayG Phi φ g) 0 < g := by rw [param_gr itf.ext φ hg]; linarith
  have h2 : g ≤ 2 ^ q * g := le_mul_of_one_le_left hg.le (one_le_pow₀ one_le_two)
  rw [dyr_top itf.boe (h1.trans_le h2), ← top_iter itf.boe h1, param_top itf.dh φ hg]

/-- **The parameter ray stays away.** -/
theorem away {l k q : ℕ} (hc : c₀ ∈ M) (hk : 0 < k)
    (hper : ∃ a : ℤ, 2 ^ (l + k) * (2 ^ q * φ) = 2 ^ l * (2 ^ q * φ) + a)
    (hl : Ld (Rb c₀) (2 ^ q * φ) u) (hrep : 1 < ‖deriv (f c₀)^[k] ((f c₀)^[l] u)‖)
    (horb : ∀ i < l, (f c₀)^[i] u ≠ 0) (hne : (f c₀)^[q] c₀ ≠ u) :
    ∃ U ∈ 𝓝 c₀, ∀ᶠ g in 𝓝[>] (0 : ℝ), rayG Phi φ g ∉ U :=
  by
  obtain ⟨v, hv, hv0, hv1, hv2⟩ :=
    stab itf.boe hk hper (def_conn itf.boe (Gr_eq_zero hc) _) ((Yoc.lands_dyr hc).2 hl) hrep
      horb
  have hpos : 0 < ‖(f c₀)^[q] c₀ - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨τ, hτ, h1⟩ := hv2 _ (half_pos hpos)
  have hcont : ContinuousAt (fun c => ‖(f c)^[q] c - v c‖) c₀ :=
    by
    have h2 : (fun c => (f c)^[q] c) = fun c => z c (q + 1) := funext fun c => iter_z c q
    have h3 : Continuous fun c : ℂ => (f c)^[q] c := by rw [h2]; exact z_cont _
    exact (h3.continuousAt.sub hv.continuousAt).norm
  have h4 : ∀ᶠ c in 𝓝 c₀, ‖(f c₀)^[q] c₀ - u‖ / 2 < ‖(f c)^[q] c - v c‖ :=
    hcont.eventually_const_lt (by beta_reduce; rw [hv0]; exact half_lt_self hpos)
  refine ⟨_, h1.and (h4.and hv1), ?_⟩
  have h5 : Tendsto (fun g : ℝ => (2 : ℝ) ^ q * g) (𝓝[>] 0) (𝓝[>] 0) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨?_, by
          filter_upwards [self_mem_nhdsWithin] with g hg using
            mul_pos (pow_pos two_pos q) (mem_Ioi.1 hg)⟩
    have : Tendsto (fun g : ℝ => (2 : ℝ) ^ q * g) (𝓝 0) (𝓝 ((2 : ℝ) ^ q * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h5 (Ioc_mem_nhdsGT hτ), self_mem_nhdsWithin] with g h6 hg h7
  obtain ⟨a1, a2, -⟩ := h7
  have h8 := a1 _ h6
  rw [← own_iter hg q] at h8
  exact lt_asymm h8 a2

/-- **A ray that stays away from all points outside a finite set lands.** -/
theorem lands_fin {Z : Set ℂ} (hZ : Z.Finite)
    (key : ∀ c₀ ∈ M, c₀ ∉ Z → ∃ U ∈ 𝓝 c₀, ∀ᶠ g in 𝓝[>] (0 : ℝ), rayG Phi φ g ∉ U) :
    ∃ v ∈ Z, PLands Phi φ v :=
  by
  have hc : Continuous fun s : ℝ => rayG Phi φ (Real.exp s) :=
    (WakeD.param_ex itf.ext).cray φ |>.comp_continuous (by fun_prop) fun s => Real.exp_pos s
  have key' : ∀ c₀ ∉ Z, ∃ U ∈ 𝓝 c₀, ∀ᶠ g in 𝓝[>] (0 : ℝ), rayG Phi φ g ∉ U := fun c₀ hc₀ =>
    by
    by_cases hM : c₀ ∈ M
    · exact key c₀ hM hc₀
    · have h0 : 0 < Gr c₀ c₀ :=
        lt_of_le_of_ne (Gr_nonneg _ _) fun h => hM (Yoc.mem_M_iff.2 h.symm)
      refine
        ⟨{c | Gr c₀ c₀ / 2 < Gr c c},
          (isOpen_lt continuous_const Yoc.gr_cont).mem_nhds (half_lt_self h0), ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (half_pos h0)] with g hg h
      have h : Gr c₀ c₀ / 2 < Gr _ _ := h
      rw [Yoc.gr_ray φ hg.1] at h; exact lt_asymm h hg.2
  obtain ⟨v, hv, h1⟩ :=
    RayL.tendsto_of_finite hc hZ fun ε hε =>
      by
      let K : Set ℂ := closedBall 0 (2 + 2 * Real.exp 1) ∩ {c | ∀ z ∈ Z, ε ≤ ‖c - z‖}
      have hK : IsCompact K :=
        by
        refine (isCompact_closedBall _ _).inter_right ?_
        simp only [ofPred_forall]
        exact
          isClosed_iInter fun z =>
            isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
      have h2 : ∀ᶠ s in atBot, rayG Phi φ (Real.exp s) ∉ K :=
        by
        refine
          hK.induction_on (p := fun A => ∀ᶠ s : ℝ in atBot, rayG Phi φ (Real.exp s) ∉ A)
            (by simp) (fun A B hAB hB => hB.mono fun s hs h => hs (hAB h))
            (fun A B hA hB => by
              filter_upwards [hA, hB] with s h1 h2 h3 using h3.elim h1 h2)
            fun x hx => ?_
        obtain ⟨U, hU, hS⟩ :=
          key' x fun h => by have := hx.2 x h; rw [sub_self, norm_zero] at this; linarith
        exact ⟨U, nhdsWithin_le_nhds hU, Real.tendsto_exp_atBot_nhdsGT.eventually hS⟩
      filter_upwards [h2, eventually_le_atBot 0] with s h3 h4
      by_contra! h5
      refine h3 ⟨mem_closedBall_zero_iff.2 (Btt.bdd_of_Gr ?_), h5⟩
      rw [param_gr itf.ext φ (Real.exp_pos s)]
      have := Real.exp_le_one_iff.2 h4; linarith
  exact ⟨v, hv, DynR.lands_iff.2 h1⟩

/-- **The angle of a parameter ray in a wake is in the arc.** -/
theorem arc_of_WP {θ₁ θ₂ g : ℝ} (hv : v ∈ M) (l1 : PLands Phi θ₁ v) (l2 : PLands Phi θ₂ v)
    (h0 : 0 ≤ θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hg : 0 < g)
    (h : rayG Phi φ g ∈ WP Phi θ₁ θ₂ v) : φ ∈ Ioo θ₁ θ₂ :=
  by
  have E := WakeD.param_ex itf.ext
  have hsub : WP Phi θ₁ θ₂ v ⊆ (cut Phi θ₁ θ₂ v)ᶜ := connectedComponentIn_subset _ _
  have hmid : rayG Phi ((θ₁ + θ₂) / 2) 1 ∈ WP Phi θ₁ θ₂ v :=
    MilS.ray_WP itf.ext hv h12 (by linarith) ⟨by linarith, by linarith⟩ one_pos
  have hy : ∀ θ t, 0 < t → rayG Phi θ t ≠ v := fun θ t ht e =>
    Crossing.rayG_notMem itf.ext θ ht (e ▸ hv)
  have hno : ∀ β ∈ Ioo θ₂ (θ₁ + 1), rayG Phi β g ∉ WP Phi θ₁ θ₂ v := fun β hβ hb =>
    E.sep itf.jan l1 l2 hy h12 (by linarith) (α := (θ₁ + θ₂) / 2) ⟨by linarith, by linarith⟩
      hβ one_pos hg isPreconnected_connectedComponentIn hmid hb
      (by rw [← cut_eq]; exact hsub)
  refine ⟨?_, ?_⟩
  · by_contra! h2
    rcases h2.eq_or_lt with rfl | h2
    · exact hsub h (Or.inl (Or.inl ⟨g, hg, rfl⟩))
    · refine hno (φ + 1) ⟨by linarith, by linarith⟩ ?_
      have := E.add φ 1 hg
      rw [Int.cast_one] at this; rwa [this]
  · by_contra! h2
    rcases h2.eq_or_lt with rfl | h2
    · exact hsub h (Or.inl (Or.inr ⟨g, hg, rfl⟩))
    · exact hno φ ⟨h2, by linarith⟩ h

/-- only the two rays land at the root -/
lemma root_only (P : Po n t t' r) (hφ : φ ∈ Ioo t t') (hr : IsRat φ) (h : PLands Phi φ r) :
    False := by
  obtain ⟨p, q, y, l, D, hl, hq, e, -⟩ := root_data P
  obtain ⟨s, s', A⟩ := itf.arc D hl hq (by rw [e]; exact P.two_le)
  have rat : ∀ {x : ℝ}, IsRat x → PLands Phi x r → 0 < x → x < 1 → x = s ∨ x = s' :=
    fun {x} hx hl' h0 h1 => by
    have a1 := A.pos; have a2 := A.lt; have a3 := A.lt_one
    obtain ⟨k, hk⟩ := itf.only_rat cuspU (Near.schottky Uz.planeUnif) D hl hq A hx hl'
    have k0 : k = 0 :=
      by
      have b1 : (k : ℝ) < 1 := by rcases hk with hk | hk <;> linarith
      have b2 : (-1 : ℝ) < k := by rcases hk with hk | hk <;> linarith
      have b1 : k < 1 := by exact_mod_cast b1
      have b2 : -1 < k := by exact_mod_cast b2
      omega
    rw [k0] at hk; simpa using hk
  have hp : ∀ {x : ℝ}, (∃ m : ℤ, 2 ^ n * x = x + m) → IsRat x := fun ⟨m, hm⟩ =>
    ⟨0, n, npos P, m, by simpa using hm⟩
  have p1 := P.pos; have p2 := P.lt; have p3 := P.lt_one; have p4 := hφ.1; have p5 := hφ.2
  have h1 := rat (hp P.per) P.lands p1 (by linarith)
  have h2 := rat (hp P.per') P.lands' (by linarith) p3
  have h3 := rat hr h (by linarith) (by linarith)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> linarith

/-- the angle of `land2` is rational -/
lemma per2 (P : Po n t t' r) (h : ∃ i, ∃ k : ℤ, 2 ^ m * φ = 2 ^ i * t + k) :
    ∃ a : ℤ, 2 ^ (m + n) * φ = 2 ^ m * φ + a :=
  by
  obtain ⟨i, k, hk⟩ := h
  obtain ⟨p, hp⟩ := P.per
  refine ⟨2 ^ i * p + 2 ^ n * k - k, ?_⟩
  rw [pow_add]
  push_cast
  linear_combination (2 ^ n - 1) * hk + 2 ^ i * hp

/-- the dynamic ray in the wake -/
lemma dyn2 (P : Po n t t' r) (h : ∃ i, ∃ k : ℤ, 2 ^ m * φ = 2 ^ i * t + k) (hc : c ∈ M)
    (hw : c ∈ WP Phi t t' r) :
    ∃ w,
      Ld (Rb c) φ w ∧
        (f c)^[n] ((f c)^[m] w) = (f c)^[m] w ∧ 1 < ‖deriv (f c)^[n] ((f c)^[m] w)‖ :=
  by
  have hn := npos P
  obtain ⟨a, ha⟩ := per2 P h
  obtain ⟨w, hw'⟩ := itf.rays.land c hc φ m n hn ⟨a, ha⟩
  have hw' : Ld (Rb c) φ w := hw'
  obtain ⟨i, k, hk⟩ := h
  obtain ⟨hD, -, y, y1, -, y2⟩ := wp_sub P hw
  obtain ⟨x, hx, hfx, -⟩ := DynR.lands itf.boe hD hn P.per
  obtain rfl : x = y := tendsto_nhds_unique hx y1
  have h1 : Ld (Rb c) (2 ^ i * t + k) ((f c)^[i] x) :=
    (itf.dyn hc).ld_add k ((itf.dyn hc).ld_iter ((Yoc.lands_dyr hc).1 y1) i)
  rw [← hk] at h1
  have e : (f c)^[m] w = (f c)^[i] x := tendsto_nhds_unique ((itf.dyn hc).ld_iter hw' m) h1
  refine ⟨w, hw', ?_, ?_⟩
  · rw [e, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfx]
  · rw [e, mult_shift hn hfx]; exact y2

/-- **Landing of a preperiodic parameter ray in the wake.** -/
theorem land2 (P : Po n t t' r) (hφ : φ ∈ Ioo t t') (h : ∃ i, ∃ k : ℤ, 2 ^ m * φ = 2 ^ i * t + k) :
    ∃ v ∈ M, v ∈ WP Phi t t' r ∧ PLands Phi φ v ∧ Ld (Rb v) φ v ∧ (f v)^[m + n] v = (f v)^[m]
        v ∧ 1 < ‖deriv (f v)^[n] ((f v)^[m] v)‖ := by
  have hn := npos P
  have hper := per2 P h
  have hray : ∀ g : ℝ, 0 < g → rayG Phi φ g ∈ WP Phi t t' r := fun g hg => MilS.ray_WP itf.ext
      P.root_mem P.lt (by linarith [P.pos, P.lt_one]) hφ hg
  have hfin : ({r} ∪ {x | z x (m + n + 1) = z x (m + 1)} : Set ℂ).Finite := (finite_singleton
      r).union (pre_finite (by omega))
  have hper0 : ∃ a : ℤ, 2 ^ (m + n) * (2 ^ 0 * φ) = 2 ^ m * (2 ^ 0 * φ) + a := by simpa using hper
  obtain ⟨v, hv, hl⟩ := lands_fin (φ := φ) (hfin.subset (inter_subset_right (s := M)))
      fun c₀ hc hcZ => by
    have hcr : c₀ ≠ r := fun e => hcZ ⟨hc, Or.inl e⟩
    have hcz : z c₀ (m + n + 1) ≠ z c₀ (m + 1) := fun e => hcZ ⟨hc, Or.inr e⟩
    by_cases hw : c₀ ∈ WP Phi t t' r
    · obtain ⟨w, w1, w2, w3⟩ := dyn2 P h hc hw
      by_cases h0 : ∀ i < m, (f c₀)^[i] w ≠ 0
      · refine away (q := 0) hc hn hper0 (by simpa using w1) w3 h0 fun e => hcz ?_
        have e : c₀ = w := e
        rw [← iter_z, ← iter_z, Function.iterate_add_apply, ← Function.iterate_add_apply,
            add_comm, Function.iterate_add_apply]
        rw [← e] at w2; exact w2
      · push Not at h0
        obtain ⟨i, hi, e⟩ := h0
        exfalso; refine hcz ?_
        have e1 : (f c₀)^[m] w = z c₀ (m - i) := by
          change _ = (f c₀)^[m - i] 0
          rw [← e, ← Function.iterate_add_apply]; congr 1; omega
        rw [e1] at w2
        have e2 := congrArg (f c₀)^[i + 1] w2
        have e3 : ∀ j k, (f c₀)^[j] (z c₀ k) = z c₀ (j + k) := fun j k =>
            (Function.iterate_add_apply _ j k _).symm
        rw [e3, e3, e3] at e2
        rwa [show i + 1 + (n + (m - i)) = m + n + 1 by omega, show i + 1 + (m - i) =
            m + 1 by omega] at e2
    · exact ⟨(closure (WP Phi t t' r))ᶜ, isClosed_closure.isOpen_compl.mem_nhds fun h1 => hw
        (wake_lim P hc hcr h1), by
        filter_upwards [self_mem_nhdsWithin] with g hg h1 using h1 (subset_closure (hray g hg))⟩
  have hvM := hv.1
  have hvr : v ≠ r := fun e => root_only P hφ ⟨m, n, hn, hper⟩ (e ▸ hl)
  have hvw : v ∈ WP Phi t t' r := wake_lim P hvM hvr (mem_closure_of_tendsto hl (by
      filter_upwards [self_mem_nhdsWithin] with g hg using hray g hg))
  obtain ⟨w, w1, w2, w3⟩ := dyn2 P h hvM hvw
  have hstop : ∀ {q l : ℕ} {u : ℂ}, (∃ a : ℤ, 2 ^ (l + n) * (2 ^ q * φ) = 2 ^ l * (2 ^ q * φ) + a)
      → Ld (Rb v) (2 ^ q * φ) u → 1 < ‖deriv (f v)^[n] ((f v)^[l] u)‖ → (∀ i < l, (f v)^[i] u ≠ 0)
      → (f v)^[q] v = u := fun h1 h2 h3 h4 => by
    by_contra hne
    obtain ⟨U, hU, h5⟩ := away hvM hn h1 h2 h3 h4 hne
    obtain ⟨g, h6, h7⟩ := (h5.and (hl.eventually hU)).exists
    exact h6 h7
  have horb : ∀ i, (f v)^[i] ((f v)^[m] w) ≠ 0 := orb_ne hn w2 w3
  -- the orbit of `w` avoids `0`
  have h0 : ∀ i < m, (f v)^[i] w ≠ 0 := by
    by_contra! hcon
    classical
    have hex : ∃ j, j ≤ m ∧ ∀ i, j ≤ i → (f v)^[i] w ≠ 0 := ⟨m, le_rfl, fun i hi e => horb (i - m)
        (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi]; exact e)⟩
    obtain ⟨j1, j2⟩ := Nat.find_spec hex
    obtain ⟨i, hi, hi0⟩ := hcon
    have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun e => j2 i (by omega) hi0
    obtain ⟨q, hq⟩ : ∃ q, Nat.find hex = q + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hq0 : (f v)^[q] w = 0 := by
      by_contra hne
      refine Nat.find_min hex (m := q) (by omega) ⟨by omega, fun i hi => ?_⟩
      rcases hi.eq_or_lt with rfl | hi
      · exact hne
      · exact j2 i (by omega)
    rw [hq] at j1 j2
    have hqv : (f v)^[q + 1] w = v := by rw [Function.iterate_succ_apply', hq0]; simp [f]
    have hshift : ∀ i, (f v)^[i] v = (f v)^[i + (q + 1)] w := fun i => by rw
        [Function.iterate_add_apply, hqv]
    have hlq : Ld (Rb v) (2 ^ (q + 1) * φ) v := by
      have h1 := (itf.dyn hvM).ld_iter w1 (q + 1)
      rwa [hqv] at h1
    have h1 : (f v)^[q + 1] v = v := by
      refine hstop (q := q + 1) (l := m - (q + 1)) ?_ hlq ?_ fun i _ => ?_
      · obtain ⟨a, ha⟩ := hper
        refine ⟨a, ?_⟩
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, show m - (q + 1) + n + (q + 1) =
            m + n by omega, show m - (q + 1) + (q + 1) = m by omega, ha]
      · rw [hshift, show m - (q + 1) + (q + 1) = m by omega]; exact w3
      · rw [hshift]; exact j2 _ (by omega)
    have h2 : (f v)^[q] v = 0 := by
      have h3 : f v ((f v)^[q] v) = v := by rw [← Function.iterate_succ_apply' (f v)]; exact h1
      have h4 : ((f v)^[q] v) ^ 2 = 0 := by
        have he : ((f v)^[q] v) ^ 2 + v = v := h3
        linear_combination he
      exact pow_eq_zero_iff two_ne_zero |>.1 h4
    exact j2 (q + (q + 1)) (by omega) (by rw [Function.iterate_add_apply, hqv, h2])
  obtain rfl : v = w := hstop (q := 0) hper0 (by simpa using w1) w3 h0
  exact ⟨v, hvM, hvw, hl, w1, by rw [add_comm, Function.iterate_add_apply]; exact w2, w3⟩

end MLC.Tr
