/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnIC
public import LeanPool.MandelbrotLocalConnectivity.LevA
public import LeanPool.MandelbrotLocalConnectivity.StrI
public import LeanPool.MandelbrotLocalConnectivity.TnFG

/-!
# Tuning of periodic angles: `Tun.TuneRay`

Paper proof: `notes-review/TunRays-proof.md`, section I. `c` is the landing point of the parameter
ray of the tuned angle (`TnI.mem_co`), `y₁` the parameter of the hybrid class of `f_c^n`, `ψ = ψ₀
∘ f_c^{n-1}` the conjugacy at the critical value. The rays of the tuned angles at the parabolic
point `w` correspond to
the rays of the angles at `w₁ = ψ(w)` for `f_{y₁}` (`TnI.Ctx.angle`), with the same order, and the
last digits show that the pair of neighbours around `c` corresponds to the pair of neighbours
around `y₁` (`same_pair`).
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.TnI
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.FinOrb MLC.MilS MLC.ParamFacts
open MLC.Tun (Po Co HRes q4)
open MLC.Prim (fill)
open MLC.Btt (Rb Phi)

variable {n μ ν : ℕ} {t t' s s' : ℝ} {r c w : ℂ} {a b : ℕ → ℕ} {A B : ℕ}

/-! ## 1. Digits: constant sequences, common periods -/

lemma T_const0 (E : Ends n A B t t') (h : Dg a μ) (h0 : ∀ i, a i = 0) : T n A B a μ = t := by
  have h1 := T_step (A := A) (B := B) E.hn h
  have e : sh a 1 = a := funext fun i => by simp only [sh, h0]
  have hQ : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two E.hn.ne'
  rw [e, ite_eq_left (h0 0), E.A_eq] at h1
  have h2 : (2 ^ n - 1) * (T n A B a μ - t) = 0 := by linear_combination h1
  have := (mul_eq_zero.1 h2).resolve_left (sub_pos.2 hQ).ne'
  linarith

lemma T_const1 (E : Ends n A B t t') (h : Dg a μ) (h0 : ∀ i, a i = 1) : T n A B a μ = t' := by
  have h1 := T_step (A := A) (B := B) E.hn h
  have e : sh a 1 = a := funext fun i => by simp only [sh, h0]
  have hQ : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two E.hn.ne'
  rw [e, ite_eq_right (by rw [h0]; exact one_ne_zero), E.B_eq] at h1
  have h2 : (2 ^ n - 1) * (T n A B a μ - t') = 0 := by linear_combination h1
  have := (mul_eq_zero.1 h2).resolve_left (sub_pos.2 hQ).ne'
  linarith

lemma Dg.per_mul (h : Dg a μ) (i k : ℕ) : a (i + k * μ) = a i := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_mul, one_mul, ← add_assoc, h.per, ih]

lemma Dg.last (h : Dg a μ) {k : ℕ} (hk : 0 < k) : a (μ * k - 1) = a (μ - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := h.pos
  rw [show μ * (j + 1) - 1 = μ - 1 + j * μ by rw [mul_add, mul_one, mul_comm j]; omega, h.per_mul]

lemma Dg.mul' (h : Dg a μ) {k : ℕ} (hk : 0 < k) : Dg a (k * μ) := by rw [mul_comm]; exact h.mul hk

/-- an angle strictly between `0` and `1` -/
lemma T01 (h : Dg a μ) (h0 : ¬∀ i, a i = 0) (h1 : ¬∀ i, a i = 1) :
    0 < T 1 0 1 a μ ∧ T 1 0 1 a μ < 1 :=
  ⟨(T_bd ends01 h).1.lt_of_ne fun e => h0 (T_eq_left ends01 h e.symm),
    (T_bd ends01 h).2.lt_of_ne fun e => h1 (T_eq_right ends01 h e)⟩

/-- binary digits, with a sequence that is not constant -/
lemma bin' (hμ : 0 < μ) {u : ℝ} (h0 : 0 < u) (h1 : u < 1)
    (hper : ∃ k : ℤ, 2 ^ μ * u = u + k) :
    ∃ a, Dg a μ ∧ u = T 1 0 1 a μ ∧ (¬∀ i, a i = 0) ∧ ¬∀ i, a i = 1 :=
  by
  obtain ⟨a, ha, e⟩ := bin hμ h0 h1 hper
  exact
    ⟨a, ha, e, fun h => h0.ne' (e.trans (T_const0 ends01 ha h)), fun h =>
      h1.ne (e.trans (T_const1 ends01 ha h))⟩

/-- the ray above, with the last digit in front -/
lemma half (hc : c ∈ M) (h : Dg a μ) (hl : Ld (Rb c) (T 1 0 1 a μ) w) :
    Ld (Rb c) ((T 1 0 1 a μ + a (μ - 1)) / 2) ((f c)^[μ - 1] w) :=
  by
  have h1 := last_eq ends01 h
  have h2 := land_sh hc ends01 h hl (μ - 1)
  rw [one_mul] at h2
  have e : T 1 0 1 (sh a (μ - 1)) μ = (T 1 0 1 a μ + a (μ - 1)) / 2 :=
    by
    rcases h.bit (μ - 1) with h3 | h3
    · rw [ite_eq_left h3] at h1; rw [h3]; push_cast at h1 ⊢; linarith
    · rw [ite_eq_right (by omega)] at h1; rw [h3]; push_cast at h1 ⊢; linarith
  rwa [e] at h2

/-! ## 2. The pair around the critical value -/

/-- the comparison of two pairs at one point -/
lemma pair_core (hc : c ∈ M) {P : ℂ} (hP : P ∈ fill c) (hP0 : P ≠ 0) {x x' u u' : ℝ}
    {d d' e e' : ℕ} (p1 : 0 < u) (p2 : u < u') (p3 : u' < 1) (b1 : 0 ≤ x) (b2 : x < x')
    (b3 : x' < 1) (hd : d = 0 ∨ d = 1) (hd' : d' = 0 ∨ d' = 1) (he : e = 0 ∨ e = 1)
    (he' : e' = 0 ∨ e' = 1) (hdd : d ≠ d') (hee : e ≠ e') (l1 : Ld (Rb c) ((x + d) / 2) P)
    (l2 : Ld (Rb c) ((x' + d') / 2) P) (l3 : Ld (Rb c) ((u + e) / 2) P)
    (l4 : Ld (Rb c) ((u' + e') / 2) P) (na : ¬(u < x ∧ x < u')) (nb : ¬(u < x' ∧ x' < u'))
    (nu : ¬(x < u ∧ u < x')) (nu' : ¬(x < u' ∧ u' < x')) : x = u ∧ x' = u' :=
  by
  rcases le_or_gt u' x with h1 | h1
  · exact (adj hc hP hP0 p2 h1 b2 (by linarith) he he' hd hd' hee hdd l3 l4 l1 l2).elim
  have h2 : x ≤ u := not_lt.1 fun h => na ⟨h, h1⟩
  rcases le_or_gt x' u with h3 | h3
  · exact (adj hc hP hP0 b2 h3 p2 (by linarith) hd hd' he he' hdd hee l1 l2 l3 l4).elim
  have h4 : u' ≤ x' := not_lt.1 fun h => nb ⟨h3, h⟩
  exact
    ⟨h2.lt_or_eq.resolve_left fun h => nu ⟨h, h3⟩,
      (h4.lt_or_eq.resolve_left fun h => nu' ⟨h1, h⟩).symm⟩

/-- the characteristic angles above, in a given common period -/
lemma char_half {N : ℕ} {u u' : ℝ} (hc : c ∈ M) (R : Pr c w N u u') (hν : 0 < ν) :
    ∃ e e' : ℕ,
      (e = 0 ∨ e = 1) ∧
        (e' = 0 ∨ e' = 1) ∧
          e ≠ e' ∧
            Ld (Rb c) ((u + e) / 2) ((f c)^[ν * N - 1] w) ∧
              Ld (Rb c) ((u' + e') / 2) ((f c)^[ν * N - 1] w) :=
  by
  have p1 := R.crit.pos; have p2 := R.crit.lt; have p3 := R.crit.lt_one
  obtain ⟨p, hp, ep, -, -⟩ := bin' R.pos p1 (by linarith) R.crit.per
  obtain ⟨q, hq, eq, -, q1⟩ := bin' R.pos (by linarith) p3 R.crit.per'
  have hp' : Dg p (ν * N) := hp.mul' hν; have hq' : Dg q (ν * N) := hq.mul' hν
  have ep' : u = T 1 0 1 p (ν * N) := ep.trans (T_same ends01 hp hp')
  have eq' : u' = T 1 0 1 q (ν * N) := eq.trans (T_same ends01 hq hq')
  have lp := half hc hp' (by rw [← ep']; exact R.crit.land)
  have lq := half hc hq' (by rw [← eq']; exact R.crit.land')
  rw [← ep'] at lp; rw [← eq'] at lq
  exact
    ⟨_, _, hp.bit _, hq.bit _, last_digit R hc ends01 le_rfl le_rfl hp' hq' q1 ep' eq', lp,
      lq⟩

lemma half' (hc : c ∈ M) (h : Dg a ν) {N : ℕ} (hN : 0 < N)
    (hl : Ld (Rb c) (T 1 0 1 a ν) w) :
    Ld (Rb c) ((T 1 0 1 a ν + a (ν - 1)) / 2) ((f c)^[ν * N - 1] w) :=
  by
  have e := T_same ends01 h (h.mul hN)
  have h1 := half hc (h.mul hN) (w := w) (by rw [← e]; exact hl)
  rwa [← e, h.last hN] at h1

/-- the point above the parabolic point is not the critical point -/
lemma up_ne {N : ℕ} {u u' : ℝ} (hc : c ∈ M) (R : Pr c w N u u') (hν : 0 < ν) :
    (f c)^[ν * N - 1] w ≠ 0 := fun h =>
  by
  obtain ⟨D, hD⟩ := R.bas
  have h1 : (f c)^[ν * N] w = w := by
    rw [mul_comm, Function.iterate_mul]
    exact Function.iterate_fixed R.crit.fix _
  have h3 := Nat.mul_pos hν R.pos
  rw [show ν * N = (ν * N - 1) + 1 by omega, Function.iterate_succ_apply', h] at h1
  have h2 : c = w := by rw [← h1]; simp [f]
  have h4 := hD.int hD.mem
  rw [h2] at h4
  exact Tn.not_int hc R.crit.land (by rw [← h2] at h4 ⊢; exact h4)

/--
**Two neighbours at the parabolic point with different last digits are the characteristic angles.**
-/
theorem same_pair {N : ℕ} {u u' : ℝ} (hc : c ∈ M) (R : Pr c w N u u') (ha : Dg a ν)
    (hb : Dg b ν) (hb1 : ¬∀ i, b i = 1) (hla : Ld (Rb c) (T 1 0 1 a ν) w)
    (hlb : Ld (Rb c) (T 1 0 1 b ν) w) (hlt : T 1 0 1 a ν < T 1 0 1 b ν)
    (hd : a (ν - 1) ≠ b (ν - 1))
    (hnone :
      ∀ x : ℝ,
        0 < x →
          x < 1 →
            (∃ N, 0 < N ∧ ∃ k : ℤ, 2 ^ N * x = x + k) →
              T 1 0 1 a ν < x → x < T 1 0 1 b ν → ¬Ld (Rb c) x w) :
    T 1 0 1 a ν = u ∧ T 1 0 1 b ν = u' :=
  by
  have p1 := R.crit.pos; have p2 := R.crit.lt; have p3 := R.crit.lt_one
  obtain ⟨e, e', he, he', hee, l3, l4⟩ := char_half hc R ha.pos
  have b2 := T_bd ends01 hb
  have b3 : T 1 0 1 b ν < 1 := b2.2.lt_of_ne fun e => hb1 (T_eq_right ends01 hb e)
  exact
    pair_core hc ((itf.dyn hc).mem_iter R.crit.mem _) (up_ne hc R ha.pos) p1 p2 p3
      (T_bd ends01 ha).1 hlt b3 (ha.bit _) (hb.bit _) he he' hd hee (half' hc ha R.pos hla)
      (half' hc hb R.pos hlb) l3 l4 (fun h => R.crit.none _ h hla)
      (fun h => R.crit.none _ h hlb)
      (fun h => hnone u p1 (by linarith) ⟨N, R.pos, R.crit.per⟩ h.1 h.2 R.crit.land)
      (fun h => hnone u' (by linarith) p3 ⟨N, R.pos, R.crit.per'⟩ h.1 h.2 R.crit.land')

/-! ## 3. The conjugacy at the critical value -/

variable {y y' α e : ℂ} {K N₀ U' U Nb : Set ℂ} {Φ bb ψ₀ : ℂ → ℂ} {ε H : ℝ} {y₁ : M}

section
variable (Q : Pb.Act n t t' c y₁ y y' K Φ bb ε Nb α U' U e ψ₀ N₀ H)
include Q

lemma kn_mem {z : ℂ} (hz : z ∈ K) : (f c)^[n - 1] z ∈ N₀ :=
  Q.sub₀ (by rw [Q.kn]; exact mem_image_of_mem _ hz)

lemma K_maps {z : ℂ} (hz : z ∈ K) : (f c)^[n] z ∈ K := by rw [Q.K_eq] at hz ⊢; exact Kf_maps hz

lemma psi_cont {z : ℂ} (hz : z ∈ K) : ContinuousAt (fun z => ψ₀ ((f c)^[n - 1] z)) z :=
  ContinuousAt.comp (f := (f c)^[n - 1]) (g := ψ₀)
    (Q.qc.cont.continuousAt (Q.qc.isOpen.mem_nhds (kn_mem Q hz)))
    (Pseudo.f_iter_diff c _).continuous.continuousAt

lemma psi_inj {z x : ℂ} (hz : z ∈ K) (hx : x ∈ K)
    (h : ψ₀ ((f c)^[n - 1] z) = ψ₀ ((f c)^[n - 1] x)) : z = x :=
  by
  have h1 : ∀ v ∈ K, v ∈ U' := fun v hv => by rw [Q.K_eq] at hv; exact hv 0
  exact Q.inj (h1 z hz) (h1 x hx) (Q.qc.inj (kn_mem Q hz) (kn_mem Q hx) h)

lemma psi_conj {z : ℂ} (hz : z ∈ K) (k : ℕ) :
    (f c)^[n * k] z ∈ K ∧
      (f y₁)^[k] (ψ₀ ((f c)^[n - 1] z)) = ψ₀ ((f c)^[n - 1] ((f c)^[n * k] z)) :=
  by
  induction k with
  | zero => exact ⟨hz, rfl⟩
  | succ k
    ih =>
    have h1 : (f c)^[n * (k + 1)] z = (f c)^[n] ((f c)^[n * k] z) := by
      rw [← Function.iterate_add_apply]; congr 2; ring
    have h2 := K_maps Q ih.1
    refine ⟨h1 ▸ h2, ?_⟩
    have h3 :
      (f c)^[n] ((f c)^[n - 1] ((f c)^[n * k] z)) =
        (f c)^[n - 1] ((f c)^[n] ((f c)^[n * k] z)) :=
      Function.Commute.iterate_iterate_self (f c) n (n - 1) _
    rw [Function.iterate_succ_apply', ih.2, h1, ← h3,
      Q.conj₀ _ (kn_mem Q ih.1) (by rw [h3]; exact kn_mem Q h2)]

/-- the critical value -/
lemma psi_val (hy₁ : Tun.HRes c n y₁) : ψ₀ ((f c)^[n - 1] c) = y₁ :=
  by
  have hn := Q.D.crit.hn
  have h0 : (0 : ℂ) ∈ Tun.Kn c n := by obtain ⟨V, W, h1, h2⟩ := hy₁; exact ⟨V, W, h1, h2.1,
      h2.2.1, h2.1⟩
  have e1 : (f c)^[n] 0 = (f c)^[n - 1] c :=
    by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Function.iterate_succ_apply]
    simp [f]
  have hc1 : (f c)^[n] 0 ∈ N₀ := by rw [e1]; exact kn_mem Q Q.val
  have hg : Continuous (f c)^[n] := (Pseudo.f_iter_diff c n).continuous
  have hN : N₀ ∩ (f c)^[n] ⁻¹' N₀ ∈ 𝓝 (0 : ℂ) :=
    inter_mem (Q.qc.isOpen.mem_nhds (Q.sub₀ h0))
      (hg.continuousAt.preimage_mem_nhds (Q.qc.isOpen.mem_nhds hc1))
  have h2 : ψ₀ 0 = 0 :=
    Lev.crit_zero (g := (f c)^[n]) (y := y₁) hN
      (Q.qc.cont.continuousAt (Q.qc.isOpen.mem_nhds (Q.sub₀ h0)))
      (Q.qc.inj.mono inter_subset_left) (fun z => Pseudo.f_iter_even c z hn) fun z hz =>
      Q.conj₀ z hz.1 hz.2
  rw [← e1, Q.conj₀ 0 (Q.sub₀ h0) hc1, h2]; simp [f]

/-- **The multiplier `1` is preserved.** -/
lemma psi_mult {m : ℕ} (hw : w ∈ K) (hf : (f c)^[n * m] w = w)
    (hd : deriv (f c)^[n * m] w = 1) (hm : 0 < m) :
    deriv (f y₁)^[m] (ψ₀ ((f c)^[n - 1] w)) = 1 :=
  by
  have hn := Q.D.crit.hn
  set x := (f c)^[n - 1] w with hx
  have hxf : (f c)^[n * m] x = x := by
    rw [hx, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hf]
  have hxd : deriv (f c)^[n * m] x = 1 := by
    rw [hx, Tn.mult_shift (Nat.mul_pos hn hm) hf, hd]
  have hit : ∀ i, (f c)^[n * i] x ∈ N₀ := fun i => by
    rw [hx, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply];
    exact kn_mem Q (psi_conj Q hw i).1
  set W : Set ℂ := ⋂ i ∈ Finset.range (m + 1), (f c)^[n * i] ⁻¹' N₀ with hW
  have hWo : IsOpen W :=
    isOpen_biInter_finset fun i _ =>
      Q.qc.isOpen.preimage (Pseudo.f_iter_diff c _).continuous
  have hWm : ∀ z ∈ W, ∀ i ≤ m, (f c)^[n * i] z ∈ N₀ := fun z hz i hi =>
    mem_iInter₂.1 hz i (Finset.mem_range.2 (by omega))
  have hWN : W ⊆ N₀ := fun z hz => hWm z hz 0 (Nat.zero_le _)
  have hcj : ∀ z ∈ W, ∀ i ≤ m, ψ₀ ((f c)^[n * i] z) = (f y₁)^[i] (ψ₀ z) := fun z hz i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      have h1 : (f c)^[n * (i + 1)] z = (f c)^[n] ((f c)^[n * i] z) := by
        rw [← Function.iterate_add_apply]; congr 2; ring
      rw [Function.iterate_succ_apply', ← ih (by omega), h1,
        Q.conj₀ _ (hWm z hz i (by omega)) (by rw [← h1]; exact hWm z hz _ hi)]
  have hdet : ∀ᵐ z, z ∈ W → 0 < (fderiv ℝ ψ₀ z).det :=
    by
    have h1 := Q.det
    rw [ae_restrict_iff' Q.qc.isOpen.measurableSet] at h1
    filter_upwards [h1] with z hz h2 using hz (hWN h2)
  have h9 :=
    TnF.mult_eq (F := (f c)^[n * m]) (g := (f y₁)^[m]) (h := ψ₀) (x := x)
      ⟨hWo, Q.qc.cont.mono hWN, Q.qc.inj.mono hWN, fun z hz => Q.qc.met z (hWN hz)⟩ hdet
      (Pseudo.f_iter_diff c _) (Pseudo.f_iter_diff _ _) (mem_iInter₂.2 fun i _ => hit i) hxf
      (fun z hz _ => hcj z hz m le_rfl) (by rw [hxd]; exact one_ne_zero)
      (Or.inl (by rw [hxd, norm_one]))
  rw [h9, hxd]

/-- points of `K` by their orbits -/
lemma K_of {z : ℂ} (hz : z ∈ fill c)
    (h : ∀ k, (f c)^[n * k] z ∈ closure (Sec' (Rb c) n y y' t t')) : z ∈ K :=
  by
  rw [Q.K_eq, Q.D.Kf]
  exact ⟨hz, fun k => by rw [← Function.iterate_mul]; exact h k⟩

/-- **The rays of the tuned angles and of the angles.** -/
theorem angle_T (E : Ends n A B t t') (ha : Dg a ν) {z : ℂ} (hz : z ∈ K)
    (hl : Ld (Rb c) (T n A B a ν) z) : Ld (Rb y₁) (T 1 0 1 a ν) (ψ₀ ((f c)^[n - 1] z)) :=
  by
  have h1 :=
    TnI.Ctx.angle Q.X y₁.property (ψ := fun z => ψ₀ ((f c)^[n - 1] z)) Q.coord hz (psi_cont Q hz)
      hl ha.pos (T_per E ha) (a := a) fun i _ =>
      by
      obtain ⟨k, hk⟩ := T_iter E ha i
      obtain ⟨g1, g2⟩ := T_mem E (ha.sh i)
      have e : sh a i 0 = a i := by simp [sh]
      rw [e] at g1 g2
      rcases ha.bit i with h | h
      · exact Or.inl ⟨h, k, by rw [hk]; exact g1 h⟩
      · exact Or.inr ⟨h, k, by rw [hk]; exact g2 h⟩
  rwa [T, one_mul, dig_eq a ha.bit]

end

/-! ## 4. The theorem for sequences -/

/-- **An angle at the parabolic point has digits.** -/
lemma digs {y y' w : ℂ} (hS : Pb.SD c n y t t' y') (E : Ends n A B t t') (hwy : w ≠ y)
    (hin : ∀ k, (f c)^[n * k] w ∈ Sec' (Rb c) n y y' t t') {N : ℕ} (hN : 0 < N) {σ : ℝ}
    (h0 : 0 < σ) (h1 : σ < 1) (hper : ∃ k : ℤ, 2 ^ N * σ = σ + k) (hl : Ld (Rb c) σ w) :
    ∃ b, Dg b N ∧ σ = T n A B b N ∧ (¬∀ i, b i = 0) ∧ ¬∀ i, b i = 1 :=
  by
  have hd := hS.ell
  have p1 := hS.C.pos; have p3 := hS.C.lt_one
  obtain ⟨-, -, -, hL, hL2⟩ := Pb.num hS
  have ho : IsOpen (Sec' (Rb c) n y y' t t') :=
    hS.four_closed.isOpen_compl.connectedComponentIn
  have hk :
    ∀ i,
      ∃ k : ℤ,
        2 ^ (n * i) * σ + k ∈ Ioo t (t + (t' - t) / 2 ^ n) ∨
          2 ^ (n * i) * σ + k ∈ Ioo (t' - (t' - t) / 2 ^ n) t' :=
    fun i =>
    by
    obtain ⟨u, hu, hu0⟩ :=
      (((hS.X.ld_iter hl (n * i)).eventually (ho.mem_nhds (hin i))).and
          self_mem_nhdsWithin).exists
    exact hS.angle_sec' hu0 hu
  have hσ : σ ∈ Icc t t' := by
    obtain ⟨k, hk⟩ := hk 0
    rw [mul_zero, pow_zero, one_mul] at hk
    have h2 : σ + k ∈ Ioo t t' := by
      rcases hk with h | h <;> constructor <;> linarith [h.1, h.2]
    have h3 : k = 0 := Pb.int_abs (by linarith [h2.1]) (by linarith [h2.2])
    rw [h3, Int.cast_zero, add_zero] at h2
    exact ⟨h2.1.le, h2.2.le⟩
  have hper' : ∃ k : ℤ, 2 ^ (n * N) * σ = σ + k :=
    by
    obtain ⟨m, h⟩ :=
      RayL.per_mul (N := 2) (θ := σ) (p := N)
        (by obtain ⟨k, hk⟩ := hper; exact ⟨k, by exact_mod_cast hk⟩) n
    exact ⟨m, by rw [Nat.mul_comm]; exact_mod_cast h⟩
  obtain ⟨b, hb, e⟩ :=
    digits E hN hσ hd.2 hper' fun i =>
      by
      obtain ⟨k, h | h⟩ := hk i
      · exact ⟨k, Or.inl ⟨h.1.le, h.2.le⟩⟩
      · exact ⟨k, Or.inr ⟨h.1.le, h.2.le⟩⟩
  refine ⟨b, hb, e, fun h => hwy ?_, fun h => hwy ?_⟩
  · rw [T_const0 E hb h] at e; exact Dyn.ld_unique (e ▸ hl) hS.C.land
  · rw [T_const1 E hb h] at e; exact Dyn.ld_unique (e ▸ hl) hS.C.land'

/-- a periodic ray lands -/
lemma per_land (hc : c ∈ M) {m : ℕ} (hm : 0 < m) {θ : ℝ} (hθ : ∃ a : ℤ, 2 ^ m * θ = θ + a) :
    ∃ x, Ld (Rb c) θ x :=
  by
  obtain ⟨x, -, hx⟩ := RayL.ray_lands (Btt.boett hc) hm hθ
  exact ⟨x, hx⟩

/-- **The angles at `w₁` between the two tuned ones.** -/
lemma none_between {w : ℂ} {K : Set ℂ} {y y' α e : ℂ} {N₀ U' U Nb : Set ℂ} {Φ bb ψ₀ : ℂ → ℂ}
    {ε H : ℝ} {y₁ : M} (Q : Pb.Act n t t' c y₁ y y' K Φ bb ε Nb α U' U e ψ₀ N₀ H)
    (hc : c ∈ M) (E : Ends n A B t t') (hw : w ∈ K) (ha : Dg a ν) (hb : Dg b ν)
    (a1 : ¬∀ i, a i = 1) (b1 : ¬∀ i, b i = 1)
    (hnone : ∀ x ∈ Ioo (T n A B a ν) (T n A B b ν), ¬Ld (Rb c) x w) {x : ℝ} (h0 : 0 < x)
    (h1 : x < 1) (hx : ∃ N, 0 < N ∧ ∃ k : ℤ, 2 ^ N * x = x + k) (hx1 : T 1 0 1 a ν < x)
    (hx2 : x < T 1 0 1 b ν) : ¬Ld (Rb y₁) x (ψ₀ ((f c)^[n - 1] w)) := fun hl =>
  by
  obtain ⟨N, hN, hk⟩ := hx
  obtain ⟨v, hv, ev, v0, v1⟩ := bin' hN h0 h1 hk
  obtain ⟨z, hz⟩ := per_land hc (Nat.mul_pos E.hn hN) (T_per E hv)
  have hzK : z ∈ K := K_of Q (Q.X.A.land_K hz) (orb_in hc Q.X.A E hv v0 v1 hz)
  have h2 := angle_T Q E hv hzK hz
  rw [← ev] at h2
  have h3 : z = w := psi_inj Q hzK hw (Dyn.ld_unique h2 hl)
  have hν := ha.pos
  have ha' := ha.mul hN; have hb' := hb.mul hN; have hv' := hv.mul' hν
  rw [ev, T_same ends01 ha ha', T_same ends01 hv hv'] at hx1
  rw [ev, T_same ends01 hb hb', T_same ends01 hv hv'] at hx2
  refine hnone (T n A B v N) ⟨?_, ?_⟩ (h3 ▸ hz)
  · rw [T_same E ha ha', T_same E hv hv']; exact T_mono ends01 E ha' hv' a1 v1 hx1
  · rw [T_same E hb hb', T_same E hv hv']; exact T_mono ends01 E hv' hb' v1 b1 hx2

/-- the parabolic point of `f_{y₁}` is the limit of the critical value -/
lemma base_eq {w v : ℂ} {K : Set ℂ} {y y' α e : ℂ} {N₀ U' U Nb : Set ℂ} {Φ bb ψ₀ : ℂ → ℂ}
    {ε H : ℝ} {y₁ : M} (Q : Pb.Act n t t' c y₁ y y' K Φ bb ε Nb α U' U e ψ₀ N₀ H)
    (hy₁ : Tun.HRes c n y₁) (hw : w ∈ K) {N N₁ : ℕ} {u u' : ℝ} (R : Pr c w N s s')
    (R₁ : Pr y₁ v N₁ u u') : v = ψ₀ ((f c)^[n - 1] w) :=
  by
  have hn := Q.D.crit.hn; have hN := R.pos; have hN₁ := R₁.pos
  have t1 : Tendsto (fun k => n * N₁ * k) atTop atTop :=
    tendsto_id.const_mul_atTop' (Nat.mul_pos hn hN₁)
  have t2 : Tendsto (fun k => N * k) atTop atTop := tendsto_id.const_mul_atTop' hN
  have h1 := (psi_cont Q hw).tendsto.comp (R.lim.comp t1)
  have h2 := R₁.lim.comp t2
  refine tendsto_nhds_unique (h2.congr fun k => ?_) h1
  have h3 := (psi_conj Q Q.val (N₁ * (N * k))).2
  rw [psi_val Q hy₁] at h3
  simp only [Function.comp]
  rw [h3]; congr 3; ring

/-- **Tuning of periodic angles**, for sequences of digits. -/
theorem tune_seq (P : Po n t t' r) (E : Ends n A B t t') (ha : Dg a μ) (h0 : ¬ ∀ i, a i = 0)
    (h1 : ¬ ∀ i, a i = 1) :
    ∃ c ∈ Co n t t' r, c ≠ r ∧ PLands Phi (T n A B a μ) c ∧ ∃ y₁ : M, HRes c n y₁ ∧ PLands Phi (T
        1 0 1 a μ) y₁ := by
  obtain ⟨c, w, N, s, s', hPl, hC, hr, R, hθs, hf, hd, hw⟩ := mem_co P E ha h0 h1
  have hc : c ∈ M := hC.1
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : M, HRes c n y₁ := by
    obtain ⟨y, y', α, U', W, e, β, Z⟩ := Tn.exists_zero P hC hr
    obtain ⟨V, hV⟩ := Z.ql
    obtain ⟨y₁, h⟩ := Str.strExists _ W V hV Z.zero Z.conn
    exact ⟨y₁, W, V, hV, Z.zero, Z.conn, h⟩
  refine ⟨c, hC, hr, hPl, y₁, hy₁, ?_⟩
  obtain ⟨y, y', K, Φ, bb, ε, Nb, α, U', U, e, ψ₀, N₀, H, Q⟩ := Pb.exists_act P hC hr hy₁
  have A₀ := Q.X.A
  have hne := never Q.D.crit.fix Q.D.rep ha.pos hf hd
  have horb := orb_in hc A₀ E ha h0 h1 hw
  have hwK : w ∈ K := K_of Q (A₀.land_K hw) horb
  obtain ⟨O, hO⟩ := R.bas
  have hin : ∀ k, (f c)^[n * k] w ∈ Sec' (Rb c) n y y' t t' := fun k => stay hc A₀ hO (A₀.land_K
      hw) Q.D.pull.map' hne horb k (mem_insert _ _)
  -- the digits of the two characteristic angles at `w`
  have q1 := R.crit.pos; have q2 := R.crit.lt; have q3 := R.crit.lt_one
  obtain ⟨p, hp, ep, p0, p1⟩ := digs A₀ E (hne 0) hin R.pos q1 (by linarith) R.crit.per R.crit.land
  obtain ⟨q, hq, eq, -, q1'⟩ := digs A₀ E (hne 0) hin R.pos (by linarith) q3 R.crit.per'
      R.crit.land'
  -- the parabolic point of `f_{y₁}`
  have hθ := T01 ha h0 h1
  have hf₁ : (f y₁)^[μ] (ψ₀ ((f c)^[n - 1] w)) = ψ₀ ((f c)^[n - 1] w) := by rw [(psi_conj Q hwK
      μ).2, hf]
  obtain ⟨N₁, j, u, u', R₁⟩ := exists_pr ha.pos hf₁ (psi_mult Q hwK hf hd ha.pos)
      hθ.1 hθ.2 (angle_T Q E ha hwK hw)
  rw [base_eq Q hy₁ hwK R R₁] at R₁
  -- the two pairs
  have hlt : T 1 0 1 p N < T 1 0 1 q N := T_mono E ends01 hp hq p1 q1'
    (by rw [← ep, ← eq]; exact q2)
  obtain ⟨g1, g2⟩ := same_pair y₁.property R₁ hp hq q1' (angle_T Q E hp hwK (by rw [← ep]; exact
      R.crit.land)) (angle_T Q E hq hwK (by rw [← eq]; exact R.crit.land')) hlt
    (last_digit R hc E P.pos.le P.lt_one.le hp hq q1' ep eq) fun x h0 h1 hx hx1 hx2 =>
        none_between Q hc E hwK hp hq p1 q1' (by rw [← ep, ← eq]; exact R.crit.none)
        h0 h1 hx hx1 hx2
  have key : ∀ {b : ℕ → ℕ}, Dg b N → (¬ ∀ i, b i = 1) → T n A B a μ = T n A B b N → T 1 0 1 a μ =
      T 1 0 1 b N := fun {b} hb b1 h => by
    have ha' := ha.mul R.pos; have hb' := hb.mul' ha.pos
    rw [T_same E ha ha', T_same E hb hb'] at h
    rw [T_same ends01 ha ha', T_same ends01 hb hb', T_inj E ha' hb' h1 b1 h]
  rcases hθs with h | h
  · rw [key hp p1 (h.trans ep), g1]; exact R₁.po.lands
  · rw [key hq q1' (h.trans eq), g2]; exact R₁.po.lands'

/-! ## 5. The theorem for words -/

/-- the periodic sequence of a word -/
def seq (x : List ℕ) : ℕ → ℕ := fun i => x.getD (i % x.length) 0

lemma dg_word (n A B : ℕ) (x : List ℕ) :
    dg n A B (fun i => x.getD i 0) x.length =
      Sib.val n (x.map fun b => if b = 0 then A else B) :=
  by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b
    ih =>
    rw [List.length_append, List.length_singleton, dg, List.map_append, Sib.val_append, ←
      ih]
    have h1 :
      ∀ m ≤ x.length,
        dg n A B (fun i => (x ++ [b]).getD i 0) m = dg n A B (fun i => x.getD i 0) m :=
      fun m => by
      induction m with
      | zero => intro _; rfl
      | succ m ih' =>
        intro hm
        rw [dg, dg, ih' (by omega), List.getD_append _ _ _ _ (by omega)]
    rw [h1 _ le_rfl, List.getD_append_right _ _ _ _ le_rfl]
    simp [Sib.val, mul_comm]

lemma dg_seq (n A B : ℕ) (x : List ℕ) :
    dg n A B (seq x) x.length = Sib.val n (x.map fun b => if b = 0 then A else B) :=
  by
  rw [← dg_word]
  have h1 : ∀ m ≤ x.length, dg n A B (seq x) m = dg n A B (fun i => x.getD i 0) m :=
    fun m => by
    induction m with
    | zero => intro _; rfl
    | succ m ih' =>
      intro hm
      have h2 : seq x m = x.getD m 0 := by
        simp only [seq]
        rw [Nat.mod_eq_of_lt (by omega : m < x.length)]
      rw [dg, dg, ih' (by omega), h2]
  exact h1 _ le_rfl

lemma T_word (n A B : ℕ) (x : List ℕ) :
    T n A B (seq x) x.length = Sib.ang n (x.map fun b => if b = 0 then A else B) := by
  rw [T, dg_seq, Sib.ang, List.length_map]

lemma seq_dg {x : List ℕ} (hx : x ≠ []) (h : ∀ b ∈ x, b = 0 ∨ b = 1) : Dg (seq x) x.length := by
  have hl : 0 < x.length := List.length_pos_iff.2 hx
  refine ⟨hl, fun i => ?_, fun i => by simp only [seq, Nat.add_mod_right]⟩
  have h1 := Nat.mod_lt i hl
  simp only [seq]; rw [List.getD_eq_getElem _ _ h1]; exact h _ (List.getElem_mem h1)

/-- the fixed ray lands at `1/4` -/
lemma land_quarter {θ : ℝ} (hθ : ∃ m : ℤ, 2 ^ 1 * θ = θ + m) {v : ℂ} (h : PLands Phi θ v) :
    v = 1 / 4 := by
  have I := itf
  obtain ⟨r, -, h1, w, -, h3, h4⟩ := DynR.param_lands I.ext I.boe I.dh one_pos hθ
  rw [tendsto_nhds_unique h h1]
  have h5 : deriv (f r)^[1] w = 2 * w := by rw [Function.iterate_one]; unfold f; simp
  rw [h5] at h4
  have h6 : w ^ 2 + r = w := by simpa [f] using h3
  linear_combination h6 + (1 / 4 - w / 2 : ℂ) * h4

/--
**Tuning of periodic angles** (`Tun.TuneRay`): the parameter ray of the tuned angle lands at the
point of the copy whose class is the landing point of the parameter ray of the angle.
-/
theorem tuneRay : Tun.TuneRay := fun n A B r P x hx hb y hy hq =>
  by
  have hn := Tn.npos P
  have hQ : (0 : ℝ) < 2 ^ n - 1 := sub_pos.2 (one_lt_pow₀ one_lt_two hn.ne')
  have E : Ends n A B (A / (2 ^ n - 1)) (B / (2 ^ n - 1)) :=
    ends_of P (by field_simp) (by field_simp)
  have ha := seq_dg hx hb
  have e1 : T 1 0 1 (seq x) x.length = Sib.ang 1 x :=
    by
    rw [T_word]; congr 1
    conv_rhs => rw [← List.map_id x]
    exact List.map_congr_left fun b hb' => by rcases hb b hb' with rfl | rfl <;> simp
  rw [← e1] at hy
  have h0 : ¬∀ i, seq x i = 0 := fun h =>
    hq
      (Subtype.ext
        (land_quarter (θ := 0) ⟨0, by simp⟩ (by rwa [T_const0 ends01 ha h] at hy)))
  have h1 : ¬∀ i, seq x i = 1 := fun h =>
    hq
      (Subtype.ext
        (land_quarter (θ := 1) ⟨1, by norm_num⟩ (by rwa [T_const1 ends01 ha h] at hy)))
  obtain ⟨c, c1, c2, c3, y₁, c4, c5⟩ := tune_seq P E ha h0 h1
  have e : y₁ = y := Subtype.ext (tendsto_nhds_unique c5 hy)
  exact ⟨c, c1, c2, by rw [← T_word]; exact c3, e ▸ c4⟩

end MLC.TnI
