/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnAC

/-!
# The multiplier of the second fixed point near the root of a copy

`c k → r` in the copy, `c k ≠ r`; `a k` is the fixed point of `f^n` in the little filled Julia set
over which no ray fixed by `f^n` lands (`Tn.Zero`). `mult_one`: its multiplier tends to `1`.

Proof. Let `w` be a limit of `a k`, with multiplier `≠ 1`. As `f_r` has only the parabolic cycle,
`w` is repelling. A ray `θ` of `f_r` at `w` is stable, so it lands at `a k`: it lies in `(t, t')`
and is not fixed by `2^n`. So two rays land at `w`, and the orbit of `w` has a critical value
sector `(s, s')`.
The set of parameters for which the rays `s`, `s'` land at a repelling point is open (`to_open`),
contains `r`, and contains parameter rays only of angles in `(s, s')` (`to_angle`). The parameter
rays `t` and `t'` land at `r`, so `s < t < θ < t' < s'`: but `(s, s')` contains no angle of the
orbit of `w` (`no_rep`).
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.TnF
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.Tn MLC.WakeD MLC.MilS MLC.DynR MLC.FinOrb
open MLC.Tun (Po Co HRes q4)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Crossing (rayG cut)
open MLC.Btt (Phi Yb Rb)

variable {n : ℕ} {t t' : ℝ} {r c : ℂ}

/-- **No ray of `(t, t')` with a longer period lands at a repelling fixed point of `f_r^n`.** -/
theorem no_rep (P : Po n t t' r) {w : ℂ} (hw : (f r)^[n] w = w) (hrep : 1 < ‖deriv (f r)^[n] w‖)
    {θ : ℝ} (hl : Lands Rb r θ w) (hθ : θ ∈ Ioo t t') (hp : ∃ p : ℕ, 0 < p ∧ ∃ m : ℤ, 2 ^ p * θ =
    θ + m) (h2 : ¬ ∃ m : ℤ, 2 ^ n * θ = θ + m) : False := by
  classical
  have I := itf
  have hrM := P.root_mem
  have X := I.dyn hrM
  have hn := npos P
  -- the exact period of `θ`
  set N := Nat.find hp with hN
  obtain ⟨hN0, hNp⟩ := Nat.find_spec hp
  have hper : PerAng N θ := ⟨hNp, fun k hk hkN m hm => Nat.find_min hp hkN ⟨hk, m, hm⟩⟩
  have hl' : Lands Rb r (2 ^ n * θ) w := by have := X.ld_iter hl n; rwa [hw] at this
  obtain ⟨j, s, s', C, -⟩ := sector_orb I.jan I.rays I.boe I.eq I.land hrM hN0 hper hl hl' fun m
      hm => h2 ⟨m, hm⟩
  obtain ⟨-, hfix, -, -⟩ := orbit_data I.jan I.rays I.boe I.eq I.land hrM hN0 hNp hl
  have hrep' : 1 < ‖deriv (f r)^[N] ((f r)^[j] w)‖ := by
    rw [mult_shift hN0 hfix]
    have e1 := deriv_pow (c := r) hw N
    have e2 := deriv_pow (c := r) hfix n
    rw [Nat.mul_comm] at e2
    have h3 : 1 < ‖deriv (f r)^[N] w‖ ^ n := by
      rw [← norm_pow, ← e2, e1, norm_pow]
      exact one_lt_pow₀ hrep hN0.ne'
    exact (one_lt_pow_iff_of_nonneg (norm_nonneg _) hn.ne').1 h3
  have Q := pair_of I.jan I.rays I.boe I.eq I.land hrM C
  have hTo := to_of I.boe I.eq hrM C hrep'
  have key : ∀ x : ℝ, 0 < x → x < 1 → PLands Phi x r → x ∈ Ioo s s' := fun x h0 h1 hx => by
    obtain ⟨g, hg, hg0⟩ := ((hx.eventually ((to_open I.boe Q).mem_nhds hTo)).and
        self_mem_nhdsWithin).exists
    obtain ⟨m, hm⟩ := to_angle I.boe I.ext I.dh I.jan Q hg0 hg
    have a1 := Q.pos; have a2 := Q.lt_one
    have b1 : (m : ℝ) < 1 := by linarith [hm.2]
    have b2 : (-1 : ℝ) < m := by linarith [hm.1]
    have b1 : m < 1 := by exact_mod_cast b1
    have b2 : -1 < m := by exact_mod_cast b2
    have b3 : m = 0 := by omega
    rw [b3] at hm; simpa using hm
  have h4 := key t P.pos (P.lt.trans P.lt_one) P.lands
  have h5 := key t' (P.pos.trans P.lt) P.lt_one P.lands'
  have hback : (f r)^[N * j - j] ((f r)^[j] w) = w := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hN0),
        Function.iterate_mul, Function.iterate_fixed hfix]
  have h6 : Ld (Rb r) θ ((f r)^[N * j - j] ((f r)^[j] w)) := by rw [hback]; exact hl
  exact disjoint_left.1 (X.orbit_ry I.jan C _ h6) (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)
      (X.mem_sec C.mem C.lt (by linarith [C.pos, C.lt_one]) ⟨h4.1.trans hθ.1, hθ.2.trans h5.2⟩
      one_pos)

/-- a fixed point of `f_r^n` is repelling, or its multiplier is `1` -/
lemma rep_or_one (P : Po n t t' r) {w : ℂ} (hw : (f r)^[n] w = w)
    (h1 : deriv (f r)^[n] w ≠ 1) : 1 < ‖deriv (f r)^[n] w‖ :=
  by
  by_contra! hle
  obtain ⟨p, q, y, l, D, hl, hq, e, C, hd⟩ := root_data P
  obtain ⟨i, rfl⟩ := RootMap.oneCycle itf.flower r y l p q D hq hl w n (npos P) hw hle
  exact h1 (by rw [mult_shift (npos P) C.fix]; exact hd)

/-- the rays at the second fixed point have angles in `(t, t')` and are not fixed by `2^n`
-/
lemma rays_α {y y' α e β : ℂ} {U' W : Set ℂ} (Z : Zero c n t t' y y' α U' W e β)
    (hc : c ∈ M) {θ : ℝ} (hl : Lands Rb c θ α) :
    (∃ k : ℤ, θ + k ∈ Ioo t t') ∧ ¬∃ m : ℤ, 2 ^ n * θ = θ + m :=
  by
  have I := itf
  obtain ⟨U, D⟩ := Z.D
  have X := I.dyn hc
  refine ⟨?_, fun ⟨m, hm⟩ => X.noray I.jan D.crit D.pull hm hl⟩
  have h1 : α ∈ Sec (Rb c) y t t' := X.sec'_sub D.crit D.pull (X.α_mem D.crit D.pull)
  have ho : IsOpen (Sec (Rb c) y t t') :=
    ((X.ry_closed D.crit.land).union
        (X.ry_closed D.crit.land')).isOpen_compl.connectedComponentIn
  obtain ⟨g, hg, hg0⟩ := ((hl.eventually (ho.mem_nhds h1)).and self_mem_nhdsWithin).exists
  exact
    X.angle_sec I.jan D.crit.mem D.crit.lt (by linarith [D.crit.pos, D.crit.lt_one])
      D.crit.land D.crit.land' hg0 hg

lemma fill_bound (hc : c ∈ M) {z : ℂ} (hz : z ∈ fill c) : ‖z‖ ≤ 3 := by
  have h1 : Gr c z = 0 := by rw [MFacts.fill_eq] at hz; exact hz
  have h2 := (CoverFacts.norm_le_exp_Lp z).trans (Real.exp_le_exp.2 (CoverFacts.Lp_le c z))
  rw [h1, zero_add, Real.exp_log (by positivity)] at h2
  linarith [Btt.M_bdd hc]

/-- **The multiplier of the second fixed point tends to `1` at the root.** -/
theorem mult_one (P : Po n t t' r) {ι : Type*} {F : Filter ι} {c a : ι → ℂ} (hc : ∀ k, c k ∈ M)
    (hZ : ∀ k, ∃ y y' U' W e β, Zero (c k) n t t' y y' (a k) U' W e β) (hcr : Tendsto c F (𝓝 r)) :
    Tendsto (fun k => deriv (f (c k))^[n] (a k)) F (𝓝 1) := by
  have I := itf
  have hn := npos P
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
  have hafix : ∀ k, (f (c k))^[n] (a k) = a k :=
    fun k => by obtain ⟨y, y', U', W, e, β, Z⟩ := hZ k; obtain ⟨U, D⟩ := Z.D; exact D.pull.αfix
  have hafill : ∀ k, a k ∈ fill (c k) := fun k => by
    obtain ⟨y, y', U', W, e, β, Z⟩ := hZ k
    obtain ⟨U, D⟩ := Z.D
    exact D.pull.αK
  have hab : ∀ k, ‖a k‖ ≤ 3 := fun k => fill_bound (hc k) (hafill k)
  obtain ⟨w, -, hw⟩ := (isCompact_closedBall (0 : ℂ) 3).ultrafilter_le_nhds (𝒰.map a)
      (le_principal_iff.2 (Ultrafilter.mem_map.2 (Eventually.of_forall fun k =>
      mem_closedBall_zero_iff.2 (hab k))))
  have hw : Tendsto a 𝒰 (𝓝 w) := hw
  have hc' : Tendsto c 𝒰 (𝓝 r) := hcr.mono_left h𝒰
  have hpair : Tendsto (fun k => (c k, a k)) 𝒰 (𝓝 (r, w)) := hc'.prodMk_nhds hw
  have hwfix : (f r)^[n] w = w := by
    have h1 : Tendsto (fun k => (f (c k))^[n] (a k)) 𝒰 (𝓝 ((f r)^[n] w)) := ((contDiff_iter
        n).continuous.tendsto (r, w)).comp hpair
    simp only [hafix] at h1
    exact tendsto_nhds_unique h1 hw
  have hderiv : Tendsto (fun k => deriv (f (c k))^[n] (a k)) 𝒰 (𝓝 (deriv (f r)^[n] w)) := by
    simp only [fun c w => (FinOrb.iter_deriv c w n).deriv]
    refine tendsto_finsetProd _ fun i _ => ?_
    exact (((contDiff_iter i).continuous.tendsto (r, w)).comp hpair).const_mul 2
  by_cases h1 : deriv (f r)^[n] w = 1
  · rwa [h1] at hderiv
  exfalso
  have hrep := rep_or_one P hwfix h1
  obtain ⟨θ, ⟨p, hp, m, hm⟩, hθ⟩ := McL.lands (Btt.boett P.root_mem) (Gr_eq_zero P.root_mem)
      hn hwfix hrep
  have hθ : Lands Rb r θ w := hθ
  -- stability
  have hpn : 0 < n * p := Nat.mul_pos hn hp
  have hθp : ∃ m : ℤ, 2 ^ (n * p) * θ = θ + m := by
    obtain ⟨m', h⟩ := RayL.per_mul (N := 2) (θ := θ) (p := p) ⟨m, by exact_mod_cast hm⟩ n
    exact ⟨m', by rw [Nat.mul_comm]; exact_mod_cast h⟩
  have hreps : 1 < ‖deriv (f r)^[n * p] w‖ := by
    rw [deriv_pow hwfix, norm_pow]
    exact one_lt_pow₀ hrep hp.ne'
  obtain ⟨v, hv, hv0, hev, -⟩ := stab_per I.boe hpn hθp (def_conn I.boe (Gr_eq_zero P.root_mem) θ)
      ((lands_M I.boe I.eq P.root_mem).2 hθ) hreps
  obtain ⟨ρ, hρ, huniq⟩ := loc_uniq (c₀ := r) (n := n * p) (w := w)
      fun h => by rw [h, norm_one] at hreps; exact lt_irrefl _ hreps
  have hvl : Tendsto (fun k => v (c k)) 𝒰 (𝓝 w) := by have := hv.continuousAt.tendsto.comp hc'; rwa
    [hv0] at this
  obtain ⟨k, ⟨-, b1, -, b2⟩, b3, b4, b5⟩ := ((hc'.eventually hev).and ((hc'.eventually
      (ball_mem_nhds r hρ)).and ((hw.eventually (ball_mem_nhds w hρ)).and (hvl.eventually
      (ball_mem_nhds w hρ))))).exists
  have e : a k = v (c k) := huniq _ b3 _ b4 _ b5
    (by rw [Function.iterate_mul]; exact Function.iterate_fixed (hafix k) p) b1
  have h3 : Lands Rb (c k) θ (a k) := by rw [e]; exact (lands_M I.boe I.eq (hc k)).1 b2
  obtain ⟨y, y', U', W, e', β, Z⟩ := hZ k
  obtain ⟨⟨i, hi⟩, h4⟩ := rays_α Z (hc k) h3
  refine no_rep P hwfix hrep (θ := θ + i) ((I.dyn P.root_mem).ld_add i hθ) hi ⟨p, hp,
      m + (2 ^ p - 1) * i, by push_cast; linear_combination hm⟩ fun ⟨m', h⟩ => h4 ⟨m' - (2 ^ n -
      1) * i, by push_cast; linear_combination h⟩

end MLC.TnF
