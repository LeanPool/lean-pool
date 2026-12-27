/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitRenG
public import LeanPool.MandelbrotLocalConnectivity.OneCycle

/-! # `Lit.LitRen` from literal citations

Last part of the proof (notes-review/LitRen-proof.md, sections 2, 3.1, 3.2, 3.7-3.9 and 4).
* `Hyps.parabolic` (case I): if some fixed point of `F = f_c^p` has multiplier `1`, then `c` is
  the root of a primitive wake of ray period `p`, and the renormalization is of disjoint type;
* `Hyps.repelling` (case II): otherwise `c` is in `P*M`, not its root, `P` a portrait of ray
  period `p`, and `P` is primitive for the disjoint type, a satellite portrait for the `β`-type;
* `litRen`: `Lit.LitRen T`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot MLC.ParamFacts
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Crossing (cut)

/-- the small sets are disjoint -/
def Dis (c : ℂ) (p : ℕ) (U : Set ℂ) : Prop :=
  ∀ i k,
    i < k → k < p → Disjoint ((f c)^[i] '' Kf (f c)^[p] U) ((f c)^[k] '' Kf (f c)^[p] U)

/-- the small sets meet only at the images of `β`, and some two do -/
structure Bet (c : ℂ) (p : ℕ) (U : Set ℂ) (β : ℂ) : Prop where
  mem : β ∈ Kf (f c)^[p] U
  fix : (f c)^[p] β = β
  conn : IsConnected (Kf (f c)^[p] U \ { β })
  meet :
    ∀ i k,
      i < k →
        k < p →
          ∀ z ∈ (f c)^[i] '' Kf (f c)^[p] U ∩ (f c)^[k] '' Kf (f c)^[p] U,
            z = (f c)^[i] β ∧ z = (f c)^[k] β
  some :
    ∃ i k,
      i < k ∧ k < p ∧ ¬Disjoint ((f c)^[i] '' Kf (f c)^[p] U) ((f c)^[k] '' Kf (f c)^[p] U)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c : ℂ} {p : ℕ} {U V : Set ℂ}

/-- for the `β`-type the point `β` has a period smaller than `p` -/
lemma Bet.per {β : ℂ} (B : Bet c p U β) : Function.minimalPeriod (f c) β < p :=
  by
  obtain ⟨i, k, h1, h2, h3⟩ := B.some
  obtain ⟨z, hz⟩ := not_disjoint_iff_nonempty_inter.1 h3
  obtain ⟨e1, e2⟩ := B.meet i k h1 h2 z hz
  have h4 : Function.IsPeriodicPt (f c) (k - i) β :=
    by
    have h5 : (f c)^[p - i] ((f c)^[i] β) = (f c)^[p - i] ((f c)^[k] β) := by
      rw [← e1, ← e2]
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (by omega), B.fix, show p - i + k = k - i + p by omega,
      Function.iterate_add_apply, B.fix] at h5
    exact h5.symm
  have := h4.minimalPeriod_le (by omega)
  omega

/-- different small sets are different -/
lemma distinct (hK : (Kf (f c)^[p] U).Nonempty) (ht : Dis c p U ∨ ∃ β, Bet c p U β) {k : ℕ}
    (hk : 0 < k) (hkp : k < p) :
    (f c)^[0] '' Kf (f c)^[p] U ≠ (f c)^[k] '' Kf (f c)^[p] U :=
  by
  intro he
  rcases ht with h | ⟨β, B⟩
  · have h1 := h 0 k hk hkp
    rw [← he, disjoint_self] at h1
    exact (hK.image _).ne_empty h1
  · obtain ⟨z, hz, hne⟩ := B.conn.nonempty
    have h1 : z ∈ (f c)^[0] '' Kf (f c)^[p] U := ⟨z, hz, rfl⟩
    exact hne (B.meet 0 k hk hkp z ⟨h1, he ▸ h1⟩).1

lemma distinct1 (hRM : Ident.RiemannMapping) (hp2 : 2 ≤ p) (h : TopQL c p U V) (hK : (Kf (f c)^[p]
    U).Nonempty) (ht : Dis c p U ∨ ∃ β, Bet c p U β) {k : ℕ} (hk : 1 < k) (hkp : k ≤ p) :
    (f c)^[1] '' Kf (f c)^[p] U ≠ (f c)^[k] '' Kf (f c)^[p] U := by
  have e0 : ∀ A : Set ℂ, (f c)^[0] '' A = A := fun A => by simp
  have hKp : (f c)^[p] '' Kf (f c)^[p] U = Kf (f c)^[p] U := by
    have := img_i hRM (by omega) h (i := 0) (by omega); rwa [Nat.sub_zero, e0] at this
  intro he
  -- apply `f^(p-k)`: then the sets `p - k + 1` and `0` agree
  have h1 : (f c)^[p - k + 1] '' Kf (f c)^[p] U = Kf (f c)^[p] U := by
    have h2 := congrArg (fun A => (f c)^[p - k] '' A) he
    simp only [← image_comp, ← Function.iterate_add] at h2
    rwa [Nat.sub_add_cancel hkp, hKp] at h2
  exact distinct hK ht (k := p - k + 1) (by omega) (by omega) (by rw [e0, h1])

/--
a fixed point of `F` in the small filled Julia set with a smaller period repels, and is `β`
-/
lemma small_per (hM : McM94P R) (hp : 0 < p) (h : TopQL c p U V)
    (hK : IsConnected (Kf (f c)^[p] U)) (ht : Dis c p U ∨ ∃ β, Bet c p U β) {x : ℂ}
    (hx : x ∈ Kf (f c)^[p] U) (hxp : (f c)^[p] x = x)
    (hd : Function.minimalPeriod (f c) x ≠ p) :
    1 < ‖deriv (f c)^[p] x‖ ∧ ¬Dis c p U ∧ ∀ β, Bet c p U β → x = β :=
  by
  have h1 : Function.IsPeriodicPt (f c) p x := hxp
  set d := Function.minimalPeriod (f c) x with hdd
  have hd0 : 0 < d := h1.minimalPeriod_pos hp
  have hdp : d < p := lt_of_le_of_ne (h1.minimalPeriod_le hp) hd
  have h2 : x ∈ (f c)^[0] '' Kf (f c)^[p] U ∩ (f c)^[d] '' Kf (f c)^[p] U :=
    ⟨⟨x, hx, rfl⟩, x, hx, Function.iterate_minimalPeriod⟩
  exact
    ⟨(hM.almost c p U V hp h hK 0 d (by omega) hdp.le (distinct ⟨x, hx⟩ ht hd0 hdp) x h2).2,
      fun h3 => disjoint_left.1 (h3 0 d hd0 hdp) h2.1 h2.2, fun β B =>
      (B.meet 0 d hd0 hdp x h2).1⟩

/--
the primitive case: if the base point has the exact period `p` of the angles, then `t` and `t'`
are on different orbits
-/
lemma not_same (X : Dyn (R c) (fill c) (f c) (FinOrb.Gr c)) {y : ℂ} {t t' : ℝ}
    (C : Crit (R c) (fill c) (f c) p c y t t') (hper : Function.minimalPeriod (f c) y = p) :
    ¬SameOrb t t' := by
  intro hO
  obtain ⟨i, m, hi⟩ := hO
  have h2 : i % p = 0 := by
    by_contra h3
    have hmod : ∃ m' : ℤ, 2 ^ i * t = 2 ^ (i % p) * t + m' :=
      pow_eq_mod C.perAng (by rw [Nat.mod_mod])
    obtain ⟨m', hm'⟩ := hmod
    have h4 : Lands R c (2 ^ (i % p) * t) y :=
      by
      have h5 := X.ld_add (-(m' + m)) C.land'
      have h6 : t' + ((-(m' + m) : ℤ) : ℝ) = 2 ^ (i % p) * t := by rw [hi, hm']; push_cast; ring
      rw [h6] at h5; exact h5
    have h7 : (f c)^[i % p] y = y := tendsto_nhds_unique (X.ld_iter C.land (i % p)) h4
    have h8 : Function.minimalPeriod (f c) y ≤ i % p :=
      Function.IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero h3) h7
    have h9 := Nat.mod_lt i C.hn
    rw [hper] at h8; omega
  obtain ⟨m', hm'⟩ := pow_eq_mod C.perAng (i := i) (j := 0) (by rw [h2, Nat.zero_mod])
  rw [hm', pow_zero, one_mul] at hi
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  have h3 : ((m' + m : ℤ) : ℝ) = t' - t := by push_cast; linarith
  have h4 : (0 : ℝ) < ((m' + m : ℤ) : ℝ) := by rw [h3]; linarith
  have h5 : ((m' + m : ℤ) : ℝ) < 1 := by rw [h3]; linarith
  have : (0 : ℤ) < m' + m := by exact_mod_cast h4
  have : m' + m < (1 : ℤ) := by exact_mod_cast h5
  omega

/-- **Case I**: a fixed point of `F` has multiplier `1`. -/
theorem Hyps.parabolic (H : Hyps Φ Y R) (hF : RootMap.Flower) (hp : 2 ≤ p) (h : TopQL c p U V)
  (hK : IsConnected (Kf (f c)^[p] U)) (ht : Dis c p U ∨ ∃ β, Bet c p U β)
    {w : ℂ} (hw : (f c)^[p] w = w) (hd : deriv (f c)^[p] w = 1) : (∃ t t', Portrait Φ p t t' c ∧ ¬
      SameOrb t t') ∧ ∀ β, ¬ Bet c p U β := by
  have hp0 : 0 < p := by omega
  have h0 := zero_mem_Kf H.riem hp0 h hK
  have hcM := mem_M_of hp0 h h0
  have hwp : Function.IsPeriodicPt (f c) p w := hw
  set d := Function.minimalPeriod (f c) w with hdd
  have hd0 : 0 < d := hwp.minimalPeriod_pos hp0
  obtain ⟨k, hk⟩ : d ∣ p := hwp.minimalPeriod_dvd
  have hwd : (f c)^[d] w = w := Function.iterate_minimalPeriod
  set l := deriv (f c)^[d] w with hl
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hk; omega
  have hlk : l ^ k = 1 := by rw [hl, ← deriv_pow hwd k, ← hk]; exact hd
  set q := orderOf l
  have hq0 : 0 < q := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk0, hlk⟩)
  obtain ⟨j, hj⟩ : q ∣ k := orderOf_dvd_of_pow_eq_one hlk
  have hcyc : FinOrb.IsCycle c d w l := ⟨hd0, hdd.symm, rfl⟩
  obtain ⟨x₀, χ, S, m, w₀, D⟩ := RootMap.exists_dyn hF hcyc hq0 (IsPrimitiveRoot.orderOf l) rfl
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hj; omega
  have hpj : p = d * q * j := by rw [hk, hj, mul_assoc]
  -- `x₀` is in the small filled Julia set
  have hx₀ : x₀ ∈ Kf (f c)^[p] U := by
    have h1 : Tendsto (fun s : ℕ => ((f c)^[p])^[s] 0) atTop (𝓝 x₀) := by
      have h2 := D.lim.comp (tendsto_id.const_mul_atTop' hj0)
      refine h2.congr fun s => ?_
      simp only [Function.comp, id]
      rw [← Function.iterate_mul, show p * s = d * q * (j * s) by rw [hpj]; ring]
    refine (K_compact H.riem hp0 h).isClosed.mem_of_tendsto h1 (Eventually.of_forall fun s => ?_)
    induction s with
    | zero => exact h0
    | succ s ih => rw [Function.iterate_succ_apply']; exact Kf_maps ih
  have hx₀p : (f c)^[p] x₀ = x₀ := by
    rw [hpj, Function.iterate_mul]
    exact Function.iterate_fixed D.fix j
  -- `x₀` is on the cycle of `w`
  obtain ⟨i, hi⟩ : ∃ i, (f c)^[i] x₀ = w := by
    by_contra! hne
    have h1 := AMap.repellingP D.pos hp0 D.fix ⟨0, by simpa using D.lim⟩ hw hne
    have h2 : ‖deriv (f c)^[p] w‖ = 1 := by rw [hd, norm_one]
    exact absurd h1 (not_lt.2 h2.le)
  have hx₀w : x₀ = (f c)^[p * i - i] w := by rw [← hi]; exact (back hp0 hx₀p).symm
  have hper₀ : Function.minimalPeriod (f c) x₀ = d := by
    rw [hx₀w, Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts hp0 hwp)]
  have hdx : deriv (f c)^[p] x₀ = 1 := by
    have hl0 : l ≠ 0 := fun h => by rw [h, zero_pow hk0.ne'] at hlk; exact zero_ne_one hlk
    have h1 := (hcyc.hasDerivAt_mul hl0 (w := x₀) (by rw [hx₀w]; exact hcyc.mem _) k).2
    rw [Nat.mul_comm, ← hk, hlk] at h1; exact h1.deriv
  have hdp : Function.minimalPeriod (f c) x₀ = p := by
    by_contra hne
    have h1 := (small_per H.mcm hp0 h hK ht hx₀ hx₀p hne).1
    rw [hdx, norm_one] at h1; exact lt_irrefl _ h1
  refine ⟨?_, fun β B => ?_⟩
  · -- `c` is the root of a primitive wake
    obtain ⟨θ, θ', a1, a2, a3⟩ := H.port.nontrivial c hcM p x₀ hp hdp hdx
    obtain ⟨i', t, t', C⟩ := H.port.sector c hcM x₀ p p θ θ' hp0 hp0 hx₀p (H.port.rayPeriod c hcM p
      x₀ hp0 hdp hdx θ a1) a1 a2 a3
    have h1 : deriv (f c)^[p] ((f c)^[i'] x₀) = 1 := by
      have h2 : FinOrb.IsCycle c p x₀ 1 := ⟨hp0, hdp, hdx⟩
      have h3 := h2.hasDerivAt one_ne_zero (h2.mem i')
      exact h3.deriv
    exact ⟨t, t', H.port.root c hcM p _ t t' C h1, not_same (H.dyn hcM) C (by rw
      [Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts hp0 hx₀p), hdp])⟩
  -- `β` would be a second fixed point
  have hQ : QE (f c)^[p] U V 0 := ql_of_top H.riem hp0 h
  obtain ⟨a, -, b, -, fa, fb, hall, -, hab⟩ := hQ.fix (Pseudo.f_iter_diff c p)
  have h1 : a = b := by
    by_contra hne
    obtain ⟨h2, h3⟩ := hab hne
    rcases hall x₀ (hx₀ 0) hx₀p with e | e
    · exact h2 (e ▸ hdx)
    · exact h3 (e ▸ hdx)
  have h2 : β = x₀ := by
    have e1 : ∀ z ∈ U, (f c)^[p] z = z → z = a := fun z hz hz' => (hall z hz hz').elim id fun e =>
      e.trans h1.symm
    rw [e1 β (B.mem 0) B.fix, e1 x₀ (hx₀ 0) hx₀p]
  have h3 := B.per
  rw [h2, hdp] at h3; exact lt_irrefl _ h3

/--
a point `b` of the closure of a connected set and the set without `b`: `b` is a limit of points of
the set
-/
lemma acc {K : Set ℂ} {a b : ℂ} (hK : IsPreconnected K) (ha : a ∈ K) (hb : b ∈ K)
    (hab : a ≠ b) {N : Set ℂ} (hN : N ∈ 𝓝 a) : ∃ u ∈ N, u ∈ K ∧ u ≠ a :=
  by
  have h1 := hK.preperfect_of_nontrivial ⟨a, ha, b, hb, hab⟩ a ha
  rw [accPt_iff_nhds] at h1
  obtain ⟨u, ⟨h2, h3⟩, h4⟩ := h1 N hN
  exact ⟨u, h2, h3, h4⟩

/--
**3.2**: the fixed point `a` of `F` at which no ray fixed by `F` lands has exact period `p`. This
uses that the renormalization is simple.
-/
theorem Hyps.a_per (H : Hyps Φ Y R) (hp : 0 < p) (h : TopQL c p U V)
    (hK : IsConnected (Kf (f c)^[p] U)) (ht : Dis c p U ∨ ∃ β, Bet c p U β) {a b : ℂ}
    (ha : a ∈ Kf (f c)^[p] U) (hb : b ∈ Kf (f c)^[p] U) (hab : a ≠ b) (fa : (f c)^[p] a = a)
    (hno : ∀ θ : ℝ, (∃ m : ℤ, 2 ^ p * θ = θ + m) → ¬Lands R c θ a) :
    Function.minimalPeriod (f c) a = p :=
  by
  by_contra hne
  obtain ⟨hrep, hnd, hβ⟩ := small_per H.mcm hp h hK ht ha fa hne
  obtain ⟨β, B⟩ := ht.resolve_left hnd
  obtain rfl := hβ β B
  have hcM := mem_M_of hp h (zero_mem_Kf H.riem hp h hK)
  have X := H.dyn hcM
  have haf : a ∈ fill c := K_fill hp h ha
  obtain ⟨θ, hθ⟩ := H.mcm.landing c hcM a p hp fa hrep
  have hper :=
    (H.land Y (ext_of_boe H.boe) c (Gr_fill (zero_fill hcM)) θ).2 a p hp fa (Or.inl hrep)
      (lands_iff H.eq hcM hθ)
  have h0 :=
    orbit_ne (a := c) (n := p) (y := a) fun h1 => by rw [h1, norm_zero] at hrep; linarith
  have hinj := Near.iter_locInj c p h0
  obtain ⟨N, hN, h2⟩ := X.local_fixed H.jan haf fa hinj hθ hper
  obtain ⟨W, hW, hWi⟩ := hinj
  obtain ⟨u, ⟨hu1, hu2⟩, hu3, hu4⟩ := acc hK.isPreconnected ha hb hab (inter_mem hN hW)
  have hFu : (f c)^[p] u ≠ a := fun h3 =>
    hu4 (hWi hu2 (mem_of_mem_nhds hW) (h3.trans fa.symm))
  have hsub : Kf (f c)^[p] U \ { a } ⊆ (St (R c) a)ᶜ :=
    by
    rintro v ⟨hv, hva⟩ (h3 | ⟨θ', s, hs, -, h3⟩)
    · exact hva h3
    · exact X.esc θ' s hs (h3 ▸ K_fill hp h hv)
  have h3 := B.conn.isPreconnected.subset_connectedComponentIn (x := u) ⟨hu3, hu4⟩ hsub
  obtain ⟨θ', h4, k, h5⟩ := h2 u hu1 (K_fill hp h hu3) hu4 (h3 ⟨Kf_maps hu3, hFu⟩)
  exact hno θ' ⟨k, h5⟩ h4

/-- **Case II**: no fixed point of `F` has multiplier `1`. -/
theorem Hyps.repelling (H : Hyps Φ Y R) (hS : StrExists) (hp : 2 ≤ p) (h : TopQL c p U V)
    (hK : IsConnected (Kf (f c)^[p] U)) (ht : Dis c p U ∨ ∃ β, Bet c p U β) (hs : Simple c p) :
    ∃ t t' r, Portrait Φ p t t' r ∧ c ∈ copyM Φ R p t t' r ∧ c ≠ r ∧ (Dis c p U → ¬ SameOrb t t')
        ∧ ∀ β, Bet c p U β → SameOrb t t' := by
  have hp0 : 0 < p := by omega
  have h0 := zero_mem_Kf H.riem hp0 h hK
  have hcM := mem_M_of hp0 h h0
  have X := H.dyn hcM
  have hJ := H.jan
  have hQ : QE (f c)^[p] U V 0 := ql_of_top H.riem hp0 h
  obtain ⟨b, hb, fb, hbc, hone⟩ := H.one_point hS hp0 h hK
  -- the second fixed point
  obtain ⟨a, ha, fa, hab, hall⟩ : ∃ a ∈ Kf (f c)^[p] U, (f c)^[p] a = a ∧ a ≠ b ∧ ∀ z ∈ Kf (f
      c)^[p] U, (f c)^[p] z = z → z = a ∨ z = b := by
    obtain ⟨a₁, h1, a₂, h2, f1, f2, h3, h4, -⟩ := hQ.fix (Pseudo.f_iter_diff c p)
    have hne : a₁ ≠ a₂ := fun e => hs a₁ f1 (h4 e)
    rcases h3 b (hb 0) fb with e | e
    · exact ⟨a₂, QE.fix_mem h2 f2, f2, fun e' => hne (e ▸ e'.symm), fun z hz hz' => (h3 z (hz 0)
        hz').symm.imp id fun e' => e'.trans e.symm⟩
    · exact ⟨a₁, QE.fix_mem h1 f1, f1, fun e' => hne (e'.trans e), fun z hz hz' => (h3 z (hz 0)
        hz').imp id fun e' => e'.trans e.symm⟩
  have hno : ∀ θ : ℝ, (∃ m : ℤ, 2 ^ p * θ = θ + m) → ¬ Lands R c θ a := fun θ hθ hl => hab (hone θ
      hθ a ha hl)
  have hper := H.a_per hp0 h hK ht ha hb hab fa hno
  obtain ⟨t, α, i, ⟨y, t', y', U', W, e, D⟩, hai⟩ := H.exists_sector hcM hp hs hper hno
  have C := D.crit; have Q := D.pull
  -- `α = f^j(a)`, `1 ≤ j ≤ p`
  obtain ⟨j, hj1, hjp, hαj⟩ : ∃ j, 1 ≤ j ∧ j ≤ p ∧ α = (f c)^[j] a := by
    have h1 : α = (f c)^[p * i - i] a := by rw [hai]; exact (back hp0 Q.αfix).symm
    have h2 : Function.IsPeriodicPt (f c) p a := fa
    by_cases h3 : (p * i - i) % p = 0
    · exact ⟨p, hp0, le_rfl, by rw [h1, ← h2.iterate_mod_apply, h3, fa]; rfl⟩
    · exact ⟨(p * i - i) % p, Nat.pos_of_ne_zero h3, (Nat.mod_lt _ hp0).le, by rw [h1,
        h2.iterate_mod_apply]⟩
  set Kj := (f c)^[j] '' Kf (f c)^[p] U with hKj
  have hKjf : Kj ⊆ fill c := img_fill hp0 h j
  have hKjc : IsPreconnected Kj := hK.isPreconnected.image _ (Pseudo.f_iter_diff c
      j).continuous.continuousOn
  have hKjcp : IsCompact Kj := (K_compact H.riem hp0 h).image (Pseudo.f_iter_diff c j).continuous
  have hαK : α ∈ Kj := ⟨a, ha, hαj.symm⟩
  have hαS : α ∈ Sec (R c) y t t' := X.sec'_sub C Q (X.α_mem C Q)
  have hsec : ∀ {A : Set ℂ}, IsPreconnected A → A ⊆ fill c → y ∉ A → α ∈ A → A ⊆ Sec (R c)
      y t t' := fun {A} h1 h2 h3 h4 => by
    refine comp_sub (X.avoid C.mem (by linarith [C.lt_one, C.pos]) ⟨by linarith [C.lt],
        by linarith [C.lt]⟩ one_pos) h1 ?_ h4 hαS
    rintro v hv (h5 | h5)
    · exact h3 (X.mem_K_ry (h2 hv) h5 ▸ hv)
    · exact h3 (X.mem_K_ry (h2 hv) h5 ▸ hv)
  have hyc : y ∈ closure (Sec (R c) y t t') := by
    have h1 : y ∈ Kf (f c)^[p] U' := QE.fix_mem D.ymem C.fix
    rw [D.Kf] at h1
    exact closure_mono (X.sec'_sub C Q) (h1.2 0)
  have hKjS : Kj ⊆ closure (Sec (R c) y t t') := by
    by_cases hy : y ∈ Kj
    · -- `y = f^j(b)`
      have h1 : (f c)^[p - j] y ∈ Kf (f c)^[p] U :=
        by rw [← img_i H.riem hp0 h hjp]; exact mem_image_of_mem _ hy
      have h2 : (f c)^[p - j] y = b := by
        obtain ⟨m, hm⟩ := C.per
        exact hone (2 ^ (p - j) * t) ⟨2 ^ (p - j) * m, by push_cast; linear_combination (2 : ℝ)
            ^ (p - j) * hm⟩ _ h1 (X.ld_iter C.land _)
      have h3 : IsConnected (Kj \ {y}) := by
        refine conn_pull hKjcp (Pseudo.f_iter_diff c (p - j)).continuous.continuousOn (inj_i hp0 h
            hj1 hjp) ?_ hy
        rw [hKj, img_i H.riem hp0 h hjp, h2]; exact hbc
      have h4 := hsec h3.isPreconnected (sdiff_subset.trans hKjf) (fun h5 => h5.2 rfl) ⟨hαK, Q.αne⟩
      intro v hv
      by_cases h5 : v = y
      · rw [h5]; exact hyc
      · exact subset_closure (h4 ⟨hv, h5⟩)
    · exact (hsec hKjc hKjf hy hαK).trans subset_closure
  have hFd := Pseudo.f_iter_diff c p
  have hKjU : Kj ⊆ U' := D.ql.conn hFd.continuous hKjc (fun v hv => D.sub ⟨hKjS (inv_i j hv),
      hKjf (inv_i j hv)⟩) ⟨α, hαK, D.αmem⟩
  -- the critical point: `j = 1`
  have hcKj : c ∈ Kj := by
    have h1 : (0 : ℂ) ∈ (f c)^[p - j] '' Kj := by rw [hKj, img_i H.riem hp0 h hjp]; exact h0
    obtain ⟨x, hx, hx0⟩ := h1
    have h2 : deriv (f c)^[p] x = 0 := by
      by_contra h3
      exact orbit_ne (a := c) h3 (p - j) (by omega) hx0
    have h3 := D.ql.crit hFd (hKjU hx) h2
    rw [← D.val, ← h3]; exact inv_i j hx
  have hc1 : c ∈ (f c)^[1] '' Kf (f c)^[p] U := ⟨0, h0, by simp [f]⟩
  obtain rfl : j = 1 := by
    by_contra hj
    have hj2 : 1 < j := by omega
    obtain ⟨h1, h2⟩ := H.mcm.almost c p U V hp0 h hK 1 j hp0 hjp (distinct1 H.riem hp h ⟨_, h0⟩
        ht hj2 hjp) c ⟨hc1, hcKj⟩
    -- `c` is fixed by `F`; `0` is on its orbit for the `β`-type
    have hj0 : ∃ k, k ≠ 1 ∧ k < p ∧ c ∈ (f c)^[k] '' Kf (f c)^[p] U := by
      rcases hjp.lt_or_eq with h3 | h3
      · exact ⟨j, hj, h3, hcKj⟩
      · refine ⟨0, by omega, hp0, ?_⟩
        have h4 := img_i H.riem hp0 h (i := 0) (by omega)
        rw [hKj, h3] at hcKj
        rw [Nat.sub_zero] at h4
        have e0 : ∀ A : Set ℂ, (f c)^[0] '' A = A := fun A => by simp
        rw [e0] at h4 ⊢; rwa [h4] at hcKj
    obtain ⟨k, hk1, hkp, hck⟩ := hj0
    have h1p : 1 < p := by omega
    rcases ht with hD | ⟨β, B⟩
    · rcases lt_or_gt_of_ne hk1 with h3 | h3
      · exact disjoint_left.1 (hD k 1 h3 h1p) hck hc1
      · exact disjoint_left.1 (hD 1 k h3 hkp) hc1 hck
    · have h3 : c = (f c)^[1] β := by
        rcases lt_or_gt_of_ne hk1 with h3 | h3
        · exact (B.meet k 1 h3 h1p c ⟨hck, hc1⟩).2
        · exact (B.meet 1 k h3 hkp c ⟨hc1, hck⟩).1
      have h4 : β = 0 := by
        rw [Function.iterate_one, f] at h3
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h3)
      have h5 : (f c)^[p - 1] c = 0 := by
        have h6 := B.fix
        rw [h4, show p = p - 1 + 1 by omega, Function.iterate_add_apply] at h6
        simpa [f] using h6
      exact orbit_ne (a := c) (n := p) (y := c) (fun h6 => by rw [h6, norm_zero] at h2; linarith)
          (p - 1) (by omega) h5
  -- the orbit of `c`
  have hinv : ∀ k : ℕ, ((f c)^[p])^[k] c ∈ closure (Sec' (R c) p y y' t t') := by
    have h1 : c ∈ Kf (f c)^[p] U' := fun k => hKjU (by
      induction k with
      | zero => exact hcKj
      | succ k ih => rw [Function.iterate_succ_apply']; exact inv_i 1 ih)
    rw [D.Kf] at h1; exact h1.2
  obtain ⟨r, hP, w1, w2⟩ := H.port.wake c hcM p y t t' C D.rep
  -- the type
  have hyb : y = (f c)^[1] b := by
    have h1 : (f c)^[1] b ∈ Kj := ⟨b, hb, rfl⟩
    have h2 : (f c)^[p] ((f c)^[1] b) = (f c)^[1] b := by rw [comm_iter, fb]
    rcases D.two _ (hKjU h1) h2 with h3 | h3
    · exact h3.symm
    · refine absurd ?_ hab
      have h4 : (f c)^[p - 1] ((f c)^[1] a) = (f c)^[p - 1] ((f c)^[1] b) := by rw [← hαj, h3]
      rw [split_iter hp0, split_iter hp0, fa, fb] at h4; exact h4
  have hyper : Function.minimalPeriod (f c) y = Function.minimalPeriod (f c) b := by
    rw [hyb, Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts hp0 fb)]
  refine ⟨t, t', r, hP, ⟨hcM, Or.inr ⟨w1, w2, fun k => ?_⟩⟩, fun h1 => w1 (h1 ▸ Or.inr rfl),
      fun hD hO => ?_, fun β B => ?_⟩
  · refine H.closure_piece hcM C Q (Prim.fill_iter (zero_fill hcM) _) ?_
    have h1 : Thurston.z c (k * p + 1) = ((f c)^[p])^[k] c := by
      change (f c)^[k * p + 1] 0 = _
      rw [Function.iterate_add_apply, ← Function.iterate_mul, Nat.mul_comm]; simp [f]
    rw [h1]; exact hinv k
  · -- disjoint type
    have h1 : Function.minimalPeriod (f c) b = p := by
      by_contra h2
      exact (small_per H.mcm hp0 h hK ht hb fb h2).2.1 hD
    exact not_same X C (hyper.trans h1) hO
  · -- `β`-type
    have h1 := B.per
    have h2 : β = b := (hall β B.mem B.fix).resolve_left fun e => by
      rw [e, hper] at h1; exact lt_irrefl _ h1
    rw [h2, ← hyper] at h1
    have h3 : 0 < Function.minimalPeriod (f c) y := Function.IsPeriodicPt.minimalPeriod_pos (n :=
        p) hp0 C.fix
    rcases H.port.cases c hcM y _ t h3 rfl ⟨p, hp0, C.perAng⟩ C.land with ⟨h4, -⟩ | h4
    · obtain ⟨m, hm⟩ := h4 t C.land
      exact absurd hm (C.exact _ h3 h1 m)
    · exact h4 t' C.land'

/-- **`LitRen`**: every simply renormalizable parameter lies in a small copy of `T`. -/
theorem litRen {T : TuningData} (H : Hyps Φ Y R) (hF : RootMap.Flower) (hS : StrExists)
    (hC : PortCopies T Φ R) : LitRen T := by
  -- from `P*M` to the word
  have word :
    ∀ {c p t t' r},
      Portrait Φ p t t' r →
        c ∈ copyM Φ R p t t' r →
          ∃ (u : List T.P) (y : M),
            u ≠ [] ∧
              (Prim.Attached T u ↔ SameOrb t t') ∧
                (c ≠ r → (y : ℂ) ≠ 1 / 4) ∧
                  T.wordPeriod u = p ∧ ((T.comp u y : M) : ℂ) = c :=
    fun {c p t t' r} hP hc =>
    by
    obtain ⟨u, h1, h2, h3, h4⟩ := hC.word p t t' r hP
    have h5 := hC.attached p t t' r hP u h1 h4
    rw [← h3] at hc
    obtain ⟨_, ⟨y, rfl⟩, h6⟩ := hc
    refine ⟨u, y, h1, h5, fun h7 h8 => h7 ?_, h2, h6⟩
    rw [← h6, ← h4]
    have : y = ⟨1 / 4, quarter_mem_M⟩ := Subtype.ext h8
    rw [this]; rfl
  constructor
  · rintro c p ⟨hp, U, V, h, hK, hD⟩
    have ht : Dis c p U ∨ ∃ β, Bet c p U β := Or.inl hD
    by_cases hs : Simple c p
    · obtain ⟨t, t', r, hP, hc, -, h1, -⟩ := H.repelling hS hp h hK ht hs
      obtain ⟨u, y, a1, a2, -, a3, a4⟩ := word hP hc
      exact ⟨u, y, a1, fun h2 => h1 hD (a2.1 h2), a3, a4⟩
    · unfold Simple at hs; push Not at hs
      obtain ⟨w, hw, hd⟩ := hs
      obtain ⟨⟨t, t', hP, h1⟩, -⟩ := H.parabolic hF hp h hK ht hw hd
      obtain ⟨u, y, a1, a2, -, a3, a4⟩ := word hP ⟨hP.root_mem, Or.inl rfl⟩
      exact ⟨u, y, a1, fun h2 => h1 (a2.1 h2), a3, a4⟩
  · rintro c p ⟨hp, U, V, β, h, hK, b1, b2, b3, b4, b5⟩
    have B : Bet c p U β := ⟨b1, b2, b3, b4, b5⟩
    have ht : Dis c p U ∨ ∃ β, Bet c p U β := Or.inr ⟨β, B⟩
    by_cases hs : Simple c p
    · obtain ⟨t, t', r, hP, hc, hr, -, h1⟩ := H.repelling hS hp h hK ht hs
      obtain ⟨u, y, a1, a2, a5, a3, a4⟩ := word hP hc
      exact ⟨u, y, a1, a2.2 (h1 β B), a5 hr, a3, a4⟩
    · unfold Simple at hs; push Not at hs
      obtain ⟨w, hw, hd⟩ := hs
      exact absurd B ((H.parabolic hF hp h hK ht hw hd).2 β)

end MLC.LitRen
