/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WakeCA
public import LeanPool.MandelbrotLocalConnectivity.RenRedD

/-! # The main component of a word is in the wake of its root

Second part of the proof of `LitRen.PortCopies` without `WakeConv` (notes-review/WakeC-proof.md).
* `Hyps.center_side`: some point of `T.main u` is on the far side of the cut at the root of `u` (a
  part of [Mil00b, Lemmas 6.1, 6.2], here proved);
* `Hyps.word'`, `portCopies_of'`: `PortCopies` from `Fib.Copies` and `AllCenters`. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot MLC.ParamFacts MLC.SatRoot
open MLC.Pseudo (Lands)
open MLC.Quad (MultChart)
open MLC.Prim (fill)
open MLC.Crossing (cut rayG ExtMap)
open MLC.FinOrb (IsCycle Gr)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {T : TuningData} {c : ℂ} {n : ℕ}

/-- no ray of the orbit of `y` has its angle in the arc of the critical value sector -/
lemma crit_angle (H : Hyps Φ Y R) (hc : c ∈ M) {y : ℂ} {t t' : ℝ}
    (C : Crit (R c) (fill c) (f c) n c y t t') {θ : ℝ} (hθ : θ = t ∨ θ = t') (i : ℕ)
    (m : ℤ) : 2 ^ i * θ + m ∉ Ioo t t' := fun h =>
  by
  have X := H.dyn hc
  have h1 : Lands R c θ y := by rcases hθ with rfl | rfl; exacts [C.land, C.land']
  have h2 : Ld (R c) (2 ^ i * θ + m) ((f c)^[i] y) := X.ld_add m (X.ld_iter h1 i)
  exact
    disjoint_left.1 (X.orbit_ry H.jan C i h2) (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)
      (X.mem_sec C.mem C.lt (by linarith [C.pos, C.lt_one]) h one_pos)

/--
a ray fixed by `2^n` that lands on the orbit of `y`: one of the two angles of the critical value
sector is on the orbit of its angle
-/
lemma parab_angle (H : Hyps Φ Y R) (hc : c ∈ M) {y : ℂ} {t t' : ℝ}
    (C : Crit (R c) (fill c) (f c) n c y t t') {θ : ℝ} {i : ℕ}
    (hl : Lands R c θ ((f c)^[i] y)) :
    ∃ (j : ℕ) (m : ℤ), t = 2 ^ j * θ + m ∨ t' = 2 ^ j * θ + m :=
  by
  have X := H.dyn hc
  have h1 : Lands R c (2 ^ (n * i - i) * θ) y :=
    by
    have := X.ld_iter hl (n * i - i)
    rwa [back C.hn C.fix] at this
  set θ' := 2 ^ (n * i - i) * θ
  have hp : 0 < Function.minimalPeriod (f c) y :=
    Function.IsPeriodicPt.minimalPeriod_pos (n := n) C.hn C.fix
  rcases H.port.cases c hc y _ t hp rfl ⟨n, C.hn, C.perAng⟩ C.land with ⟨-, h2⟩ | h2
  · rcases h2 _ _ _ C.land C.land' h1 with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
    · exfalso
      have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
      have b1 : (-1 : ℝ) < m := by linarith
      have b2 : (m : ℝ) < 0 := by linarith
      have b1 : -1 < m := by exact_mod_cast b1
      have b2 : m < 0 := by exact_mod_cast b2
      omega
    · exact ⟨_, m, Or.inr hm⟩
    · exact ⟨_, m, Or.inl hm⟩
  · obtain ⟨j, m, h3⟩ := orb_symm C.hn C.per (h2 _ h1)
    exact ⟨j + (n * i - i), m, Or.inl (by rw [h3, pow_add, mul_assoc])⟩

/-- the critical orbit does not hit a repelling cycle, if there is a parabolic one -/
lemma no_hit (H : Hyps Φ Y R) (hc : c ∈ M) {y l z : ℂ} {p q : ℕ} (D : IsCycle c p y l)
    (hq : 0 < q) (hl : IsPrimitiveRoot l q) {θ : ℝ} (hn : 0 < n) (hθ : ∃ m : ℤ, 2 ^ n * θ = θ + m)
    {j : ℕ} (hland : Lands R c θ ((f c)^[j] y))
    (hd : deriv (f c)^[n] ((f c)^[j] y) = 1) (hz : (f c)^[n] z = z) (hrep : 1 < ‖deriv (f c)^[n]
        z‖) (i : ℕ) : (f c)^[i] 0 ≠ z := fun h => by
  obtain ⟨w, h1, h2, h3⟩ := H.rays.land_per c hc θ n hn hθ
  obtain rfl : w = (f c)^[j] y := tendsto_nhds_unique h1 hland
  have h3 := h3.resolve_left (by rw [hd]; simp)
  have hfin : (range (Thurston.z c)).Finite := finite_of_per (j := i)
      hn (by change (f c)^[n] ((f c)^[i] 0) = (f c)^[i] 0; rw [h, hz])
  obtain ⟨m, hm⟩ := hfin.isClosed.closure_subset h3
  have hm : (f c)^[m] 0 = (f c)^[j] y := hm
  -- a later point of the critical orbit is on both cycles
  have h4 : (f c)^[m] z = (f c)^[i + j] y := by
    rw [← h, ← Function.iterate_add_apply, Nat.add_comm m i, Function.iterate_add_apply, hm,
        ← Function.iterate_add_apply]
  have h5 : (f c)^[n * m - m] ((f c)^[m] z) = z := back hn hz
  rw [h4, ← Function.iterate_add_apply] at h5
  obtain ⟨d, h6⟩ : ∃ d, z = (f c)^[d] y := ⟨_, h5.symm⟩
  have e1 := isCycle_shift D d
  rw [← h6] at e1
  obtain ⟨e, he⟩ : p ∣ n := by rw [← e1.per]; exact Function.IsPeriodicPt.minimalPeriod_dvd hz
  rw [he, deriv_pow e1.fix, e1.mult, norm_pow, hl.norm'_eq_one hq.ne', one_pow] at hrep
  exact lt_irrefl _ hrep

/-- at a parameter with an attracting cycle no multiplier is `1` -/
lemma Words.simple (W : Words T) {ζ l : ℂ} (hn : 0 < n) (D : IsCycle c n ζ l)
    (hl : ‖l‖ < 1) : Simple c n := fun z hz hd =>
  by
  have hper : Function.IsPeriodicPt (f c) n z := hz
  set p := Function.minimalPeriod (f c) z with hp
  have hzp : (f c)^[p] z = z := Function.iterate_minimalPeriod
  obtain ⟨e, he⟩ := hper.minimalPeriod_dvd
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at he; omega
  have h1 : deriv (f c)^[p] z ^ e = 1 := by rw [← deriv_pow hzp, ← he]; exact hd
  exact
    W.no_attr (y := z) ⟨hper.minimalPeriod_pos hn, hp.symm, rfl⟩
      (orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨e, he0, h1⟩))
      (IsPrimitiveRoot.orderOf _) D hl

/--
**A critical value sector at each parameter with an attracting cycle of period `n ≥ 2`**, with a
point of the cycle in `Sec'`
-/
lemma Hyps.attr_sector (H : Hyps Φ Y R) (W : Words T) (hc : c ∈ M) (hn : 2 ≤ n) {ζ l : ℂ}
    (D : IsCycle c n ζ l) (hl : ‖l‖ < 1) :
    ∃ (t t' : ℝ) (r y y' α : ℂ),
      Portrait Φ n t t' r ∧
        c ∉ connectedComponentIn (cut Φ t t' r)ᶜ 0 ∧
          Crit (R c) (fill c) (f c) n c y t t' ∧
            Pull (R c) (fill c) (f c) n y y' α t t' ∧ IsCycle c n α l :=
  by
  have hn0 : 0 < n := by omega
  have hs := W.simple hn0 D hl
  obtain ⟨t, α, i, ⟨y, t', y', U', U, e, Q⟩, hi⟩ :=
    H.exists_sector hc hn hs D.per fun θ hθ hθl =>
      by
      obtain ⟨w, h1, -, h2⟩ := H.rep hc hn0 hs hθ
      obtain rfl : w = ζ := tendsto_nhds_unique h1 hθl
      rw [D.mult] at h2; linarith
  obtain ⟨r, h1, -, h2⟩ := H.port.wake c hc n y t t' Q.crit Q.rep
  refine ⟨t, t', r, y, y', α, h1, h2, Q.crit, Q.pull, ?_⟩
  have h3 := isCycle_shift D (n * i - i)
  rwa [hi, back hn0 Q.pull.αfix] at h3

/-- **The main component of a word is not on the side of `0` of the cut at its root**: it has a
point on the far side. -/
theorem Hyps.center_side (H : Hyps Φ Y R) (W : Words T) (hΦ : ExtMap Φ) (hf : ∀ q : ℕ,
    2 ≤ q → PLands Φ (1 / (2 ^ q - 1)) (Chart.cardioid (Chart.e (1 / q)))) {u : List T.P}
    (hu : u ≠ []) {a b : ℝ} (P₀ : Portrait Φ (T.wordPeriod u) a b (T.root u)) :
    ∃ c ∈ T.main u, c ∉ connectedComponentIn (cut Φ a b (T.root u))ᶜ 0 := by
  classical
  by_contra! hcon
  have hn := two_le_word hu
  set n := T.wordPeriod u with hndef
  have hn0 : 0 < n := by omega
  have := neZero_word T u
  obtain ⟨A, B, hAB⟩ := H.rootConv W
  obtain ⟨u₀, -, -, b2, b3, b4, y₀, C₀, hd₀⟩ := hAB P₀
  obtain rfl : u₀ = u := W.root_inj b2
  set c₀ := T.root u₀ with hc₀def
  have hc₀ : c₀ ∈ M := P₀.root_mem
  obtain ⟨p, q, yp, lp, D, hq, hlp, hpq⟩ := W.par_of_word u₀
  obtain ⟨ψ, h1, h2, -, h4⟩ := W.chart u₀
  obtain ⟨l, hl, hl1⟩ := one_seq
  have hcl : Tendsto (fun k => ψ (l k)) atTop (𝓝 c₀) := h4.comp (tendsto_nhdsWithin_iff.2 ⟨hl1,
      Eventually.of_forall hl⟩)
  have hmain : ∀ k, ψ (l k) ∈ T.main u₀ := fun k => by rw [← h2]; exact mem_image_of_mem _ (hl k)
  have hcM : ∀ k, ψ (l k) ∈ M := fun k => T.main_subset_M _ (hmain k)
  choose ζ hζ using fun k => multChart_cycle h1 (hl k)
  choose t t' r y y' α hP hside hC hQ hα using fun k => H.attr_sector W (hcM k) hn (hζ k)
      (mem_ball_zero_iff.1 (hl k))
  -- one pair of angles for infinitely many `k`
  obtain ⟨F1, -⟩ := Fx_card (n := n) (by omega)
  have hF : ∀ k, (t k, t' k) ∈ Fx n ×ˢ Fx n := fun k => by
    have p1 := (hP k).pos; have p2 := (hP k).lt; have p3 := (hP k).lt_one
    exact ⟨⟨p1, by linarith, (hP k).per⟩, by linarith, p3, (hP k).per'⟩
  obtain ⟨⟨s, s'⟩, hfreq⟩ : ∃ v : ℝ × ℝ, ∃ᶠ k in atTop, (t k, t' k) = v := by
    by_contra! h5
    have h6 : ∀ᶠ k in atTop, ∀ v ∈ Fx n ×ˢ Fx n, (t k, t' k) ≠ v := (eventually_all_finite
        (F1.prod F1)).2 fun v _ => by simpa using h5 v
    obtain ⟨k, hk⟩ := h6.exists
    exact hk _ (hF k) rfl
  obtain ⟨φ, hφ, hφe⟩ := extraction_of_frequently_atTop hfreq
  have et : ∀ k, t (φ k) = s := fun k => congrArg Prod.fst (hφe k)
  have et' : ∀ k, t' (φ k) = s' := fun k => congrArg Prod.snd (hφe k)
  -- the points `α` have a limit on the parabolic cycle
  have hcl' := hcl.comp hφ.tendsto_atTop
  obtain ⟨x, κ, hκ, hx⟩ : ∃ x, ∃ κ : ℕ → ℕ, StrictMono κ ∧ Tendsto (fun k => α (φ (κ k)))
      atTop (𝓝 x) := by
    obtain ⟨K, hK⟩ := (isBounded_range_of_tendsto _ hcl').exists_norm_le
    obtain ⟨x, -, κ, hκ, hx⟩ := tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : ℂ))
        (r := 1 + K)) (x := fun k => α (φ k)) (fun k => by
      rw [mem_closedBall_zero_iff]
      have := (hα (φ k)).norm_le; have := hK _ ⟨k, rfl⟩
      simp only [Function.comp] at this
      linarith)
    exact ⟨x, κ, hκ, hx⟩
  have hcl'' := hcl'.comp hκ.tendsto_atTop
  have hlk := (hl1.comp hφ.tendsto_atTop).comp hκ.tendsto_atTop
  have hx2 : Tendsto (fun k => (ψ (l (φ (κ k))), α (φ (κ k)))) atTop (𝓝 (c₀, x)) :=
      hcl''.prodMk_nhds hx
  have hit : ∀ m, Tendsto (fun k => (f (ψ (l (φ (κ k)))))^[m] (α (φ (κ k)))) atTop (𝓝 ((f c₀)^[m]
      x)) := fun m => ((FinOrb.contDiff_iter m).continuous.tendsto (c₀, x)).comp hx2
  have hxf : (f c₀)^[n] x = x := tendsto_nhds_unique (hit n) (hx.congr fun k => ((hα _).fix).symm)
  have hxd : deriv (f c₀)^[n] x = 1 := by
    have h5 : Tendsto (fun k => l (φ (κ k))) atTop (𝓝 (deriv (f c₀)^[n] x)) := by
      rw [(FinOrb.iter_deriv c₀ x n).deriv]
      refine (tendsto_finsetProd (Finset.range n) fun j _ => (hit j).const_mul 2).congr fun k => ?_
      have e := (hα (φ (κ k))).mult
      rw [(FinOrb.iter_deriv _ _ n).deriv] at e; exact e
    exact tendsto_nhds_unique h5 hlk
  obtain ⟨i₁, hi₁⟩ := W.one c₀ yp lp p q D hq hlp x n hn0 hxf (by rw [hxd]; simp)
  obtain ⟨i₀, hi₀⟩ := W.one c₀ yp lp p q D hq hlp y₀ n hn0 C₀.fix (by rw [hd₀]; simp)
  -- every point of the cycle is `f^j(y₀)`
  have hyp : ∀ i, ∃ j, (f c₀)^[i] yp = (f c₀)^[j] y₀ := fun i => by
    refine ⟨i + (p * i₀ - i₀), ?_⟩
    rw [Function.iterate_add_apply, hi₀, back D.pos D.fix]
  obtain ⟨j₁, hj₁⟩ := hyp i₁
  -- the root of the pair `(s, s')`
  have P : Portrait Φ n s s' (r (φ 0)) := by have := hP (φ 0); rwa [et, et'] at this
  set r₀ := r (φ 0)
  have hr : ∀ k, r (φ k) = r₀ := fun k => by
    have := hP (φ k); rw [et, et'] at this
    exact tendsto_nhds_unique this.lands P.lands
  have hside' : ∀ k, ψ (l (φ k)) ∉ connectedComponentIn (cut Φ s s' r₀)ᶜ 0 :=
      fun k => by have := hside (φ k); rwa [et, et', hr] at this
  obtain ⟨v, -, v1, v2, v3, v4, -⟩ := hAB P
  have hne : c₀ ≠ r₀ := fun h => by
    have h5 : v = u₀ := W.root_inj (v2.trans h.symm)
    refine hside' 0 ?_
    rw [v3, v4, h5, ← b3, ← b4, ← h]
    exact hcon _ (hmain _)
  have hc₀side : c₀ ∉ connectedComponentIn (cut Φ s s' r₀)ᶜ 0 := fun h => by
    obtain ⟨k, hk⟩ := (hcl'.eventually ((Crossing.isClosed_cut hΦ P.lands
        P.lands').isOpen_compl.connectedComponentIn.mem_nhds h)).exists
    exact hside' k hk
  have q1 := P₀.pos; have q2 := P₀.lt; have q3 := P₀.lt_one
  have ha := inner hΦ W hf P v2 v1 hc₀ hne hc₀side q1 (by linarith) P₀.lands
  have hb := inner hΦ W hf P v2 v1 hc₀ hne hc₀side (by linarith) q3 P₀.lands'
  -- the rays `s`, `s'` land at repelling points
  have C1 := hC (φ 0)
  rw [et, et'] at C1
  have hrep : ∀ θ, (θ = s ∨ θ = s') → (∃ m : ℤ, 2 ^ n * θ = θ + m) → ∃ z, Lands R c₀ θ z ∧ (f
      c₀)^[n] z = z ∧ 1 < ‖deriv (f c₀)^[n] z‖ := fun θ hθ ⟨m, hm⟩ => by
    obtain ⟨w, h5, h6, -⟩ := H.rays.land_per c₀ hc₀ θ n hn0 ⟨m, hm⟩
    obtain ⟨w', a1, a2, a3⟩ := (H.land Y (ext_of_boe H.boe) c₀ (Gr_fill (zero_fill hc₀))
        θ).1 n hn0 ⟨m, by linarith⟩
    obtain rfl : w' = w := tendsto_nhds_unique a1 (lands_iff H.eq hc₀ h5)
    refine ⟨w', h5, h6, a3.resolve_right ?_⟩
    rintro ⟨e, he, hde⟩
    have h7 : ‖deriv (f c₀)^[n] w'‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _)
        he.ne').1 (by rw [← norm_pow, hde, norm_one])
    obtain ⟨i, hi⟩ := W.one c₀ yp lp p q D hq hlp w' n hn0 h6 h7.le
    obtain ⟨j, hj⟩ := hyp i
    rw [hi, hj] at h5
    obtain ⟨j', m', h8 | h8⟩ := parab_angle H hc₀ C₀ h5
    · exact crit_angle H (hcM _) C1 hθ j' m' (h8 ▸ ha)
    · exact crit_angle H (hcM _) C1 hθ j' m' (h8 ▸ hb)
  obtain ⟨z₁, k1, k2, k3⟩ := hrep s (Or.inl rfl) P.per
  obtain ⟨z₂, k4, k5, k6⟩ := hrep s' (Or.inr rfl) P.per'
  -- the critical orbit does not hit them
  have D₀ := isCycle_shift D i₀
  rw [← hi₀] at D₀
  have hhit : ∀ z, (f c₀)^[n] z = z → 1 < ‖deriv (f c₀)^[n] z‖ → ∀ i, (f c₀)^[i] 0 ≠ z :=
      fun z hz hz' i =>
    no_hit H hc₀ D₀ hq hlp hn0 C₀.per (j := 0) C₀.land hd₀ hz hz' i
  have hnez : ∀ z, 1 < ‖deriv (f c₀)^[n] z‖ → x ≠ z :=
    fun z hz h => by rw [← h, hxd, norm_one] at hz; exact lt_irrefl _ hz
  have hxK : x ∈ fill c₀ := by rw [hi₁, hj₁]; exact (H.dyn hc₀).mem_iter C₀.mem j₁
  have hφl : Lands R c₀ (2 ^ j₁ * a) x := by rw [hi₁, hj₁]; exact (H.dyn hc₀).ld_iter C₀.land j₁
  obtain ⟨m, hm⟩ := C₀.per
  exact H.no_limit hc₀ (c := fun k => ψ (l (φ (κ k)))) (y := fun k => y (φ (κ k))) (y' :=
      fun k => y' (φ (κ k))) (α := fun k => α (φ (κ k))) (fun k => hcM _) hcl'' hx
    (fun k => by have := hC (φ (κ k)); rwa [et, et'] at this)
        (fun k => by have := hQ (φ (κ k)); rwa [et, et'] at this)
    k1 k4 k3 k6 (hhit _ k2 k3) (hhit _ k5 k6) hxK hxf (hnez _ k3) (hnez _ k6) ⟨2 ^ j₁ * m,
        by push_cast; linear_combination (2 : ℝ) ^ j₁ * hm⟩ hφl

/--
**`P * M` is the copy of a word**: [Mil00b, Theorem 8.2] with [Lyu99, §5.1], as `Hyps.word`,
without `WakeConv`
-/
theorem Hyps.word' (H : Hyps Φ Y R) (W : Words T) (hΦ : ExtMap Φ)
    (hf : ∀ q : ℕ, 2 ≤ q → PLands Φ (1 / (2 ^ q - 1)) (Chart.cardioid (Chart.e (1 / q))))
    (hC : Copies T Φ R) {t t' : ℝ} {r : ℂ} (P : Portrait Φ n t t' r) :
    ∃ u : List T.P,
      u ≠ [] ∧
        T.wordPeriod u = n ∧ Subtype.val '' T.copy u = copyM Φ R n t t' r ∧ T.root u = r :=
  by
  obtain ⟨a, b, hab⟩ := H.rootConv W
  obtain ⟨u, hu, u1, u2, u3, u4, -⟩ := hab P
  obtain ⟨n₂, s, s', r₂, P₂, hcop⟩ := hC u hu
  obtain ⟨v, hv, v1, v2, v3, v4, -⟩ := hab P₂
  refine ⟨u, hu, u1, ?_, u2⟩
  suffices h : u = v by
    subst h
    rw [hcop, u3, u4, v3, v4, ← u1, ← v1, ← u2, ← v2]
  by_contra hne
  have hrr : r ≠ r₂ := fun h => hne (W.root_inj (by rw [u2, v2, h]))
  have hr₂ : r₂ ∈ Subtype.val '' T.copy u := by rw [hcop]; exact
      ⟨P₂.root_mem, Or.inl rfl⟩
        -- `r` is on the far side of the cut at `r₂`
  have h1 : r ∉ connectedComponentIn (cut Φ s s' r₂)ᶜ 0 :=
    by
    have h2 : r ∈ copyM Φ R n₂ s s' r₂ := by rw [← hcop, ← u2]; exact ⟨_, ⟨_, rfl⟩, rfl⟩
    exact
      (h2.2.resolve_left hrr).2.1
        -- `r₂` is on the far side of the cut at `r`
  have h2 : r₂ ∉ connectedComponentIn (cut Φ t t' r)ᶜ 0 := fun h3 =>
    by
    obtain ⟨c, hc, hcs⟩ :=
      H.center_side W hΦ hf hu (a := t) (b := t') (by rw [u1, u2]; exact P)
    rw [u2] at hcs
    have h4 :=
      copy_sub_wake hΦ H.mil.limb u (t := t) (t' := t') (by rw [u2]; exact P.lands)
        (by rw [u2]; exact P.lands')
    rw [u2] at h4
    have h5 := (h4 hr₂).resolve_left hrr.symm
    have h6 : c ∈ Crossing.wake Φ t t' r (T.center u) :=
      by
      refine (h4 ?_).resolve_left fun h7 => ?_
      · obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := hc
        exact ⟨_, ⟨x, rfl⟩, rfl⟩
      · -- the root has a parabolic cycle
        have := neZero_word T u
        obtain ⟨ψ, k1, k2, -, -⟩ := W.chart u
        rw [← k2] at hc
        obtain ⟨l, hl, hlc⟩ := hc
        obtain ⟨ζ, hζ⟩ := multChart_cycle k1 hl
        obtain ⟨p, q, y, m, D, hq, hm, -⟩ := W.par_of_word u
        rw [hlc, h7, ← u2] at hζ
        exact W.no_attr D hq hm hζ (mem_ball_zero_iff.1 hl)
    refine hcs ?_
    unfold Crossing.wake at h5 h6
    rw [connectedComponentIn_eq h3, ← connectedComponentIn_eq h5]
    exact h6
  have h0 : r ≠ 0 := fun h =>
    by
    obtain ⟨p, q, y, m, D, hq, hm, -⟩ := W.par_of_word u
    rw [u2, h, show (0 : ℂ) = Chart.cardioid 0 by simp [Chart.cardioid]] at D
    exact W.no_attr D hq hm (cardioid_cycle 0) (by simp)
  exact cross hΦ P P₂ hrr h0 h2 h1

/-- **`PortCopies`** from `Fib.Copies` and `AllCenters` (in `Words`). -/
theorem portCopies_of' (H : Hyps Φ Y R) (W : Words T) (hΦ : ExtMap Φ)
    (hf : ∀ q : ℕ, 2 ≤ q → PLands Φ (1 / (2 ^ q - 1)) (Chart.cardioid (Chart.e (1 / q))))
    (hC : Copies T Φ R) : PortCopies T Φ R :=
  ⟨fun _ _ _ _ P => H.word' W hΦ hf hC P, fun _ _ _ _ P _ _ h => H.attached W P h⟩

end MLC.LitRen
