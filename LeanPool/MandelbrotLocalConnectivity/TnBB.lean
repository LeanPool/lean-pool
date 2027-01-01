/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnBA
public import LeanPool.MandelbrotLocalConnectivity.FlowD
public import LeanPool.MandelbrotLocalConnectivity.TnAB

/-! # The tuning data, package B, II: the parabolic point at a primitive root

Paper proof: `notes-review/TunPackages-proof.md`, B1 to B3.
* `par_away`: for `P(u) = u + A u^(N+1) + …`, the points near `0` outside the attracting petals
  move away from `0`;
* `prim_data`: at a primitive root `y` has exact period `n` and multiplier `1`;
* `Basin`, `exists_basin`: a connected invariant set `D ⊆ S ∩ K` with `r ∈ D`, `y ∈ closure D`,
  `F^k(r) → y`;
* **`away`**: the points near `y` outside the critical value sector move away from `y`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.FinOrb MLC.Delay MLC.Centers
open MLC.Tun (Po Co)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.ParaJ (Zc)

variable {n : ℕ} {t t' : ℝ} {r y : ℂ}

lemma V_conn (R : ℝ) : IsPreconnected (Flw.V R) :=
  by
  have e : Flw.V R = {Z : ℂ | R < Z.re + Z.im} ∪ {Z : ℂ | R < Z.re - Z.im} :=
    by
    ext Z; change R < Z.re + |Z.im| ↔ R < Z.re + Z.im ∨ R < Z.re - Z.im
    rcases abs_cases Z.im with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · exact ⟨Or.inl, fun h => by rcases h with h | h <;> linarith⟩
    · exact ⟨fun h => Or.inr (by linarith), fun h => by rcases h with h | h <;> linarith⟩
  have c1 : Convex ℝ {Z : ℂ | R < Z.re + Z.im} :=
    convex_halfSpace_gt (f := fun Z : ℂ => Z.re + Z.im)
      ⟨fun a b => by simp; ring, fun s a => by simp; ring⟩ R
  have c2 : Convex ℝ {Z : ℂ | R < Z.re - Z.im} :=
    convex_halfSpace_gt (f := fun Z : ℂ => Z.re - Z.im)
      ⟨fun a b => by simp; ring, fun s a => by simp; ring⟩ R
  rw [e]
  exact c1.isPreconnected.union ((R + 1 : ℝ) : ℂ) (by simp) (by simp) c2.isPreconnected

lemma pet_conn {N : ℕ} (hN : 0 < N) (v : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected (Flw.Pet N v R) :=
  (V_conn R).image _ (Flw.psi_diff hN v hR).continuousOn

/-- **Away from the attracting petals a parabolic germ expands.** -/
theorem par_away {P g : ℂ → ℂ} {N : ℕ} {A : ℂ} (E : ParaJ.Par P g N A) {R : ℝ}
    (hR : 0 < R) : ∃ ρ > 0, ∀ u, u ≠ 0 → ‖u‖ ≤ ρ → Zc N A u ∉ Flw.V R → ‖u‖ < ‖P u‖ :=
  by
  obtain ⟨ρ₀, hρ₀, h1⟩ := ParaJ.Par.near_one E (ε := 1 / 8) (by norm_num)
  have hN := E.hN
  have hk : 0 < N * ‖A‖ := mul_pos (by exact_mod_cast hN) (norm_pos_iff.2 E.hA)
  have h2 : ∀ᶠ u : ℂ in 𝓝 0, N * ‖A‖ * ‖u‖ ^ N < 1 / (4 * (R + 1)) :=
    by
    have h3 : Continuous fun u : ℂ => N * ‖A‖ * ‖u‖ ^ N := by fun_prop
    have h4 := h3.tendsto 0
    rw [norm_zero, zero_pow hN.ne', mul_zero] at h4
    exact h4.eventually_lt_const (by positivity)
  obtain ⟨ρ₁, hρ₁, h2⟩ := Metric.eventually_nhds_iff_ball.1 h2
  have hm : 0 < min ρ₀ ρ₁ := lt_min hρ₀ hρ₁
  refine ⟨min ρ₀ ρ₁ / 2, by linarith, fun u hu hun hV => ?_⟩
  have hu1 : ‖u‖ < min ρ₀ ρ₁ := by linarith
  obtain ⟨hP, h5⟩ := h1 u hu (hu1.trans_le (min_le_left _ _))
  have h6 := h2 u (mem_ball_zero_iff.2 (hu1.trans_le (min_le_right _ _)))
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hP0 : 0 < ‖P u‖ := norm_pos_iff.2 hP
  have hZ := ParaJ.Z_norm (N := N) (A := A) u
  have hZ' := ParaJ.Z_norm (N := N) (A := A) (P u)
  have hlt : ‖Zc N A (P u)‖ < ‖Zc N A u‖ :=
    by
    have hbig : 4 * (R + 1) < ‖Zc N A u‖ := by
      rw [hZ, lt_inv_comm₀ (by positivity) (by positivity)]; simpa using h6
    set Z := Zc N A u
    have hV : Z.re + |Z.im| ≤ R := not_lt.1 hV
    have hn1 := norm_le_abs_re_add_abs_im Z
    have hi := abs_nonneg Z.im
    have hre : Z.re < 0 := by by_contra! h; rw [abs_of_nonneg h] at hn1; linarith
    rw [abs_of_neg hre] at hn1
    have hsq : ‖Z + 1‖ ^ 2 = ‖Z‖ ^ 2 + 2 * Z.re + 1 := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]; simp; ring
    have h7 : ‖Z + 1‖ < ‖Z‖ - 1 / 8 :=
      lt_of_pow_lt_pow_left₀ 2 (by linarith) (by rw [hsq]; nlinarith)
    have h8 : ‖Zc N A (P u)‖ ≤ ‖Zc N A (P u) - Z - 1‖ + ‖Z + 1‖ := by
      have := norm_add_le (Zc N A (P u) - Z - 1) (Z + 1);
      rwa [show Zc N A (P u) - Z - 1 + (Z + 1) = Zc N A (P u) by ring] at this
    linarith
  rw [hZ, hZ', inv_lt_inv₀ (by positivity) (by positivity)] at hlt
  exact lt_of_pow_lt_pow_left₀ N hP0.le (lt_of_mul_lt_mul_left hlt hk.le)

/-- at a primitive root the cycle has exact period `n` -/
theorem prim_data (P : Po n t t' r) (hs : ¬SameOrb t t') :
    ∃ y, IsCycle r n y 1 ∧ Crit (Rb r) (fill r) (f r) n r y t t' :=
  by
  obtain ⟨p, q, y, l, D, hq, hq0, e, C, hd⟩ := root_data P
  have I := MilS.itf
  have hp : p = n := by
    by_contra hne
    have hlt : p < n := lt_of_le_of_ne (Nat.le_of_dvd C.hn ⟨q, e.symm⟩) hne
    rcases
      cases_of I.jan I.rays I.boe I.eq I.land r P.root_mem y p t D.pos D.per
        ⟨n, C.hn, C.perAng⟩ C.land with
      ⟨h2, -⟩ | h2
    · obtain ⟨m, h3⟩ := h2 t C.land
      exact C.exact _ D.pos hlt m h3
    · exact hs (h2 t' C.land')
  subst hp
  exact ⟨y, ⟨D.pos, D.per, hd⟩, C⟩

lemma not_int {c : ℂ} (hc : c ∈ M) {θ : ℝ} {x : ℂ} (h : Ld (Rb c) θ x) : x ∉ intK c :=
  fun hx =>
  by
  obtain ⟨s, h1, h2⟩ :=
    ((h.eventually ((isOpen_intK c).mem_nhds hx)).and self_mem_nhdsWithin).exists
  have X := hyps.dyn hc
  have h3 : Gr c (Rb c θ s) = 0 := interior_subset h1
  rw [X.gr _ _ h2] at h3
  exact (mem_Ioi.1 h2).ne' h3

lemma int_fill {c z : ℂ} (h : z ∈ intK c) : z ∈ fill c := by
  by_contra h1
  have h2 : Gr c z = 0 := interior_subset h
  exact (Gr_pos h1).ne' h2

/-- a connected set in the interior of `K` that meets the sector is in it -/
lemma in_sec (hr : r ∈ M) (C : Crit (Rb r) (fill r) (f r) n r y t t') {T : Set ℂ}
    (hT : IsPreconnected T) (hTK : ∀ z ∈ T, z ∈ fill r ∧ z ≠ y) {w : ℂ} (hw : w ∈ T)
    (hw' : w ∈ Sec (Rb r) y t t') : T ⊆ Sec (Rb r) y t t' :=
  by
  have X := hyps.dyn hr
  have h1 := C.pos; have h2 := C.lt; have h3 := C.lt_one
  refine
    comp_sub (X.avoid C.mem (by linarith) ⟨by linarith, by linarith⟩ one_pos) hT
      (fun z hz h => ?_) hw hw'
  rcases h with h | h <;> exact (hTK z hz).2 (X.mem_K_ry (hTK z hz).1 h)

/-- the image of the critical component -/
structure Basin (r y : ℂ) (n : ℕ) (t t' : ℝ) (D : Set ℂ) : Prop where
  conn : IsPreconnected D
  mem : r ∈ D
  int : D ⊆ intK r
  maps : MapsTo (f r)^[n] D D
  sec : D ⊆ Sec (Rb r) y t t'
  clos : y ∈ closure D
  lim : Tendsto (fun k => (f r)^[n * k] r) atTop (𝓝 y)

/-- the basin at a root: `D` is a connected invariant set (primitive and satellite roots) -/
theorem exists_basin' {p q : ℕ} {l : ℂ} (hr : r ∈ M) (hy : IsCycle r p y l) (hq : 0 < q)
    (hl : IsPrimitiveRoot l q) (e : p * q = n) (hd : deriv (f r)^[n] y = 1)
    (C : Crit (Rb r) (fill r) (f r) n r y t t') : ∃ D, Basin r y n t t' D :=
  by
  have hn := C.hn
  have X := hyps.dyn hr
  obtain ⟨x₀, χ, S, k, w₀, D⟩ := RootMap.exists_dyn Flw.flower hy hq hl (n := n) e.symm
  have hcm : ∀ j z, (f r)^[j] (f r z) = f r ((f r)^[j] z) := fun j z => by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  have h0 : f r 0 = r := by simp [f]
  set B := f r '' Delay.basin r 0 with hB
  have b1 : IsPreconnected B :=
    isPreconnected_connectedComponentIn.image _ (f_diff r).continuous.continuousOn
  have b2 : r ∈ B := ⟨0, D.zero, h0⟩
  have b3 : B ⊆ intK r := by rintro _ ⟨z, hz, rfl⟩; exact f_intK (connectedComponentIn_subset _ _
      hz)
  have b4 : MapsTo (f r)^[n] B B := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, D.maps hz, (hcm n z).symm⟩
  have b5 : B ⊆ Sec (Rb r) y t t' :=
    in_sec hr C b1 (fun z hz => ⟨int_fill (b3 hz), fun h => not_int hr C.land (h ▸ b3 hz)⟩)
      b2 C.crit
  have b6 : f r x₀ ∈ closure B :=
    map_mem_closure (f_diff r).continuous (frontier_subset_closure D.bdry) fun z hz =>
      ⟨z, hz, rfl⟩
  have b7 : Tendsto (fun k => (f r)^[n * k] r) atTop (𝓝 (f r x₀)) :=
    by
    refine (((f_diff r).continuous.tendsto x₀).comp D.lim).congr fun k => ?_
    simp only [Function.comp]; rw [← hcm, h0]
  obtain ⟨i, hi⟩ : ∃ i, (f r)^[i] x₀ = y :=
    by
    by_contra! hne
    have h1 : 1 < ‖deriv (f r)^[n] y‖ :=
      AMap.repellingP D.pos hn D.fix ⟨0, by simpa using D.lim⟩ C.fix hne
    rw [hd, norm_one] at h1; exact lt_irrefl _ h1
  have hx : f r x₀ = (f r)^[n * i - i + 1] y := by
    rw [Function.iterate_succ_apply', ← hi, back hn D.fix]
  have he : f r x₀ = y := by
    by_contra hne
    refine C.orb (n * i - i + 1) (hx ▸ hne) (hx ▸ ?_)
    have hK : f r x₀ ∈ fill r := hx ▸ X.mem_iter C.mem _
    have h1 : IsPreconnected (insert (f r x₀) B) :=
      b1.subset_closure (subset_insert _ _) (insert_subset b6 subset_closure)
    refine in_sec hr C h1 ?_ (mem_insert_of_mem _ b2) C.crit (mem_insert _ _)
    rintro z (rfl | hz)
    · exact ⟨hK, hne⟩
    · exact ⟨int_fill (b3 hz), fun h => not_int hr C.land (h ▸ b3 hz)⟩
  rw [he] at b6 b7
  exact ⟨B, b1, b2, b3, b4, b5, b6, b7⟩

theorem exists_basin (hr : r ∈ M) (hy : IsCycle r n y 1)
    (C : Crit (Rb r) (fill r) (f r) n r y t t') : ∃ D, Basin r y n t t' D :=
  exists_basin' hr hy one_pos IsPrimitiveRoot.one (mul_one n) hy.mult C

/-- **The points near `y` outside the critical value sector move away from `y`.** -/
theorem away (hr : r ∈ M) (hy : IsCycle r n y 1)
    (C : Crit (Rb r) (fill r) (f r) n r y t t') : ∃ ρ > 0, Away (Rb r) r y n t t' ρ :=
  by
  have hn := C.hn
  obtain ⟨D, B⟩ := exists_basin hr hy C
  obtain ⟨a, ha, hO⟩ :=
    Flw.flower.leauFatou.nondeg hn one_pos hy.per IsPrimitiveRoot.one
      (hy.hasDerivAt one_ne_zero (hy.mem 0))
  rw [mul_one] at hO
  set P : ℂ → ℂ := fun u => (f r)^[n] (y + u) - y with hP
  have hPd : Differentiable ℂ P :=
    ((Pseudo.f_iter_diff r n).comp
          (by fun_prop : Differentiable ℂ fun u : ℂ => y + u)).sub_const
      y
  obtain ⟨g, E⟩ : ∃ g, ParaJ.Par P g 1 a := Flw.par_of_bigO one_pos ha (hPd.analyticAt 0) hO
  obtain ⟨R, φ, F, -⟩ := Flw.Par.flower E one_pos
  have hit : ∀ (k : ℕ) (u : ℂ), P^[k] u = (f r)^[n * k] (y + u) - y := fun k u => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Nat.mul_succ, Nat.add_comm,
        Function.iterate_add_apply];
      simp only [P, add_sub_cancel]
        -- the petal is in `K`
  have hK : ∀ v, Flw.Att 1 a v → ∀ u ∈ Flw.Pet 1 v R, y + u ∈ fill r ∧ y + u ≠ y :=
    fun v hv u hu =>
    by
    have h1 : RootMap.Dir r y n 1 v (y + u) :=
      by
      have h2 := F.dir v hv u hu
      unfold Flw.Dr at h2; unfold RootMap.Dir; simpa only [hit] using h2
    refine ⟨?_, fun h => (Flw.mem_Pet one_pos hv F.R0.le hu).1 (by simpa using h)⟩
    by_contra h3
    exact
      (Gr_pos h3).ne'
        (RootMap.Gr_of_lim hn C.fix (h1.lim one_pos))
          -- the critical orbit enters it
  have horb : ∀ k, (f r)^[n * k] r ∈ D := fun k =>
    by
    rw [Function.iterate_mul]
    induction k with
    | zero => exact B.mem
    | succ k ih => rw [Function.iterate_succ_apply']; exact B.maps ih
  obtain ⟨v, hv, h1⟩ :=
    F.absorb (fun k => (f r)^[n * k] r - y)
      (fun k => by
        simp only [P, add_sub_cancel]
        rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply])
      (fun k h => not_int hr C.land (sub_eq_zero.1 h ▸ B.int (horb k)))
      (by have := B.lim.sub_const y; rwa [sub_self] at this)
  obtain ⟨k, hk⟩ := h1.exists
  have hS : (fun u => y + u) '' Flw.Pet 1 v R ⊆ Sec (Rb r) y t t' :=
    by
    refine
      in_sec hr C ((pet_conn one_pos v F.R0.le).image _ (by fun_prop)) ?_ ⟨_, hk, rfl⟩
        (by simpa using B.sec (horb k))
    rintro _ ⟨u, hu, rfl⟩; exact hK v hv u hu
  obtain ⟨ρ, hρ, h2⟩ := par_away E F.R0
  refine ⟨ρ, hρ, fun z hz hzy hzS => ?_⟩
  have h3 :=
    h2 (z - y) (sub_ne_zero.2 hzy) hz fun h4 =>
      by
      obtain ⟨v', hv', h5⟩ := Flw.exists_Pet one_pos ha (sub_ne_zero.2 hzy) h4
      have e : v' = v := by
        unfold Flw.Att at hv hv'
        rw [← hv, pow_one, pow_one] at hv'
        exact mul_left_cancel₀ (by simpa using ha) hv'
      rw [e] at h5
      exact hzS (hS ⟨_, h5, by ring⟩)
  simpa [hP] using h3

end MLC.Tn
