/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuE
public import LeanPool.MandelbrotLocalConnectivity.BuD

/-! # Rounds, II: change of the access, and the theorem for one bush

* `log_bound`: a logarithm of `p - y` is bounded on bounded parts of the disk (Schwarz-Pick in a
  half-plane);
* `turn_core`: two lifts of the annulus that differ by a turn with winding number `≤ m` about a
  point `y` have near points with near real coordinates (this is [W, 4.3], the change of the
  access);
* `Dsk`: a bush in normal form with its accesses; `Link`: the annulus around `Y j` in the disk of
  `X` is over the annulus around the bush in its own disk;
* `rounds`: **the arcs from the base point of a bush to the base points of the next bushes make
  boundedly many rounds**. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt

noncomputable section
namespace MLC.Bus

lemma norm_of_dd {u : ℂ} (hu : ‖u‖ < 1) {D : ℝ} (h : dd 0 u ≤ D) : 1 / (1 - ‖u‖) ≤ Real.exp D := by
  have h1 := exp_dd (a := 0) (by simp) hu
  rw [pd_zero] at h1
  have h2 := Real.exp_le_exp.2 h
  rw [h1] at h2
  have : 0 < 1 - ‖u‖ := by linarith
  exact (div_le_div_of_nonneg_right (by linarith [norm_nonneg u]) this.le).trans h2

/--
**a logarithm of `p - y` is bounded on bounded parts**: `p` maps the disk to itself, `p 0 = 0`,
`y` is a point that is omitted, `‖y‖ ≥ ρ`
-/
theorem log_bound {p N : ℂ → ℂ} (hp : MapsTo p (ball 0 1) (ball 0 1)) (h0 : p 0 = 0) {y : ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hy : ρ ≤ ‖y‖) (hy1 : ‖y‖ < 1)
    (hN : DifferentiableOn ℂ N (ball 0 1)) (hNe : ∀ u ∈ ball (0 : ℂ) 1, exp (N u) = p u - y)
    {u : ℂ} (hu : ‖u‖ < 1) {D : ℝ} (hD : dd 0 u ≤ D) :
    ‖N u - N 0‖ ≤ 2 * (Real.log 2 + 1 - Real.log ρ) * Real.exp D :=
  by
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have re : ∀ u ∈ ball (0 : ℂ) 1, (N u).re = Real.log ‖p u - y‖ := fun u hu => by
    rw [← hNe u hu, norm_exp, Real.log_exp]
  have hpos : ∀ u ∈ ball (0 : ℂ) 1, 0 < ‖p u - y‖ := fun u hu => by
    rw [← hNe u hu]
    exact norm_pos_iff.2 (exp_ne_zero _)
  set f : ℂ → ℂ := fun u => (Real.log 2 + 1 : ℝ) - N u with hf
  have fre : ∀ u ∈ ball (0 : ℂ) 1, 0 < (f u).re := fun u hu =>
    by
    have h1 : ‖p u - y‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by have := mem_ball1.1 (hp hu); linarith)
    have := Real.log_le_log (hpos u hu) h1
    simp only [hf, sub_re, ofReal_re, re u hu]; linarith
  have f0 : (f 0).re ≤ Real.log 2 + 1 - Real.log ρ :=
    by
    have := Real.log_le_log hρ hy
    simp only [hf, sub_re, ofReal_re, re 0 b0, h0, zero_sub, norm_neg]; linarith
  set a := f 0 with ha
  have a0 := fre 0 b0
  rw [← ha] at a0
  have den : ∀ w : ℂ, 0 < w.re → w + conj a ≠ 0 := fun w hw h => by
    have := congrArg Complex.re h; simp at this; linarith
  set g : ℂ → ℂ := fun u => (f u - a) / (f u + conj a) with hg
  have fd : DifferentiableOn ℂ f (ball 0 1) := (differentiableOn_const _).sub hN
  have gd : DifferentiableOn ℂ g (ball 0 1) :=
    (fd.sub_const _).div (fd.add_const _) fun u hu => den _ (fre u hu)
  have gl : MapsTo g (ball 0 1) (ball 0 1) := fun u hu =>
    by
    have h1 := fre u hu
    rw [mem_ball1]; simp only [hg]
    rw [norm_div, div_lt_one (norm_pos_iff.2 (den _ h1)), ←
      sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply, normSq_apply]
    simp; nlinarith [mul_pos h1 a0]
  have g0 : g 0 = 0 := by simp [hg, ha]
  have k1 : ‖g u‖ ≤ ‖u‖ :=
    Complex.norm_le_norm_of_mapsTo_ball gd (gl.mono_right ball_subset_closedBall) g0 hu
  have k2 : ‖f u - a‖ ≤ ‖u‖ * ‖f u + conj a‖ :=
    by
    simp only [hg, norm_div] at k1
    rwa [div_le_iff₀ (norm_pos_iff.2 (den _ (fre u (mem_ball1.2 hu))))] at k1
  have k3 : ‖f u + conj a‖ ≤ ‖f u - a‖ + 2 * a.re :=
    by
    have e : f u + conj a = (f u - a) + ((2 * a.re : ℝ) : ℂ) := by
      rw [show ((2 * a.re : ℝ) : ℂ) = a + conj a from (add_conj a).symm]; ring
    rw [e]; refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have k4 : ‖N u - N 0‖ = ‖f u - a‖ := by rw [ha]; simp only [hf]; rw [← norm_neg]; congr 1; ring
  have hu1 : 0 < 1 - ‖u‖ := by linarith
  have k5 : ‖f u - a‖ ≤ 2 * a.re * (1 / (1 - ‖u‖)) :=
    by
    rw [mul_one_div, le_div_iff₀ hu1]
    nlinarith [norm_nonneg u, mul_le_mul_of_nonneg_left k3 (norm_nonneg u)]
  rw [k4]
  exact k5.trans (mul_le_mul (by linarith) (norm_of_dd hu hD) (by positivity) (by linarith))

/--
**change of the access**: `B₀`, `B₁` = two lifts of one annulus, `N` = a logarithm of `p - y`; if
the turn from `B₀` to `B₁` winds at most `m` times about `y`, their points near `0` have near real
coordinates
-/
theorem turn_core {K h C₁ M m : ℝ} (hK : 0 < K) (h1 : 1 / K ≤ h) {N B₀ B₁ : ℂ → ℂ}
    (hN : DifferentiableOn ℂ N (ball 0 1))
    (hM : ∀ u, ‖u‖ < 1 → dd 0 u ≤ C₁ + π * K → ‖N u - N 0‖ ≤ M)
    (a1 : DifferentiableOn ℂ B₀ (S h)) (a2 : ∀ z ∈ S h, ‖B₀ z‖ < 1)
    (b1 : DifferentiableOn ℂ B₁ (S h)) (b2 : ∀ z ∈ S h, ‖B₁ z‖ < 1)
    (he : ∀ z ∈ S h, exp (N (B₁ z)) = exp (N (B₀ z))) {c : ℂ} (hc : ‖c‖ = 2 * π)
    (hs : ∀ z ∈ S h, N (B₀ (z + 1)) = N (B₀ z) + c)
    (ht : ∃ z ∈ S h, ‖N (B₁ z) - N (B₀ z)‖ ≤ 2 * π * m) {x y : ℂ} (hx : x.im = h / 2)
    (hy : y.im = h / 2) (nx : dd 0 (B₀ x) ≤ C₁) (ny : dd 0 (B₁ y) ≤ C₁) :
    |y.re - x.re| ≤ M / π + m + 1 :=
  by
  have hh : 0 < h := lt_of_lt_of_le (by positivity) h1
  have pK : 0 < π * K := by positivity
  obtain ⟨z₀, hz₀, t0⟩ := ht
  have hyS := mid_mem' hh hy; have hxS := mid_mem' hh hx
  have k1 : N (B₁ y) - N (B₀ y) = N (B₁ z₀) - N (B₀ z₀) :=
    by
    have :=
      log_incr (convex_S h).isPreconnected
        (hN.continuousOn.comp b1.continuousOn fun z hz => mem_ball1.2 (b2 z hz))
        (hN.continuousOn.comp a1.continuousOn fun z hz => mem_ball1.2 (a2 z hz)) he hz₀ hyS
    simp only [Function.comp_apply] at this
    linear_combination this
  set n := ⌊y.re - x.re⌋ with hn
  have n1 := Int.floor_le (y.re - x.re); have n2 := Int.lt_floor_add_one (y.re - x.re)
  rw [← hn] at n1 n2
  set s : ℂ := y + (-n : ℤ) with hsd
  have s1 : s.im = h / 2 := by simpa [s] using hy
  have s2 : s.re = y.re - n := by simp [s, sub_eq_add_neg]
  have sS := mid_mem' hh s1
  have k2 : N (B₀ y) = N (B₀ s) + n * c :=
    by
    have := shift_int (L := fun z => N (B₀ z)) hs n s sS
    rwa [show s + (n : ℂ) = y by simp [s]] at this
  have k3 : dd 0 (B₀ s) ≤ C₁ + π * K :=
    by
    have t1 := hol_dd hh a1 a2 hxS sS
    rw [sd_mid hh hx s1] at t1
    have e2 : π / h ≤ π * K := by
      rw [div_le_iff₀ hK] at h1
      rw [div_le_iff₀ hh]; nlinarith [Real.pi_pos]
    have e3 : |x.re - s.re| ≤ 1 := by rw [s2, abs_le]; constructor <;> linarith
    have := (mul_le_mul e2 e3 (abs_nonneg _) pK.le).trans (mul_one _).le
    have := dd_tri (a := 0) (by simp) (a2 x hxS) (a2 s sS)
    linarith
  have k4 := hM _ (a2 s sS) k3
  have k5 := hM _ (b2 y hyS) (by linarith)
  have k6 : ‖(n : ℂ) * c‖ ≤ 2 * M + 2 * π * m :=
    by
    have e : (n : ℂ) * c = (N (B₁ y) - N 0) - (N (B₀ s) - N 0) - (N (B₁ z₀) - N (B₀ z₀)) :=
      by rw [← k1, k2]; ring
    rw [e]; refine (norm_sub_le _ _).trans ?_
    linarith [norm_sub_le (N (B₁ y) - N 0) (N (B₀ s) - N 0)]
  rw [norm_mul, hc, Complex.norm_intCast] at k6
  have k7 : |(n : ℝ)| ≤ M / π + m := by
    rw [← sub_le_iff_le_add, le_div_iff₀ Real.pi_pos]; linarith
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (n : ℝ), le_abs_self (n : ℝ)]

/-- **a bush in normal form, with a cycle of accesses to its base point** -/
structure Dsk (K : ℝ) where
  /-- The number of branches of the bush in disk coordinates. -/
  q : ℕ
  [nz : NeZero q]
  /-- The compact bush in the disk. -/
  X : Set ℂ
  /-- The branches of the bush in cyclic order. -/
  Y : ZMod q → Set ℂ
  /-- The covering-strip heights of the branches. -/
  h : ZMod q → ℝ
  /-- The covering projections onto the annuli around the branches. -/
  P : ZMod q → ℂ → ℂ
  /-- The covering-strip height at the distinguished initial region. -/
  h₀ : ℝ
  /-- The covering projection for the distinguished initial region. -/
  P₀ : ℂ → ℂ
  /-- The covering projection from the unit disk. -/
  p : ℂ → ℂ
  /-- The height of the strip covering the whole bush annulus. -/
  hX : ℝ
  /-- The covering map of the whole bush annulus. -/
  R : ℂ → ℂ
  /-- The parameter of the disk map used in the return. -/
  v : ℂ
  /-- The distinguished point lifting the base point of the bush. -/
  a : ℂ
  /-- The cyclic offset of the selected branch. -/
  k : ZMod q
  /-- The lift of the return to the unit disk. -/
  ι : ℂ → ℂ
  /-- The return map in the bush coordinates. -/
  e : ℂ → ℂ
  wd : Wd K X Y h P h₀ P₀ p hX R v a k ι e
  /-- The period of the access cycle at the base point. -/
  r : ℕ
  [rz : NeZero r]
  /-- The access curves in the order of that cycle. -/
  κ : ZMod r → ℝ → ℂ
  out : ∀ i, ∃ ε > 0, Out X (κ i) ε
  step : ∀ i, AStep v a ι (κ (i + 1)) (κ i)

attribute [instance] Dsk.nz Dsk.rz

/--
the annulus around `Y j` in the disk of `X`, covered by `S h`, is over the annulus around the bush
in its own disk. `ρX`, `ρ` = the maps of the two disks to the plane. `ξ` turns the strip around,
since `R` starts at the unit circle.
-/
structure Link {K : ℝ} (ρX : ℂ → ℂ) (P : ℂ → ℂ) (h : ℝ) (D : Dsk K) (ρ ξ : ℂ → ℂ) :
    Prop where
  holo : DifferentiableOn ℂ ξ (S h)
  maps : MapsTo ξ (S h) (S D.hX)
  turn : ∀ z ∈ S h, ξ (z + 1) = ξ z - 1
  proj : ∀ z ∈ S h, ρX (P z) = ρ (D.R (ξ z))

/--
the lift of the annulus to the universal covering of the disk of the bush that belongs to an access
-/
def Side {K : ℝ} (D : Dsk K) (h : ℝ) (ξ B : ℂ → ℂ) : Prop :=
  ∃ i lam, Acs D.p D.R D.hX (D.κ i) lam ∧ ∀ z ∈ S h, B z = lam (ξ z)

/-- the flip of a strip -/
lemma flip_mem {H : ℝ} {z : ℂ} (hz : z ∈ S H) : H * I - z ∈ S H := by
  have h1 := hz.1; have h2 := hz.2
  change 0 < (_ : ℂ).im ∧ (_ : ℂ).im < H
  simp; constructor <;> linarith

lemma flip_sb {H : ℝ} {L : ℂ → ℂ} (hL : Sb H L) : Sb H fun z => L (H * I - z) :=
  ⟨hL.1.comp (by fun_prop) fun z hz => flip_mem hz, fun z hz w hw e => by
    have := hL.2.1 (flip_mem hz) (flip_mem hw) e; linear_combination -this,
    by
    rw [← hL.2.2]; ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, flip_mem hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, flip_mem hz, by simp⟩⟩

/-- **the second side**: it is of the kind `Strp`, and it passes near `0` -/
theorem side_facts (b : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∀ (D : Dsk K),
          D.q ≤ b →
            (∃ ρ, 0 < ρ ∧ 1 / C ≤ ρ ∧ ∀ y ∈ ⋃ j, D.Y j, ρ ≤ ‖y‖) ∧
              ∀ (h : ℝ) (ρX P ρ ξ B : ℂ → ℂ),
                1 / K ≤ h →
                  Link ρX P h D ρ ξ →
                    Side D h ξ B → Strp C h B ∧ ∃ y : ℂ, y.im = h / 2 ∧ dd 0 (B y) ≤ C :=
  by
  obtain ⟨C₁, θ, C0, -, -, hC⟩ := oneBush b K hK
  obtain ⟨C₂, hC₂⟩ := outer_near b K hK
  obtain ⟨c, hc⟩ := near_pull K C₁ hK
  refine ⟨C₁ + |C₂| + |c| + 1, by linarith [abs_nonneg C₂, abs_nonneg c], fun D hD => ?_⟩
  have H := D.wd
  obtain ⟨-, c0, -, c1, -⟩ :=
    hC D.q D.X D.Y D.h D.P D.h₀ D.P₀ D.p D.hX D.R D.v D.a D.k D.ι D.e hD H
  have a1 := abs_nonneg C₂; have a2 := abs_nonneg c
  refine
    ⟨⟨1 / C₁, by positivity, by gcongr; linarith, fun y hy => ?_⟩,
      fun h ρX P ρ ξ B h1 L hB => ?_⟩
  · by_contra! h; exact (c1 (mem_ball_zero_iff.2 h)).2 hy
  have hh : 0 < h := lt_of_lt_of_le (by positivity) h1
  obtain ⟨i, lam, A, hB⟩ := hB
  obtain ⟨Λ, l1, l2, l3, l4, -⟩ := H.out_lift one_pos
  have hx := H.ring.pos
  have F := H.bd.af_out hER
  have hz₀ := Funnel.mid_mem hx
  obtain ⟨l, hl, e⟩ :=
    exists_lf F H.bd.univ (l2 hz₀) (A.maps _ hz₀) (by rw [A.eq _ hz₀, l3 _ hz₀])
  have hlam :=
    lift_thr H.bd.univ hx l1 l2 A.holo (fun z hz => by rw [A.eq z hz, l3 z hz]) hl hz₀ e
  have x1 : D.hX ≤ C₁ := (equi_le hx H.bd.outer.pos l1 l2 l4).trans c0
  constructor
  · refine
      ⟨D.h₀, fun z => l (D.h₀ * I - z), fun z => D.h₀ * I - Λ (ξ z), H.bd.outer.pos, by
        linarith, flip_sb hl.1, (l1.comp L.holo L.maps).const_sub _, fun z hz =>
        flip_mem (l2 (L.maps hz)), fun z hz => ?_, fun z hz => ?_⟩
    · have := equi_int l4 (-1) _ (L.maps hz)
      beta_reduce;
      rw [L.turn z hz, show ξ z - 1 = ξ z + ((-1 : ℤ) : ℂ) by push_cast; ring, this];
      push_cast; ring
    · simp only [sub_sub_cancel]; rw [hlam _ (L.maps hz), hB z hz]
  · obtain ⟨z, z1, z2⟩ :=
      hC₂ D.q D.X D.Y D.h D.P D.h₀ D.P₀ D.p D.hX D.R D.v D.a D.k D.ι D.e hD H D.r D.κ D.out
        D.step i lam A
    obtain ⟨w, w1, w2⟩ :=
      hc h D.hX h1 hx x1 (fun z => lam (D.hX * I - z)) (fun z => D.hX * I - ξ z)
        (A.holo.comp (by fun_prop) fun z hz => flip_mem hz)
        (fun z hz => A.maps _ (flip_mem hz)) (L.holo.const_sub _)
        (fun z hz => flip_mem (L.maps hz)) (fun z hz => by rw [L.turn z hz]; ring)
        (D.hX * I - z) (by simp [z1]; ring)
    simp only [sub_sub_cancel] at w2
    refine ⟨w, w1, ?_⟩
    rw [hB _ (mid_mem' hh w1)]
    linarith [le_abs_self C₂, le_abs_self c]

/-- `Foll` as a map of strips -/
lemma foll_map {G l l' : ℂ → ℂ} {h h' : ℝ} {d : ℕ} (hG : Self G) (hl : Sb h l)
    (hl' : Sb h' l') (hf : Foll G l l' h h' d) :
    ∃ Φ : ℂ → ℂ,
      DifferentiableOn ℂ Φ (S h) ∧
        MapsTo Φ (S h) (S h') ∧
          (∀ z ∈ S h, l' (Φ z) = G (l z)) ∧ ∀ z ∈ S h, Φ (z + d) = Φ z + 1 :=
  by
  have Gm : MapsTo (fun z => G (l z)) (S h) (l' '' S h') := fun z hz => by
    rw [hl'.2.2]
    exact hG.2 (mem_ball1.2 (hl.lt hz))
  have k :
    ∀ z ∈ S h,
      Function.invFunOn l' (S h') (G (l z)) ∈ S h' ∧
        l' (Function.invFunOn l' (S h') (G (l z))) = G (l z) :=
    fun z hz => ⟨Function.invFunOn_mem (Gm hz), Function.invFunOn_eq (Gm hz)⟩
  refine
    ⟨fun z => Function.invFunOn l' (S h') (G (l z)),
      (inv_holo hl'.1 hl'.2.1 (isOpen_S h')).comp
        (hG.1.comp hl.1 fun z hz => mem_ball1.2 (hl.lt hz)) Gm,
      fun z hz => (k z hz).1, fun z hz => (k z hz).2, fun z hz => ?_⟩
  have hzd : z + d ∈ S h := by simpa using add_int_S hz (d : ℤ)
  obtain ⟨ζ, z1, z2, z3⟩ := hf z hz
  have e1 := hl'.2.1 (k z hz).1 z1 ((k z hz).2.trans z2.symm)
  have z4 : ζ + 1 ∈ S h' := by simpa using add_int_S z1 1
  have := hl'.2.1 (k _ hzd).1 z4 ((k _ hzd).2.trans z3.symm)
  beta_reduce; rw [this, e1]

lemma inj_of_deriv {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E (ball 0 1)) {x : ℂ} (hx : ‖x‖ < 1)
    (h : deriv E x ≠ 0) : ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn E V :=
  by
  have h1 :=
    ((hE.analyticAt
            (isOpen_ball.mem_nhds
              (mem_ball1.2 hx))).hasStrictDerivAt).hasStrictFDerivAt_equiv
      h
  exact
    ⟨_, (h1.toOpenPartialHomeomorph E).open_source, h1.mem_toOpenPartialHomeomorph_source,
      (h1.toOpenPartialHomeomorph E).injOn⟩

/-- on the image of the inverse branch `G'` the dynamics has no critical point -/
lemma inj_on_branch {E T G' : ℂ → ℂ} (hE : DifferentiableOn ℂ E (ball 0 1)) (hG : Self G')
    (he : ∀ u, ‖u‖ < 1 → E (G' u) = T u) {u : ℂ} (hu : ‖u‖ < 1) (hT : deriv T u ≠ 0) :
    ∃ V, IsOpen V ∧ G' u ∈ V ∧ InjOn E V :=
  by
  refine inj_of_deriv hE (hG.lt hu) fun h0 => hT ?_
  have h1 :=
    ((hE.differentiableAt (isOpen_ball.mem_nhds (mem_ball1.2 (hG.lt hu)))).hasDerivAt.comp u
      (hG.at hu).hasDerivAt)
  rw [h0, zero_mul] at h1
  exact (h1.congr_of_eventuallyEq (by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball1.2 hu)] with x hx
          exact (he x (mem_ball1.1 hx)).symm)).deriv

/-- **Rounds.** `X` = a bush in normal form with its petals, `D j` = the disk of the bush `Y j`,
`ρX`, `ρ j` = the maps of these disks to the plane, `F` = the dynamics in the plane; `G`, `G' j` =
the lifts of its inverse branch, for `X` and for `D j → D (j + 1)`.
An arc from the base point of `X` to that of `Y j` is given by the lifts `A` (from the side of
`X`) and `B` (from the side of `Y j`) of the annulus around `Y j`. `A i`, `B i` = a chain of such
arcs, each one the lift of the one before under `F` (one point where they agree is enough).
After one cycle the arc comes back, up to a turn with winding number `≤ m` about one point `y₀` of
the bush. **Then for each arc both sides pass near their base points at one common point `y`**:
this is a mark that can be reached from `0` by a bounded path of the class of the arc, and from
the base point of `Y j` by a bounded path in the access. -/
theorem rounds (b : ℕ) (K m : ℝ) (hK : 0 < K) (hm : 0 ≤ m) : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q]
    (X : Set ℂ) (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ)
    (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ) (k : ZMod q) (ι e : ℂ → ℂ),
    q ≤ b → Wd K X Y h P h₀ P₀ p hX R v a k ι e → Ptl X Y v k ι Q → ∀ G pr : ℂ → ℂ, Self G → G 0 =
        0 → Self pr → pr 0 = a → (∀ u, ‖u‖ < 1 → gg v (pr u) = p u ∧ p (G u) = ι (pr u)) →
    ∀ D : ZMod q → Dsk K, (∀ j, (D j).q ≤ b) → ∀ (ρX F : ℂ → ℂ) (ρ ξ G' : ZMod q → ℂ → ℂ), (∀ j,
        Link ρX (P j) (h j) (D j) (ρ j) (ξ j)) → (∀ x, ‖x‖ < 1 → ρX (gg v x) = F (ρX (ι x))) →
    (∀ j, Self (G' j) ∧ G' j 0 = 0 ∧ ∀ u, ‖u‖ < 1 → F (ρ j ((D j).p (G' j u))) = ρ (j + 1)
        ((D (j + 1)).p u)) → Differentiable ℂ F → (∀ j, DifferentiableOn ℂ (ρ j) (ball 0 1)
        ∧ ∀ x ∈ ball (0 : ℂ) 1, deriv (ρ j) x ≠ 0) →
    ∀ (J : ℕ → ZMod q) (A B : ℕ → ℂ → ℂ), (∀ i, J i = J (i + 1) + 1) → (∀ i ≤ q, CL Y Q h P p (J
        i) (A i) ∧ Side (D (J i)) (h (J i)) (ξ (J i)) (B i)) →
    (∀ i < q, ∃ z ∈ S (h (J i)), ∃ w ∈ S (h (J (i + 1))), A (i + 1) w = G (A i z) ∧ B (i + 1) w =
        G' (J (i + 1)) (B i z)) →
    (∃ n : ℤ, (∀ z ∈ S (h (J 0)), A q z = A 0 (z + n)) ∧ ∃ y₀ ∈ ⋃ j, (D (J 0)).Y j, ∃ N : ℂ → ℂ,
        DifferentiableOn ℂ N (ball 0 1) ∧ (∀ u ∈ ball (0 : ℂ) 1, exp (N u) = (D (J 0)).p u - y₀)
        ∧ ∃ z ∈ S (h (J 0)), ‖N (B q z) - N (B 0 (z + n))‖ ≤ 2 * π * m) →
    ∀ i ≤ q, ∃ y : ℂ, y.im = h (J i) / 2 ∧ dd 0 (A i y) ≤ C ∧ dd 0 (B i y) ≤ C := by
  obtain ⟨C₁, θ, C10, -, -, hC₁⟩ := oneBush b K hK
  obtain ⟨C₂, hC₂⟩ := lines_near b K hK
  obtain ⟨C₃, C31, hC₃⟩ := side_facts b K hK
  set E := C₁ + |C₂| + C₃ with hE
  have E0 : 0 ≤ E := by positivity
  have eE : C₁ ≤ E ∧ C₂ ≤ E ∧ C₃ ≤ E := by have := le_abs_self C₂; have := abs_nonneg C₂; refine
      ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨c₁, c10, hc₁⟩ := rounds_step K E E hK E0
  obtain ⟨c₂, c20, hc₂⟩ := Strp.disp K E hK
  set M := 2 * (Real.log 2 + 1 + Real.log C₃) * Real.exp (E + π * K) with hM
  have M0 : 0 ≤ M := by have := Real.log_nonneg C31; have :=
          Real.log_nonneg (one_le_two (α := ℝ)); positivity
  set c := c₁ + (c₂ * (2 * E + 1) + (M / π + m + 1)) with hc
  have cc0 : 0 ≤ c₂ * (2 * E + 1) + (M / π + m + 1) := by have : 0 ≤ M / π := by positivity
                                                          have : 0 ≤ c₂ * (2 * E + 1) :=
                                                              by positivity
                                                          linarith
  have c0 : 0 ≤ c := by linarith
  have pK : 0 < π * K := by positivity
  refine ⟨E + π * K * (3 * (b + 1) * c), fun q _ X Y Q h P h₀ P₀ p hX R v a k ι e hq H T G pr g1
      g0 p1 p0 gp D hD ρX F ρ ξ G' hL hF hG' Fd hρ J A B hJ hAB hs ⟨n, hn, y₀, hy₀, N, N1, N2, z₁,
      hz₁, hz₂⟩ => ?_⟩
  obtain ⟨c1, -⟩ := hC₁ q X Y h P h₀ P₀ p hX R v a k ι e hq H
  have hJ' : ∀ i : ℕ, J i = J 0 - i := fun i => by
    induction i with
    | zero => simp
    | succ i ih => have := hJ i; rw [ih] at this; push_cast; linear_combination -this
  have hJq : J q = J 0 := by rw [hJ' q]; simp
  have hpos : ∀ j, 0 < h j := fun j => (H.bd.inner j).pos
  -- the near points
  have nA : ∀ i ≤ q, ∃ x : ℂ, x.im = h (J i) / 2 ∧ dd 0 (A i x) ≤ E := fun i hi => by
    obtain ⟨_, ⟨x, hx, rfl⟩, h2⟩ := hC₂ q X Y Q h P h₀ P₀ p hX R v a k ι e hq H T (J i) (A i)
        (hAB i hi).1
    exact ⟨x, hx, h2.trans eE.2.1⟩
  have sB : ∀ i ≤ q, Strp E (h (J i)) (B i) ∧ ∃ y : ℂ, y.im = h (J i) / 2 ∧ dd 0 (B i y) ≤ E :=
      fun i hi => by
    obtain ⟨⟨H', L', Ψ, q1, q2, q3⟩, y, y1, y2⟩ := (hC₃ (D (J i)) (hD _)).2 _ _ _ _ _ _ (H.high _)
        (hL (J i)) (hAB i hi).2
    exact ⟨⟨H', L', Ψ, q1, q2.trans eE.2.2, q3⟩, y, y1, y2.trans eE.2.2⟩
  have sA : ∀ i ≤ q, Strp E (h (J i)) (A i) := fun i hi => strp_id (hpos _) (((c1 _).2).trans
      eE.1) (CL.lf (hAB i hi).1).1
  have bX : ∀ i ≤ q, ∀ z ∈ S (h (J i)), ρX (p (A i z)) = ρ (J i) ((D (J i)).p (B i z)) :=
      fun i hi z hz => by
    obtain ⟨i', lam, a1, a2⟩ := (hAB i hi).2
    rw [(CL.lf (hAB i hi).1).2 z hz, (hL (J i)).proj z hz, a2 z hz, a1.eq _ ((hL (J i)).maps hz)]
  choose! x x1 x2 using nA
  have nB := fun i hi => (sB i hi).2
  choose! y y1 y2 using nB
  set d : ℕ → ℕ := fun i => if J (i + 1) = k then 2 else 1 with hd
  -- one step
  have stp : ∀ i < q, |((x (i + 1)).re - (y (i + 1)).re) - ((x i).re - (y i).re) / d i| ≤ c :=
      fun i hi => by
    have la := CL.lf (hAB i hi.le).1; have la' := CL.lf (hAB (i + 1) hi).1
    have fl := cyc_foll H T g1 g0 p1 p0 gp (J (i + 1)) (l₁ := A i) (l₂ := A (i + 1))
        (by rw [← hJ i]; exact (hAB i hi.le).1) (hAB (i + 1) hi).1
    rw [← hJ i] at fl
    obtain ⟨Φ, f1, f2, f3, f4⟩ := foll_map g1 la.1 la'.1 fl
    have sb := (sB i hi.le).1.holo; have sb' := (sB (i + 1) hi).1.holo
    obtain ⟨q1, q2, q3⟩ := hG' (J (i + 1))
    rw [← hJ i] at q3
    obtain ⟨z, hz, w, hw, w1, w2⟩ := hs i hi
    have f5 : ∀ z ∈ S (h (J i)), B (i + 1) (Φ z) = G' (J (i + 1)) (B i z) := by
      have U := (D (J (i + 1))).wd.bd.univ; have U' := (D (J i)).wd.bd.univ
      have Um : MapsTo (D (J (i + 1))).p (ball 0 1) (ball 0 1) := fun u hu => (U.maps hu).1
      have Um' : MapsTo (D (J i)).p (ball 0 1) (ball 0 1) := fun u hu => (U'.maps hu).1
      refine fun z' hz' => (lift_eq (convex_S _).isPreconnected (q := fun u => F (ρ (J (i + 1))
          ((D (J (i + 1))).p u))) (g := fun z => B (i + 1) (Φ z)) (f := fun z => G' (J (i + 1))
          (B i z)) (q1.1.continuousOn.comp sb.1.continuousOn fun z hz => mem_ball1.2 (sb.2 z hz))
          (sb'.1.continuousOn.comp f1.continuousOn f2)
        (fun z hz => inj_on_branch (T := fun u => ρ (J i) ((D (J i)).p u))
            (Fd.comp_differentiableOn ((hρ _).1.comp U.diff Um)) q1 q3 (sb.2 z hz) ?_)
            (fun z hz => ?_) hz ?_ z' hz').symm
      · have ub := mem_ball1.2 (sb.2 z hz)
        have := (((hρ (J i)).1.differentiableAt (isOpen_ball.mem_nhds (Um' ub))).hasDerivAt.comp _
            (U'.diff.differentiableAt (isOpen_ball.mem_nhds ub)).hasDerivAt).deriv
        simp only [Function.comp_def] at this
        rw [this]; exact mul_ne_zero ((hρ _).2 _ (Um' ub)) (U'.deriv_ne _ ub)
      · have e1 := la.1.lt hz
        rw [q3 _ (sb.2 z hz), ← bX i hi.le z hz, ← bX (i + 1) hi _ (f2 hz), f3 z hz, (gp _ e1).2,
            ← hF _ (p1.lt e1), (gp _ e1).1]
      · rw [← w2, la'.1.2.1 (f2 hz) hw ((f3 z hz).trans w1.symm)]
    refine (hc₁ (h (J i)) (h (J (i + 1))) (d i) (A i) (B i) (A (i + 1)) (B (i + 1))
        Φ G (G' (J (i + 1))) (H.high _) (H.high _) ((c1 _).2.trans eE.1)
        (by simp only [hd]; split_ifs <;> norm_num) (by simp only [hd]; split_ifs <;> norm_num)
      la.1.1 (fun z hz => la.1.lt hz) sb.1 sb.2 (sA _ hi) (sB _ hi).1 g1 g0 q1 q2 f1 f2 f4 f3 f5 _
          _ _ _ (x1 i hi.le) (y1 i hi.le) (x1 _ hi) (y1 _ hi) (x2 i hi.le) (y2 i hi.le) (x2 _ hi)
          (y2 _ hi)).trans (by linarith)
  -- the end of the cycle
  have cls : |((x q).re - (y q).re) - ((x 0).re - (y 0).re)| ≤ c := by
    have q0 := Nat.zero_le q
    have a1 := x1 q le_rfl; have a2 := y1 q le_rfl; have sq := (sB q le_rfl).1.holo; have s0 :=
        (sB 0 q0).1.holo
    rw [hJq] at a1 a2 sq
    have h0S := H.high (J 0)
    have ad : ∀ {z : ℂ}, z ∈ S (h (J 0)) → z + n ∈ S (h (J 0)) := fun hz => add_int_S hz n
    have t1 := hc₂ (2 * E) (by linarith) _ h0S _ (sA 0 q0) (x q + n) (x 0) (by simpa using a1)
        (x1 0 q0) (by
      have k1 := x2 q le_rfl
      rw [hn _ (mid_mem' (hpos _) a1)] at k1
      have l0 := (CL.lf (hAB 0 q0).1).1
      have := dd_tri (l0.lt (ad (mid_mem' (hpos _) a1))) (by simp : ‖(0 : ℂ)‖ < 1)
          (l0.lt (mid_mem' (hpos _) (x1 0 q0)))
      rw [dd_comm _ 0] at this; linarith [x2 0 q0])
    have W := (D (J 0)).wd
    obtain ⟨⟨r₀, r0, r1, r2⟩, -⟩ := hC₃ (D (J 0)) (hD _)
    have y0X : y₀ ∈ (D (J 0)).X := iUnion_subset W.holes hy₀
    obtain ⟨i₀, lam, l1, l2⟩ := (hAB 0 q0).2
    have hsq := (hAB q le_rfl).2
    rw [hJq] at hsq
    obtain ⟨i₁, lam', l1', l2'⟩ := hsq
    have LK := hL (J 0)
    have Q₀ := W.aX hER
    have ξn : ∀ z ∈ S (h (J 0)), ξ (J 0) (z + n) = ξ (J 0) z + (-n : ℤ) := fun z hz => by
      have := shift_int (L := ξ (J 0)) (c := -1) (fun z hz => by rw [LK.turn z hz]; ring) n z hz
      rw [this]; push_cast; ring
    have pB0 : ∀ z ∈ S (h (J 0)), (D (J 0)).p (B 0 z) = (D (J 0)).R (ξ (J 0) z) :=
        fun z hz => by rw [l2 z hz, l1.eq _ (LK.maps hz)]
    have pBq : ∀ z ∈ S (h (J 0)), (D (J 0)).p (B q z) = (D (J 0)).R (ξ (J 0) z) :=
        fun z hz => by rw [l2' z hz, l1'.eq _ (LK.maps hz)]
    obtain ⟨L, L1, L2, L3⟩ := outer_log Q₀ W.ring.inj W.cont.cpt W.sub y0X
    have b0 : ∀ z ∈ S (h (J 0)), B 0 z ∈ ball (0 : ℂ) 1 := fun z hz => mem_ball1.2 (s0.2 z hz)
    have per : ∀ z ∈ S (h (J 0)), N (B 0 (z + 1)) = N (B 0 z) + -(2 * π * I) := fun z hz => by
      have hz1 : z + 1 ∈ S (h (J 0)) := by simpa using add_int_S hz 1
      have k1 := log_incr (convex_S _).isPreconnected (L := fun z => N (B 0 z)) (L' :=
          fun z => L (ξ (J 0) z)) (N1.continuousOn.comp s0.1.continuousOn b0) (L1.comp
          LK.holo.continuousOn LK.maps)
        (fun z hz => by rw [N2 _ (b0 z hz), pB0 z hz, L2 _ (LK.maps hz)]) hz hz1
      have k2 := L3 _ (LK.maps hz1)
      simp only [LK.turn z hz, sub_add_cancel] at k1 k2
      linear_combination k1 - k2
    have hlogr : -Real.log r₀ ≤ Real.log C₃ := by
      have := Real.log_le_log (by positivity) r1
      rw [one_div, Real.log_inv] at this; linarith
    have hMb : ∀ u, ‖u‖ < 1 → dd 0 u ≤ E + π * K → ‖N u - N 0‖ ≤ M := fun u hu hd => by
      refine (log_bound (p := (D (J 0)).p) (fun u hu => (W.bd.univ.maps hu).1) W.base r0 (r2 y₀
          hy₀) (mem_ball1.1 (W.sub y0X)) N1 N2 hu hd).trans ?_
      rw [hM]; gcongr; linarith
    have nn : ∀ z : ℂ, z - n + n = z := fun z => by ring
    have t2 := turn_core (B₀ := fun z => B 0 (z + n)) (B₁ := B q) (x := y 0 - n) (y := y q) (m :=
        m) hK h0S N1 hMb (s0.1.comp (by fun_prop) fun z hz => ad hz) (fun z hz => s0.2 _ (ad hz))
        sq.1 sq.2
      (fun z hz => by rw [N2 _ (mem_ball1.2 (sq.2 z hz)), N2 _ (b0 _ (ad hz)), pBq z hz,
          pB0 _ (ad hz), ξn z hz, ap_int Q₀ _ (LK.maps hz)]) (c := -(2 * π * I)) (by simp
          [abs_of_pos Real.pi_pos])
      (fun z hz => by have := per _ (ad hz); rwa [show z + n + 1 = z + 1 + n by ring] at this)
          ⟨z₁, hz₁, hz₂⟩ (by simpa using y1 0 q0) a2 (by simp only [nn]; exact y2 0 q0)
          (y2 q le_rfl)
    have e1 : (x q + n).re = (x q).re + n := by simp
    have e2 : (y 0 - n).re = (y 0).re - n := by simp
    rw [e1] at t1; rw [e2] at t2
    rw [abs_le] at t1 t2 ⊢
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]
  have dk : ∃ i < q, 2 ≤ d i := by
    refine ⟨(J 0 - 1 - k).val, ZMod.val_lt _, ?_⟩
    have : J ((J 0 - 1 - k).val + 1) = k := by rw [hJ']; push_cast; rw [ZMod.natCast_zmod_val]; ring
    simp [hd, this]
  have R0 := rounds_cycle (q := q) (r := fun i => (x i).re - (y i).re) (d := d) c0 (fun i _ => by
      simp only [hd]; split_ifs <;> norm_num) dk stp cls
  -- all arcs of the chain
  have Rb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have Ri : ∀ i ≤ q, |(x i).re - (y i).re| ≤ 2 * (b + 1) * c + i * c := fun i => by
    induction i with
    | zero => intro _; have : (q : ℝ) ≤ b := by exact_mod_cast hq
              refine R0.trans ?_; push_cast; rw [zero_mul, add_zero]; gcongr
    | succ i ih =>
      intro hi
      have d1 : (1 : ℝ) ≤ d i := by simp only [hd]; split_ifs <;> norm_num
      have h1 := stp i hi
      have h2 : |((x i).re - (y i).re) / d i| ≤ 2 * (b + 1) * c + i * c := by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < d i)]
        exact (div_le_self (abs_nonneg _) d1).trans (ih (by omega))
      have := abs_add_le (((x (i + 1)).re - (y (i + 1)).re) - ((x i).re - (y i).re) / d i)
          (((x i).re - (y i).re) / d i)
      rw [sub_add_cancel] at this
      push_cast; linarith
  intro i hi
  refine ⟨y i, y1 i hi, ?_, (y2 i hi).trans (le_add_of_nonneg_right (by positivity))⟩
  have l0 := (CL.lf (hAB i hi).1).1
  have t1 := step (hpos (J i)) l0 (x i).re (y i).re
  rw [← eq_mid (x1 i hi), ← eq_mid (y1 i hi)] at t1
  have t2 := dd_tri (by simp : ‖(0 : ℂ)‖ < 1) (l0.lt (mid_mem' (hpos _) (x1 i hi)))
      (l0.lt (mid_mem' (hpos _) (y1 i hi)))
  have e2 : π / h (J i) ≤ π * K := by
    have h1 := H.high (J i)
    rw [div_le_iff₀ hK] at h1
    rw [div_le_iff₀ (hpos _)]; nlinarith [Real.pi_pos]
  have ib : (i : ℝ) ≤ b := by exact_mod_cast hi.trans hq
  have e3 : |(x i).re - (y i).re| ≤ 3 * (b + 1) * c := (Ri i hi).trans (by
      nlinarith [mul_le_mul_of_nonneg_right ib c0])
  have := mul_le_mul e2 e3 (abs_nonneg _) pK.le
  linarith [x2 i hi]

end MLC.Bus
