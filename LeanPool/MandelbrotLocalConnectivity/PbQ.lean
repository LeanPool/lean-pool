/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.LinearAlgebra.FreeModule.Determinant
public import LeanPool.MandelbrotLocalConnectivity.PbB
public import LeanPool.MandelbrotLocalConnectivity.PbP
public import LeanPool.MandelbrotLocalConnectivity.TnAD

/-! # Tools for the pull-back argument (`Tun.PullBack`), VIII: the coordinate exists

* `up`: the rays with angles in `(t' - ℓ/2^n, t')` are in `Sec'` (a separation argument in the
  plane);
* `strip_of_conj`: a conjugacy of `g` near `K` to `f_{y₀}` near its filled Julia set, with
  orientation, gives a coordinate `Strip`.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

variable {n : ℕ} {t t' : ℝ} {c y y' : ℂ}

/-- **The second interval of angles of `Sec'`.** -/
theorem up (A : SD c n y t t' y') {θ u : ℝ} (hθ : θ ∈ Ioo (t' - (t' - t) / 2 ^ n) t') (hu : 0 < u)
    : Rb c θ u ∈ Sec' (Rb c) n y y' t t' := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  have X := A.X
  have hy' := A.land_K A.l₃
  set F := ry (Rb c) y t ∪ ry (Rb c) y t' with hF
  set G := ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n) with hG
  set E : Set ℂ := {z | 1 ≤ Gr c z} with hE
  have cE : IsClosed E := isClosed_le continuous_const X.gc
  have cF : IsClosed F := (X.ry_closed A.C.land).union (X.ry_closed A.C.land')
  have cG : IsClosed G := (X.ry_closed A.l₃).union (X.ry_closed A.l₄)
  have hEi : E = (fun q : ℝ × ℝ => Rb c q.1 q.2) '' (univ ×ˢ Ici 1) := by
    ext z; constructor
    · intro hz
      obtain ⟨a, s, hs, rfl⟩ := A.sur z fun h => by
        have hz : 1 ≤ Gr c z := hz
        rw [X.gK z h] at hz; linarith
      have hz : 1 ≤ Gr c (Rb c a s) := hz
      rw [X.gr _ _ hs] at hz
      exact ⟨(a, s), ⟨mem_univ _, hz⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hq2 : (1 : ℝ) ≤ q.2 := hq.2
      change 1 ≤ Gr c (Rb c q.1 q.2)
      rw [X.gr _ _ (by linarith)]; exact hq2
  have hEc : IsPreconnected E := by
    rw [hEi]; exact X.pre (isPreconnected_univ.prod isPreconnected_Ici) (prod_mono Subset.rfl fun
        s hs => mem_Ioi.2 (one_pos.trans_le hs))
  have hFG : F ∩ G = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have d : ∀ {a b : ℝ}, Ld (Rb c) a y → Ld (Rb c) b y' → z ∈ ry (Rb c) y a → z ∈ ry (Rb c)
        y' b → False := fun h1 h2 h3 h4 => disjoint_left.1 (X.ry_disj A.C.mem hy' h1 h2 A.ne.symm)
        h3 h4
    rcases hz with ⟨h1 | h1, h2 | h2⟩
    exacts [d A.C.land A.l₃ h1 h2, d A.C.land A.l₄ h1 h2, d A.C.land' A.l₃ h1 h2,
        d A.C.land' A.l₄ h1 h2]
  have hi : (F ∪ E) ∩ (G ∪ E) = E := by rw [← inter_union_distrib_right, hFG, empty_union]
  -- the two points
  set p := Rb c (t + (t' - t) / 2 ^ (n + 1)) (1 / 2) with hp
  set q := Rb c θ (1 / 2) with hq
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨m1, m2, -, -⟩ := Dyn.num A.C
  have hlow : ∀ x : ℝ, Gr c (Rb c x (1 / 2)) < 1 := fun x => by rw [X.gr _ _ hh]; norm_num
  have h1 : t' < t + 1 := by linarith
  have cC := A.sec_low
  have pC : p ∈ {z | z ∈ Sec (Rb c) y t t' ∧ Gr c z < 1} := ⟨X.mem_sec A.C.mem n2 h1 ⟨by linarith,
      by linarith⟩ hh, hlow _⟩
  have qC : q ∈ {z | z ∈ Sec (Rb c) y t t' ∧ Gr c z < 1} := ⟨X.mem_sec A.C.mem n2 h1 ⟨by linarith
      [hθ.1], hθ.2⟩ hh, hlow _⟩
  have hCF : Disjoint {z | z ∈ Sec (Rb c) y t t' ∧ Gr c z < 1} (F ∪ E) := disjoint_left.2 fun z hz
      h => h.elim (Dat.not_pair hz.1) fun h => absurd hz.2 (not_lt.2 h)
  set B : Set ℂ := (fun q : ℝ × ℝ => Rb c q.1 q.2) '' (Ioo (t' - (t' - t) / 2 ^ n) (t + (t' - t)
      / 2 ^ n + 1) ×ˢ Ioo 0 1) with hB
  have cB : IsPreconnected B := X.pre (isPreconnected_Ioo.prod isPreconnected_Ioo)
      (prod_mono (subset_univ _) fun s hs => hs.1)
  have hBG : Disjoint B (G ∪ E) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩ (h | h)
    · rcases h with h | h
      · obtain ⟨k, hk⟩ := X.ray_mem_ry hy' hx2.1 h
        have a1 := hx1.1; have a2 := hx1.2
        have b1 : (-2 : ℝ) < k := by linarith
        have b2 : (k : ℝ) < 0 := by linarith
        have b1 : (-2 : ℤ) < k := by exact_mod_cast b1
        have b2 : k < (0 : ℤ) := by exact_mod_cast b2
        obtain rfl : k = -1 := by omega
        push_cast at hk; linarith
      · obtain ⟨k, hk⟩ := X.ray_mem_ry hy' hx2.1 h
        have a1 := hx1.1; have a2 := hx1.2
        have b1 : (-1 : ℝ) < k := by linarith
        have b2 : (k : ℝ) < 0 := by linarith
        have b1 : (-1 : ℤ) < k := by exact_mod_cast b1
        have b2 : k < (0 : ℤ) := by exact_mod_cast b2
        omega
    · have h : 1 ≤ Gr c (Rb c x.1 x.2) := h
      rw [X.gr _ _ hx2.1] at h; linarith [hx2.2]
  have pB : p ∈ B := ⟨(t + (t' - t) / 2 ^ (n + 1) + 1, 1 / 2), ⟨⟨by simp only; linarith,
      by simp only; linarith⟩, by simp only; norm_num⟩, by
    have := X.add (t + (t' - t) / 2 ^ (n + 1)) 1 hh
    simp only [Int.cast_one] at this; exact this⟩
  have qB : q ∈ B := ⟨(θ, 1 / 2), ⟨⟨hθ.1, by simp only; linarith [hθ.2]⟩, by simp only; norm_num⟩,
      rfl⟩
  have hbd : Bornology.IsBounded (connectedComponentIn (F ∪ E ∪ (G ∪ E))ᶜ p) := by
    obtain ⟨R, hR⟩ := A.bd
    refine isBounded_iff_forall_norm_le.2 ⟨R, fun z hz => ?_⟩
    by_contra! h
    exact connectedComponentIn_subset _ _ hz (Or.inl (Or.inr (hR z h.le)))
  have key := jan_closed (cF.union cE) (cG.union cE) (by rw [hi]; exact hEc) cC cB hCF hBG pC qC
      pB qB hbd
  have hpS : p ∈ Sec' (Rb c) n y y' t t' := A.mem_sec' ⟨by linarith, by linarith⟩ hh
  have hpc : p ∈ (F ∪ E ∪ (G ∪ E))ᶜ := connectedComponentIn_nonempty_iff.1 ⟨q, key⟩
  have hqS : q ∈ Sec' (Rb c) n y y' t t' := comp_sub A.mid_mem isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 (by
    rintro z (h | h); exacts [Or.inl (Or.inl h), Or.inr (Or.inl h)]))) (mem_connectedComponentIn
        hpc) hpS key
  -- along the box of the second interval
  refine comp_sub A.mid_mem (X.box_conn (t' - (t' - t) / 2 ^ n) t') ?_ ⟨(θ, 1 / 2), ⟨hθ, hh⟩, rfl⟩
      hqS ⟨(θ, u), ⟨hθ, hu⟩, rfl⟩
  rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩ (h | h)
  · exact X.avoid A.C.mem h1 ⟨by linarith [hx1.1], hx1.2⟩ hx2 h
  · have a1 := hx1.1; have a2 := hx1.2
    rcases h with h | h
    · obtain ⟨k, hk⟩ := X.ray_mem_ry hy' hx2 h
      have := int_abs (k := k) (by linarith) (by linarith)
      rw [this, Int.cast_zero, add_zero] at hk; linarith
    · obtain ⟨k, hk⟩ := X.ray_mem_ry hy' hx2 h
      have := int_abs (k := k) (by linarith) (by linarith)
      rw [this, Int.cast_zero, add_zero] at hk; linarith

/-! ## 2. The coordinate of a conjugacy -/

/-- `ψ` conjugates `g` near `K` to `f_{y₀}` near its filled Julia set, and keeps the orientation -/
structure Cj (ψ g : ℂ → ℂ) (K : Set ℂ) (y₀ : ℂ) (N : Set ℂ) : Prop where
  opn : IsOpen N
  sub : K ⊆ N
  cont : ContinuousOn ψ N
  inj : InjOn ψ N
  conj : ∀ z ∈ N, g z ∈ N → ψ (g z) = f y₀ (ψ z)
  img : ψ '' K = FJ y₀
  ori : ∀ O ⊆ N, IsOpen O → O.Nonempty → ∃ a ∈ O, DifferentiableAt ℝ ψ a ∧ 0 < (fderiv ℝ ψ a).det

lemma Cj.mono {ψ g : ℂ → ℂ} {K N N' : Set ℂ} {y₀ : ℂ} (C : Cj ψ g K y₀ N) (h : IsOpen N')
    (h1 : K ⊆ N') (h2 : N' ⊆ N) : Cj ψ g K y₀ N' :=
  ⟨h, h1, C.cont.mono h2, C.inj.mono h2, fun z hz hz' => C.conj z (h2 hz) (h2 hz'), C.img,
    fun O hO => C.ori O (hO.trans h2)⟩

/-- the inverse of a map with positive Jacobian -/
lemma inv_det {ψ ι : ℂ → ℂ} {w : ℂ} (hc : ContinuousAt ι w)
    (hd : DifferentiableAt ℝ ψ (ι w)) (h0 : 0 < (fderiv ℝ ψ (ι w)).det)
    (hr : ∀ᶠ x in 𝓝 w, ψ (ι x) = x) : DifferentiableAt ℝ ι w ∧ 0 < (fderiv ℝ ι w).det :=
  by
  set L := (fderiv ℝ ψ (ι w)).toContinuousLinearEquivOfDetNeZero h0.ne' with hL
  have h1 : HasFDerivAt ψ (L : ℂ →L[ℝ] ℂ) (ι w) := by
    rw [hL, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hd.hasFDerivAt
  have h2 := HasFDerivAt.of_local_left_inverse hc h1 hr
  refine ⟨h2.differentiableAt, ?_⟩
  rw [h2.fderiv]
  have h3 : (L.symm : ℂ →L[ℝ] ℂ).det = ((L : ℂ →L[ℝ] ℂ).det)⁻¹ :=
    ContinuousLinearEquiv.det_coe_symm L
  rw [h3, hL, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  exact inv_pos.2 h0

private lemma conjugacy_strip_log {ψ g ι Φ : ℂ → ℂ} {K N₁ : Set ℂ} {y₀ y q : ℂ} {ε : ℝ}
    (hy₀ : y₀ ∈ M) (C : Cj ψ g K y₀ N₁) (hy : y ∈ K) (hq : q ∈ K) (hε : 0 < ε)
    (hopen : IsOpen (N₁ ∩ ψ ⁻¹' {w | Gr y₀ w < ε})) (hψopen : IsOpen (ψ '' N₁))
    (ιc : ContinuousOn ι (ψ '' N₁)) (ι1 : ∀ w ∈ ψ '' N₁, ι w ∈ N₁ ∧ ψ (ι w) = w)
    (ι2 : ∀ z ∈ N₁, ι (ψ z) = z) (h1 : {w | Gr y₀ w < ε} ⊆ ψ '' N₁)
    (hΦ : ∀ s, Φ s = ι (Str.X y₀ s)) (hΦc : ContinuousOn Φ (St ε))
    (hΦK : ∀ s ∈ St ε, Φ s ∉ K) :
    ∃ Ω : ℂ → ℂ, ContinuousOn Ω (St ε) ∧
      (∀ s ∈ St ε, exp (Ω s) = Φ s - q) ∧
        ∀ s ∈ St ε, Ω (s + 2 * π * I) = Ω s + 2 * π * I := by
  let P : Set ℂ := {w | Gr y₀ w < ε}
  have hSo := Str.St_open ε
  have hΦq : ∀ s ∈ St ε, Φ s - q ≠ 0 := fun s hs h =>
    hΦK s hs (by rw [sub_eq_zero.1 h]; exact hq)
  have hSn : (St ε).Nonempty :=
    ⟨((ε / 2 : ℝ) : ℂ), by constructor <;> rw [ofReal_re] <;> linarith⟩
  obtain ⟨Ω, o1, o2⟩ :=
    exists_continuousOn_eqOn_exp_comp
      (Str.isSimplyConnected_of_convex (Str.St_convex ε) hSn) hSo
      (hΦc.sub continuousOn_const) (by rintro ⟨s, hs, e⟩; exact hΦq s hs e)
  have o2 : ∀ s ∈ St ε, exp (Ω s) = Φ s - q := o2
  refine ⟨Ω, o1, o2, ?_⟩
  have hper : ∀ s ∈ St ε, Φ (s + 2 * π * I) = Φ s := fun s _ => by
    rw [hΦ, hΦ, Str.X_per]
  -- A point with positive Jacobian.
  have hyP : ψ y ∈ P := by
    have hyFJ : ψ y ∈ FJ y₀ := C.img ▸ mem_image_of_mem ψ hy
    rw [Str.FJ_eq] at hyFJ
    change Gr y₀ (ψ y) < ε
    rw [show Gr y₀ (ψ y) = 0 from hyFJ]
    exact hε
  obtain ⟨a, ha, hd₀, hdet₀⟩ :=
    C.ori _ inter_subset_left hopen ⟨y, C.sub hy, hyP⟩
  obtain ⟨hι₁, hι₂⟩ :=
    inv_det (ψ := ψ) (ι := ι) (w := ψ a)
      (ιc.continuousAt (hψopen.mem_nhds ⟨a, ha.1, rfl⟩))
      (by rw [ι2 a ha.1]; exact hd₀) (by rw [ι2 a ha.1]; exact hdet₀)
      (by
        filter_upwards [hψopen.mem_nhds ⟨a, ha.1, rfl⟩] with w hw using
          (ι1 w hw).2)
  -- Choose a Riemann map through that point.
  have hPe : P = Delay.Om y₀ (-Real.logb 2 ε) := by
    ext z
    rw [Delay.mem_Om, neg_neg, Real.rpow_logb two_pos (by norm_num) hε]
    rfl
  obtain ⟨E, hE⟩ :=
    CoverFacts.omegaRiemann ParaJ.riemann y₀ (Btt.Gr_M hy₀) (-Real.logb 2 ε) (ψ a)
      (by rw [← hPe]; exact ha.2)
  rw [← hPe] at hE
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hEm : MapsTo E (ball 0 1) P := fun b hb => by
    rw [← hE.image]
    exact mem_image_of_mem E hb
  have hEd : HasDerivAt E (deriv E 0) 0 :=
    (hE.diff.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have hE0 : deriv E 0 ≠ 0 := Koebe.deriv_ne_zero_of_injOn isOpen_ball hE.diff hE.inj h00
  obtain ⟨e1, -, e3⟩ := RingD.fderiv_hol hEd
  have hEdet : 0 < (fderiv ℝ E 0).det := by
    rw [e3]
    have hnorm := norm_pos_iff.2 hE0
    positivity
  obtain ⟨g1, g2⟩ := Two.inv_holo isOpen_ball hE.diff hE.inj
  rw [hE.image] at g1 g2
  set J := Function.invFunOn E (ball 0 1) with hJ
  have hKc : IsCompact (FJ y₀) := RootActual.Kf_compact y₀
  have hKPP : FJ y₀ ⊆ P := fun z hz => by
    rw [Str.FJ_eq] at hz
    change Gr y₀ z < ε
    rw [show Gr y₀ z = 0 from hz]
    exact hε
  have h0K : (0 : ℂ) ∈ FJ y₀ := by rw [Str.FJ_eq]; exact Btt.Gr_M hy₀
  obtain ⟨x, hx, hxm⟩ :=
    (hKc.image_of_continuousOn (g2.continuousOn.mono hKPP)).exists_isMaxOn
      ((show (FJ y₀).Nonempty from ⟨0, h0K⟩).image J) continuous_norm.continuousOn
  have hx1 : ‖x‖ < 1 := by
    obtain ⟨z, hz, rfl⟩ := hx
    exact mem_ball_zero_iff.1 (g1 z (hKPP hz)).1
  obtain ⟨r, r1, r2⟩ := exists_between hx1
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨(norm_nonneg _).trans_lt r1, r2⟩
  have hrm : ∀ u : Circle, E (r * u) ∈ P := fun u => hEm (Str.ofReal_circle_mem hr u)
  have hrpos : ∀ u : Circle, 0 < Gr y₀ (E (r * u)) := fun u =>
    by
    refine (Gr_nonneg _ _).lt_of_ne' fun h0 => ?_
    have h1 : E (r * u) ∈ FJ y₀ := by rw [Str.FJ_eq]; exact h0
    have h2 : J (E (r * u)) = r * u :=
      hE.inj (g1 _ (hrm u)).1 (Str.ofReal_circle_mem hr u) (g1 _ (hrm u)).2
    have h3 : ‖J (E (r * u))‖ ≤ ‖x‖ := hxm (mem_image_of_mem J h1)
    rw [h2, Str.norm_circle hr.1] at h3; linarith
  have hψq : ψ q ∈ FJ y₀ := by rw [← C.img]; exact ⟨q, hq, rfl⟩
  have hb0 : ‖J 0‖ < r := (hxm (mem_image_of_mem J h0K) : ‖J 0‖ ≤ ‖x‖).trans_lt r1
  have hbq : ‖J (ψ q)‖ < r := (hxm (mem_image_of_mem J hψq) : ‖J (ψ q)‖ ≤ ‖x‖).trans_lt r1
  have w1 := Str.wind_of_diff hE.diff.continuousOn hE.inj e1 hEdet hr hb0
  rw [(g1 0 (hKPP h0K)).2] at w1
  have hd' : HasFDerivAt (fun b => ι (E b)) ((fderiv ℝ ι (ψ a)).comp (fderiv ℝ E 0)) 0 :=
    by
    refine HasFDerivAt.comp (g := ι) (f := E) 0 ?_ e1.hasFDerivAt
    rw [hE.zero]; exact hι₁.hasFDerivAt
  have w2 :=
    Str.wind_of_diff (f := fun b => ι (E b)) ((ιc.mono h1).comp hE.diff.continuousOn hEm)
      (fun a ha b hb e =>
        hE.inj ha hb
          (by
            rw [← (ι1 _ (h1 (hEm ha))).2, ← (ι1 _ (h1 (hEm hb))).2]
            exact congrArg ψ e))
      hd'.differentiableAt (by rw [hd'.fderiv, Str.det_comp]; exact mul_pos hι₂ hEdet) hr
      hbq
  rw [(g1 _ (hKPP hψq)).2, ι2 q (C.sub hq)] at w2
  have hcE : Continuous fun u : Circle => E (r * u) :=
    hE.diff.continuousOn.comp_continuous (by fun_prop) fun u => Str.ofReal_circle_mem hr u
  obtain ⟨θ, a1, a2, a3⟩ :=
    w1.out hy₀ (Btt.Gr_M hy₀) (ω := fun u => Str.Bo y₀ (E (r * u)))
      ((Str.Bo_hol hy₀).continuousOn.comp_continuous hcE hrpos)
      (fun u => (Str.Bo_spec hy₀ (hrpos u)).1) fun u => (Str.Bo_spec hy₀ (hrpos u)).2.symm
  obtain ⟨θ', b1, b2, b3⟩ := w2
  have hXθ : ∀ t, Str.X y₀ (θ t) = E (r * Circle.exp t) := fun t => by
    rw [Str.X, ← a2]
    exact (Str.Bo_spec hy₀ (hrpos _)).2
  have a4 : ∀ t, θ t ∈ St ε := fun t =>
    by
    have h1 : 0 < (θ t).re := by
      rw [← Real.one_lt_exp_iff, ← norm_exp, ← a2]
      exact (Str.Bo_spec hy₀ (hrpos _)).1
    refine ⟨h1, ?_⟩
    rw [← Str.X_gr hy₀ h1, hXθ]; exact hrm _
  have h2 : Ω (θ (2 * π)) - Ω (θ 0) = 2 * π * I :=
    by
    have h3 :=
      ArmLoop.log_unique (isPreconnected_univ (α := ℝ)) (L₁ := fun t => Ω (θ t)) (L₂ :=
        θ') (o1.comp a1.continuousOn fun t _ => a4 t) b1.continuousOn
        (fun t _ => by rw [o2 _ (a4 t), ← b2, hΦ, hXθ]) (mem_univ 0) (mem_univ (2 * π))
    rw [h3, b3]; ring
  intro s hs
  have h4 :=
    const_on (Str.St_convex ε).isPreconnected (F := fun s => Ω (s + 2 * π * I) - Ω s)
      ((o1.comp (by fun_prop) fun s hs => Str.St_add hs).sub o1)
      (fun s hs => by
        rw [exp_sub, o2 _ (Str.St_add hs), o2 s hs, hper s hs, div_self (hΦq s hs)])
      hs (a4 0)
  rw [← a3, h2] at h4
  linear_combination h4


/-- **The coordinate of a conjugacy.** -/
theorem strip_of_conj {ψ g : ℂ → ℂ} {K N₀ : Set ℂ} {y₀ : ℂ} (hg : Continuous g)
    (hgK : MapsTo g K K) (hy₀ : y₀ ∈ M) (C₀ : Cj ψ g K y₀ N₀) (hy : y ∈ K)
    (hl : Ld (Rb y₀) 0 (ψ y)) :
    ∃ (Φ b : ℂ → ℂ) (ε : ℝ) (N : Set ℂ),
      Strip g K y Φ b ε N ∧
        N ⊆ N₀ ∧
          (∀ s ∈ St ε, ψ (Φ s) = Str.X y₀ s) ∧
            (∀ z, b z = Str.Bo y₀ (ψ z)) ∧ ∀ z ∈ N, Gr y₀ (ψ z) < ε :=
  by
  -- The new neighborhood and its image under `g` lie in the original neighborhood.
  set N₁ := N₀ ∩ g ⁻¹' N₀ with hN₁
  have oN₁ : IsOpen N₁ := C₀.opn.inter (C₀.opn.preimage hg)
  have C := C₀.mono oN₁ (fun z hz => ⟨C₀.sub hz, C₀.sub (hgK hz)⟩) inter_subset_left
  have him : ∀ O ⊆ N₁, IsOpen O → IsOpen (ψ '' O) := fun O hO h =>
    IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) h (C.cont.mono hO)
      (C.inj.mono hO) rfl
  have hFJ : ∀ O : Set ℂ, K ⊆ O → FJ y₀ ⊆ ψ '' O := fun O h => by
    rw [← C.img]
    exact image_mono h
  obtain ⟨ε, hε, h1⟩ :=
    Str.exists_level hy₀ (him N₁ Subset.rfl oN₁)
      (hFJ N₁ C.sub)
  -- The inverse on the image of the new neighborhood.
  set ι := Function.invFunOn ψ N₁ with hι
  have ι1 : ∀ w ∈ ψ '' N₁, ι w ∈ N₁ ∧ ψ (ι w) = w := fun w hw =>
    ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have ι2 : ∀ z ∈ N₁, ι (ψ z) = z := fun z hz =>
    C.inj (ι1 _ ⟨z, hz, rfl⟩).1 hz (ι1 _ ⟨z, hz, rfl⟩).2
  have ιc : ContinuousOn ι (ψ '' N₁) :=
    by
    refine
      continuousOn_iff'.2 fun O hO =>
        ⟨ψ '' (N₁ ∩ O), him _ inter_subset_left (oN₁.inter hO), ?_⟩
    ext w; constructor
    · rintro ⟨h2, h3⟩; exact ⟨⟨ι w, ⟨(ι1 w h3).1, h2⟩, (ι1 w h3).2⟩, h3⟩
    · rintro ⟨⟨z, hz, rfl⟩, h3⟩; exact ⟨by rw [mem_preimage, ι2 z hz.1]; exact hz.2, h3⟩
  have hK0 : ∀ z ∈ N₁, z ∈ K ↔ Gr y₀ (ψ z) = 0 := fun z hz =>
    by
    constructor
    · intro h
      have : ψ z ∈ FJ y₀ := by rw [← C.img]; exact ⟨z, h, rfl⟩
      rwa [Str.FJ_eq] at this
    · intro h
      have : ψ z ∈ FJ y₀ := by rw [Str.FJ_eq]; exact h
      rw [← C.img] at this
      obtain ⟨x, hx, e⟩ := this
      rwa [← C.inj (C.sub hx) hz e]
  have hpos : ∀ z ∈ N₁, z ∉ K → 0 < Gr y₀ (ψ z) := fun z hz h =>
    (Gr_nonneg _ _).lt_of_ne' fun h0 => h ((hK0 z hz).2 h0)
  have hGc := Delay.Gr_continuous y₀
  set P : Set ℂ := {w | Gr y₀ w < ε} with hP
  have hPo : IsOpen P := isOpen_lt hGc continuous_const
  have hX : ∀ s ∈ St ε, Str.X y₀ s ∈ ψ '' N₁ := fun s hs =>
    h1 (by change Gr y₀ _ < ε; rw [Str.X_gr hy₀ hs.1]; exact hs.2)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ, ∀ s, Φ s = ι (Str.X y₀ s) := ⟨_, fun _ => rfl⟩
  have hΦN : ∀ s ∈ St ε, Φ s ∈ N₁ ∧ ψ (Φ s) = Str.X y₀ s := fun s hs => by
    rw [hΦ]
    exact ι1 _ (hX s hs)
  have hΦK : ∀ s ∈ St ε, Φ s ∉ K := fun s hs h =>
    by
    have := (hK0 _ (hΦN s hs).1).1 h
    rw [(hΦN s hs).2, Str.X_gr hy₀ hs.1] at this; exact hs.1.ne' this
  have hΦc : ContinuousOn Φ (St ε) :=
    (ιc.comp ((Str.X_hol hy₀).continuousOn.mono fun s (hs : s ∈ St ε) => hs.1) hX).congr
      fun s _ => hΦ s
  have hsub : ∀ O : Set ℂ, IsOpen O → IsOpen (N₁ ∩ ψ ⁻¹' O) := fun O hO =>
    C.cont.isOpen_inter_preimage oN₁ hO
  have hKP : ∀ δ > 0, K ⊆ N₁ ∩ ψ ⁻¹' {w | Gr y₀ w < δ} := fun δ hδ z hz =>
    ⟨C.sub hz, by change Gr y₀ _ < δ; rw [(hK0 z (C.sub hz)).1 hz]; exact hδ⟩
  have hnear : ∀ O, IsOpen O → K ⊆ O → ∃ δ > 0, δ ≤ ε ∧ ∀ s ∈ St δ, Φ s ∈ O :=
    fun O hO hKO =>
    by
    obtain ⟨δ, hδ, h2⟩ :=
      Str.exists_level hy₀ (him (N₁ ∩ O) inter_subset_left (oN₁.inter hO))
        (hFJ _ (subset_inter C.sub hKO))
    refine ⟨min δ ε, lt_min hδ hε, min_le_right _ _, fun s hs => ?_⟩
    have hx : Str.X y₀ s ∈ {w | Gr y₀ w < δ} := by
      rw [mem_ofPred_eq, Str.X_gr hy₀ hs.1]
      exact hs.2.trans_le (min_le_left _ _)
    obtain ⟨z, hz, e⟩ := h2 hx
    rw [hΦ, ← e, ι2 z hz.1]
    exact hz.2
  refine
    ⟨Φ, fun z => Str.Bo y₀ (ψ z), ε, N₁ ∩ ψ ⁻¹' P, ?_,
      inter_subset_left.trans inter_subset_left, fun s hs => (hΦN s hs).2, fun _ => rfl,
      fun z hz => hz.2⟩
  refine
    ⟨hε, hsub P hPo, hKP ε hε, hΦc, fun s hs =>
      ⟨⟨(hΦN s hs).1, by
          rw [mem_preimage, (hΦN s hs).2]
          change Gr y₀ (Str.X y₀ s) < ε
          rw [Str.X_gr hy₀ hs.1]
          exact hs.2⟩, hΦK s hs⟩,
      ?_, fun s hs => ?_, fun z hz s hs e => ?_, fun s hs => ?_, fun O hO hKO => ?_,
      fun δ hδ => ?_, fun B V hV => ?_, fun q hq => ?_⟩
  · exact
      (Str.Bo_hol hy₀).continuousOn.comp (C.cont.mono fun z hz => hz.1.1) fun z hz =>
        hpos z hz.1.1 hz.2
  · show Str.Bo y₀ (ψ (Φ s)) = _
    rw [(hΦN s hs).2, Str.X, Str.Bo_Yb hy₀ (Str.one_lt_exp hs.1)]
  · have h2 := (Str.Bo_spec hy₀ (hpos z hz.1.1 hz.2)).2
    rw [← e] at h2
    rw [hΦ, Str.X, h2, ι2 z hz.1.1]
  · have hs1 : s ∈ St ε := St_mono (by linarith) hs
    have h2s := two_St hs
    have h2 := (hΦN s hs1).1
    have h3 := C₀.conj (Φ s) h2.1 h2.2
    rw [(hΦN s hs1).2, Str.X_dyn hy₀ hs.1, ← (hΦN _ h2s).2] at h3
    exact C₀.inj h2.2 (hΦN _ h2s).1.1 h3
  · obtain ⟨δ, hδ, -, h2⟩ := hnear O hO hKO; exact ⟨δ, hδ, h2⟩
  · refine
      ⟨N₁ ∩ ψ ⁻¹' {w | Gr y₀ w < min δ ε}, hsub _ (isOpen_lt hGc continuous_const),
        hKP _ (lt_min hδ hε), fun z hz => ?_⟩
    have h2 := Str.Bo_spec hy₀ (hpos z hz.1.1 hz.2)
    have h3 : Gr y₀ (ψ z) < min δ ε := hz.1.2
    refine ⟨⟨hz.1.1, h3.trans_le (min_le_right _ _)⟩, h2.1, ?_⟩
    rw [← Str.Yb_gr' hy₀ h2.1, h2.2]; exact h3.trans_le (min_le_left _ _)
  · -- Cone convergence.
    have hGy : Gr y₀ (ψ y) = 0 := (hK0 y (C.sub hy)).1 hy
    obtain ⟨m, hm⟩ := exists_nat_ge (2 * (|B| + 1))
    have hm0 : 0 < m :=
      by
      have : (0 : ℝ) < m := by have := abs_nonneg B; linarith
      exact_mod_cast this
    have h2 : ContinuousAt ι (ψ y) :=
      ιc.continuousAt ((him N₁ Subset.rfl oN₁).mem_nhds ⟨y, C.sub hy, rfl⟩)
    have h3 : ι ⁻¹' V ∈ 𝓝 (ψ y) := h2.preimage_mem_nhds (by rw [ι2 y (C.sub hy)]; exact hV)
    obtain ⟨ρ, hρ, h4⟩ := Metric.mem_nhds_iff.1 h3
    have h5 : (0 : ℝ) < 9 ^ m + 2 := by positivity
    obtain ⟨x₀, hx₀, h6⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1 (hl (ball_mem_nhds (ψ y) (div_pos hρ h5)))
    have hx₀ : (0 : ℝ) < x₀ := hx₀
    refine ⟨min (min x₀ 3) ε, by positivity, fun s hs hsB => ?_⟩
    have a1 : s.re < x₀ := hs.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have a2 : s.re < 3 := hs.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have a3 : ‖Str.X y₀ (s.re : ℂ) - ψ y‖ < ρ / (9 ^ m + 2) :=
      by
      have := h6 ⟨hs.1, a1⟩
      rw [mem_preimage, mem_ball_iff_norm, rb_X hy₀ _ hs.1] at this
      simpa using this
    have a4 : ‖s - (s.re : ℂ)‖ ≤ (|B| + 1) * s.re :=
      by
      have b1 := norm_sub_le s (s.re : ℂ)
      rw [norm_real, Real.norm_of_nonneg hs.1.le] at b1
      have b2 : B * s.re ≤ |B| * s.re := mul_le_mul_of_nonneg_right (le_abs_self B) hs.1.le
      linarith
    have a5 : 2 * ‖s - (s.re : ℂ)‖ ≤ m * s.re := by nlinarith [hs.1]
    have a6 :=
      Str.X_chain hy₀ hm0 (p := (s.re : ℂ)) (w := s) (q := ψ y) (by simpa using hs.1)
        (by simpa using a2.le) hs.1 a2.le (by simpa using a5) a5 hGy
    have a7 : Str.X y₀ s ∈ ball (ψ y) ρ :=
      by
      rw [mem_ball_iff_norm]
      have b1 := norm_sub_le_norm_sub_add_norm_sub (Str.X y₀ s) (Str.X y₀ (s.re : ℂ)) (ψ y)
      rw [lt_div_iff₀ h5] at a3
      linarith
    rw [hΦ]; exact h4 a7
  · exact conjugacy_strip_log hy₀ C hy hq hε (hsub P hPo) (him N₁ Subset.rfl oN₁)
      ιc ι1 ι2 h1 hΦ hΦc hΦK

/-! ## 3. The actual maps -/

/--
**The coordinate of the little set at the critical value**, for a parameter `c` of the copy with
the point `y₀` of `M`. `K` is the little set at the critical value, `ψ₀` the hybrid conjugacy of
`f_c^n` at `0` to `f_{y₀}`,
defined near `Kn c n = f_c^{n-1}(K)`, and `Φ` the coordinate at `K`: `ψ₀ (f_c^{n-1} (Φ s)) = X y₀
s` where `X y₀ s = Yb (e^s) y₀` is the inverse Böttcher map of `f_{y₀}`, with `f_{y₀} (X y₀ s) = X
y₀ (2 s)` (`Str.X_dyn`).
So `Φ s` corresponds to the point of `f_{y₀}` with the external angle `Im s / 2π` and the Green
value `Re s`.
-/
structure Act (n : ℕ) (t t' : ℝ) (c y₀ y y' : ℂ) (K : Set ℂ) (Φ b : ℂ → ℂ) (ε : ℝ)
    (N : Set ℂ) (α : ℂ) (U' U : Set ℂ) (e : ℂ) (ψ₀ : ℂ → ℂ) (N₀ : Set ℂ) (H : ℝ) :
    Prop where
  X : Ctx c n y t t' y' K Φ b ε N
  D : Data Rb c n y t t' y' α U' U e
  K_eq : K = Kf (f c)^[n] U'
  val : c ∈ K
  cpt : IsCompact K
  kn : Tun.Kn c n = (f c)^[n - 1] '' K
  opnU : IsOpen U'
  inj : InjOn (f c)^[n - 1] U'
  qc : Gehr.MQc N₀ ψ₀ H
  det : ∀ᵐ z ∂(volume.restrict N₀), 0 < (fderiv ℝ ψ₀ z).det
  hol : ∀ᵐ z ∂(volume.restrict (Tun.Kn c n)), DifferentiableAt ℂ ψ₀ z
  sub₀ : Tun.Kn c n ⊆ N₀
  conj₀ : ∀ z ∈ N₀, (f c)^[n] z ∈ N₀ → ψ₀ ((f c)^[n] z) = f y₀ (ψ₀ z)
  img₀ : ψ₀ '' Tun.Kn c n = FJ y₀
  subU : N ⊆ U'
  subN : MapsTo (f c)^[n - 1] N N₀
  land : Ld (Rb y₀) 0 (ψ₀ ((f c)^[n - 1] y))
  coord : ∀ s ∈ St ε, ψ₀ ((f c)^[n - 1] (Φ s)) = Str.X y₀ s
  b_eq : ∀ z, b z = Str.Bo y₀ (ψ₀ ((f c)^[n - 1] z))
  gr : ∀ z ∈ N, Gr y₀ (ψ₀ ((f c)^[n - 1] z)) < ε

/-- **The coordinate exists.** -/
theorem exists_act {r : ℂ} (P : Tun.Po n t t' r) (hc : c ∈ Tun.Co n t t' r) (hr : c ≠ r) {y₀ : M}
    (hy₀ : Tun.HRes c n y₀) :
    ∃ y y' K Φ b ε N α U' U e ψ₀ N₀ H, Act n t t' c y₀ y y' K Φ b ε N α U' U e ψ₀ N₀ H := by
  have hn := Tn.npos P
  have hcM : c ∈ M := hc.1
  obtain ⟨y, y', α, U', U, e, D, A, hv⟩ := dat P hc hr
  obtain ⟨hkn, hUo, hKU, hinj⟩ := Tn.kn_eq hn D.ql D.val hv
  obtain ⟨W, V, hQ, hC⟩ := hy₀
  obtain ⟨ψ₀, hψ⟩ := hyb_iff.1 hC.2.2
  obtain ⟨hl, -, -⟩ := Tn.beta_conj P hc hr D.crit.land hQ hC hψ
  have hkW : Tun.Kn c n = Kf (f c)^[n] W := Tn.kn_of hn hQ hC.1 hC.2.1
  obtain ⟨N₀, H, o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := hψ
  rw [← hkW] at o2 o8 o9
  have hg : Differentiable ℂ (f c)^[n] := Pseudo.f_iter_diff c n
  have hq : Differentiable ℂ (f c)^[n - 1] := Pseudo.f_iter_diff c (n - 1)
  set K := Kf (f c)^[n] U' with hK
  have hgK : MapsTo (f c)^[n] K K := fun z hz => Kf_maps hz
  obtain ⟨u1, u2⟩ := A.y_clos
  have hfy : (f c)^[n] y = y := by
    obtain ⟨k, hk⟩ := A.C.per
    have h1 := A.X.ld_iter A.C.land n
    rw [hk] at h1
    exact tendsto_nhds_unique h1 (A.X.ld_add k A.C.land)
  have hit : ∀ k, ((f c)^[n])^[k] y = y := fun k => Function.iterate_fixed hfy k
  have hyK : y ∈ K := by rw [hK, D.Kf]; exact ⟨A.C.mem, fun k => by rw [hit]; exact u1⟩
  have hy'K : y' ∈ K := by
    rw [hK, D.Kf]; refine ⟨D.pull.mem', fun k => ?_⟩
    rcases k with _ | k
    · exact u2
    · rw [Function.iterate_succ_apply, D.pull.map', hit]; exact u1
  have heK : e ∈ K := fun k => by
    rcases k with _ | k
    · exact McL.QE.memU D.ql
    · rw [Function.iterate_succ_apply, D.val]; exact hv k
  have hKc : IsCompact K := McL.QE.compact D.ql hg.continuous
  have hKp : IsPreconnected K := McL.QE.conn D.ql hg.continuous (Pseudo.isOpenMap_iter c n) heK
  -- the conjugacy at the critical value
  have hcomm : ∀ z, (f c)^[n - 1] ((f c)^[n] z) = (f c)^[n] ((f c)^[n - 1] z) := fun z => by rw [←
      Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  have C : Cj (fun z => ψ₀ ((f c)^[n - 1] z)) (f c)^[n] K y₀ (U' ∩ (f c)^[n - 1] ⁻¹' N₀) := by
    have hO : IsOpen (U' ∩ (f c)^[n - 1] ⁻¹' N₀) := hUo.inter (o1.preimage hq.continuous)
    refine ⟨hO, fun z hz => ⟨hKU hz, o2 (by rw [hkn]; exact mem_image_of_mem _ hz)⟩,
        o3.comp hq.continuous.continuousOn fun z hz => hz.2, fun a ha b hb h => hinj ha.1 hb.1 (o4
        ha.2 hb.2 h), fun z hz hz' => ?_, ?_, fun O hO' hOo hOn => ?_⟩
    · have h1 : (f c)^[n - 1] ((f c)^[n] z) ∈ N₀ := hz'.2
      change ψ₀ ((f c)^[n - 1] ((f c)^[n] z)) = _
      rw [hcomm] at h1 ⊢
      exact o7 _ hz.2 h1
    · rw [← image_image ψ₀ (f c)^[n - 1], ← hkn]; exact o8
    · have h1 : IsOpen ((f c)^[n - 1] '' O) := Pseudo.isOpenMap_iter c (n - 1) O hOo
      have h2 : (f c)^[n - 1] '' O ⊆ N₀ := by rintro _ ⟨z, hz, rfl⟩; exact (hO' hz).2
      have h3 : ∀ᵐ z ∂(volume.restrict ((f c)^[n - 1] '' O)), 0 < (fderiv ℝ ψ₀ z).det :=
          ae_restrict_of_ae_restrict_of_subset h2 o6
      have : (ae (volume.restrict ((f c)^[n - 1] '' O))).NeBot := by
        rw [ae_neBot, Ne, Measure.restrict_eq_zero]; exact (h1.measure_pos volume (hOn.image _)).ne'
      obtain ⟨_, h4, ⟨a, ha, rfl⟩⟩ := (h3.and (ae_restrict_mem h1.measurableSet)).exists
      have h5 : DifferentiableAt ℝ ψ₀ ((f c)^[n - 1] a) := by
        by_contra h
        rw [fderiv_zero_of_not_differentiableAt h, ContinuousLinearMap.det,
            ContinuousLinearMap.toLinearMap_zero, LinearMap.det_zero''] at h4; exact lt_irrefl _ h4
      have h6 : deriv (f c)^[n - 1] a ≠ 0 := Koebe.deriv_ne_zero_of_injOn hUo hq.differentiableOn
          hinj (hO' ha).1
      obtain ⟨e1, -, e3⟩ := RingD.fderiv_hol (hq a).hasDerivAt
      have h7 : HasFDerivAt (fun z => ψ₀ ((f c)^[n - 1] z)) ((fderiv ℝ ψ₀ ((f c)^[n - 1]
          a)).comp (fderiv ℝ (f c)^[n - 1] a)) a := HasFDerivAt.comp (g := ψ₀) (f :=
          (f c)^[n - 1]) a h5.hasFDerivAt e1.hasFDerivAt
      refine ⟨a, ha, h7.differentiableAt, ?_⟩
      rw [h7.fderiv, Str.det_comp, e3]
      have := norm_pos_iff.2 h6
      positivity
  obtain ⟨Φ, b, ε, N, Z, z1, z2, z3, z4⟩ := strip_of_conj hg.continuous hgK y₀.property C hyK hl
  obtain ⟨k, hk⟩ := A.C.per
  obtain ⟨k', hk'⟩ := A.C.per'
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  have hloc := loc_in A hfy (norm_pos_iff.1 (one_pos.trans D.rep)) hk hk' A.C.land A.C.land'
    (fun ξ v h1 h2 h3 => A.mem_sec' ⟨by linarith, by linarith⟩ h3) (fun ξ v h1 h2 h3 => up A ⟨by
        linarith, by linarith⟩ h3)
  refine ⟨y, y', K, Φ, b, ε, N, α, U', U, e, ψ₀, N₀, H, ⟨A, hcM, fun z hz => ?_, hyK, hy'K, hKp,
      fun z hz => ?_, D.pull.maps, hloc, Z⟩, D, rfl, hv, hKc, hkn, hUo, hinj, ⟨o1, o3, o4, o5⟩,
      o6, o9, o2, o7, o8, fun z hz => (z1 hz).1, fun z hz => (z1 hz).2, hl, z2, z3, z4⟩
  · rw [hK, D.Kf] at hz; exact hz.1
  · rw [hK, D.Kf] at hz; exact hz.2 0

end MLC.Pb
