/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LgA
public import LeanPool.MandelbrotLocalConnectivity.LzA
public import LeanPool.MandelbrotLocalConnectivity.McLG
public import LeanPool.MandelbrotLocalConnectivity.PrimCopyB
public import LeanPool.MandelbrotLocalConnectivity.TnCC
public import LeanPool.MandelbrotLocalConnectivity.LyA

/-! # Graphs of hybrid classes in a slice, II: the equation of a center

Paper proof: `notes-review/Lyubich99-plan.md`, section 3, P9.
* `fj_conn`, `exists_cls`: a quadratic-like map whose critical point does not escape has a class;
* `joint`: `(h, z) ↦ fn h z` is analytic on `Tan U × U`; `psi_an`: so is `h ↦ (fn h)^n (z)`;
* `Good.local_eq`: near a map of class `y`, `y` a center of period `n`, the class is given by the
  equation `(fn h)^n (0) = 0`.
-/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Lg
open MLC.HC

/-! ## Classes -/

theorem fj_conn {y : ℂ} (hy : y ∈ M) : IsConnected (FJ y) := by
  have h2 := PrimCopy.norm_two hy
  have h0 : (0 : ℂ) ∈ FJ y := hy
  refine ⟨⟨0, h0⟩, ?_⟩
  rw [← PrimCopy.f_Kf h2] at h0 ⊢
  exact McL.QE.conn (McL.ql_qe (PrimCopy.f_ql h2)) (Prim.f_cont y) (Annul.isOpenMap_f y) h0

theorem exists_cls {g : ℂ → ℂ} {U V : Set ℂ} (hQ : QL g U V) (h0 : 0 ∈ Kf g U) :
    ∃ y : M, Cls y g U := by
  obtain ⟨y, H, O, G⟩ := Ly.glob0 hQ h0
  refine ⟨y, h0, ?_, G.hyb hQ⟩
  have h1 : Kf g U = H.symm '' FJ y := by rw [← G.img, H.image_symm, H.preimage_image]
  rw [h1]
  exact (fj_conn y.property).image _ H.symm.continuous.continuousOn

lemma kf_iter {g : ℂ → ℂ} {U : Set ℂ} {z : ℂ} (hz : z ∈ Kf g U) (n : ℕ) : g^[n] z ∈ Kf g U := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [Function.iterate_succ_apply']; exact Kf_maps ih

/-- the period of the critical point is an invariant of the class -/
lemma cls_per {y : M} {g : ℂ → ℂ} {U V : Set ℂ} (hQ : QL g U V) (h : Cls y g U) (n : ℕ) :
    g^[n] 0 = 0 ↔ (f y)^[n] 0 = 0 :=
  by
  obtain ⟨H, O, G⟩ := Ly.glob hQ h
  have key : ∀ n, H (g^[n] 0) = (f y)^[n] 0 := fun n => by
    induction n with
    | zero => exact G.zero
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        G.dyn _ (G.sub (kf_iter h.1 n)), ih]
  rw [← key]
  exact ⟨fun h => by rw [h, G.zero], fun h => H.injective (h.trans G.zero.symm)⟩

/-! ## Analyticity -/

variable {U Q T : Set ℂ}

/-- **evaluation is analytic in both variables** -/
theorem joint (hU : IsOpen U) (k : Tan U) {a : ℂ} (ha : a ∈ U) :
    AnalyticAt ℂ (fun p : Tan U × ℂ => fn p.1 p.2) (k, a) :=
  by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ha)
  let e : Tan U → ℂ → ℂ := fun h z => fn h z - z ^ 2
  have hev : ∀ h : Tan U, ∀ z (hz : z ∈ closure U), e h z = h.val ⟨z, hz⟩ := fun h z hz => by
    simp only [e]; rw [fn_of h hz, add_sub_cancel_right]
  have hed : ∀ h, DifferentiableOn ℂ (e h) U := fun h => (fn_diff h).1.sub (by fun_prop)
  have hcd : ∀ h (j : ℕ), ContDiffAt ℂ j (e h) a := fun h j =>
    ((hed h).analyticAt (hU.mem_nhds ha)).contDiffAt
  have hadd :
    ∀ (j : ℕ) h h',
      iteratedDeriv j (e (h + h')) a = iteratedDeriv j (e h) a + iteratedDeriv j (e h') a :=
    fun j h h' => by
    rw [← iteratedDeriv_fun_add (hcd h j) (hcd h' j)]
    refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
    filter_upwards [hU.mem_nhds ha] with z hz
    rw [hev _ z (subset_closure hz), hev _ z (subset_closure hz),
      hev _ z (subset_closure hz)];
    rfl
  have hsmul :
    ∀ (j : ℕ) (c : ℂ) h, iteratedDeriv j (e (c • h)) a = c • iteratedDeriv j (e h) a :=
    fun j c h => by
    rw [← iteratedDeriv_const_smul_field]
    refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
    filter_upwards [hU.mem_nhds ha] with z hz
    rw [Pi.smul_apply, hev _ z (subset_closure hz), hev _ z (subset_closure hz)]; rfl
  have hbd : ∀ (j : ℕ) h, ‖iteratedDeriv j (e h) a‖ ≤ j.factorial / ρ ^ j * ‖h‖ :=
    fun j h =>
    by
    have hd : DiffContOnCl ℂ (e h) (ball a ρ) :=
      ((hed h).mono (by rw [closure_ball _ hρ.ne']; exact hρU)).diffContOnCl
    refine
      (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ hd fun z hz => ?_).trans_eq
        (by ring : (j.factorial : ℝ) * ‖h‖ / ρ ^ j = _)
    rw [hev _ z (subset_closure (hρU (sphere_subset_closedBall hz)))];
    exact h.val.norm_coe_le_norm _
  let C : ℕ → Tan U →L[ℂ] ℂ := fun j =>
    LinearMap.mkContinuous
      { toFun := fun h => iteratedDeriv j (e h) a, map_add' := hadd j,
        map_smul' := hsmul j }
      (j.factorial / ρ ^ j) (hbd j)
  have hC : ∀ j h, C j h = iteratedDeriv j (e h) a := fun j h => rfl
  let S : ℕ → Tan U × ℂ → ℂ := fun N p =>
    ∑ j ∈ Finset.range N, (j.factorial : ℂ)⁻¹ * (p.2 - a) ^ j * C j p.1
  have hSan : ∀ N, AnalyticOnNhd ℂ (S N) (ball (k, a) (ρ / 2)) := fun N p _ =>
    by
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    exact
      (analyticAt_const.mul ((analyticAt_snd.sub analyticAt_const).pow j)).mul
        (((C j).analyticAt _).comp analyticAt_fst)
  have hb : ∀ p ∈ ball (k, a) (ρ / 2), ‖p.1‖ ≤ ‖k‖ + ρ / 2 ∧ ‖p.2 - a‖ ≤ ρ / 2 :=
    fun p hp =>
    by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
    exact ⟨by have := norm_le_norm_add_norm_sub' p.1 k; linarith [hp.1], hp.2.le⟩
  have hlim :=
    Ly.analytic_lim (F₀ := fun p : Tan U × ℂ => e p.1 p.2) hSan (C := (‖k‖ + ρ / 2) * 2)
      (fun N p hp => ?_) fun p hp => ?_
  · have h1 : (fun p : Tan U × ℂ => fn p.1 p.2) = fun p => e p.1 p.2 + p.2 ^ 2 := by
      funext p; simp only [e]; ring
    rw [h1]
    exact (hlim _ (mem_ball_self (half_pos hρ))).add (analyticAt_snd.pow 2)
  · obtain ⟨b1, b2⟩ := hb p hp
    have h3 :
      ∀ j ∈ Finset.range N,
        ‖(j.factorial : ℂ)⁻¹ * (p.2 - a) ^ j * C j p.1‖ ≤ (‖k‖ + ρ / 2) * (1 / 2) ^ j :=
      fun j _ =>
      by
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, hC]
      have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
      calc
        (j.factorial : ℝ)⁻¹ * ‖p.2 - a‖ ^ j * ‖iteratedDeriv j (e p.1) a‖ ≤
            (j.factorial : ℝ)⁻¹ * (ρ / 2) ^ j * (j.factorial / ρ ^ j * (‖k‖ + ρ / 2)) :=
          by gcongr; exact (hbd j p.1).trans (by gcongr)
        _ = _ := by rw [div_pow, div_pow, one_pow]; field_simp
    refine (norm_sum_le_of_le _ h3).trans ?_
    rw [← Finset.mul_sum]
    have := (summable_geometric_two).sum_le_tsum (Finset.range N) fun _ _ => by positivity
    rw [tsum_geometric_two] at this
    gcongr
  · have hz : p.2 ∈ ball a ρ := by
      have := (hb p hp).2; rw [mem_ball, dist_eq_norm]; linarith
    have h4 :=
      (Complex.hasSum_taylorSeries_on_ball (f := e p.1)
          ((hed p.1).mono (ball_subset_closedBall.trans hρU)) hz).tendsto_sum_nat
    refine h4.congr fun N => Finset.sum_congr rfl fun j _ => ?_
    rw [hC, smul_eq_mul, smul_eq_mul]; ring

/-- **the iterates are analytic in the map** -/
theorem psi_an (hU : IsOpen U) (k : Tan U) (z : ℂ) :
    ∀ n : ℕ, (∀ i < n, (fn k)^[i] z ∈ U) → AnalyticAt ℂ (fun h : Tan U => (fn h)^[n] z) k :=
  fun n => by
  induction n with
  | zero => exact fun _ => analyticAt_const
  | succ n ih =>
    intro hn
    simp only [Function.iterate_succ_apply']
    exact
      AnalyticAt.comp (g := fun p : Tan U × ℂ => fn p.1 p.2) (f := fun h : Tan U =>
        (h, (fn h)^[n] z)) (joint hU k (hn n n.lt_succ_self))
        (AnalyticAt.prod analyticAt_id (ih fun i hi => hn i (hi.trans n.lt_succ_self)))

/-! ## The equation of a center -/

lemma centers_fin {n : ℕ} (hn : 1 ≤ n) : {c : ℂ | (f c)^[n] 0 = 0}.Finite :=
  by
  have h1 : {c : ℂ | (f c)^[n] 0 = 0} = {c : ℂ | Thurston.z c n = Thurston.z c 0} := by
    ext c; simp [Thurston.z]
  rw [h1]; exact Tn.pre_finite hn

/--
the critical point of a map near one with periodic critical orbit does not escape if it is periodic
-/
lemma Good.per_near (hU : IsOpen U) (hTQ : T ⊆ Q) {m : Tan U} (hm : Good U Q T m)
    (h0 : 0 ∈ Kf (fn m) (cs (fn m) U Q)) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᶠ h in 𝓝 m, Good U Q T h → (fn h)^[n] 0 = 0 → 0 ∈ Kf (fn h) (cs (fn h) U Q) :=
  by
  have horb : ∀ i, (fn m)^[i] 0 ∈ cs (fn m) U Q := fun i => h0 i
  have hcsU : cs (fn m) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  have h1 : ∀ᶠ h in 𝓝 m, ∀ i ∈ Finset.range n, (fn h)^[i] 0 ∈ cs (fn m) U Q :=
    (Filter.eventually_all_finset _).2 fun i _ =>
      (psi_an hU m 0 i fun j _ => hcsU (horb j)).continuousAt.eventually_mem
        (hm.ql.isOpen.mem_nhds (horb i))
  filter_upwards [h1] with h h2 hG hper
  have h3 : ∀ i, (fn h)^[i] 0 ∈ cs (fn m) U Q := fun i =>
    by
    have h4 : Function.IsPeriodicPt (fn h) n 0 := hper
    rw [← h4.iterate_mod_apply i]
    exact h2 _ (Finset.mem_range.2 (Nat.mod_lt _ hn))
  have hT : cs (fn m) U Q ⊆ T := subset_closure.trans hm.sub
  exact fun i =>
    hG.full _ (hT (h3 i))
      (by have := hTQ (hT (h3 (i + 1))); rwa [Function.iterate_succ_apply'] at this)

/-- **Near a map of class `y`, a center of period `n`, the class is given by one equation.** -/
theorem Good.local_eq (hU : IsOpen U) (hQU : Q ⊆ U) (hT : IsCompact T) (hTQ : T ⊆ Q) {m : Tan U}
    (hG : ∀ᶠ h in 𝓝 m, Good U Q T h) {y : M} (hy : Cls y (fn m) (cs (fn m) U Q)) {n : ℕ}
    (hn : 1 ≤ n) (hyn : (f y)^[n] 0 = 0) :
    ∀ᶠ h in 𝓝 m, (Cls y (fn h) (cs (fn h) U Q) ↔ (fn h)^[n] 0 = 0) := by
  have hm := hG.self_of_nhds
  have hrev : ∀ᶠ h in 𝓝 m, (fn h)^[n] 0 = 0 → Cls y (fn h) (cs (fn h) U Q) := by
    by_contra hcon
    have hfr := (not_eventually.1 hcon).and_eventually (hG.and (hm.per_near hU hTQ hy.1 hn))
    obtain ⟨h, hh, hs⟩ := exists_seq_forall_of_frequently hfr
    have hs1 : ∀ j, (fn (h j))^[n] 0 = 0 ∧ ¬ Cls y (fn (h j)) (cs (fn (h j)) U Q) :=
        fun j => by have := (hs j).1; push Not at this; exact this
    have hz : ∀ j, 0 ∈ Kf (fn (h j)) (cs (fn (h j)) U Q) := fun j => (hs j).2.2 (hs j).2.1 (hs1 j).1
    choose x hx using fun j => exists_cls (hs j).2.1.ql (hz j)
    have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
    obtain ⟨x', φ, hφ, hl⟩ := CompactSpace.tendsto_subseq x
    have h1 := Good.cls_lim hU hQU hT hTQ hm (fun j => (hs (φ j)).2.1) (hh.comp hφ.tendsto_atTop)
        hl fun j => hx (φ j)
    obtain rfl : x' = y := Str.strUnique _ _ _ _ _ hm.ql h1 hy
    -- the classes are in a finite set
    have hfin : ({c : ℂ | (f c)^[n] 0 = 0} \ {(x' : ℂ)}).Finite := (centers_fin hn).sdiff
    have h2 := ((continuous_subtypeVal.tendsto x').comp hl).eventually_mem
        (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    obtain ⟨j, hj⟩ := h2.exists
    have h3 : (x (φ j) : ℂ) = x' := by
      by_contra hne
      exact hj ⟨(cls_per (hs _).2.1.ql (hx _) n).1 (hs1 _).1, hne⟩
    exact (hs1 (φ j)).2 (Subtype.ext h3 ▸ hx (φ j))
  filter_upwards [hG, hrev] with h h1 h2
  exact ⟨fun h3 => (cls_per h1.ql h3 n).2 hyn, h2⟩

end MLC.Lg
