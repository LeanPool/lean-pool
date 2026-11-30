/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage
public import LeanPool.Hilbert16.Proof.Analysis.ScalarSignedStableOrbit
public import LeanPool.Hilbert16.Analysis.ODE.ScalarCofactorSign
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Regular transport between two positive unstable faces

Source: manuscript §2.4, lines 253–274, corrected forward draft Lemma 2.3 (published as Lemma 7.1).
This is a finite regular passage inside the supplied factorized coordinates.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16

/-- Transport from an internal unstable face to a larger unstable face is smooth
on a signed input strip, fixes the axis, and has positive nominal derivative.
Its positive-input trajectories stay in the positive rectangle.

Source: manuscript §2.4, lines 253–274; PROOF_ROUTE Section 2 item 4.
DAG: G11_FactorizedOutgoingTransport.

Proof: On x=0 integrate y'=y*B(p₀,(0,y)) from v₀ to v. The reciprocal speed
is continuous and positive on [v₀,v], so its integral gives a finite positive
flight time and a smooth reference curve. It stays in the open box and is regular.
The horizontal faces x↦(x,v₀) and x↦(x,v) are transverse because y*B>0.
Apply localPassage with the given box and parameters. Restrict its compact
corridor and parameters so that y stays positive and strictly below 2*v and
the horizontal coordinate has absolute value less than 2*u. The selected hit
time remains positive. For every nearby parameter the solution starting at
(0,v₀) stays on x=0 by uniqueness; hence its selected output is zero.
For positive x the scalar equation x'=-A*x preserves strict positivity.
Thus both coordinates are positive throughout each closed flight interval,
and the output is positive. The scalar passage derivative is nonzero by the
smooth inverse in localPassage. At p₀ the right difference quotients are
nonnegative since f(p₀,0)=0 and f(p₀,x)>0 for x>0; their limit is the
derivative. Nonvanishing makes this derivative strictly positive. Restrict
to a product neighborhood and a symmetric input interval, retaining the actual
ODE curves and their endpoint derivatives. No saddle crossing or asymptotic
Dulac estimate is needed for this regular segment. -/
theorem factorizedOutgoingTransport
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (P : Set Q) (p₀ : Q) (hP : IsOpen P) (hp₀ : p₀ ∈ P)
    (A B : Q → (ℝ × ℝ) → ℝ) (u v v₀ speed : ℝ)
    (hu : 0 < u) (hv₀ : 0 < v₀) (hv : v₀ < v) (hspeed : 0 < speed)
    (hA : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ A z.1 z.2)
      (P ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hB : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ B z.1 z.2)
      (P ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hb : ∀ p ∈ P, ∀ z ∈ Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v),
      speed ≤ A p z ∧ speed ≤ B p z) :
    ∃ (U : Set Q) (r : ℝ) (f : Q → ℝ → ℝ),
      IsOpen U ∧ p₀ ∈ U ∧ U ⊆ P ∧ 0 < r ∧
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ f z.1 z.2) (U ×ˢ Ioo (-r) r) ∧
      (∀ p ∈ U, f p 0 = 0) ∧ 0 < deriv (f p₀) 0 ∧
      ∀ p ∈ U, ∀ y ∈ Ioo 0 r, 0 < f p y ∧
        ∃ (L : ℝ) (path : ℝ → ℝ × ℝ), 0 < L ∧
          path 0 = (y, v₀) ∧ path L = (f p y, v) ∧
          (∀ t ∈ Icc 0 L, path t ∈ Ioo (0 : ℝ) (2 * u) ×ˢ Ioo (0 : ℝ) (2 * v)) ∧
          ∀ t ∈ Icc 0 L, HasDerivAt path
            (-(path t).1 * A p (path t), (path t).2 * B p (path t)) t := by
  -- Reverse a finite segment of the existing scalar stable orbit to obtain the
  -- forward unstable-axis reference path, retaining derivatives at both endpoints.
  have hvpos : 0 < v := hv₀.trans hv
  let box := Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)
  have haxis (y : ℝ) (hy : y ∈ Ioo (-(3 * v)) (3 * v)) :
      (0, y) ∈ box := by
    exact ⟨⟨by linarith, by linarith⟩, by simpa only [neg_mul] using hy⟩
  have hBs : ContDiffOn ℝ 1 (fun y ↦ B p₀ (0, y)) (Ioo (-(3 * v)) (3 * v)) :=
    (hB.of_le (by simp)).comp
      (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
      (fun y hy ↦ ⟨hp₀, haxis y hy⟩)
  obtain ⟨a, ha0, ha, halim⟩ := scalarSignedStableOrbit (fun y ↦ B p₀ (0, y))
    (3 * v) speed v (by positivity) hspeed (by constructor <;> linarith) hBs
    (fun y hy ↦ (hb p₀ hp₀ (0, y) (haxis y hy)).2)
  have hac : ContinuousOn a (Ici 0) :=
    fun t ht ↦ (ha t ht).2.1.continuousAt.continuousWithinAt
  have hapos (t : ℝ) (ht : 0 ≤ t) : 0 < a t := by
    have hcoef : ContinuousOn (fun s ↦ -B p₀ (0, a s)) (Icc 0 t) :=
      (hBs.continuousOn.comp (hac.mono Icc_subset_Ici_self)
        (fun s hs ↦ (ha s hs.1).1)).neg
    have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
        HasDerivWithinAt (fun s ↦ -a s)
          ((-B p₀ (0, a s)) * (-a s)) (Icc 0 t) s := by
      convert (ha s hs.1).2.1.neg.hasDerivWithinAt using 1
      ring
    have hh := scalarCofactorSign hcoef hd (by simpa [ha0] using neg_neg_of_pos hvpos)
      t ⟨ht, le_rfl⟩
    linarith
  have hamono : AntitoneOn a (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hac
      (fun t ht ↦ (ha t (interior_subset ht)).2.1.differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(ha t (interior_subset ht)).2.1.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hapos t (interior_subset ht)).le)
      (hspeed.le.trans (hb p₀ hp₀ (0, a t) (haxis _ (ha t (interior_subset ht)).1)).2)
  obtain ⟨t, hat⟩ := Filter.eventually_atTop.mp (halim.eventually (gt_mem_nhds hv₀))
  let t' := max t 0
  have ht' : 0 ≤ t' := le_max_right _ _
  obtain ⟨L, hL, haL⟩ := intermediate_value_Icc' ht'
    (hac.mono Icc_subset_Ici_self)
    (show v₀ ∈ Icc (a t') (a 0) from ⟨(hat t' (le_max_left _ _)).le, ha0 ▸ hv.le⟩)
  have hLpos : 0 < L := by
    refine lt_of_le_of_ne hL.1 ?_
    intro h
    have he : v = v₀ := by simpa [← h, ha0] using haL
    exact hv.ne he.symm
  have hamem (t : ℝ) (ht : t ∈ Icc 0 L) : a t ∈ Icc v₀ v := by
    exact ⟨haL ▸ hamono ht.1 hL.1 ht.2, ha0 ▸ hamono (by simp) ht.1 ht.1⟩
  let γ : ℝ → ℝ × ℝ := fun t ↦ (0, a (L - t))
  let X : Q → (ℝ × ℝ) → ℝ × ℝ := fun p z ↦ (-z.1 * A p z, z.2 * B p z)
  -- The restricted open domain forces every supplied flight into these bounds.
  let corridor := Ioo (-2 * u) (2 * u) ×ˢ Ioo (0 : ℝ) (2 * v)
  let Ω := P ×ˢ corridor
  have hsub : corridor ⊆ box := by
    rintro z ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hΩ : IsOpen Ω := hP.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hX : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ X z.1 z.2) Ω :=
    ((contDiffOn_snd.fst.neg.mul hA).prodMk (contDiffOn_snd.snd.mul hB)).mono
      (fun z hz ↦ ⟨hz.1, hsub hz.2⟩)
  have hγmem (t : ℝ) (ht : t ∈ Icc 0 L) : γ t ∈ corridor := by
    have hh := hamem (L - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩,
      ⟨hv₀.trans_le hh.1, hh.2.trans_lt (by linarith)⟩⟩
  have hγode (t : ℝ) (ht : t ∈ Icc 0 L) : HasDerivAt γ (X p₀ (γ t)) t := by
    have hd := HasDerivAt.comp_const_sub L t (ha (L - t) (by linarith [ht.2])).2.1
    convert (hasDerivAt_const t (0 : ℝ)).prodMk hd using 1
    simp [γ, X]
  have hγreg (t : ℝ) (ht : t ∈ Icc 0 L) : X p₀ (γ t) ≠ 0 := by
    have hy := (hγmem t ht).2.1
    have hBpos := hspeed.trans_le (hb p₀ hp₀ (γ t) (hsub (hγmem t ht))).2
    intro he
    have he' := congrArg Prod.snd he
    exact (mul_pos hy hBpos).ne' he'
  have hface (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) (2 * v)) (p : Q) (hp : p ∈ P)
      (x : ℝ) (hx : x ∈ Ioo (-u) u) : (p, (x, w)) ∈ Ω :=
    ⟨hp, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hw⟩
  have hfaceDeriv (w : ℝ) : deriv (fun x : ℝ ↦ (x, w)) 0 = (1, 0) :=
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 w)).deriv
  have hγ0 : γ 0 = (0, v₀) := by simp [γ, haL]
  have hγL : γ L = (0, v) := by simp [γ, ha0]
  obtain ⟨U, r, R, w, ε, C, F, θ, c, s, hU, hpU, hUP, hr, hru, hR, hRu,
    hw, hwL, hε, hC, hγC, hreg, hsource, htarget, hFf, hFi, hFs, hFis, hFbase,
    hθs, hθbase, hθmem, hcs, hcstart, hcend, hcode, hcmem, hcref, hhit, hderiv,
    hs, hpos, hinv, hback, hfirst⟩ := localPassage P p₀ Ω X hP hp₀ hΩ hX L γ hLpos
      hγode (fun t ht ↦ ⟨hp₀, hγmem t ht⟩) hγreg u hu
      (fun _ x ↦ (x, v₀)) (fun _ x ↦ (x, v))
      (contDiffOn_snd.prodMk contDiffOn_const) (contDiffOn_snd.prodMk contDiffOn_const)
      (fun _ _ _ _ _ _ he ↦ congrArg Prod.fst he)
      (fun _ _ _ _ _ _ he ↦ congrArg Prod.fst he)
      (hface v₀ ⟨hv₀, by linarith⟩) (hface v ⟨hvpos, by linarith⟩)
      hγ0.symm hγL.symm
      (by
        rw [hfaceDeriv, hγ0]
        simpa [X] using (mul_pos hv₀
          (hspeed.trans_le (hb p₀ hp₀ (0, v₀) (hsub (hγ0 ▸ hγmem 0 ⟨le_rfl, hLpos.le⟩))).2)).ne')
      (by
        rw [hfaceDeriv, hγL]
        simpa [X] using (mul_pos hvpos
          (hspeed.trans_le (hb p₀ hp₀ (0, v) (hsub (hγL ▸ hγmem L ⟨hLpos.le, le_rfl⟩))).2)).ne')
  let f : Q → ℝ → ℝ := fun p x ↦ (F (p, x)).2
  have hsrc (p : Q) (hp : p ∈ U) (x : ℝ) (hx : x ∈ Ioo (-r) r) :
      (p, x) ∈ F.source := by rw [hsource]; exact ⟨hp, hx⟩
  have htime (p : Q) (x : ℝ) (hx : (p, x) ∈ F.source) : 0 < θ p x := by
    have hh := hθmem (p, x) hx
    linarith [hh.1]
  have htJ (p : Q) (x : ℝ) (hx : (p, x) ∈ F.source)
      (t : ℝ) (ht : t ∈ Icc 0 (θ p x)) : t ∈ Ioo (-ε) (L + w + ε) := by
    have hh := hθmem (p, x) hx
    constructor <;> linarith [ht.1, ht.2, hh.2]
  have hpathmem (p : Q) (x : ℝ) (hx : (p, x) ∈ F.source)
      (t : ℝ) (ht : t ∈ Icc 0 (θ p x)) : c p x t ∈ corridor :=
    (hreg p ((hsource ▸ hx).1) _ (hcmem _ hx _ (htJ p x hx t ht))).1.2
  have hxd (p : Q) (x : ℝ) (hx : (p, x) ∈ F.source)
      (t : ℝ) (ht : t ∈ Icc 0 (θ p x)) :
      HasDerivAt (fun t ↦ (c p x t).1) ((-A p (c p x t)) * (c p x t).1) t := by
    convert (hcode (p, x) hx t (htJ p x hx t ht)).hasFDerivAt.fst.hasDerivAt using 1
    dsimp [X]
    ring
  have hcoef (p : Q) (x : ℝ) (hx : (p, x) ∈ F.source) :
      ContinuousOn (fun t ↦ -A p (c p x t)) (Icc 0 (θ p x)) := by
    apply (hA.continuousOn.comp
      (continuousOn_const.prodMk (fun t ht ↦
        (hcode (p, x) hx t (htJ p x hx t ht)).continuousAt.continuousWithinAt)) ?_).neg
    intro t ht
    exact ⟨hUP ((hsource ▸ hx).1), hsub (hpathmem p x hx t ht)⟩
  -- Gronwall gives axis invariance uniformly for all retained parameters.
  have hzero (p : Q) (hp : p ∈ U) : f p 0 = 0 := by
    have hx := hsrc p hp 0 ⟨by linarith, hr⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcoef p 0 hx)
    have hstart : (c p 0 0).1 = 0 := congrArg Prod.fst (hcstart (p, 0) hx)
    have hh := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun t ht ↦ (hxd p 0 hx t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hxd p 0 hx t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hstart
      (fun t ht ↦ show ‖(-A p (c p 0 t)) * (c p 0 t).1‖ ≤ M * ‖(c p 0 t).1‖ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM t ⟨ht.1, ht.2.le⟩) (norm_nonneg _))
      (θ p 0) ⟨(htime p 0 hx).le, le_rfl⟩
    simpa only [hcend (p, 0) hx] using hh
  have hpositive (p : Q) (hp : p ∈ U) (x : ℝ) (hx : x ∈ Ioo 0 r) :
      ∀ t ∈ Icc 0 (θ p x), 0 < (c p x t).1 := by
    have hx' := hsrc p hp x ⟨by linarith [hx.1], hx.2⟩
    have hneg := scalarCofactorSign (hcoef p x hx')
      (fun t ht ↦ by
        convert (hxd p x hx' t ht).neg.hasDerivWithinAt using 1
        simp only [Pi.neg_apply]
        ring)
      (show -(c p x 0).1 < 0 by rw [hcstart (p, x) hx']; exact neg_neg_of_pos hx.1)
    intro t ht
    exact neg_neg_iff_pos.mp (hneg t ht)
  have hfpos (p : Q) (hp : p ∈ U) (x : ℝ) (hx : x ∈ Ioo 0 r) : 0 < f p x := by
    have hx' := hsrc p hp x ⟨by linarith [hx.1], hx.2⟩
    have hh := hpositive p hp x hx (θ p x) ⟨(htime p x hx').le, le_rfl⟩
    simpa only [hcend (p, x) hx'] using hh
  have hfs : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ f z.1 z.2) (U ×ˢ Ioo (-r) r) := by
    simpa only [f, hsource] using hFs.snd
  have hdf : HasDerivAt (f p₀) (deriv (f p₀) 0) 0 :=
    (((hfs.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds
      ⟨hpU, neg_neg_of_pos hr, hr⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
  -- Positive right-hand values make the derivative nonnegative; the regular
  -- passage theorem excludes zero.
  have hdnonneg : 0 ≤ deriv (f p₀) 0 := by
    apply ge_of_tendsto hdf.tendsto_slope_zero_right
    have hsmall : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), x < r :=
      Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)) (fun _ h ↦ h)
    filter_upwards [hsmall, self_mem_nhdsWithin] with x hx hxp
    simp only [zero_add, hzero p₀ hpU, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hxp)) (hfpos p₀ hpU x ⟨hxp, hx⟩).le
  have hdpos : 0 < deriv (f p₀) 0 :=
    lt_of_le_of_ne hdnonneg (hderiv (p₀, 0) (hsrc p₀ hpU 0 ⟨by linarith, hr⟩)).symm
  refine ⟨U, r, f, hU, hpU, hUP, hr, hfs, hzero, hdpos, ?_⟩
  intro p hp x hx
  have hx' := hsrc p hp x ⟨by linarith [hx.1], hx.2⟩
  refine ⟨hfpos p hp x hx, θ p x, c p x, htime p x hx', hcstart (p, x) hx',
    hcend (p, x) hx', ?_, ?_⟩
  · intro t ht
    have hm := hpathmem p x hx' t ht
    exact ⟨⟨hpositive p hp x hx t ht, hm.1.2⟩, hm.2⟩
  · intro t ht
    exact hcode (p, x) hx' t (htJ p x hx' t ht)

end Hilbert16
