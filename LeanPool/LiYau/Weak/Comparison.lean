/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.PHIWeak

/-!
# Harnack comparison for weak solutions on an open time strip

A weak solution is tested on closed cylinders in the strip, also in translated
time coordinates. The comparison principle uses time mollification, so the
difference with a regular solution need not be positive outside the cylinder.
-/

@[expose] public section

open Set Metric Filter Topology MeasureTheory

namespace LiYau.SolClass.WeakSolData

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {S : SolClass X} (W : WeakSolData S)

/-- Positive weak solution on the whole space, in every translated time
coordinate. Each test is the existing local weak-solution predicate. -/
def OnStrip (T : ℝ) (u : ℝ → X → ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∀ s z R, 0 < R → 0 < s - R^2 → a+s < T →
    W.Weak s z R (fun t => u (a+t))

/-- The continuous representative locally agrees a.e. with a weak solution. -/
def LocalVersion (T : ℝ) (u : ℝ → X → ℝ) : Prop :=
  ContinuousOn (fun q : ℝ × X => u q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
  ∀ s z R, 0 < R → 0 < s - R^2 → s < T →
    ∃ v, W.Weak s z R v ∧ ∀ᵐ q ∂((volume : Measure ℝ).prod S.μ).restrict (ocyl s z R),
      u q.1 q.2 = v q.1 q.2

variable [ProperSpace X] {W} {r0 C T : ℝ} {u : ℝ → X → ℝ}

/-- The comparison argument uses only uniform approximation by regular
solutions on smaller cylinders, independently of any energy densities. -/
def Approx (S : SolClass X) (T : ℝ) (u : ℝ → X → ℝ) : Prop :=
  ContinuousOn (fun q : ℝ × X => u q.1 q.2) (Ioo 0 T ×ˢ univ) ∧
  ∀ s z R, 0 < R → 0 < s-R^2 → s < T →
    ∃ f ft : ℕ → ℝ → X → ℝ,
      (∀ t y r, 0 < r → cyl t y r ⊆ ocyl s z R →
        ∀ᶠ n in atTop, S.Sol (cyl t y r) (f n) (ft n)) ∧
      TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => f n q.1 q.2)
        (fun q => u q.1 q.2) atTop (ocyl s z R)

omit [ProperSpace X] in
lemma LocalVersion.approx (hu : W.LocalVersion T u) : Approx S T u := by
  refine ⟨hu.1,?_⟩
  intro s z R hR hs ht
  obtain ⟨w,hw,heq⟩ := hu.2 s z R hR hs ht
  have hsub : ocyl s z R ⊆ Ioo 0 T ×ˢ univ :=
    prod_mono (Ioo_subset_Ioo hs.le ht.le) (subset_univ _)
  obtain ⟨f,ft,hreg,hconv,-⟩ := W.mollify hw heq (hu.1.mono hsub)
  exact ⟨f,ft,hreg,hconv⟩

/-- Spatial comparison from an earlier time to the top center of the box,
for an affine combination with a regular solution. -/
lemma compare_of_approx (hu : Approx S T u) (hphi : S.PHI r0 C)
    {s r : ℝ} (z : X) (hr : 0 < r) (hr0 : r ≤ r0) (hs : 9 * r ^ 2 < s) (hT : s < T)
    {v vt : ℝ → X → ℝ} (hv : S.Sol (cyl s z (2 * r)) v vt)
    (a b : ℝ) (hn : ∀ q ∈ cyl s z (2 * r), 0 ≤ a * u q.1 q.2 + b + v q.1 q.2)
    {x : X} (hx : dist x z < r) :
    a*u (s-2*r^2) x + b + v (s-2*r^2) x ≤ C * (a*u s z + b + v s z) := by
  let d := min (r^2) ((T-s)/2)
  have hd : 0 < d := lt_min (by positivity) (by linarith)
  have hd1 : d ≤ r^2 := min_le_left _ _
  have hd2 : d ≤ (T-s)/2 := min_le_right _ _
  have hbot : 0 < s+d-(3*r)^2 := by nlinarith
  obtain ⟨f,ft,hreg,hconv⟩ := hu.2 (s+d) z (3*r) (by positivity) hbot (by linarith)
  have hK : cyl s z (2*r) ⊆ ocyl (s+d) z (3*r) := by
    rintro ⟨t,y⟩ ⟨⟨ht,ht'⟩,hy⟩
    rw [mem_closedBall] at hy
    exact ⟨⟨by dsimp only at ht ⊢; nlinarith, by dsimp only at ht' ⊢; linarith⟩,
      mem_ball.mpr (by dsimp only at hy ⊢; linarith)⟩
  have hc : IsCompact (cyl s z (2*r)) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have ho : IsOpen (ocyl (s+d) z (3*r)) := isOpen_Ioo.prod isOpen_ball
  have huni := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hconv _ hK hc
  have hq : (s-2*r^2,x) ∈ cyl s z (2*r) :=
    ⟨⟨by dsimp; nlinarith,by dsimp; nlinarith⟩,mem_closedBall.mpr (by dsimp; linarith)⟩
  have ht := mem_cyl_self (t := s) (x := z) (r := 2*r) (by positivity)
  let e := fun n : ℕ => 1 / ((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have aux (ε : ℝ) (hε : 0 < ε) :
      a*u (s-2*r^2) x + (b+ε) + v (s-2*r^2) x ≤ C * (a*u s z + (b+ε) + v s z) := by
    have lim (q : ℝ × X) (h : q ∈ cyl s z (2*r)) :
        Tendsto (fun n => a*f n q.1 q.2 + (b+ε) + v q.1 q.2) atTop
          (𝓝 (a*u q.1 q.2 + (b+ε) + v q.1 q.2)) :=
      (((hconv.tendsto_at (hK h)).const_mul a).add_const _).add_const _
    have l1 := lim (s-2*r^2,x) hq
    have l2 := (lim (s,z) ht).const_mul C
    dsimp only at l1 l2
    refine le_of_tendsto_of_tendsto l1 l2 ?_
    have hε' : 0 < ε / (|a|+1) := by positivity
    filter_upwards [hreg s z (2*r) (by positivity) hK,
      Metric.tendstoUniformlyOn_iff.mp huni _ hε'] with n hf hclose
    have hsol := S.sol_add (S.sol_affine hf a (b+ε)) hv
    have heK : Icc (s-4*r^2) s ×ˢ closedBall z (2*r) = cyl s z (2*r) := by
      rw [cyl,mul_pow]; norm_num
    rw [← heK] at hsol
    refine hphi s z r hr hr0 _ _ hsol ?_ (s-2*r^2,x)
      ⟨⟨by dsimp; nlinarith,le_rfl⟩,hx⟩ (s,z) ⟨⟨by dsimp; nlinarith,le_rfl⟩,mem_ball_self hr⟩
    intro q h
    rw [heK] at h
    have hdis : dist (u q.1 q.2) (f n q.1 q.2) < ε / (|a|+1) := hclose q h
    rw [Real.dist_eq,lt_div_iff₀ (by positivity)] at hdis
    have hle := le_abs_self (a * (u q.1 q.2 - f n q.1 q.2))
    rw [abs_mul] at hle
    nlinarith [hn q h,abs_nonneg (u q.1 q.2 - f n q.1 q.2)]
  have l (t : ℝ) (y : X) := ((he.const_add b).const_add (a*u t y)).add_const (v t y)
  simpa only [add_zero] using le_of_tendsto_of_tendsto' (l (s-2*r^2) x)
    ((l s z).const_mul C) (fun n => aux (e n) (by unfold e; positivity))

/-- Minimum principle with a uniform lower limit at the initial time. -/
lemma minimum_of_approx (hu : Approx S T u) (hphi : S.PHI r0 C) (hr0 : 0 < r0)
    {t R : ℝ} (ht : 0 < t) (htT : t < T) (o : X) (hR : 0 < R)
    {v vt : ℝ → X → ℝ} (hv : S.Sol (Ioi 0 ×ˢ univ) v vt)
    (a b : ℝ) (hi : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ closedBall o R,
      -ε ≤ a * u s z + b + v s z)
    (hb : ∀ s ∈ Ioc 0 t, ∀ z, dist z o = R → 0 ≤ a * u s z + b + v s z) :
    0 ≤ a*u t o + b + v t o := by
  let w := fun q : ℝ × X => a*u q.1 q.2 + b + v q.1 q.2
  by_contra! h
  change w (t,o) < 0 at h
  let ε := -w (t,o) / (t+2)
  have he : 0 < ε := div_pos (by linarith) (by linarith)
  have heq : ε * (t+2) = -w (t,o) := div_mul_cancel₀ _ (by linarith)
  obtain ⟨d,hd,hd0,hdt⟩ := ((hi ε he).and
    ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and
      ((gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds))).exists
  change 0 < d at hd0
  let K := Icc d t ×ˢ closedBall o R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hmem : (t,o) ∈ K := ⟨⟨hdt.le,le_rfl⟩,mem_closedBall_self hR.le⟩
  have hsub : K ⊆ Ioo 0 T ×ˢ univ := prod_mono
    (Icc_subset_Ioo hd0 htT) (subset_univ _)
  have hw : ContinuousOn w K :=
    (((continuousOn_const.mul (hu.1.mono hsub)).add continuousOn_const).add
      ((S.sol_cont hv).1.mono (hsub.trans (prod_mono Ioo_subset_Ioi_self Subset.rfl))))
  obtain ⟨⟨s,z⟩,⟨⟨hds,hst⟩,hz⟩,hmin⟩ := hK.exists_isMinOn ⟨_,hmem⟩
    (hw.add (continuousOn_const.mul continuous_fst.continuousOn : ContinuousOn
      (fun q : ℝ × X => ε*q.1) K))
  have hle : ∀ q ∈ K, w (s,z) + ε*s ≤ w q + ε*q.1 := fun q hq => hmin hq
  change d ≤ s at hds
  change s ≤ t at hst
  have hs := hd0.trans_le hds
  have hwz : w (s,z) < -ε := by
    have hh := hle (t,o) hmem
    dsimp only at hh
    nlinarith
  have hsd : d < s := hds.lt_of_ne (by
    intro he'; subst s; exact (not_le_of_gt hwz) (hd z hz))
  have hzr : dist z o < R := (mem_closedBall.mp hz).lt_of_ne (by
    intro he'
    have hnn : 0 ≤ w (s,z) := hb s ⟨hs,hst⟩ z he'
    linarith)
  let r := min r0 (min ((R-dist z o)/3) (Real.sqrt (s-d)/4))
  have hr : 0 < r := by unfold r; exact lt_min hr0 (lt_min (by linarith)
    (by have := sub_pos.mpr hsd; positivity))
  have hr1 : r ≤ r0 := min_le_left _ _
  have hr2 : r ≤ (R-dist z o)/3 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ Real.sqrt (s-d)/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hr4 : 9*r ^ 2 < s-d := by
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hsd.le),sq_pos_of_pos hr]
  have hbox : cyl s z (2*r) ⊆ K := by
    rintro ⟨l,y⟩ ⟨⟨h1,h2⟩,h3⟩
    change s - (2*r)^2 ≤ l at h1
    rw [mem_closedBall] at h3
    exact ⟨⟨by dsimp; nlinarith,le_trans h2 hst⟩,
      mem_closedBall.mpr (by dsimp only at h3 ⊢; linarith [dist_triangle y z o])⟩
  have hreg := S.sol_mono hv (hbox.trans (hsub.trans (prod_mono Ioo_subset_Ioi_self Subset.rfl)))
  have hh := compare_of_approx hu hphi z hr hr1 (by linarith) (hst.trans_lt htT) hreg a
    (b-w (s,z)) (x := z) (by
      intro q hq
      have h1 := hle q (hbox hq)
      have h2 : q.1 ≤ s := hq.1.2
      unfold w at *
      dsimp only at *
      linarith [mul_le_mul_of_nonneg_left h2 he.le]) (by simpa using hr)
  have hq : (s-2*r^2,z) ∈ cyl s z (2*r) :=
    ⟨⟨by dsimp; nlinarith,by dsimp; nlinarith⟩,mem_closedBall_self (by linarith)⟩
  have h1 := hle _ (hbox hq)
  have h0 : a*u s z + (b-w (s,z)) + v s z = 0 := by unfold w; dsimp; ring
  rw [h0,mul_zero] at hh
  unfold w at h1 hh
  dsimp only at h1 hh
  linarith [mul_pos he (sq_pos_of_pos hr)]


lemma compare (hu : W.LocalVersion T u) (hphi : S.PHI r0 C)
    {s r : ℝ} (z : X) (hr : 0 < r) (hr0 : r ≤ r0) (hs : 9 * r ^ 2 < s) (hT : s < T)
    {v vt : ℝ → X → ℝ} (hv : S.Sol (cyl s z (2 * r)) v vt)
    (a b : ℝ) (hn : ∀ q ∈ cyl s z (2 * r), 0 ≤ a * u q.1 q.2 + b + v q.1 q.2)
    {x : X} (hx : dist x z < r) :
    a*u (s-2*r^2) x + b + v (s-2*r^2) x ≤ C * (a*u s z + b + v s z) := by
  exact compare_of_approx hu.approx hphi z hr hr0 hs hT hv a b hn hx

lemma minimum (hu : W.LocalVersion T u) (hphi : S.PHI r0 C) (hr0 : 0 < r0)
    {t R : ℝ} (ht : 0 < t) (htT : t < T) (o : X) (hR : 0 < R)
    {v vt : ℝ → X → ℝ} (hv : S.Sol (Ioi 0 ×ˢ univ) v vt)
    (a b : ℝ) (hi : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ closedBall o R,
      -ε ≤ a * u s z + b + v s z)
    (hb : ∀ s ∈ Ioc 0 t, ∀ z, dist z o = R → 0 ≤ a * u s z + b + v s z) :
    0 ≤ a*u t o + b + v t o := by
  exact minimum_of_approx hu.approx hphi hr0 ht htT o hR hv a b hi hb

end LiYau.SolClass.WeakSolData
