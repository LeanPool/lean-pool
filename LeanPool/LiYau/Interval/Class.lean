/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Transfer
public import LeanPool.LiYau.Interval.Regular
public import LeanPool.LiYau.Interval.LocalRules
public import LeanPool.LiYau.Interval.WeightedSums
public import LeanPool.LiYau.Form.KernelContinuity

/-! # The regular solution class for the reflecting interval -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

variable {K : Set (ℝ × X)} {v vt : ℝ → X → ℝ}

lemma LocalSol.spatial (h : LocalSol K v vt) (s : ℝ) (B : Set X) (ho : IsOpen B)
    (hs : {s} ×ˢ B ⊆ K) : Spatial B (v s) (vt s) := by
  obtain ⟨I,U,hi,_,hk,hr⟩ := h
  rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · intro V _ hV
    have he : V = ∅ := eq_empty_of_subset_empty (subset_closure.trans hV)
    subst V
    refine ⟨0,0,?_,?_,fun _ => 0,
      (LipschitzWith.const (0:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,rfl,rfl,?_⟩
    all_goals simp [Matches, FormData.Matches, Filter.EventuallyEq]
  have H (y) (hy : y ∈ B) : (s,y) ∈ I ×ˢ U := hk (hs ⟨rfl,hy⟩)
  exact (hr.mono Subset.rfl (show B ⊆ U from fun y hy => (H y hy).2)).spatial hi ho (H x hx).1

/-- The local parabolic solution class for the interval form. -/
noncomputable def localClass : SolClass X where
  μ := volume
  Γ := gamma
  Γ_nonneg _ _ := sq_nonneg _
  Sol := LocalSol
  sol_mono := by
    rintro K K' v vt ⟨I,U,hi,ho,hk,h⟩ hs
    exact ⟨I,U,hi,ho,hs.trans hk,h⟩
  sol_cont := by
    rintro K v vt ⟨I,U,hi,ho,hk,h⟩
    exact ⟨h.cont.1.mono hk, h.cont.2.1.mono hk,fun q hq => h.cont.2.2 _ (hk hq).1 _ (hk hq).2⟩
  sol_affine := by
    rintro K v vt ⟨I,U,hi,ho,hk,h⟩ a c
    exact ⟨I,U,hi,ho,hk,h.affine hi a c⟩
  sol_add := by
    rintro K v vt w wt ⟨I,U,hi,hu,hk,h⟩ ⟨J,V,hj,hv,hl,h'⟩
    exact ⟨I ∩ J,U ∩ V,hi.inter hj,hu.inter hv,
      fun q hq => ⟨⟨(hk hq).1,(hl hq).1⟩,⟨(hk hq).2,(hl hq).2⟩⟩,
      (h.mono inter_subset_left inter_subset_left).add
        (h'.mono inter_subset_right inter_subset_right) (hi.inter hj)⟩
  sol_dt := by
    rintro K v vt ⟨I,U,hi,ho,hk,h⟩
    obtain ⟨w,hw⟩ := h.dt hi
    exact ⟨w,I,U,hi,ho,hk,hw⟩
  Poisson := Spatial
  slice := fun h => h.spatial
  Floc := localForm
  Floc_zero B := fun x _ => ⟨univ,isOpen_univ,mem_univ _,OnPatch.const _ 0⟩
  Floc_add := by
    intro B f g hf hg
    simpa only [one_mul] using local_lin 1 1 hf hg
  Floc_smul := by
    intro B f a hf
    simpa only [zero_mul,add_zero] using local_lin a 0 hf hf
  Γ_meas f := (slopeD_meas f).pow_const 2
  Γ_add_le := by
    intro B f g _ hf hg
    filter_upwards [slopeD_add hf hg] with x hx
    simp only [gamma,Real.sqrt_sq_eq_abs,hx]
    exact abs_add_le _ _
  Γ_smul := fun a _ hf => local_gamma_smul a hf
  sol_Floc := fun h s B ho hs => (h.spatial s B ho hs).floc ho
  riemann := by
    rintro K u ut ⟨I,U,hi,hu,hk,h⟩ B θ s r ho _ hr hs
    rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have hB : closure B ⊆ U := fun y hy =>
      (hk (hs (a := (s,y)) ⟨⟨by linarith,le_rfl⟩,hy⟩)).2
    have hI : Icc (s-r) s ⊆ I := fun t ht => (hk (hs (a := (t,x)) ⟨ht,subset_closure hx⟩)).1
    obtain ⟨g,hg⟩ := h.2 B ho hB
    have hd := hg.dt hi ho (vt:=ut) (fun t ht y hy => h.cont.2.2 t ht y (hB (subset_closure hy)))
    exact weighted_sums hi ho hg.smooth hg.matches_on hd.matches_on θ s r hr hI
  chain_log := by
    intro K u ut h hp s B ho hs
    apply local_gamma_log ho ((h.spatial s B ho hs).floc ho)
    · obtain ⟨I,U,_,_,hk,hr⟩ := h
      exact (hr.cont.1.mono hk).comp (f := fun y => (s,y)) (by fun_prop) (fun y hy => hs ⟨rfl,hy⟩)
    · exact fun y hy => hp (s,y) (hs ⟨rfl,hy⟩)

theorem accepts_regular : form.AcceptsRegular localClass := by
  intro I U v vt hi ho h K hk
  exact ⟨I,U,hi,ho,hk,h.2.1,fun V hv hs => regular_path hi ho hv hs h⟩

/-- For form data the local flux description is equivalent to the test identity. -/
theorem spatial_iff {U : Set X} (ho : IsOpen U) (a b : F) :
    Spatial U (form.j a) (form.j b) ↔
      ∀ φ, form.Test U φ → form.mass φ b + form.energy a φ = 0 := by
  constructor
  · intro h φ hφ
    obtain ⟨K,hk,hs,hz⟩ := hφ
    obtain ⟨V,hv,hk',hs'⟩ := enlarge hk ho hs
    have ht : form.Test V φ := ⟨K,hk,hk',hz⟩
    obtain ⟨c,d,hc,hd,hf⟩ := h V hv hs'
    unfold Matches FormData.Matches EventuallyEq at hc hd
    rw [ae_restrict_iff' hv.measurableSet] at hc hd
    rw [← FormData.mass_congr ht hd,← FormData.energy_congr dirichlet.locality hv ht hc,
      form.mass_eq]
    exact hf.parts hv φ ht
  · intro h V hv hs
    have he : LocalPoisson U a (form.j b) := by
      intro φ hφ
      rw [← form.mass_eq]
      exact h φ hφ
    exact ⟨a,b,EventuallyEq.rfl,EventuallyEq.rfl,he.flux ho hv hs⟩

theorem accepts_poisson : form.AcceptsPoisson localClass := by
  intro o r _ a b h
  exact (spatial_iff isOpen_ball a b).mpr h

/-- A single sequence approximates a continuous representative locally uniformly.
On each smaller cylinder it eventually belongs to the interval solution class. -/
theorem local_approx {I : Set ℝ} {U : Set X} {u : ℝ → X → ℝ}
    (hw : form.Weak I U u) (hi : IsOpen I) (hu : IsOpen U)
    (hc : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ U))
    (he : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure X)).restrict (I ×ˢ U),
      u q.1 q.2 = v q.1 q.2) :
    ∃ f ft : ℕ → ℝ → X → ℝ,
      TendstoLocallyUniformlyOn (fun n (q : ℝ × X) => f n q.1 q.2)
        (fun q => v q.1 q.2) atTop (I ×ˢ U) ∧
      ∀ a b c d : ℝ, Icc a b ⊆ I → a < c → d < b →
      ∀ V : Set X, IsOpen V → closure V ⊆ U →
      ∀ᶠ n in atTop, localClass.Sol (Ioo c d ×ˢ V) (f n) (ft n) := by
  obtain ⟨w,hconv,hw'⟩ := hw.approximants hi hu hc he
  refine ⟨fun n => w n 0,fun n => w n 1,hconv,?_⟩
  intro a b c d hs ha hb V hv hV
  filter_upwards [hw' a b c d hs ha hb V hv isClosed_closure.isCompact hV] with n hn
  apply accepts_regular isOpen_Ioo hv _ _ Subset.rfl
  refine ⟨(hn 0).1,⟨w n,rfl,rfl,fun k => (hn k).2.2⟩,?_⟩
  intro χ L hl hk hχ
  obtain ⟨g,hg,hg'⟩ := (hn 0).2.1.lipschitz_cutoff compatible dirichlet hv hl hk hχ
  exact ⟨g,hg.contDiffOn,hg'⟩

theorem elliptic_continuity : form.EllipticContinuity := by
  intro z R _ a _
  obtain ⟨f,hf,ha,_⟩ := representative (a 0)
  exact ⟨_,(acContinuous hf).continuousOn,ae_restrict_of_ae ha⟩

local instance : energyStructure.μ.IsOpenPosMeasure := full_support
local instance : IsLocallyFiniteMeasure energyStructure.μ :=
  inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure X))

/-- On an interior ball one can approximate even before obtaining a
continuous version. The time windows expand as the mollifier shrinks. -/
theorem local_approx_ae {I : Set ℝ} {U : Set X} {u : ℝ → X → ℝ}
    (hw : form.Weak I U u) {a b R : ℝ} {z : X} (hr : 0 < R)
    (ht : Icc a b ⊆ I) (hx : closure (ball z R) ⊆ U) :
    ∃ (f ft : ℕ → ℝ → X → ℝ) (p : ℕ → ℕ), StrictMono p ∧
      (∀ n, localClass.Sol (FormData.trimmed a b n ×ˢ ball z R) (f n) (ft n)) ∧
      ∀ᵐ q ∂(volume : Measure ℝ).prod (volume : Measure X),
        q ∈ Ioo a b ×ˢ ball z R →
          Tendsto (fun i => f (p i) q.1 q.2) atTop (𝓝 (u q.1 q.2)) := by
  obtain ⟨g,hg,he⟩ := hw.2 _ isCompact_Icc ordConnected_Icc ht _ isOpen_ball
    isClosed_closure.isCompact hx
  choose f ft hreg hv using fun n =>
    he.regular_mollification compatible dirichlet elliptic_continuity hr hg.1 n
  have hw' := hw.restrict isOpen_Ioo isOpen_ball (Ioo_subset_Icc_self.trans ht)
    (subset_closure.trans hx)
  obtain ⟨p,hp,hlim⟩ := hg.subsequence dirichlet isOpen_ball hw' (fun n => (hreg n).1) hv
  exact ⟨f,ft,p,hp,fun n => accepts_regular isOpen_Ioo isOpen_ball (hreg n) _ Subset.rfl,hlim⟩

/-- Transferring a regular Harnack bound preserves its constant and scale. -/
theorem weak_phi {r C : ℝ} (h : localClass.PHI r C) : form.WeakPHI r C :=
  FormData.weakPHI_of_regular (G := energyStructure) (D := form) (S := localClass)
    compatible dirichlet elliptic_continuity accepts_regular h

end LiYau.Interval
