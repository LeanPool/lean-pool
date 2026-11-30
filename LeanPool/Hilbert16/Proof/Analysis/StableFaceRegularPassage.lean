/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage
public import LeanPool.Hilbert16.Proof.Analysis.ScalarStableAxisOrbit
public import LeanPool.Hilbert16.Proof.Analysis.LinearVariationZero

/-! # A regular passage between two positive stable faces
Source: corrected forward draft Lemma 2.3 (published as Lemma 7.1), manuscript §2.4, lines 253–274.
This is a finite regular segment away from the saddle, not a Dulac crossing.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16

/-- The factorized field has a centered smooth passage from `x=u` to `x=a`, for
`0<a<u`, with positive nominal derivative. Its positive paths stay in the positive
rectangle, including both endpoints.

Source: manuscript §2.4, lines 253–274, corrected forward passage; the regular
axis extension in G11_SuppliedIncomingRegularGerm. DAG: G11_StableFaceRegularPassage.
Proof to be formalized:
Apply scalarStableAxisOrbit to x ↦ A(p₀,(x,0)). Its solution starts at u,
stays positive and converges to zero. The intermediate value theorem gives a
finite time L>0 at which it equals a. On [0,L], the equation x'=-x*A<0
makes it strictly decreasing, so its image lies in [a,u]. Extend the solution
slightly beyond both endpoints by local ODE existence; this stays in the open
regular corridor (a/2,3u/2) × (-v,v). Use the full factorized field
X(p,(x,y))=(-x*A(p,(x,y)),y*B(p,(x,y))). The two sections y ↦ (u,y) and
y ↦ (a,y) have tangent (0,1). Their determinants with X are u*A and a*A,
which are positive and hence nonzero. Both sections are smooth and injective.
Apply localPassage on the given parameter set and box, restricting its compact
corridor to (a/2,3u/2) × (-v,v). This yields a signed smooth scalar germ,
positive flight times, and paths on an open time interval containing each closed
flight. For every nearby parameter the stable axis is invariant, so uniqueness
and the selected hit window show the passage sends zero to zero. At nominal
parameters a positive initial y remains positive: along the path it equals its
initial value times exp of the time integral of B. Thus the scalar passage is
positive for small positive inputs. Its nonzero derivative from localPassage,
together with differentiability at zero, implies a positive derivative. Shrink
parameters and the signed input radius so the closed paths remain in the above
corridor. For positive inputs the exponential identity gives y>0 on the entire
closed path; the corridor bounds give y<2v and 0<x<2u. These bounds include
the entrance x=u and the internal endpoint x=a. No singular passage estimate,
compact parameter set, or global completeness is needed. -/
theorem stableFaceRegularPassage
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (P : Set Q) (p₀ : Q) (hP : IsOpen P) (hp₀ : p₀ ∈ P)
    (A B : Q → (ℝ × ℝ) → ℝ) (u v a speed : ℝ)
    (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hau : a < u) (hs : 0 < speed)
    (hA : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ A z.1 z.2)
      (P ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hB : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ B z.1 z.2)
      (P ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hbound : ∀ p ∈ P, ∀ z ∈ Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v),
      speed ≤ A p z ∧ speed ≤ B p z) :
    ∃ (V : Set Q) (δ : ℝ) (g : Q → ℝ → ℝ),
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ P ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ g z.1 z.2) (V ×ˢ Ioo (-δ) δ) ∧
      (∀ p ∈ V, g p 0 = 0) ∧ 0 < deriv (g p₀) 0 ∧
      ∀ p ∈ V, ∀ y ∈ Ioo 0 δ,
        ∃ (L : ℝ) (path : ℝ → ℝ × ℝ), 0 < L ∧
          path 0 = (u, y) ∧ path L = (a, g p y) ∧
          (∀ t ∈ Icc 0 L, path t ∈ Ioo (0 : ℝ) (2 * u) ×ˢ Ioo (0 : ℝ) (2 * v)) ∧
          ∀ t ∈ Icc 0 L, HasDerivAt path
            (-(path t).1 * A p (path t), (path t).2 * B p (path t)) t := by
  have hbox (x : ℝ) (hx : x ∈ Icc (0 : ℝ) u) :
      (x, (0 : ℝ)) ∈ Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v) := by
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith, by linarith⟩⟩
  have haxis : ContDiffOn ℝ 1 (fun x ↦ A p₀ (x, 0)) (Ioo (-3 * u) (3 * u)) := by
    apply (hA.of_le (by simp)).comp
      (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
    intro x hx
    exact ⟨hp₀, hx, by constructor <;> linarith⟩
  obtain ⟨b, hb0, hbode, hbmem, hblim⟩ := scalarStableAxisOrbit
    (fun x ↦ A p₀ (x, 0)) u speed hu hs haxis
    (fun x hx ↦ (hbound p₀ hp₀ _ (hbox x hx)).1)
  obtain ⟨T, hTnonneg, hTa⟩ : ∃ T ≥ 0, b T < a := by
    have he := hblim.eventually (Iio_mem_nhds ha)
    obtain ⟨T, hT⟩ := (he.and (Filter.eventually_ge_atTop 0)).exists
    exact ⟨T, hT.2, hT.1⟩
  obtain ⟨L, hLmem, hLa⟩ := intermediate_value_Icc' hTnonneg
    (hbode.continuousOn.mono Icc_subset_Ici_self)
    (show a ∈ Icc (b T) (b 0) from ⟨hTa.le, by rw [hb0]; exact hau.le⟩)
  have hL : 0 < L := lt_of_le_of_ne hLmem.1 (by
    intro he
    have : a = u := by simpa [← he, hb0] using hLa.symm
    linarith)
  -- Give the half-orbit an ambient derivative at its initial endpoint.
  let d := -u * A p₀ (u, 0)
  let b₁ : ℝ → ℝ := fun t ↦ if t < 0 then u + d * t else b t
  have heq (t : ℝ) (ht : 0 ≤ t) : b₁ t = b t := by simp [b₁, not_lt.mpr ht]
  have hb₁0 : b₁ 0 = u := (heq 0 le_rfl).trans hb0
  have hb₁d (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt b₁ (-b₁ t * A p₀ (b₁ t, 0)) t := by
    rw [heq t ht]
    rcases eq_or_lt_of_le ht with hzero | hpos
    · subst t
      have hr : HasDerivWithinAt b₁ d (Ici 0) 0 := by
        simpa only [d, hb0] using
          (hbode 0 (by simp)).congr_of_mem (fun t ht ↦ heq t ht) (by simp)
      have hl : HasDerivWithinAt b₁ d (Iic 0) 0 := by
        have hd : HasDerivAt (fun t : ℝ ↦ u + d * t) d 0 := by
          simpa using (((hasDerivAt_id 0).const_mul d).const_add u)
        apply hd.hasDerivWithinAt.congr_of_mem
        · intro t ht
          change t ≤ 0 at ht
          rcases lt_or_eq_of_le ht with ht | rfl
          · simp [b₁, ht]
          · simp [hb₁0]
        · simp
      simpa only [hb0, d, Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
    · apply ((hbode t ht).hasDerivAt (Ici_mem_nhds hpos)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hpos] with r hr
      exact heq r hr.le
  let Ω := P ×ˢ (Ioo (0 : ℝ) (2 * u) ×ˢ Ioo (-v) v)
  let X : Q → (ℝ × ℝ) → ℝ × ℝ := fun p z ↦ (-z.1 * A p z, z.2 * B p z)
  let γ : ℝ → ℝ × ℝ := fun t ↦ (b₁ t, 0)
  have hΩ : IsOpen Ω := hP.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hΩsub : Ω ⊆ P ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)) := by
    intro z hz
    exact ⟨hz.1, ⟨by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩,
      ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩⟩
  have hX : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ X z.1 z.2) Ω :=
    ((contDiffOn_snd.fst.neg.mul (hA.mono hΩsub)).prodMk
      (contDiffOn_snd.snd.mul (hB.mono hΩsub)))
  have hγmem (t : ℝ) (ht : t ∈ Icc 0 L) : (p₀, γ t) ∈ Ω := by
    have hm := (hbmem t ht.1).1
    exact ⟨hp₀, ⟨by simpa [γ, heq t ht.1] using hm.1,
      by dsimp [γ]; rw [heq t ht.1]; linarith [hm.2]⟩,
      ⟨by simpa [γ] using neg_lt_zero.mpr hv, hv⟩⟩
  have hγd (t : ℝ) (ht : t ∈ Icc 0 L) : HasDerivAt γ (X p₀ (γ t)) t := by
    simpa [γ, X] using (hb₁d t ht.1).prodMk (hasDerivAt_const t (0 : ℝ))
  have hreg (p : Q) (z : ℝ × ℝ) (hz : (p,z) ∈ Ω) : X p z ≠ 0 := by
    have hAp := hs.trans_le (hbound p hz.1 z (hΩsub hz).2).1
    intro he
    have he' := congrArg Prod.fst he
    have hn : -z.1 * A p z < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hz.2.1.1) hAp
    exact ne_of_lt hn he'
  have hsection (c : ℝ) (hc : c ∈ Ioo (0 : ℝ) (2*u)) :
      ∀ p ∈ P, ∀ y ∈ Ioo (-v) v, (p, (c,y)) ∈ Ω :=
    fun p hp y hy ↦ ⟨hp, hc, hy⟩
  have htrans (c : ℝ) (hc : c ∈ Ioo (0 : ℝ) (2*u)) :
      (deriv (fun y : ℝ ↦ (c,y)) 0).1 * (X p₀ (c,0)).2 -
        (deriv (fun y : ℝ ↦ (c,y)) 0).2 * (X p₀ (c,0)).1 ≠ 0 := by
    rw [((hasDerivAt_const 0 c).prodMk (hasDerivAt_id 0)).deriv]
    have hz := hsection c hc p₀ hp₀ 0 ⟨neg_lt_zero.mpr hv, hv⟩
    have hAp := hs.trans_le (hbound p₀ hp₀ _ (hΩsub hz).2).1
    simpa [X] using (mul_pos hc.1 hAp).ne'
  have hu₂ : u ∈ Ioo (0 : ℝ) (2*u) := ⟨hu, by linarith⟩
  have ha₂ : a ∈ Ioo (0 : ℝ) (2*u) := ⟨ha, by linarith⟩
  obtain ⟨V, r, R, w, ε, C, F, θ, c, s, hV, hpV, hVP, hr, hrv, hR, hRv,
    hw, hwL, hε, hC, hγC, hCΩ, hsource, htarget, hFfst, hFifst, hFs, hFis,
    hFbase, hθs, hθbase, hθmem, hcs, hcstart, hcend, hcode, hcmem, hcref,
    hhit, hderiv, hsign, hpos, hinv, hback, hfirst⟩ :=
    localPassage P p₀ Ω X hP hp₀ hΩ hX L γ hL hγd hγmem
      (fun t ht ↦ hreg p₀ _ (hγmem t ht)) v hv
      (fun _ y ↦ (u,y)) (fun _ y ↦ (a,y))
      (contDiffOn_const.prodMk contDiffOn_snd) (contDiffOn_const.prodMk contDiffOn_snd)
      (fun _ _ _ _ _ _ he ↦ congrArg Prod.snd he)
      (fun _ _ _ _ _ _ he ↦ congrArg Prod.snd he)
      (hsection u hu₂) (hsection a ha₂)
      (by simp [γ, hb₁0]) (by simp [γ, heq L hL.le, hLa])
      (by simpa [γ, hb₁0] using htrans u hu₂)
      (by simpa [γ, heq L hL.le, hLa] using htrans a ha₂)
  have hS (p : Q) (hp : p ∈ V) (y : ℝ) (hy : y ∈ Ioo (-r) r) :
      (p,y) ∈ F.source := by rw [hsource]; exact ⟨hp,hy⟩
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have htime (p : Q) (hp : p ∈ V) (y : ℝ) (hy : y ∈ Ioo (-r) r) :
      0 < θ p y := by have := (hθmem _ (hS p hp y hy)).1; linarith
  have hJ (p : Q) (hp : p ∈ V) (y : ℝ) (hy : y ∈ Ioo (-r) r)
      (t : ℝ) (ht : t ∈ Icc 0 (θ p y)) : t ∈ Ioo (-ε) (L+w+ε) := by
    have := (hθmem _ (hS p hp y hy)).2
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpathΩ (p : Q) (hp : p ∈ V) (y : ℝ) (hy : y ∈ Ioo (-r) r)
      (t : ℝ) (ht : t ∈ Icc 0 (θ p y)) : (p,c p y t) ∈ Ω :=
    (hCΩ p hp _ (hcmem _ (hS p hp y hy) _ (hJ p hp y hy t ht))).1
  have hpathd (p : Q) (hp : p ∈ V) (y : ℝ) (hy : y ∈ Ioo (-r) r)
      (t : ℝ) (ht : t ∈ Icc 0 (θ p y)) :
      HasDerivAt (c p y) (X p (c p y t)) t :=
    hcode _ (hS p hp y hy) _ (hJ p hp y hy t ht)
  have hvanish (p : Q) (hp : p ∈ V) (y : ℝ) (hy : y ∈ Ioo (-r) r)
      (t₁ t₂ : ℝ) (ht₁ : t₁ ∈ Icc 0 (θ p y)) (ht₂ : t₂ ∈ Icc 0 (θ p y))
      (hz : (c p y t₁).2 = 0) : (c p y t₂).2 = 0 := by
    have hccont : ContinuousOn (c p y) (Icc 0 (θ p y)) :=
      fun t ht ↦ (hpathd p hp y hy t ht).continuousAt.continuousWithinAt
    have hbcont : ContinuousOn (fun t ↦ B p (c p y t)) (Icc 0 (θ p y)) :=
      hB.continuousOn.comp (continuousOn_const.prodMk hccont)
        (fun t ht ↦ hΩsub (hpathΩ p hp y hy t ht))
    apply linearVariationZero (Icc 0 (θ p y)) (inferInstance)
      (fun t ↦ B p (c p y t) • (1 : ℝ →L[ℝ] ℝ))
      (hbcont.smul continuousOn_const) (fun t ↦ (c p y t).2) _ ht₁ ht₂ hz
    intro t ht
    simpa [X, mul_comm] using (hpathd p hp y hy t ht).hasFDerivAt.snd.hasDerivAt
  have hcenter (p : Q) (hp : p ∈ V) : (F (p,0)).2 = 0 := by
    have ht := htime p hp 0 hzero
    have hz : (c p 0 0).2 = 0 := by rw [hcstart _ (hS p hp 0 hzero)]
    have hend := hvanish p hp 0 hzero 0 (θ p 0) ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ hz
    simpa only [hcend _ (hS p hp 0 hzero)] using hend
  have hpositive (p : Q) (hp : p ∈ V) (y : ℝ) (hy : y ∈ Ioo 0 r)
      (t : ℝ) (ht : t ∈ Icc 0 (θ p y)) : 0 < (c p y t).2 := by
    have hy' : y ∈ Ioo (-r) r := ⟨(neg_lt_zero.mpr hr).trans hy.1, hy.2⟩
    have hinit : (c p y 0).2 = y := by rw [hcstart _ (hS p hp y hy')]
    by_contra hn
    have hn' : (c p y t).2 ≤ 0 := le_of_not_gt hn
    have hccont : ContinuousOn (fun s ↦ (c p y s).2) (Icc 0 t) := by
      intro s hs
      exact (hpathd p hp y hy' s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.snd.continuousWithinAt
    obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc' ht.1 hccont
      (show (0 : ℝ) ∈ Icc (c p y t).2 (c p y 0).2 from ⟨hn', by rw [hinit]; exact hy.1.le⟩)
    have hz := hvanish p hp y hy' s 0 ⟨hs.1, hs.2.trans ht.2⟩
      ⟨le_rfl, (htime p hp y hy').le⟩ hsz
    rw [hinit] at hz
    exact hy.1.ne' hz
  have hgsm : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ (F z).2) (V ×ˢ Ioo (-r) r) := by
    simpa only [← hsource] using hFs.snd
  have hgd : DifferentiableAt ℝ (fun y ↦ (F (p₀,y)).2) 0 := by
    have hh := hgsm.contDiffAt ((hV.prod isOpen_Ioo).mem_nhds
      (show (p₀, (0 : ℝ)) ∈ V ×ˢ Ioo (-r) r from ⟨hpV, hzero⟩))
    exact (hh.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hnonneg : 0 ≤ deriv (fun y ↦ (F (p₀,y)).2) 0 := by
    have hlim := hgd.hasDerivAt.tendsto_slope.mono_left
      (show nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin 0 ({0}ᶜ) from
        nhdsWithin_mono _ (fun x hx ↦ ne_of_gt hx))
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with y hy hyr
    have hyy : y ∈ Ioo 0 r := ⟨hy, hyr⟩
    have hy' : y ∈ Ioo (-r) r := ⟨(neg_lt_zero.mpr hr).trans hy, hyr⟩
    have hval := hpositive p₀ hpV y hyy (θ p₀ y) ⟨(htime p₀ hpV y hy').le, le_rfl⟩
    rw [hcend _ (hS p₀ hpV y hy')] at hval
    simpa [slope, hcenter p₀ hpV, div_eq_mul_inv, mul_comm] using
      (div_nonneg hval.le hy.le : 0 ≤ (F (p₀,y)).2 / y)
  refine ⟨V, r, fun p y ↦ (F (p,y)).2, hV, hpV, hVP, hr, hgsm, hcenter,
    lt_of_le_of_ne hnonneg (Ne.symm (hderiv _ (hS p₀ hpV 0 hzero))), ?_⟩
  intro p hp y hy
  have hy' : y ∈ Ioo (-r) r := ⟨(neg_lt_zero.mpr hr).trans hy.1, hy.2⟩
  refine ⟨θ p y, c p y, htime p hp y hy', hcstart _ (hS p hp y hy'),
    hcend _ (hS p hp y hy'), ?_, hpathd p hp y hy'⟩
  intro t ht
  have hm := hpathΩ p hp y hy' t ht
  exact ⟨hm.2.1, hpositive p hp y hy t ht, hm.2.2.2.trans (by linarith)⟩

end Hilbert16
