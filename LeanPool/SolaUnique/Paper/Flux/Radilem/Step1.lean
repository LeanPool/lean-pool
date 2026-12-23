/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.Super
public import LeanPool.SolaUnique.Paper.Prelim.Potential
import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
import LeanPool.SolaUnique.Library.Common.Potential.WeakGradientProduct
import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
import LeanPool.SolaUnique.Library.Measure.BallDifferentiation.Defs
import Mathlib.Topology.Semicontinuity.Basic

/-! # Radilem: Step1 -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped CompactlySupported ContDiff ENNReal

namespace PLaplace.Paper

private theorem ereal_shift_back (t : EReal) (a : ℝ) :
    t + (a : EReal) + ((-a : ℝ) : EReal) = t := by
  rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

private theorem superharmonic_shift_on_ball {n : ℕ} {p : ℝ} {hp : 2 < p} {hpn : p < n}
    {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {hb : IsCenteredField Q p hp hpn b} {u : (Fin n → ℝ) → EReal}
    (hu : IsSuperharmonic Q p hp hpn b hb u) {x y : Fin n → ℝ} {R : ℝ} (hR : 0 < R)
    (hBQ : (euclidBall x R : Set (Fin n → ℝ)) ⊆ Q)
    (hy : y ∈ (euclidBall x R : Set (Fin n → ℝ))) (hyfin : u y ≠ ⊤) (a : ℝ) :
    IsSuperharmonic (euclidBall x R) p hp hpn b (hb.mono hBQ)
      (fun z => u z + (a : EReal)) := by
  have shift_ne_bot (z) (hz : z ∈ (euclidBall x R : Set (Fin n → ℝ))) :
      u z + (a : EReal) ≠ ⊥ := by
    intro hzbot
    have := ereal_shift_back (u z) a
    rw [hzbot, EReal.bot_add] at this
    exact hu.1 z (hBQ hz) this.symm
  refine ⟨shift_ne_bot, ?_, ?_, ?_⟩
  · intro z hz t ht
    have ht' : t + ((-a : ℝ) : EReal) < u z := by
      simpa only [ereal_shift_back] using EReal.add_lt_add_right_coe ht (-a)
    filter_upwards [hu.2.1 z (hBQ hz) _ ht' |>.filter_mono (nhdsWithin_mono _ hBQ)] with w hw
    have hback := ereal_shift_back t (-a)
    rw [neg_neg] at hback
    have hlt := EReal.add_lt_add_right_coe hw a
    rwa [hback] at hlt
  · intro z hz
    refine ⟨y, (isPreconnected_ball x hR).subset_connectedComponentIn hz (Set.Subset.rfl) hy, ?_⟩
    intro hytop
    change u y + (a : EReal) = ⊤ at hytop
    have := ereal_shift_back (u y) a
    rw [hytop, EReal.top_add_coe] at this
    exact hyfin this.symm
  · intro D hD hDB f hf hsol hle
    obtain ⟨G, hjet, heq⟩ := hsol
    have hcomp (z : Fin n → ℝ) (hz : z ∈ frontier (D : Set (Fin n → ℝ))) :
        ((f z + -a : ℝ) : EReal) ≤ u z := by
      simpa only [EReal.coe_add, ereal_shift_back] using add_le_add_left (hle z hz) ((-a : ℝ) :
          EReal)
    have hshift := hu.2.2.2 D hD (hDB.trans hBQ) (fun z => f z + -a)
      (hf.add continuousOn_const) ⟨G, add_const_locJet hjet (-a), heq⟩ hcomp
    intro z hz
    have hc : ((f z + -a + a : ℝ) : EReal) ≤ u z + (a : EReal) := by
      rw [EReal.coe_add]
      exact add_le_add_left (hshift z hz) _
    simpa only [neg_add_cancel_right] using hc

private theorem riesz_shift_restrict {n : ℕ} {Q B : TopologicalSpace.Opens (Fin n → ℝ)}
    (hBQ : (B : Set (Fin n → ℝ)) ⊆ Q)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {u : (Fin n → ℝ) → EReal} {μ : Measure Q} (hμ : Positive.IsRieszMeasure Q b u μ)
    (a : ℝ) :
    Positive.IsRieszMeasure B b (fun x => u x + (a : EReal)) (μ.comap (Set.inclusion hBQ)) := by
  obtain ⟨hfin, hreg, hlf, G, hjet, hflux, hid⟩ := hμ
  let incl : B → Q := Set.inclusion hBQ
  have hemb : MeasurableEmbedding incl :=
    (TopologicalSpace.Opens.isOpenEmbedding_of_le hBQ).measurableEmbedding
  have hregB : (μ.comap incl).Regular :=
    Measure.Regular.comap' μ (TopologicalSpace.Opens.isOpenEmbedding_of_le hBQ)
  have hlfB : IsLocallyFiniteMeasure (μ.comap incl) := inferInstance
  have hfinB := ae_mono (Measure.restrict_mono hBQ le_rfl) hfin
  have hshift : (fun x => (u x + (a : EReal)).toReal) =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
      fun x => (u x).toReal + a := by
    filter_upwards [hfinB] with x hx
    rw [← EReal.coe_toReal hx.2 hx.1, ← EReal.coe_add, EReal.toReal_coe]
    simp only [EReal.toReal_coe]
  refine ⟨?_, hregB, hlfB, G, ?_, fun V hVc hVB => hflux V hVc (hVB.trans hBQ), ?_⟩
  · filter_upwards [hfinB] with x hx
    rw [← EReal.coe_toReal hx.2 hx.1, ← EReal.coe_add]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · have hs := add_const_locJet hjet a
    refine ⟨fun V hVc hVB => (hs.1 V hVc (hVB.trans hBQ)).ae_eq ?_,
      fun V hVc hVB => hs.2.1 V hVc (hVB.trans hBQ), ?_⟩
    · exact (hshift.filter_mono (ae_mono (Measure.restrict_mono (subset_closure.trans hVB)
        le_rfl))).symm
    · exact hasWeakGradient_restrict hBQ hs.2.2 hshift (ae_of_all _ fun _ _ => rfl)
  · intro φ hφ hφc hφB
    have hφ₀ : ∀ x : Q, x ∉ Set.range incl → φ x = 0 := by
      intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun h => hx ⟨⟨x, hφB h⟩, rfl⟩)
    have hD₀ : ∀ x, x ∉ (B : Set (Fin n → ℝ)) →
        dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := by
      intro x hx
      have hDx : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (hφB (tsupport_fderiv_subset ℝ h))
      rw [image_eq_zero_of_notMem_tsupport hDx]
      exact PLaplace.dot_zero _
    have hmap := hemb.integral_map (μ := μ.comap incl) (fun x : Q => φ x)
    rw [hemb.map_comap, setIntegral_eq_integral_of_forall_compl_eq_zero hφ₀] at hmap
    calc
      _ = ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))
          := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hD₀,
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hD₀ x (fun h => hx (hBQ h)))]
      _ = ∫ x : Q, φ x ∂μ := hid φ hφ hφc (hφB.trans hBQ)
      _ = _ := hmap

private theorem open_ball_mass_comap {n : ℕ} {Q B : TopologicalSpace.Opens (Fin n → ℝ)}
    (hBQ : (B : Set (Fin n → ℝ)) ⊆ Q) (μ : Measure Q) (x : Fin n → ℝ) (ρ : ℝ)
    (hball : (euclidBall x ρ : Set (Fin n → ℝ)) ⊆ B) :
    (μ.comap (Set.inclusion hBQ))
        (Subtype.val ⁻¹' (euclidBall x ρ : Set (Fin n → ℝ))) =
      μ (Subtype.val ⁻¹' (euclidBall x ρ : Set (Fin n → ℝ))) := by
  rw [(TopologicalSpace.Opens.isOpenEmbedding_of_le hBQ).measurableEmbedding.comap_apply]
  congr 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hy
    exact ⟨⟨y, hball hy⟩, hy, rfl⟩

private theorem wolff_tail_lt_top {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < n)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (μ : Measure Q) [IsLocallyFiniteMeasure μ]
    (x₀ : Q) {R : ℝ} (hR : 0 < R)
    (hRQ : {y | len (y - (x₀ : Fin n → ℝ)) ≤ 3 * R} ⊆ (Q : Set (Fin n → ℝ))) :
    ∫⁻ ρ in Set.Ico R (2 * R),
      (μ (Subtype.val ⁻¹' (euclidBall (x₀ : Fin n → ℝ) ρ : Set (Fin n → ℝ))) /
        ENNReal.ofReal (ρ ^ ((n : ℝ) - p))) ^ (1 / (p - 1)) / ENNReal.ofReal ρ < ⊤ := by
  let K := Radon.closedBallIn Q x₀ (3 * R)
  have hK : IsCompact K := by
    unfold K Radon.closedBallIn
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset]
    · exact isCompact_euclidClosedBall (x₀ : Fin n → ℝ) (3 * R)
    · exact fun y hy => ⟨⟨y, hRQ hy⟩, rfl⟩
  let C := (μ K / ENNReal.ofReal (R ^ ((n : ℝ) - p))) ^ (1 / (p - 1)) / ENNReal.ofReal R
  have hRpow : 0 < R ^ ((n : ℝ) - p) := Real.rpow_pos_of_pos hR _
  have he : 0 ≤ 1 / (p - 1) := one_div_nonneg.mpr (by linarith)
  have hC : C ≠ ⊤ := ENNReal.div_ne_top
    (ENNReal.rpow_ne_top_of_nonneg he (ENNReal.div_ne_top hK.measure_lt_top.ne
      (ENNReal.ofReal_pos.mpr hRpow).ne')) (ENNReal.ofReal_pos.mpr hR).ne'
  have _ : IsFiniteMeasure (volume.restrict (Set.Ico R (2 * R))) :=
    isFiniteMeasure_restrict.2 (measure_Ico_lt_top.ne)
  refine (lintegral_mono_ae ?_).trans_lt (lintegral_const_lt_top hC)
  rw [ae_restrict_iff' measurableSet_Ico]
  filter_upwards [] with ρ hρ
  have hmass : μ (Subtype.val ⁻¹' (euclidBall (x₀ : Fin n → ℝ) ρ : Set (Fin n → ℝ))) ≤ μ K :=
    measure_mono fun y hy =>
      (show len ((y : Fin n → ℝ) - (x₀ : Fin n → ℝ)) < ρ from hy).le.trans
        (hρ.2.le.trans (by linarith))
  exact ENNReal.div_le_div (ENNReal.rpow_le_rpow
    (ENNReal.div_le_div hmass (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow hR.le hρ.1 (sub_nonneg.mpr hpn.le)))) he) (ENNReal.ofReal_le_ofReal hρ.1)

private theorem wolff_double_to_radius {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < n)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (μ : Measure Q) [IsLocallyFiniteMeasure μ]
    (x₀ : Q) {R : ℝ} (hR : 0 < R)
    (hRQ : {y | len (y - (x₀ : Fin n → ℝ)) ≤ 3 * R} ⊆ (Q : Set (Fin n → ℝ)))
    (hB₁ : (euclidBall (x₀ : Fin n → ℝ) R : Set (Fin n → ℝ)) ⊆ Q)
    (hB₂ : (euclidBall (x₀ : Fin n → ℝ) (2 * R) : Set (Fin n → ℝ)) ⊆ Q)
    (hW₂ : wolffPotential Q p hp hpn μ x₀ (2 * R) (by linarith) hB₂ = ⊤) :
    wolffPotential Q p hp hpn μ x₀ R hR hB₁ = ⊤ := by
  by_contra hW₁
  let F : ℝ → ENNReal := fun ρ =>
    (μ (Subtype.val ⁻¹' (euclidBall (x₀ : Fin n → ℝ) ρ : Set (Fin n → ℝ))) /
      ENNReal.ofReal (ρ ^ ((n : ℝ) - p))) ^ (1 / (p - 1)) / ENNReal.ofReal ρ
  have hfin : ∫⁻ ρ in Set.Ioo 0 R, F ρ < ⊤ := lt_top_iff_ne_top.mpr hW₁
  have htail : ∫⁻ ρ in Set.Ico R (2 * R), F ρ < ⊤ :=
    wolff_tail_lt_top hp hpn Q μ x₀ hR hRQ
  have hsub : Set.Ioo 0 (2 * R) ⊆ Set.Ioo 0 R ∪ Set.Ico R (2 * R) := by
    intro ρ hρ
    by_cases h : ρ < R
    · exact Or.inl ⟨hρ.1, h⟩
    · exact Or.inr ⟨le_of_not_gt h, hρ.2⟩
  have hle : wolffPotential Q p hp hpn μ x₀ (2 * R) (by linarith) hB₂ ≤
      (∫⁻ ρ in Set.Ioo 0 R, F ρ) + ∫⁻ ρ in Set.Ico R (2 * R), F ρ :=
    (lintegral_mono_set hsub).trans (lintegral_union_le F _ _)
  exact (hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hfin, htail⟩)).ne hW₂

/-- `radilem#step1`: the superharmonic representative of the first
limit is infinite at almost every point for the polar datum. For each admissible radius the
representative has a nonnegative shift on the closed triple ball, and the Wolff potential
diverges at the original radius. -/
theorem radilem.step1 {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b)
    (I : ℕ) (hI : 1 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q)
    (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq)
    (hnonneg : ∀ i j, (mSeq i j).neg = 0) (m : Radon.LocalSigned Q)
    (hm : ∀ (i : Fin I) (φ : C_c(Q, ℝ)),
      Tendsto (fun j => (∫ x, φ x ∂(mSeq i j).pos) - ∫ x, φ x ∂(mSeq i j).neg)
        atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg)))
    (hpolar : let _ : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, IsPolar p (Subtype.val '' N) ∧ m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0)
    (v₁ : (Fin n → ℝ) → ℝ) (Dv₁ : (Fin n → ℝ) → (Fin n → ℝ))
    (hv₁ : IsLocalFluxLimit Q p hp hpn (vSeq ⟨0, by omega⟩) v₁ Dv₁) :
    let _ := m.pos_lf
    m.neg = 0 ∧ ∃ u₁ : (Fin n → ℝ) → EReal,
      IsSuperharmonic Q p hp hpn b hL.1 u₁ ∧
      u₁ =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => (v₁ x : EReal)) ∧
      Positive.IsRieszMeasure Q b u₁ m.pos ∧
      ∀ᵐ x₀ : Q ∂(m.pos + m.neg),
        u₁ x₀ = ⊤ ∧ ∀ (R₀ : ℝ) (hR₀ : 0 < R₀)
          (hadm : {x | len (x - (x₀ : Fin n → ℝ)) ≤ 3 * R₀} ⊆ (Q : Set (Fin n → ℝ))),
          ∃ a : ℝ,
            (∀ x, len (x - (x₀ : Fin n → ℝ)) ≤ 3 * R₀ → 0 ≤ u₁ x + (a : EReal)) ∧
            wolffPotential Q p hp hpn m.pos x₀ R₀ hR₀
              (fun y hy => hadm
                ((show len (y - (x₀ : Fin n → ℝ)) < R₀ from hy).le.trans (by linarith))) = ⊤ := by
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  let _ := m.pos_lf
  let i₁ : Fin I := ⟨0, by omega⟩
  obtain ⟨-, -, u, hu, huv, hm₀, hμ, -, -, hsing⟩ :=
    lem_super Q p hp hpn b I hI mSeq vSeq hL hnonneg m hm i₁ v₁ Dv₁ hv₁
  refine ⟨hm₀, u, hu, huv, hμ, ?_⟩
  obtain ⟨N, hN, hNmass, -⟩ := hpolar
  obtain ⟨H, hNH, hHmeas, hH⟩ := Capacity.exists_polar_borel_superset (by linarith : 1 < p) hN
  let Hrel : Set Q := Subtype.val ⁻¹' H
  have hNHrel : N ⊆ Hrel := fun x hx => hNH ⟨x, hx, rfl⟩
  have hHmass : m.pos Hrelᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hNHrel) hNmass
  have hHpol : IsPolar p (Subtype.val '' Hrel) :=
    le_antisymm ((Capacity.wholeCap_mono (by linarith : 1 < p)
      (Set.image_preimage_subset (Subtype.val : Q → Fin n → ℝ) H)).trans_eq hH) bot_le
  have hae : ∀ᵐ x : Q ∂m.pos, u (x : Fin n → ℝ) = ⊤ :=
    hsing 0 m.pos (zero_add _).symm (fun _ _ _ => rfl)
      ⟨Hrel, hHmeas.preimage measurable_subtype_coe, hHpol, hHmass⟩
  obtain ⟨cW, hcW, hpot⟩ := thm_potential n p hp hpn ν Λ
  have hup := (hpot Q b hb).2.2.2.1
  rw [hm₀, add_zero]
  filter_upwards [hae] with x₀ hx₀
  refine ⟨hx₀, ?_⟩
  intro R hR hRQ
  let B₁ := euclidBall (x₀ : Fin n → ℝ) R
  let B₃ := euclidBall (x₀ : Fin n → ℝ) (3 * R)
  let K : Set (Fin n → ℝ) := {y | len (y - (x₀ : Fin n → ℝ)) ≤ 3 * R}
  have hB₃Q : (B₃ : Set (Fin n → ℝ)) ⊆ Q := fun y hy => hRQ (show len (y - (x₀ : Fin n → ℝ)) ≤ 3
      * R from le_of_lt hy)
  have hB₁₃ : (B₁ : Set (Fin n → ℝ)) ⊆ B₃ := euclidBall_mono _ (by linarith)
  have hB₁Q := hB₁₃.trans hB₃Q
  obtain ⟨z, hz, hzmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (f := u) (s := K) ⟨x₀, (show len ((x₀ : Fin n → ℝ) - (x₀ : Fin n → ℝ)) < 3 * R from
      mem_euclidBall_self (x₀ : Fin n → ℝ) (by linarith)).le⟩
    (isCompact_euclidClosedBall (x₀ : Fin n → ℝ) (3 * R)) (hu.2.1.mono hRQ)
  let a := -(u z).toReal
  have hshift (y) (hy : y ∈ K) : 0 ≤ u y + (a : EReal) := by
    have hzu := (EReal.coe_toReal_le (hu.1 z (hRQ hz))).trans (hzmin hy)
    simpa only [← EReal.coe_add, a, add_neg_cancel, EReal.coe_zero] using
      add_le_add_left hzu (a : EReal)
  refine ⟨a, hshift, ?_⟩
  obtain ⟨y, hy, hybot, hytop⟩ := exists_mem_euclidBall_of_ae hR
    ((ae_restrict_mem B₁.isOpen.measurableSet).and
      (ae_mono (Measure.restrict_mono hB₁Q le_rfl) hμ.1))
  let w : (Fin n → ℝ) → EReal := fun x => u x + (a : EReal)
  let μ₃ : Measure B₃ := m.pos.comap (Set.inclusion hB₃Q)
  have hμ₃ : Positive.IsRieszMeasure B₃ b w μ₃ := riesz_shift_restrict hB₃Q hμ a
  let _ := hμ₃.2.2.1
  have hws := superharmonic_shift_on_ball hu (by linarith : 0 < 3 * R) hB₃Q (hB₁₃ hy) hytop a
  have hupp := (hup (x₀ : Fin n → ℝ) R hR hB₃Q w hws
    (fun x hx => hshift x (show len (x - (x₀ : Fin n → ℝ)) ≤ 3 * R from le_of_lt hx)) μ₃ hμ₃).2
  let x₃ : B₃ := ⟨x₀, mem_euclidBall_self _ (by linarith)⟩
  let W₂ := wolffPotential B₃ p hp hpn μ₃ x₃ (2 * R) (by linarith)
    (euclidBall_mono _ (by linarith))
  change w x₀ ≤ (cW : EReal) * ((⨅ t ∈ (B₁ : Set (Fin n → ℝ)), w t) + (W₂ : EReal)) at hupp
  have hW₂ : W₂ = ⊤ := by
    by_contra hfin
    have hI : (⨅ t ∈ (B₁ : Set (Fin n → ℝ)), w t) ≤ ((u y).toReal + a : ℝ) := by
      calc
        _ ≤ w y := (iInf_le _ y).trans (iInf_le _ hy)
        _ = (((u y).toReal + a : ℝ) : EReal) := by
          change u y + (a : EReal) = _
          rw [EReal.coe_add, EReal.coe_toReal hytop hybot]
    have hW : (W₂ : EReal) = (W₂.toReal : EReal) := by
      calc
        (W₂ : EReal) = (ENNReal.ofReal W₂.toReal : EReal) :=
          congrArg (fun z : ENNReal => (z : EReal)) (ENNReal.ofReal_toReal hfin).symm
        _ = _ := by rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    have htop : w x₀ = ⊤ := by dsimp [w]; rw [hx₀, EReal.top_add_coe]
    have hcW₀ : (0 : EReal) ≤ (cW : EReal) := EReal.coe_nonneg.mpr (by linarith)
    rw [hW, htop] at hupp
    have hle := hupp.trans (mul_le_mul_of_nonneg_left (add_le_add_left hI (W₂.toReal : EReal)) hcW₀)
    rw [← EReal.coe_add, ← EReal.coe_mul] at hle
    exact (not_le_of_gt (EReal.coe_lt_top _)) hle
  have hB₂₃ : (euclidBall (x₀ : Fin n → ℝ) (2 * R) : Set (Fin n → ℝ)) ⊆ B₃ :=
    euclidBall_mono _ (by linarith)
  have hB₂Q := hB₂₃.trans hB₃Q
  have hW₂Q : wolffPotential Q p hp hpn m.pos x₀ (2 * R) (by linarith) hB₂Q = ⊤ := by
    refine Eq.trans ?_ hW₂
    unfold W₂ wolffPotential
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := 2 * R))]
      with ρ hρ
    have hsub : (euclidBall (x₀ : Fin n → ℝ) ρ : Set (Fin n → ℝ)) ⊆ B₃ :=
      (euclidBall_mono _ hρ.2.le).trans hB₂₃
    change _ =
      (μ₃ (Subtype.val ⁻¹' (euclidBall (x₀ : Fin n → ℝ) ρ : Set (Fin n → ℝ))) /
        ENNReal.ofReal (ρ ^ ((n : ℝ) - p))) ^ (1 / (p - 1)) / ENNReal.ofReal ρ
    exact congrArg (fun M : ENNReal =>
      (M / ENNReal.ofReal (ρ ^ ((n : ℝ) - p))) ^ (1 / (p - 1)) / ENNReal.ofReal ρ)
      (open_ball_mass_comap hB₃Q m.pos _ _ hsub).symm
  exact wolff_double_to_radius hp hpn Q m.pos x₀ hR hRQ hB₁Q hB₂Q hW₂Q

end PLaplace.Paper

end
