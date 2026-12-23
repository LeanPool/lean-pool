/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.NoExcessp.DirichletBallEstimate
import all LeanPool.SolaUnique.Paper.Excess.NoExcessp.DirichletBallEstimate
public import LeanPool.SolaUnique.Paper.Excess.NoExcessp.ZeroExtensionRepresentative
public import LeanPool.SolaUnique.Paper.Excess.Locexlem
public import LeanPool.SolaUnique.Paper.Excess.Locexlem.IntegerTruncations
public import LeanPool.SolaUnique.Paper.Excess.Poincare
public import LeanPool.SolaUnique.Paper.Prelim.Finite.Local
public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic

/-! # No Excessp: Step2 -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper.no_excessp

variable {n : ℕ} {P : Problem} {Ω Q : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}

private def TruncBounds (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    (w : (Fin n → ℝ) → ℝ) : Prop :=
  Integrable w (volume.restrict (Q : Set (Fin n → ℝ))) ∧
  ∃ C : ℝ, ∀ (j : ℕ) (hj : (0 : ℝ) < j), ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
    MemSobolev Q p Fact.out (fun x => trunc j hj (w x)) G ∧
      ∫ x in (Q : Set (Fin n → ℝ)), len (G x) ^ p ≤ C * j

private def LocalRep (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    (w wt : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (j : ℕ) (hj : (0 : ℝ) < j),
    IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) (fun x => trunc j hj (wt x)) ∧
    (fun x => trunc j hj (wt x)) =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
      fun x => trunc j hj (w x)

private theorem local_rep (hp : 2 < p) (hpn : p < n) (hQ : Bornology.IsBounded (Q : Set (Fin n →
    ℝ)))
    {w : (Fin n → ℝ) → ℝ} (h : TruncBounds Q p w) : ∃ wt, LocalRep Q p w wt := by
  obtain ⟨hw, C, hT⟩ := h
  obtain ⟨hl, hb⟩ := locexlem.integer_truncations Q hQ p hp hpn w hw C hT
  have hw' : MemLpLoc Q 1 le_rfl w := by
    intro V _ hv
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    exact hw.mono_measure (Measure.restrict_mono (subset_closure.trans hv) le_rfl)
  obtain ⟨u, hu, hf⟩ := lem_finite.local p hp hpn Q w hw' hl
  have h1 := one_lt_two.trans hp
  let E := {x | x ∈ (Q : Set (Fin n → ℝ)) ∧ ¬ (u x ≠ ⊤ ∧ u x ≠ ⊥)}
  have he : IsPolar p E := (hf hb).2
  have hz : volume E = 0 := nonpos_iff_eq_zero.mp ((Capacity.volume_le_wholeCap h1 E).trans_eq he)
  refine ⟨fun x => (u x).toReal, ?_⟩
  intro j hj
  obtain ⟨hc, ha⟩ := hu j hj
  have heq (x) (hx : x ∈ (Q : Set (Fin n → ℝ))) (hne : x ∉ E) :
      trunc j hj (u x).toReal =
        (max ((-(j : ℝ) : ℝ) : EReal) (min ((j : ℝ) : EReal) (u x))).toReal := by
    have hu' : u x ≠ ⊤ ∧ u x ≠ ⊥ := by_contra fun hh => hne ⟨hx, hh⟩
    conv => rhs; rw [← EReal.coe_toReal hu'.1 hu'.2]
    have hm : Monotone (fun t : ℝ => (t : EReal)) := fun _ _ h => EReal.coe_le_coe_iff.mpr h
    rw [← hm.map_min, ← hm.map_max, EReal.toReal_coe, min_comm, trunc]
  constructor
  · intro ε hε
    obtain ⟨U, hU, hcap, hcont⟩ := hc ε hε
    have hlt := (capacity_union_polar_le h1 U he).trans_lt hcap
    rw [Capacity.wholeCap_eq_iInf_open h1, iInf_lt_iff] at hlt
    obtain ⟨G, hG⟩ := hlt
    obtain ⟨ho, hG⟩ := iInf_lt_iff.mp hG
    obtain ⟨hs, hG⟩ := iInf_lt_iff.mp hG
    refine ⟨G, ho, hG, (hcont.mono (show (Q : Set (Fin n → ℝ)) \ G ⊆ (Q : Set (Fin n → ℝ)) \ U from
      fun _ hx => ⟨hx.1, fun h => hx.2 (hs (.inl h))⟩)).congr ?_⟩
    exact fun x hx => heq x hx.1 (fun he' => hx.2 (hs (.inr he')))
  · refine EventuallyEq.trans ?_ ha
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet,
      ae_restrict_of_ae (ae_iff.mpr (show volume {x | ¬ x ∉ E} = 0 by simpa using hz))] with x hx hy
    exact heq x hx hy

private def SinkOn (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    (S : ℝ) (A : Set (Fin n → ℝ)) (s : Measure (Fin n → ℝ)) : Prop :=
  s Set.univ ≤ ENNReal.ofReal S ∧ diffuse p s ∧ s ((Q : Set (Fin n → ℝ)) ∩ A) = 0

private def LocalConclusion (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    (B C : Measure (Fin n → ℝ)) : Prop :=
  (∃ N : Set (Fin n → ℝ), MeasurableSet N ∧ IsPolar p N ∧
    B ((Q : Set (Fin n → ℝ)) \ N) = 0 ∧ C ((Q : Set (Fin n → ℝ)) \ N) = 0) ∧
  ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
    B ((Q : Set (Fin n → ℝ)) ∩ E) = 0 ∧ C ((Q : Set (Fin n → ℝ)) \ E) = 0

private def Both (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < n) (c C S : ℝ) (w wt : (Fin n → ℝ) → ℝ)
    (B D : Measure (Fin n → ℝ)) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ s t : Measure (Fin n → ℝ),
    SinkOn Q p S {x | wt x < ℓ} s ∧ SinkOn Q p S {x | -(ℓ : ℝ) < wt x} t ∧
    Estimate Q p hp hpn c C {x | (ℓ : ℝ) < w x} B s ∧
    Estimate Q p hp hpn c C {x | w x < -(ℓ : ℝ)} D t

private theorem apply_local {w wt : (Fin n → ℝ) → ℝ}
    (hQ : Bornology.IsBounded (Q : Set (Fin n → ℝ))) (hw : TruncBounds Q p w)
    (hwt : LocalRep Q p w wt) {c C S : ℝ} (hc : 0 < c)
    (hc' : c ≤ volume.real (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) / (2 * 16 ^ n))
    {B D : Measure (Fin n → ℝ)} [IsFiniteMeasure B] [IsFiniteMeasure D]
    (h : Both Q p hp hpn c C S w wt B D) :
    LocalConclusion Q p B D ∧
    ∀ E : Set (Fin n → ℝ), MeasurableSet E → E ⊆ Q →
      (∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s < r →
        16 ^ n * c * s ^ n ≤
          volume.real ({y | y ∈ (Q : Set (Fin n → ℝ)) ∧ w y = 0} ∩
            (euclidBall x s : Set (Fin n → ℝ)))) → B E = 0 ∧ D E = 0 := by
  obtain ⟨hi, L, ht⟩ := hw
  unfold Both at h
  choose! s t hs ht' h1 h2 using h
  let f := (Subtype.val : ↥(Q : Set (Fin n → ℝ)) → (Fin n → ℝ))
  have hm := Q.isOpen.measurableSet
  have em := MeasurableEmbedding.subtype_coe hm
  have hm' {A : Set (Fin n → ℝ)} {μ : Measure (Fin n → ℝ)} (hμ : SinkOn Q p S A μ) :
      μ.comap f Set.univ ≤ ENNReal.ofReal S ∧ NoCharge p (μ.comap f) ∧
      μ.comap f (f ⁻¹' A) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [em.comap_apply]
      exact (measure_mono (Set.subset_univ _)).trans hμ.1
    · intro E hE he
      rw [em.comap_apply]
      exact hμ.2.1 _ (em.measurableSet_image' hE) he
    · rw [em.comap_apply]
      exact measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x.property, hx⟩) hμ.2.2
  have H := locexlem p hp hpn Q hQ w hi L ht wt hwt (B.comap f) (D.comap f)
    (fun ℓ => (s ℓ).comap f) (fun ℓ => (t ℓ).comap f)
    ⟨S, fun ℓ hℓ => ⟨(hm' (hs ℓ hℓ)).1, (hm' (ht' ℓ hℓ)).1⟩⟩
    (fun ℓ hℓ E hE he => ⟨(hm' (hs ℓ hℓ)).2.1 E hE he, (hm' (ht' ℓ hℓ)).2.1 E hE he⟩)
    (fun ℓ hℓ => ⟨(hm' (hs ℓ hℓ)).2.2, (hm' (ht' ℓ hℓ)).2.2⟩) c C hc hc' (by
      intro ℓ hℓ x r hr hrQ
      have hu := (euclidBall_mono x (show r / 16 ≤ r by linarith)).trans hrQ
      rw [comap_ball hm _ hu, comap_ball hm _ hrQ, comap_ball hm _ hu, comap_ball hm _ hrQ]
      exact ⟨h1 ℓ hℓ x r hr hrQ, h2 ℓ hℓ x r hr hrQ⟩)
  obtain ⟨⟨N, hN, hpN, hB, hD⟩, ⟨A, hA, ha, hb⟩, hzero⟩ := H
  simp only [f, em.comap_apply, Set.image_compl_eq_range_sdiff_image Subtype.val_injective,
    Subtype.range_val] at hB hD ha hb
  refine ⟨⟨⟨_, em.measurableSet_image' hN, hpN, hB, hD⟩,
    ⟨_, em.measurableSet_image' hA, measure_mono_null Set.inter_subset_right ha, hb⟩⟩, ?_⟩
  intro E hE hEQ he
  have H := hzero (f ⁻¹' E) (hE.preimage em.measurable) (fun x hx => he _ hx)
  simpa only [f, em.comap_apply, Set.image_preimage_eq_inter_range, Subtype.range_val,
    Set.inter_eq_self_of_subset_left hEQ] using H

private theorem TData.sinks (d : TData P Ω p hp hpn ν Λ hν hνΛ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ς τ : Measure ↥(P.carrier Ω)} [IsFiniteMeasure ς] [IsFiniteMeasure τ]
    (hs : d.Level ℓ ς) (ht : d.neg.Level ℓ τ) :
    (d.sink ℓ ς Set.univ ≤ ENNReal.ofReal (2 * d.M₀) ∧
      d.neg.sink ℓ τ Set.univ ≤ ENNReal.ofReal (2 * d.M₀)) ∧
    (NoCharge p (d.sink ℓ ς) ∧ NoCharge p (d.neg.sink ℓ τ)) ∧
    (d.sink ℓ ς {x | d.ut (x : Fin n → ℝ) < ℓ} = 0 ∧
      d.neg.sink ℓ τ {x | -(ℓ : ℝ) < d.ut (x : Fin n → ℝ)} = 0) ∧
    d.mstar.toJordanDecomposition.posPart.restrict
      {x | d.ut (x : Fin n → ℝ) < -(ℓ : ℝ)} + τ = d.neg.sink ℓ τ := by
  obtain ⟨hb, hp, hc, he, -⟩ := eq_sinks P Ω d.hΩb d.hΩc d.hΩL p hp hpn ν Λ hν hνΛ
    d.a d.ha d.hgrowth d.ha0 d.u d.hu d.M₀ d.hT d.m d.hm d.ut d.hutm d.hut d.G d.hG
    d.mstar d.hmstar ℓ hℓ ς hs τ ht
  rw [he] at hb hp hc
  exact ⟨hb, ⟨fun E hE h => (hp E hE h).1, fun E hE h => (hp E hE h).2⟩, hc, he⟩

private theorem sink_on_map {T : Set (Fin n → ℝ)} {s : Measure ↥T} (hT : MeasurableSet T)
    {S : ℝ} (hb : s Set.univ ≤ ENNReal.ofReal S) (hd : NoCharge p s)
    {A : Set (Fin n → ℝ)} (ha : s (Subtype.val ⁻¹' A) = 0) :
    SinkOn Q p S A (s.map Subtype.val) := by
  refine ⟨?_, map_diffuse hT hd, ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
    exact hb
  · rw [(MeasurableEmbedding.subtype_coe hT).map_apply]
    exact measure_mono_null (Set.preimage_mono Set.inter_subset_right) ha

private theorem TData.trunc_bounds (d : TData P Ω p hp hpn ν Λ hν hνΛ)
    (hΩQ : (Ω : Set (Fin n → ℝ)) ⊆ Q) (hP : P = Problem.dirichlet ∨ Q = Ω)
    {w : (Fin n → ℝ) → ℝ} (hw : Set.EqOn w ((Ω : Set (Fin n → ℝ)).indicator d.u)
      (Q : Set (Fin n → ℝ))) :
    TruncBounds Q p w := by
  have he := (lem_trunc P Ω d.hΩb d.hΩc d.hΩL p hp hpn ν Λ hν hνΛ d.a d.ha d.hgrowth
    d.ha0 d.u d.hu d.M₀ d.hT d.m d.hm).1
  have hm := Ω.isOpen.measurableSet
  have hq := ae_restrict_mem (μ := volume) Q.isOpen.measurableSet
  refine ⟨((integrable_indicator_iff hm).mpr d.hu).integrableOn.congr
    (hq.mono fun _ hx => (hw hx).symm), d.M₀ / ν, ?_⟩
  intro j hj
  obtain ⟨v, hv, -⟩ := d.hT j hj
  let G := fun x => WithLp.ofLp ((v : SobolevSpace Ω p).grad x)
  refine ⟨(Ω : Set (Fin n → ℝ)).indicator G,
    jet_congr (extended_jet hP v) ?_ EventuallyEq.rfl, ?_⟩
  · filter_upwards [hq, ae_restrict_of_ae ((ae_restrict_iff' hm).mp hv)] with x hx h
    rw [hw hx]
    by_cases h' : x ∈ (Ω : Set (Fin n → ℝ))
    · rw [Set.indicator_of_mem h', Set.indicator_of_mem h', h h']
    · rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h', trunc, min_eq_left hj.le,
        max_eq_right (neg_nonpos.mpr hj.le)]
  · have H : (fun x => len ((Ω : Set (Fin n → ℝ)).indicator G x) ^ p) =
        (Ω : Set (Fin n → ℝ)).indicator (fun x => ‖(v : SobolevSpace Ω p).grad x‖ ^ p) := by
      funext x
      by_cases h : x ∈ (Ω : Set (Fin n → ℝ))
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, norm_ofLp_eq_len]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, len_zero,
          Real.zero_rpow (by linarith : p ≠ 0)]
    rw [H, setIntegral_indicator hm, Set.inter_eq_self_of_subset_right hΩQ, div_mul_eq_mul_div,
      le_div_iff₀ hν, mul_comm _ ν, mul_comm d.M₀]
    exact he _ hj _ hv

private theorem dirichlet_both (d : TData .dirichlet Ω p hp hpn ν Λ hν hνΛ)
    (ks : ℕ → ℝ) (hks : Tendsto ks atTop atTop)
    (B D : FiniteMeasure ↥(closure (Ω : Set (Fin n → ℝ))))
    (hb : Tendsto (fun j => (d.beta (ks j)).map (Set.inclusion
      (subset_closure (s := (Ω : Set (Fin n → ℝ)))))) atTop (𝓝 B))
    (hd : Tendsto (fun j => (d.neg.beta (ks j)).map (Set.inclusion
      (subset_closure (s := (Ω : Set (Fin n → ℝ)))))) atTop (𝓝 D))
    {wt : (Fin n → ℝ) → ℝ} (hwt : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ))
      (fun x => wt x = d.ut x)) {Γ : ℝ} (hΓ : 1 ≤ Γ) :
    ∃ C : ℝ, Both Q p hp hpn
      (min (volume.real (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) / 2) Γ⁻¹ / 16 ^ n)
      C (2 * d.M₀) ((Ω : Set (Fin n → ℝ)).indicator d.u) wt
      ((B : Measure ↥(closure (Ω : Set (Fin n → ℝ)))).map Subtype.val)
      ((D : Measure ↥(closure (Ω : Set (Fin n → ℝ)))).map Subtype.val) := by
  obtain ⟨C, -, H⟩ := dirichlet_ball_estimate p hp hpn ν Λ hν hνΛ Ω d.hΩb d.hΩc d.hΩL Γ hΓ
  simp only [TData.beta_neg] at hd
  have h := H d.a d.ha d.hgrowth d.ha0 d.u d.hu d.M₀ d.hT d.m d.hm d.ut d.hutm d.hut
    d.G d.hG d.mstar d.hmstar ks hks B D hb hd
  refine ⟨C, ?_⟩
  intro ℓ hℓ
  obtain ⟨ς, fς, hς⟩ := d.levels ℓ hℓ
  obtain ⟨τ, fτ, hτ⟩ := d.neg.levels ℓ hℓ
  obtain ⟨⟨hs, ht⟩, ⟨hs', ht'⟩, ⟨hs'', ht''⟩, he⟩ := d.sinks hℓ hς hτ
  have H' := h ℓ hℓ ς hς τ hτ
  dsimp only at H'
  rw [he] at H'
  have ae (μ : Measure ↥(Problem.dirichlet.carrier Ω)) (hμ : NoCharge p μ) :
      ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂μ, wt (x : Fin n → ℝ) = d.ut (x : Fin n → ℝ) := by
    apply ae_of_isPolar_exception hμ
    exact isPolar_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x.property, hx⟩) hwt
  refine ⟨(d.sink ℓ ς).map Subtype.val, (d.neg.sink ℓ τ).map Subtype.val,
    sink_on_map (carrier_meas _ _) hs hs' ?_, sink_on_map (carrier_meas _ _) ht ht' ?_,
    fun x r hr _ => (H' x r hr).1, fun x r hr _ => (H' x r hr).2⟩
  · refine (measure_congr (μ := d.sink ℓ ς) ?_).trans hs''
    filter_upwards [ae _ hs'] with x hx
    exact (show wt (x : Fin n → ℝ) < ℓ ↔ d.ut (x : Fin n → ℝ) < ℓ from by rw [hx])
  · refine (measure_congr (μ := d.neg.sink ℓ τ) ?_).trans ht''
    filter_upwards [ae _ ht'] with x hx
    exact (show -(ℓ : ℝ) < wt (x : Fin n → ℝ) ↔ -(ℓ : ℝ) < d.ut (x : Fin n → ℝ) from by rw [hx])

private theorem boundary_density (Ω Q : TopologicalSpace.Opens (Fin n → ℝ))
    {Γ r : ℝ} (hr : 0 < r)
    (hball : ∀ x ∈ frontier (Ω : Set (Fin n → ℝ)), ∀ s : ℝ, 0 < s → s < r →
      (euclidBall x s : Set (Fin n → ℝ)) ⊆ Q)
    (hd : ∀ (s : ℝ), 0 < s → s ≤ r → ∀ x ∈ frontier (Ω : Set (Fin n → ℝ)),
      ENNReal.ofReal (Γ⁻¹ * s ^ n) ≤
        volume ((euclidBall x s : Set (Fin n → ℝ)) \ closure (Ω : Set (Fin n → ℝ))))
    (u : (Fin n → ℝ) → ℝ) :
    let c := min (volume.real (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) / 2) Γ⁻¹ / 16 ^ n
    ∀ x ∈ frontier (Ω : Set (Fin n → ℝ)), ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, 0 < s → s < t →
      16 ^ n * c * s ^ n ≤
        volume.real ({y | y ∈ (Q : Set (Fin n → ℝ)) ∧ (Ω : Set (Fin n → ℝ)).indicator u y = 0} ∩
          (euclidBall x s : Set (Fin n → ℝ))) := by
  intro c x hx
  refine ⟨r, hr, fun s hs hsr => ?_⟩
  have hc : 16 ^ n * c ≤ Γ⁻¹ := by
    unfold c
    rw [mul_div_cancel₀ _ (by positivity : (16 : ℝ) ^ n ≠ 0)]
    exact min_le_right _ _
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hs.le _)).trans
    ((ENNReal.ofReal_le_iff_le_toReal (ne_of_lt ((measure_mono Set.inter_subset_right).trans_lt
      (lt_top_iff_ne_top.mpr (volume_euclidBall_ne_top x s))))).mp ((hd s hs hsr.le x hx).trans
        (measure_mono ?_)))
  exact fun y hy => ⟨⟨hball x hx s hs hsr hy.1,
    Set.indicator_of_notMem (fun hy' => hy.2 (subset_closure hy')) _⟩, hy.1⟩

private def PatchConclusion {S : Set (Fin n → ℝ)} (p : ℝ) [Fact (1 ≤ p)]
    (μ ν : Measure ↥S) (U : Set ↥S) : Prop :=
  (∃ N ⊆ U, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧ μ (U \ N) = 0 ∧ ν (U \ N) = 0) ∧
  μ.restrict U ⟂ₘ ν.restrict U

private theorem pull_local {S : Set (Fin n → ℝ)} {μ ν : Measure ↥S}
    {B D : Measure (Fin n → ℝ)} (h : LocalConclusion Q p B D)
    {U : Set ↥S} (hU : MeasurableSet U) (f : ↥S → (Fin n → ℝ))
    (hf : Measurable f) (hQ : Set.MapsTo f U (Q : Set (Fin n → ℝ)))
    (hpol : ∀ N, MeasurableSet N → IsPolar p N → IsPolar p (Subtype.val '' (U ∩ f ⁻¹' N)))
    (hb : ∀ E, MeasurableSet E → B E = 0 → μ (U ∩ f ⁻¹' E) = 0)
    (hd : ∀ E, MeasurableSet E → D E = 0 → ν (U ∩ f ⁻¹' E) = 0) :
    PatchConclusion p μ ν U := by
  obtain ⟨⟨N, hN, hpN, hB, hD⟩, ⟨A, hA, ha, he⟩⟩ := h
  have hm := Q.isOpen.measurableSet
  have hs : U \ (U ∩ f ⁻¹' N) ⊆ U ∩ f ⁻¹' ((Q : Set (Fin n → ℝ)) \ N) :=
    fun _ hx => ⟨hx.1, hQ hx.1, fun h => hx.2 ⟨hx.1, h⟩⟩
  refine ⟨⟨_, Set.inter_subset_left, hU.inter (hf hN), hpol N hN hpN,
    measure_mono_null hs (hb _ (hm.diff hN) hB),
    measure_mono_null hs (hd _ (hm.diff hN) hD)⟩, f ⁻¹' A, hf hA, ?_, ?_⟩
  · rw [Measure.restrict_apply (hf hA)]
    refine measure_mono_null ?_ (hb _ (hm.inter hA) ha)
    exact fun _ hx => ⟨hx.2, hQ hx.2, hx.1⟩
  · rw [Measure.restrict_apply (hf hA).compl]
    refine measure_mono_null ?_ (hd _ (hm.diff hA) he)
    exact fun _ hx => ⟨hx.2, hQ hx.2, hx.1⟩

private theorem flat_pull {S : Set (Fin n → ℝ)} {μ ν : Measure ↥S}
    (h : LocalConclusion Q p (μ.map Subtype.val) (ν.map Subtype.val)) :
    PatchConclusion p μ ν (Subtype.val ⁻¹' (Q : Set (Fin n → ℝ))) := by
  refine pull_local h (Q.isOpen.measurableSet.preimage measurable_subtype_coe) Subtype.val
    measurable_subtype_coe (fun _ hx => hx) (fun _ _ hp =>
      isPolar_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) hp) ?_ ?_ <;>
    intro E hE he <;> rw [Measure.map_apply measurable_subtype_coe hE] at he <;>
    exact measure_mono_null Set.inter_subset_right he

private theorem dirichlet_pull {μ ν : Measure ↥(closure (Ω : Set (Fin n → ℝ)))}
    (hΩQ : closure (Ω : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
    (h : LocalConclusion Q p (μ.map Subtype.val) (ν.map Subtype.val))
    (hm : μ (Subtype.val ⁻¹' frontier (Ω : Set (Fin n → ℝ))) = 0)
    (hn : ν (Subtype.val ⁻¹' frontier (Ω : Set (Fin n → ℝ))) = 0) :
    let i : (Ω : Set (Fin n → ℝ)) ⊆ closure (Ω : Set (Fin n → ℝ)) := subset_closure
    (∃ N : Set ↥(Ω : Set (Fin n → ℝ)), MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
      μ (Set.inclusion i '' N)ᶜ = 0 ∧ ν (Set.inclusion i '' N)ᶜ = 0) ∧ μ ⟂ₘ ν := by
  intro i
  have hl := flat_pull h
  have he : (Subtype.val ⁻¹' (Q : Set (Fin n → ℝ)) : Set ↥(closure (Ω : Set (Fin n → ℝ)))) =
      Set.univ := Set.eq_univ_of_forall fun x => hΩQ x.property
  rw [he] at hl
  obtain ⟨⟨N, -, hN, hpN, hB, hD⟩, hs⟩ := hl
  rw [Measure.restrict_univ, Measure.restrict_univ] at hs
  have hsub : (Set.inclusion i '' (Set.inclusion i ⁻¹' N))ᶜ ⊆
      (Set.univ \ N) ∪ Subtype.val ⁻¹' frontier (Ω : Set (Fin n → ℝ)) := by
    intro x hx
    by_cases h : x ∈ N
    · exact .inr ⟨x.property, fun hi => hx ⟨⟨x, interior_subset hi⟩, h, rfl⟩⟩
    · exact .inl ⟨Set.mem_univ _, h⟩
  exact ⟨⟨_, hN.preimage (measurable_inclusion i), isPolar_mono
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨Set.inclusion i x, hx, rfl⟩) hpN,
    measure_mono_null hsub (measure_union_null hB hm),
    measure_mono_null hsub (measure_union_null hD hn)⟩, hs⟩

/-- `no-excessp#step2`. For Dirichlet data the preliminary
limits are carried by a polar Borel subset of Ω, are mutually singular on the
closure and vanish on the boundary. -/
theorem step2 {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- Assumption (T), with its constant `M₀`
    (u : (Fin n → ℝ) → ℝ) (_hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (M₀ : ℝ)
    (_hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(Problem.dirichlet.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
          M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|))
    -- the measures `m_k`
    (m : ℝ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (_hm : ∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), Problem.dirichlet.IsSmoothTest Ω φ →
      (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k))
    -- `ū̃`
    (ut : (Fin n → ℝ) → ℝ) (_hutm : Measurable ut)
    (_hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    -- `Dū` (lem:trunc, (ts1))
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (_hG : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0)
    -- `m_*` (lem:trunc, (ts2))
    (mstar : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (_hmstar : ∀ k : ℝ, 0 < k →
      (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} =
        mstar.restrict {x | |ut (x : Fin n → ℝ)| < k}) :
    let P := Problem.dirichlet
    let i : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := subset_closure
    let b : ℝ → FiniteMeasure ↥(P.carrier Ω) := fun k =>
      ⟨SignedMeasure.totalVariation ((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)}), inferInstance⟩
    let c : ℝ → FiniteMeasure ↥(P.carrier Ω) := fun k =>
      ⟨SignedMeasure.totalVariation (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}), inferInstance⟩
    ∀ ks : ℕ → ℝ, Tendsto ks atTop atTop →
      ∀ B C : FiniteMeasure ↥(closure (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (b (ks j)).map (Set.inclusion i)) atTop (𝓝 B) →
      Tendsto (fun j => (c (ks j)).map (Set.inclusion i)) atTop (𝓝 C) →
      (∃ N : Set ↥(P.carrier Ω), MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        (B : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) (Set.inclusion i '' N)ᶜ = 0 ∧
        (C : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) (Set.inclusion i '' N)ᶜ = 0) ∧
      (B : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) ⟂ₘ
        (C : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) ∧
      (B : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) (Subtype.val ⁻¹' frontier (Ω : Set (Fin n →
          ℝ))) = 0 ∧
      (C : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) (Subtype.val ⁻¹' frontier (Ω : Set (Fin n →
          ℝ))) = 0 := by
  intro P i b c ks hks B C hb hc
  let d : TData P Ω p hp hpn ν Λ hν hνΛ :=
    ⟨hΩb, _hΩc, hΩL, a, _ha, _hgrowth, _ha0, u, _hu, M₀, _hT, m, _hm, ut, _hutm, _hut,
      G, _hG, mstar, _hmstar⟩
  let Q : TopologicalSpace.Opens (Fin n → ℝ) :=
    ⟨Metric.thickening 1 (Ω : Set (Fin n → ℝ)), Metric.isOpen_thickening⟩
  have hQ : Bornology.IsBounded (Q : Set (Fin n → ℝ)) := hΩb.thickening
  have hsub : closure (Ω : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) :=
    Metric.closure_subset_thickening zero_lt_one _
  have hΩQ := subset_closure.trans hsub
  have hw := d.trunc_bounds hΩQ (.inl rfl) (Set.eqOn_refl _ _)
  obtain ⟨wt, hwt⟩ := local_rep hp hpn hQ hw
  have hrep := zero_extension_representative Ω hΩb hΩL p hp Q hΩQ u ut wt (by
    intro j hj
    obtain ⟨v, hv, -⟩ := _hT j hj
    exact ⟨v, v.property, hv, _hut _ hj _ hv⟩) hwt
  obtain ⟨_, -, -, H⟩ := lem_poincare p hp hpn
  obtain ⟨Γ, r, hΓ, hr, hr', hd⟩ := H Ω hΩb _hΩc hΩL
  have hn : Tendsto (fun j => (d.neg.beta (ks j)).map (Set.inclusion i)) atTop (𝓝 C) := by
    simp only [TData.beta_neg]
    exact hc
  obtain ⟨L, hL⟩ := dirichlet_both (Q := Q) d ks hks B C hb hn hrep hΓ
  obtain ⟨hl, he⟩ := apply_local hQ hw hwt (cstar_pos n hΓ) (by
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)) hL
  have hz := he _ isClosed_frontier.measurableSet (frontier_subset_closure.trans hsub)
    (boundary_density Ω Q hr (by
      intro x hx s _ hs
      exact (euclidBall_subset_ball x s).trans ((Metric.ball_subset_ball
        (hs.le.trans hr')).trans (Metric.ball_subset_thickening (frontier_subset_closure hx) 1
          |>.trans (by exact le_of_eq Metric.thickening_closure))))
      (fun s hs hsr => (hd s hs hsr).1) u)
  rw [Measure.map_apply measurable_subtype_coe isClosed_frontier.measurableSet,
    Measure.map_apply measurable_subtype_coe isClosed_frontier.measurableSet] at hz
  obtain ⟨h1, h2⟩ := dirichlet_pull hsub hl hz.1 hz.2
  exact ⟨h1, h2, hz⟩

end PLaplace.Paper.no_excessp

end
