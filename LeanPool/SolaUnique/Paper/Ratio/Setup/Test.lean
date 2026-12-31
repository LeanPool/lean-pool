/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.UVS
public import LeanPool.SolaUnique.Paper.Prelim.Ramps
public import LeanPool.SolaUnique.Frozen.Definitions
import LeanPool.SolaUnique.Paper.Flux.Super
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
import LeanPool.SolaUnique.Library.Common.ZeroTraceTruncation
import LeanPool.SolaUnique.Library.Sobolev.VectorChain.Extension
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The band-supported Sobolev test (`lem:setup#test`)

Clause (iii) of Lemma `lem:setup`, without its last sentence, from its proof: "Let `N ≥ 1`, let `η`
be a Lipschitz function with compact support in `Q'`, and let
`ℓ : [0,1] → ℝ` and `Θ : ℝ → ℝ` be Lipschitz functions. Then `ψ := η χ_N(S) ℓ(t) Θ(U - V)` belongs
to `W^{1,p}(Q') ∩ L^∞(Q')`, has compact support in `Q'`, and `(eq:Dpsi)` holds."

The clause (iii) of `lem_setup`, word for word, without the identities `(eq:test-UV)` of its last
sentence (`lem:setup#polar-test`), in the setting `IsRatioSetting` (`eq:UVS`). As there:
`ℓ` is a function `ℝ → ℝ` Lipschitz on `[0,1]`; `ℓ'`, `Θ'` are Lean's `deriv`; `χ_N` is
`evenCutoffN N`, `𝟙_{D_N}` the indicator of `ratioBand`, `DS = ξ + ζ`, `Dη = smoothGradient η`;
"`ψ ∈ W^{1,p}(Q')` with `Dψ` given by `(eq:Dpsi)`" is `MemSobolev Q' p ψ Dψ`, and compact support
in `Q'` is `HasCompactSupport ψ ∧ tsupport ψ ⊆ Q'`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace

namespace PLaplace.Paper

private theorem bounded_jet_mul {n : ℕ} {Ω : Opens (Fin n → ℝ)}
    [IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))] {p : ℝ} {hp : 1 ≤ p}
    {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → Fin n → ℝ}
    (hu : MemSobolev Ω p hp u G) (hv : MemSobolev Ω p hp v H)
    (bu : MemLp u ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (bv : MemLp v ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    MemSobolev Ω p hp (fun x => u x * v x) (fun x => u x • H x + v x • G x) ∧
      MemLp (fun x => u x * v x) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  obtain ⟨hb, hval, hgrad⟩ := P1_memLp_mul bu bv hu.2.1 hv.2.1
  have hw := (bounded_mul_locJet hp
    (P4_memSobolevLoc hp hu.1 hu.2.1 hu.2.2)
    (P4_memSobolevLoc hp hv.1 hv.2.1 hv.2.2)
    (fun _ _ hV => bu.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl))
    (fun _ _ hV => bv.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl))).1.2.2
  exact ⟨⟨hval, hgrad, hw⟩, hb⟩

private theorem bounded_jet_comp {n : ℕ} {Ω : Opens (Fin n → ℝ)}
    [IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))] {p : ℝ} {hp : 1 ≤ p}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → Fin n → ℝ} {F : ℝ → ℝ} {L : NNReal}
    (hu : MemSobolev Ω p hp u G) (hF : LipschitzWith L F) {B : ℝ}
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |u x| ≤ B) :
    MemSobolev Ω p hp (F ∘ u) (fun x => deriv F (u x) • G x) ∧
      MemLp (F ∘ u) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hb : MemLp (F ∘ u) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine MemLp.of_bound (hF.continuous.comp_aestronglyMeasurable hu.1.aestronglyMeasurable)
      (|F 0| + (L : ℝ) * B) ?_
    filter_upwards [hB] with x hx
    have hdist := hF.dist_le_mul (u x) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hdist
    rw [Function.comp_apply, Real.norm_eq_abs]
    calc
      |F (u x)| ≤ |F (u x) - F 0| + |F 0| := by
        simpa only [sub_add_cancel] using abs_add_le (F (u x) - F 0) (F 0)
      _ ≤ |F 0| + (L : ℝ) * B := by
        linarith [mul_le_mul_of_nonneg_left hx L.coe_nonneg]
  exact ⟨lipschitz_comp_jet hp hu hF (hb.mono_exponent le_top), hb⟩

private theorem upper_cap_jet {n : ℕ} {Q Ω : Opens (Fin n → ℝ)} {p : ℝ} (hp : 1 ≤ p)
    (hΩc : IsCompact (closure (Ω : Set (Fin n → ℝ)))) (hΩQ : closure (Ω : Set (Fin n → ℝ)) ⊆ Q)
    {v : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → Fin n → ℝ} (hv : MemSobolevLoc Q 1 le_rfl v H)
    (c M : ℝ) (hM : 1 ≤ M)
    (hlower : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 1 ≤ v x + c)
    (henergy : ∀ (k : ℝ), 0 < k → IntegrableOn
      (fun x => len (if |v x| < k then H x else 0) ^ p) (Ω : Set (Fin n → ℝ))) :
    ∃ G : (Fin n → ℝ) → Fin n → ℝ,
      MemSobolev Ω p hp (fun x => min (v x + c) M) G ∧
      MemLp (fun x => min (v x + c) M) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), v x + c < M → G x = H x) := by
  -- Start with a symmetric truncation at a height that leaves the lower bound intact.
  let k := M + |c| + 1
  have hk : 0 < k := by dsimp [k]; linarith [abs_nonneg c]
  let w := fun x => trunc k hk (v x)
  let W := fun x => if |v x| < k then H x else 0
  let F := fun t : ℝ => min (t + c) M
  have hτ : MemSobolevLoc Q 1 le_rfl w W := trunc_locJet le_rfl k hk hv
  have hm := hτ.1 Ω hΩc hΩQ
  have hmG := (hτ.2.1 Ω hΩc hΩQ).aestronglyMeasurable
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    P4_isFiniteMeasure_restrict hΩc
  have hwB : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |w x| ≤ k :=
    Eventually.of_forall fun x => abs_trunc_le_height k hk (v x)
  have hw : MemSobolev Ω p hp w W := by
    refine ⟨MemLp.of_bound hm.aestronglyMeasurable k (by simpa only [Real.norm_eq_abs] using hwB),
      ?_, (P1_locJet_restrict hτ (subset_closure.trans hΩQ)).2.2⟩
    have hi : Integrable (fun x => ‖W x‖ ^ p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (henergy k hk).mono' (hmG.norm.aemeasurable.pow_const _).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_len _) (zero_le_one.trans hp))
    exact (integrable_norm_rpow_iff hmG (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne'
      ENNReal.ofReal_ne_top).1 (by simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hp)]
          using hi)
  have hF : LipschitzWith 1 F := by
    apply LipschitzWith.min_const
    refine lipschitzWith_iff_dist_le_mul.2 fun x y => ?_
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [add_sub_add_right_eq_sub]
  obtain ⟨hj, hb⟩ := bounded_jet_comp hw hF hwB
  have hvalue : F ∘ w =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => min (v x + c) M := by
    filter_upwards [hlower] with x hx
    have hbottom : -k < v x := by dsimp [k]; linarith [le_abs_self c]
    change min (max (-k) (min (v x) k) + c) M = min (v x + c) M
    rw [max_eq_right (le_min hbottom.le (by linarith))]
    by_cases h : v x ≤ k
    · rw [min_eq_left h]
    · have htop : M ≤ k + c := by dsimp [k]; linarith [neg_abs_le c]
      rw [min_eq_right (le_of_not_ge h), min_eq_right htop,
        min_eq_right (htop.trans (by linarith))]
  let G := fun x => deriv F (w x) • W x
  refine ⟨G, ⟨hj.1.ae_eq hvalue, hj.2.1,
    hasWeakGradient_congr_ae hj.2.2 hvalue EventuallyEq.rfl⟩, hb.ae_eq hvalue, ?_⟩
  filter_upwards [hlower] with x hlow htop
  have hsmall : |v x| < k := by
    apply abs_lt.mpr
    dsimp [k]
    constructor <;> linarith [le_abs_self c, neg_abs_le c]
  have hwx : w x = v x := P4_trunc_eq hsmall
  have hderiv : deriv F (v x) = 1 := by
    refine ((hasDerivAt_id' (v x)).add_const c |>.congr_of_eventuallyEq ?_).deriv
    have hmem : v x ∈ Iio (M - c) := by simp only [mem_Iio]; linarith
    filter_upwards [Iio_mem_nhds hmem] with t ht
    exact min_eq_left (by linarith [mem_Iio.1 ht])
  simp only [G, hwx, hderiv, W, ite_eq_left hsmall, one_smul]

private theorem ratio_cutoff_lipschitz (N : ℝ) (hN : 0 < N) :
    ∃ L : NNReal, LipschitzWith L (evenCutoffN N hN) := by
  let L : NNReal := ⟨N⁻¹, inv_nonneg.2 hN.le⟩
  have ha : LipschitzWith L (fun t : ℝ => (t - N) / N) := by
    refine lipschitzWith_iff_dist_le_mul.2 fun x y => ?_
    change |(x - N) / N - (y - N) / N| ≤ N⁻¹ * |x - y|
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hN, div_eq_inv_mul]
  have hR : LipschitzWith L (ramp N N hN) := by
    have h : (fun t : ℝ => min 1 (max ((t - N) / N) 0)) = ramp N N hN := by
      funext t
      change min 1 (max ((t - N) / N) 0) = min 1 (max (t - N) 0 / N)
      conv_lhs => rw [← zero_div N, max_div_div_right hN.le]
    rw [← h]
    exact (ha.max_const 0).const_min 1
  have hneg : LipschitzWith 1 (fun t : ℝ => -t) := isometry_neg.lipschitzWith
  have hconst : LipschitzWith 0 (fun _ : ℝ => (1 : ℝ)) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp
  exact ⟨(0 + L) + L * 1, (hconst.sub hR).sub (hR.comp hneg)⟩

private theorem cutoff_deriv_of_lt (N : ℝ) (hN : 0 < N) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs : s < N) : deriv (evenCutoffN N hN) s = 0 := by
  refine ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioo_mem_nhds (show -N < s by linarith) hs] with t ht
  exact (evenCutoff_spec N N hN hN).2.1 t (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)

private theorem cutoff_deriv_of_gt (N : ℝ) (hN : 0 < N) {s : ℝ} (hs : 2 * N < s) :
    deriv (evenCutoffN N hN) s = 0 := by
  refine ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact (evenCutoff_spec N N hN hN).2.2.1 t (by linarith [mem_Ioi.1 ht, le_abs_self t])

private theorem capped_reciprocal :
    ∃ (F : ℝ → ℝ) (L : NNReal), LipschitzWith L F ∧
      ∀ s : ℝ, 1 < s → F s = s⁻¹ ∧ deriv F s = -(s ^ 2)⁻¹ := by
  have h : LipschitzOnWith 1 (fun s : ℝ => s⁻¹) (Ici 1) := by
    refine lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy => ?_
    change 1 ≤ x at hx
    change 1 ≤ y at hy
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [inv_sub_inv (by linarith : x ≠ 0) (by linarith : y ≠ 0), abs_div, abs_sub_comm y x,
      abs_of_nonneg (show 0 ≤ x * y by positivity)]
    exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy)
  obtain ⟨F, hF, heq⟩ := exists_lipschitz_extension_real h
  refine ⟨F, 1, hF, fun s hs => ⟨(heq hs.le).symm, ?_⟩⟩
  exact ((hasDerivAt_inv (show s ≠ 0 by linarith)).congr_of_eventuallyEq
    (eventuallyEq_of_mem (Ioi_mem_nhds hs) fun _ hx => (heq (le_of_lt (mem_Ioi.1 hx))).symm)).deriv

private theorem bounded_pair_quotient {n : ℕ} {Q' : Opens (Fin n → ℝ)}
    [IsFiniteMeasure (volume.restrict (Q' : Set (Fin n → ℝ)))] {p : ℝ} {hp1 : 1 ≤ p}
    {a d : (Fin n → ℝ) → ℝ} {A B : (Fin n → ℝ) → Fin n → ℝ}
    (ha : MemSobolev Q' p hp1 a A) (haTop : MemLp a ⊤ (volume.restrict (Q' : Set (Fin n → ℝ))))
    (hsum : MemSobolev Q' p hp1 (fun x => a x + d x) (fun x => A x + B x)) {N : ℝ}
    (hsum_bound : ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)), |a x + d x| ≤ 4 * N)
    (hcaps : ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)),
      a x ∈ Icc 1 (2 * N) ∧ d x ∈ Icc 1 (2 * N)) :
    let tₙ := fun x => a x / (a x + d x)
    MemSobolev Q' p hp1 tₙ (fun x => (a x + d x)⁻¹ • ((1 - tₙ x) • A x - tₙ x • B x)) ∧
      ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)), tₙ x ∈ Ioo (0 : ℝ) 1 := by
  let μ := volume.restrict (Q' : Set (Fin n → ℝ))
  let Sₙ := fun x => a x + d x
  let DSₙ := fun x => A x + B x
  let tₙ := fun x => a x / Sₙ x
  let Dtₙ := fun x => (Sₙ x)⁻¹ • ((1 - tₙ x) • A x - tₙ x • B x)
  obtain ⟨R, LR, hR, hR_eq⟩ := capped_reciprocal
  obtain ⟨hInv, hInvTop⟩ := bounded_jet_comp hsum hR hsum_bound
  obtain ⟨hprod, _⟩ := bounded_jet_mul ha hInv haTop hInvTop
  have heqt : ∀ᵐ x ∂μ, a x * R (Sₙ x) = tₙ x ∧
      a x • (deriv R (Sₙ x) • DSₙ x) + R (Sₙ x) • A x = Dtₙ x := by
    filter_upwards [hcaps] with x hx
    have hS : 1 < Sₙ x := by dsimp [Sₙ]; linarith [hx.1.1, hx.2.1]
    have hne : Sₙ x ≠ 0 := by linarith
    obtain ⟨hRv, hRd⟩ := hR_eq (Sₙ x) hS
    refine ⟨by dsimp only [tₙ]; rw [hRv, div_eq_mul_inv], ?_⟩
    rw [hRv, hRd]
    ext j
    simp only [Dtₙ, DSₙ, tₙ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have ht : MemSobolev Q' p hp1 tₙ Dtₙ :=
    ⟨hprod.1.ae_eq (heqt.mono fun _ hx => hx.1), hprod.2.1.ae_eq (heqt.mono fun _ hx => hx.2),
      hasWeakGradient_congr_ae hprod.2.2 (heqt.mono fun _ hx => hx.1)
        (heqt.mono fun _ hx => hx.2)⟩
  have ht_range : ∀ᵐ x ∂μ, tₙ x ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [hcaps] with x hx
    have hS : 0 < Sₙ x := by dsimp [Sₙ]; linarith [hx.1.1, hx.2.1]
    exact ⟨div_pos (by linarith [hx.1.1]) hS,
      (div_lt_one hS).2 (by dsimp [Sₙ]; linarith [hx.2.1])⟩
  exact ⟨ht, ht_range⟩

private theorem cap_sum_high {u v N : ℝ} (hN : 1 ≤ N) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hbad : ¬ (u < 2 * N ∧ v < 2 * N)) :
    2 * N < u + v ∧ 2 * N < min u (2 * N) + min v (2 * N) := by
  have hu₁ : 1 ≤ min u (2 * N) := le_min hu (by linarith)
  have hv₁ : 1 ≤ min v (2 * N) := le_min hv (by linarith)
  rcases not_and_or.1 hbad with h | h
  · have hU := le_of_not_gt h
    have hu' : min u (2 * N) = 2 * N := min_eq_right hU
    exact ⟨by linarith, by linarith⟩
  · have hV := le_of_not_gt h
    have hv' : min v (2 * N) = 2 * N := min_eq_right hV
    exact ⟨by linarith, by linarith⟩

/-- The derivative of the cutoff is `-1 / N` inside the band `N < s < 2N` and `0` off its closure.
The value at the corners `N` and `2N` does not matter if the vector `D` vanishes there. -/
private theorem cutoff_deriv_smul {n : ℕ} {N : ℝ} (hN0 : 0 < N) {s : ℝ} (hs : 0 < s)
    {D : Fin n → ℝ} (hkn : s ∈ ({N, 2 * N} : Set ℝ) → D = 0) :
    deriv (evenCutoffN N hN0) s • D = (if N < s ∧ s < 2 * N then -(1 / N) else 0) • D := by
  by_cases hband : N < s ∧ s < 2 * N
  · have hdχ : deriv (evenCutoffN N hN0) s = -(1 / N) :=
      ((evenCutoff_spec N N hN0 hN0).2.2.2.1 s hband.1 (by linarith [hband.2])).deriv
    rw [ite_eq_left hband, hdχ]
  · rw [ite_eq_right hband, zero_smul]
    rcases lt_trichotomy s N with hlt | he | hgt
    · rw [cutoff_deriv_of_lt N hN0 (by linarith) hlt, zero_smul]
    · rw [hkn (by simp [he]), smul_zero]
    · have hge : 2 * N ≤ s := le_of_not_gt fun hlt => hband ⟨hgt, hlt⟩
      rcases hge.eq_or_lt with he | hgt'
      · rw [hkn (by simp [← he]), smul_zero]
      · rw [cutoff_deriv_of_gt N hN0 hgt', zero_smul]

/-- `lem:setup#test`: in the setting `eq:UVS`, the test
`ψ = η χ_N(S) ℓ(t) Θ(U - V)` lies in `W^{1,p}(Q') ∩ L^∞(Q')`, has compact support in `Q'`, and its
gradient is `(eq:Dpsi)`. -/
theorem lem_setup.test {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ)
    (hI : 2 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ)
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ (N : ℝ) (hN : 1 ≤ N) (η : (Fin n → ℝ) → ℝ), (∃ K : NNReal, LipschitzWith K η) →
      HasCompactSupport η → tsupport η ⊆ (Q' : Set (Fin n → ℝ)) →
      ∀ ℓ : ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K ℓ (Set.Icc 0 1)) →
      ∀ Θ : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K Θ) →
        let χ : ℝ → ℝ := evenCutoffN N (zero_lt_one.trans_le hN)
        let ψ : (Fin n → ℝ) → ℝ := fun x =>
          η x * χ (ratioS v₁ v₂ cStar x) * ℓ (ratioT v₁ v₂ cStar x) *
            Θ (ratioU v₁ cStar x - ratioV v₂ cStar x)
        let Dψ : (Fin n → ℝ) → (Fin n → ℝ) := fun x =>
          (χ (ratioS v₁ v₂ cStar x) * ℓ (ratioT v₁ v₂ cStar x) *
              Θ (ratioU v₁ cStar x - ratioV v₂ cStar x)) • WithLp.ofLp (smoothGradient η x) -
            ((1 / N) * (ratioBand Q' v₁ v₂ cStar N hN).indicator (fun _ => (1 : ℝ)) x * η x *
              ℓ (ratioT v₁ v₂ cStar x) * Θ (ratioU v₁ cStar x - ratioV v₂ cStar x)) •
              (ratioXi H₁ x + ratioZeta H₂ x) +
            (η x * χ (ratioS v₁ v₂ cStar x)) •
              ((deriv ℓ (ratioT v₁ v₂ cStar x) * Θ (ratioU v₁ cStar x - ratioV v₂ cStar x)) •
                  ((ratioS v₁ v₂ cStar x)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ x) +
                (ℓ (ratioT v₁ v₂ cStar x) * deriv Θ (ratioU v₁ cStar x - ratioV v₂ cStar x)) •
                  (ratioXi H₁ x - ratioZeta H₂ x))
        MemSobolev Q' p (by linarith) ψ Dψ ∧
        MemLp ψ ⊤ (volume.restrict (Q' : Set (Fin n → ℝ))) ∧
        HasCompactSupport ψ ∧ tsupport ψ ⊆ (Q' : Set (Fin n → ℝ)) := by
  dsimp only
  intro N hN η ⟨Lη, hη⟩ hηc hηQ ℓ ⟨Lℓ, hℓ⟩ Θ ⟨LΘ, hΘ⟩
  let μ := volume.restrict (Q' : Set (Fin n → ℝ))
  let _ : IsFiniteMeasure μ := P4_isFiniteMeasure_restrict hset.compact_closure
  have hp1 : 1 ≤ p := by linarith
  have hN0 : 0 < N := by linarith
  have hs : 1 < sStar n p hp hpn := by linarith [(sStar_spec n p hp hpn).1]
  let U := ratioU v₁ cStar
  let V := ratioV v₂ cStar
  let S := ratioS v₁ v₂ cStar
  let t := ratioT v₁ v₂ cStar
  let a := fun x => min (U x) (2 * N)
  let d := fun x => min (V x) (2 * N)
  let Sₙ := fun x => a x + d x
  let tₙ := fun x => a x / Sₙ x
  let δₙ := fun x => a x - d x
  let χ := evenCutoffN N hN0
  let Dη := fun x => WithLp.ofLp (smoothGradient η x)
  obtain ⟨_, _, _, _, ⟨m, hm⟩, _⟩ := hset.localFlux
  obtain ⟨_, _, hv₁, _⟩ := hset.limit₁
  obtain ⟨_, _, hv₂, _⟩ := hset.limit₂
  have henergy (i : Fin I) (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → Fin n → ℝ)
      (hv : IsLocalFluxLimit Q p hp hpn (vSeq i) v H) (hV : MemSobolevLoc Q 1 le_rfl v H)
      (k : ℝ) (hk : 0 < k) :
      IntegrableOn (fun x => len (if |v x| < k then H x else 0) ^ p) (Q' : Set (Fin n → ℝ)) := by
    obtain ⟨C, _, hC⟩ := (lem_super Q p hp hpn b I (by omega) mSeq vSeq hset.localFlux hset.nonneg
      m hm i v H hv).2.1 (closure (Q' : Set (Fin n → ℝ))) hset.compact_closure hset.closure_subset
    exact (hC k hk _ (trunc_locJet le_rfl k hk hV)).1.mono_set subset_closure
  obtain ⟨A, ha, haTop, hA⟩ := upper_cap_jet hp1 hset.compact_closure hset.closure_subset
    (hv₁ 1 le_rfl hs).1 cStar (2 * N) (by linarith) (hset.ae_bounds.mono fun _ h => h.1)
    (henergy ⟨0, by omega⟩ v₁ H₁ hset.limit₁ (hv₁ 1 le_rfl hs).1)
  obtain ⟨B, hd, hdTop, hB⟩ := upper_cap_jet hp1 hset.compact_closure hset.closure_subset
    (hv₂ 1 le_rfl hs).1 cStar (2 * N) (by linarith) (hset.ae_bounds.mono fun _ h => h.2.1)
    (henergy ⟨1, by omega⟩ v₂ H₂ hset.limit₂ (hv₂ 1 le_rfl hs).1)
  change MemSobolev Q' p hp1 a A at ha
  change MemSobolev Q' p hp1 d B at hd
  let DSₙ := fun x => A x + B x
  let Dδₙ := fun x => A x - B x
  have hal := P4_memSobolevLoc hp1 ha.1 ha.2.1 ha.2.2
  have hdl := P4_memSobolevLoc hp1 hd.1 hd.2.1 hd.2.2
  have hsum : MemSobolev Q' p hp1 Sₙ DSₙ :=
    ⟨ha.1.add hd.1, ha.2.1.add hd.2.1, by
      simpa only [one_mul, one_smul] using (P1_lincomb_locJet hal hdl 1 1).2.2⟩
  have hdiff : MemSobolev Q' p hp1 δₙ Dδₙ :=
    ⟨ha.1.sub hd.1, ha.2.1.sub hd.2.1, (memSobolevLoc_sub hp1 hal hdl).2.2⟩
  have hcaps : ∀ᵐ x ∂μ, a x ∈ Icc 1 (2 * N) ∧ d x ∈ Icc 1 (2 * N) := by
    filter_upwards [hset.ae_bounds] with x hx
    exact ⟨⟨le_min hx.1 (by linarith), min_le_right _ _⟩,
      ⟨le_min hx.2.1 (by linarith), min_le_right _ _⟩⟩
  have hsum_bound : ∀ᵐ x ∂μ, |Sₙ x| ≤ 4 * N := by
    filter_upwards [hcaps] with x hx
    change |a x + d x| ≤ 4 * N
    exact abs_le.2 ⟨by linarith [hx.1.1, hx.2.1], by linarith [hx.1.2, hx.2.2]⟩
  let Dtₙ := fun x => (Sₙ x)⁻¹ • ((1 - tₙ x) • A x - tₙ x • B x)
  obtain ⟨ht, ht_range⟩ := bounded_pair_quotient ha haTop hsum hsum_bound hcaps
  obtain ⟨ℓe, hℓe, hℓeq⟩ := exists_lipschitz_extension_real hℓ
  have ht_bound : ∀ᵐ x ∂μ, |tₙ x| ≤ 1 := ht_range.mono fun _ hx =>
    abs_le.2 ⟨by linarith [hx.1], hx.2.le⟩
  have hδ_bound : ∀ᵐ x ∂μ, |δₙ x| ≤ 2 * N := by
    filter_upwards [hcaps] with x hx
    change |a x - d x| ≤ 2 * N
    exact abs_le.2 ⟨by linarith [hx.1.1, hx.2.2], by linarith [hx.1.2, hx.2.1]⟩
  obtain ⟨Lχ, hχ⟩ := ratio_cutoff_lipschitz N hN0
  obtain ⟨hχjet, hχTop⟩ := bounded_jet_comp hsum hχ hsum_bound
  obtain ⟨hℓjet, hℓTop⟩ := bounded_jet_comp ht hℓe ht_bound
  obtain ⟨hΘjet, hΘTop⟩ := bounded_jet_comp hdiff hΘ hδ_bound
  obtain ⟨hℓΘ, hℓΘTop⟩ := bounded_jet_mul hℓjet hΘjet hℓTop hΘTop
  obtain ⟨hχℓΘ, hχℓΘTop⟩ := bounded_jet_mul hχjet hℓΘ hχTop hℓΘTop
  have hDη : (fun x i => lineDeriv ℝ η x (Pi.single i 1)) =ᵐ[μ] Dη := by
    filter_upwards [ae_mono (Measure.restrict_le_self (s := (Q' : Set (Fin n → ℝ))))
      (hη.ae_differentiableAt (μ := volume))] with x hx
    exact funext fun i => hx.lineDeriv_eq_fderiv
  obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hηc
  have hηTop : MemLp η ⊤ μ :=
    MemLp.of_bound hη.continuous.aestronglyMeasurable Cη (Eventually.of_forall hCη)
  have hηjet : MemSobolev Q' p hp1 η Dη :=
    ⟨hηTop.mono_exponent le_top, (memLp_lipschitzGrad hη (ENNReal.ofReal p)).ae_eq hDη,
      hasWeakGradient_congr_ae (hasWeakGradient_of_lipschitz hη) EventuallyEq.rfl hDη⟩
  obtain ⟨hψₙ, hψₙTop⟩ := bounded_jet_mul hηjet hχℓΘ hηTop hχℓΘTop
  let ψ := fun x => η x * χ (S x) * ℓ (t x) * Θ (U x - V x)
  let ψₙ := fun x => η x * (χ (Sₙ x) * (ℓ (tₙ x) * Θ (δₙ x)))
  let ψext := fun x => η x * (χ (Sₙ x) * (ℓe (tₙ x) * Θ (δₙ x)))
  let Dψₙ := fun x =>
    η x • (χ (Sₙ x) • (ℓe (tₙ x) • (deriv Θ (δₙ x) • Dδₙ x) +
        Θ (δₙ x) • (deriv ℓe (tₙ x) • Dtₙ x)) +
      (ℓe (tₙ x) * Θ (δₙ x)) • (deriv χ (Sₙ x) • DSₙ x)) +
      (χ (Sₙ x) * (ℓe (tₙ x) * Θ (δₙ x))) • Dη x
  let Dψ := fun x =>
    (χ (S x) * ℓ (t x) * Θ (U x - V x)) • Dη x -
      ((1 / N) * (ratioBand Q' v₁ v₂ cStar N hN).indicator (fun _ => (1 : ℝ)) x *
        η x * ℓ (t x) * Θ (U x - V x)) • (H₁ x + H₂ x) +
      (η x * χ (S x)) •
        ((deriv ℓ (t x) * Θ (U x - V x)) • ((S x)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ x) +
          (ℓ (t x) * deriv Θ (U x - V x)) • (H₁ x - H₂ x))
  change MemSobolev Q' p hp1 ψext Dψₙ at hψₙ
  have hext : ψext =ᵐ[μ] ψₙ := by
    filter_upwards [ht_range] with x hx
    dsimp only [ψext, ψₙ]
    rw [← hℓeq ⟨hx.1.le, hx.2.le⟩]
  have hhigh (x : Fin n → ℝ) (hu : 1 ≤ U x) (hv : 1 ≤ V x)
      (hbad : ¬ (U x < 2 * N ∧ V x < 2 * N)) : 2 * N < S x ∧ 2 * N < Sₙ x :=
    cap_sum_high hN hu hv hbad
  have hχzero (s : ℝ) (hs : 2 * N ≤ s) : χ s = 0 :=
    (evenCutoff_spec N N hN0 hN0).2.2.1 s (by linarith [le_abs_self s])
  have heqψ : ψₙ =ᵐ[μ] ψ := by
    filter_upwards [hset.ae_bounds] with x hx
    by_cases h : U x < 2 * N ∧ V x < 2 * N
    · have ha' : a x = U x := min_eq_left h.1.le
      have hd' : d x = V x := min_eq_left h.2.le
      have hS' : Sₙ x = S x := by change a x + d x = U x + V x; rw [ha', hd']
      have ht'₁ : tₙ x = t x := by dsimp only [tₙ]; rw [hS', ha']; rfl
      have hδ' : δₙ x = U x - V x := by dsimp only [δₙ]; rw [ha', hd']
      dsimp only [ψₙ, ψ]
      rw [hS', hδ', ht'₁]
      ring
    · obtain ⟨hS', hSₙ'⟩ := hhigh x hx.1 hx.2.1 h
      simp only [ψ, ψₙ, hχzero _ hS'.le, hχzero _ hSₙ'.le, mul_zero, zero_mul]
  -- The gradient of the sum vanishes at both corner levels of the cutoff.
  have hknots : ∀ᵐ x ∂μ, Sₙ x ∈ ({N, 2 * N} : Set ℝ) → DSₙ x = 0 :=
    grad_zero_on_null_preimage hp1 (P4_memSobolevLoc hp1 hsum.1 hsum.2.1 hsum.2.2)
      (((Set.finite_singleton (2 * N)).insert N).countable.measure_zero volume)
  have hgrad_eq : Dψₙ =ᵐ[μ] Dψ := by
    filter_upwards [hset.ae_bounds, ht_range, hA, hB, hknots,
      ae_restrict_mem Q'.isOpen.measurableSet] with x hx ht' hAx hBx hkn hxQ
    by_cases h : U x < 2 * N ∧ V x < 2 * N
    · have ha' : a x = U x := min_eq_left h.1.le
      have hd' : d x = V x := min_eq_left h.2.le
      have hS' : Sₙ x = S x := by change a x + d x = U x + V x; rw [ha', hd']
      have ht'₁ : tₙ x = t x := by dsimp only [tₙ]; rw [hS', ha']; rfl
      have hδ' : δₙ x = U x - V x := by dsimp only [δₙ]; rw [ha', hd']
      have hℓval : ℓe (tₙ x) = ℓ (t x) := (hℓeq ⟨ht'.1.le, ht'.2.le⟩).symm.trans (congrArg ℓ ht'₁)
      have hℓder : deriv ℓe (tₙ x) = deriv ℓ (t x) := by
        rw [← ht'₁]
        exact (eventuallyEq_of_mem (Ioo_mem_nhds ht'.1 ht'.2)
          (fun s hs => (hℓeq ⟨hs.1.le, hs.2.le⟩).symm)).deriv_eq
      have hDS : DSₙ x = H₁ x + H₂ x := by
        change A x + B x = _
        rw [hAx h.1, hBx h.2]
      have hDδ : Dδₙ x = H₁ x - H₂ x := by
        change A x - B x = _
        rw [hAx h.1, hBx h.2]
      have hDt : Dtₙ x = (S x)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ x := by
        simp only [Dtₙ, hS', ht'₁, hAx h.1, hBx h.2, ratioZ, ratioXi, ratioZeta, t]
      have hDχ : deriv χ (Sₙ x) • DSₙ x =
          (-(1 / N) * (ratioBand Q' v₁ v₂ cStar N hN).indicator (fun _ => (1 : ℝ)) x) •
            (H₁ x + H₂ x) := by
        rw [cutoff_deriv_smul hN0 (by rw [hS']; linarith [hx.2.2.1]) hkn, hS', hDS]
        by_cases hband : N < S x ∧ S x < 2 * N
        · have hb : x ∈ ratioBand Q' v₁ v₂ cStar N hN := ⟨hxQ, hband⟩
          rw [ite_eq_left hband, indicator_of_mem hb, mul_one]
        · have hb : x ∉ ratioBand Q' v₁ v₂ cStar N hN := fun hm => hband hm.2
          rw [ite_eq_right hband, indicator_of_notMem hb, mul_zero]
      dsimp only [Dψₙ, Dψ]
      rw [hDχ, hℓval, hℓder, hDδ, hDt, hS', hδ']
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · obtain ⟨hS', hSₙ'⟩ := hhigh x hx.1 hx.2.1 h
      have hb : x ∉ ratioBand Q' v₁ v₂ cStar N hN := fun hmem => not_lt_of_ge hS'.le hmem.2.2
      have hDχ : deriv χ (Sₙ x) = 0 := cutoff_deriv_of_gt N hN0 hSₙ'
      simp only [Dψₙ, Dψ, hχzero _ hS'.le, hχzero _ hSₙ'.le, hDχ, indicator_of_notMem hb,
        mul_zero, zero_mul, zero_smul, smul_zero, add_zero, sub_zero]
  have hsupport : Function.support ψ ⊆ Function.support η := by
    intro x hx
    contrapose hx
    simp [ψ, Function.notMem_support.mp hx]
  have hvalue := hext.trans heqψ
  exact ⟨⟨hψₙ.1.ae_eq hvalue, hψₙ.2.1.ae_eq hgrad_eq,
    hasWeakGradient_congr_ae hψₙ.2.2 hvalue hgrad_eq⟩, hψₙTop.ae_eq hvalue,
      hηc.mono hsupport, (closure_mono hsupport).trans hηQ⟩

end PLaplace.Paper

end
