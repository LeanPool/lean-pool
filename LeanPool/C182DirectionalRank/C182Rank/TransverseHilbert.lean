/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.TransversePackets

/-! The actual finite-dimensional subspace of spatial L², not merely a
pointwise-independent family. Every vector has a certified compact-frequency
synthesis, and leakage is bounded by its actual global L² norm. -/

@[expose] public section
noncomputable section
namespace C182Rank
open MeasureTheory Set FourierTransform
open scoped FourierTransform ENNReal Real
/-- Complex square-integrable functions in the transverse coordinate. -/
abbrev TransverseL2 := Lp ℂ 2 (volume : Measure ℝ)

theorem transverse_packet_memLp {a : ℝ} (ha : 0 < a) (M : ℕ) {J : ℕ} (c : Fin J → ℂ) :
    MemLp (transversePacket a M c) 2 := by
  have h := inverse_memLp_of_L1_L2 (transverseAmplitude_L1 a M c) (transverseAmplitude_L2 a M c)
  have he : (𝓕⁻ (transverseAmplitude a M c) : ℝ → ℂ) = transversePacket a M c :=
    funext (transverseAmplitude_inverse ha M c)
  rw [← he]
  exact h

/-- The linear map from coefficients to the transverse packet in L². -/
def transversePacketLp {a : ℝ} (ha : 0 < a) (M J : ℕ) : (Fin J → ℂ) →ₗ[ℂ] TransverseL2 where
  toFun c := (transverse_packet_memLp ha M c).toLp _
  map_add' c d := by
    apply Lp.ext
    filter_upwards [(transverse_packet_memLp ha M (c+d)).coeFn_toLp,
      (transverse_packet_memLp ha M c).coeFn_toLp,(transverse_packet_memLp ha M d).coeFn_toLp,
      Lp.coeFn_add ((transverse_packet_memLp ha M c).toLp _) ((transverse_packet_memLp ha M
          d).toLp _)] with y hy hc hd hadd
    rw [hy,hadd]
    simp only [Pi.add_apply,hc,hd]
    exact congrFun ((transversePacketLinear a M J).map_add c d) y
  map_smul' r c := by
    apply Lp.ext
    filter_upwards [(transverse_packet_memLp ha M (r • c)).coeFn_toLp,
      (transverse_packet_memLp ha M c).coeFn_toLp,
      Lp.coeFn_smul r ((transverse_packet_memLp ha M c).toLp _)] with y hy hc hsmul
    rw [RingHom.id_apply,hy,hsmul]
    simp only [Pi.smul_apply,hc]
    exact congrFun ((transversePacketLinear a M J).map_smul r c) y

theorem transverse_packet_lp_injective {a : ℝ} (ha : 0 < a) (M J : ℕ) :
    Function.Injective (transversePacketLp ha M J) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  have hC := transverse_core_coercive ha M c
  have hLp : ∀ᵐ y ∂(volume : Measure ℝ), transversePacketLp ha M J c y = 0 :=
    Lp.eq_zero_iff_ae_eq_zero.mp hc
  have hrep : (transversePacketLp ha M J c : ℝ → ℂ) =ᵐ[volume] transversePacket a M c :=
    (transverse_packet_memLp ha M c).coeFn_toLp
  have he : transverseEnergy (transversePacket a M c) (transverseCore a) = 0 := by
    unfold transverseEnergy
    rw [← integral_zero ℝ ℝ (μ := volume.restrict (transverseCore a))]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_of_ae hLp), (ae_restrict_of_ae hrep)] with y hy hz
    rw [← hz,hy,norm_zero]
    norm_num
  rw [he] at hC
  have hQ := nonpos_of_mul_nonpos_right hC (by positivity : 0 < (1/2:ℝ)^(2*(M+1)) * (1/(4*a)))
  ext j
  have hj := Finset.single_le_sum (f := fun j => ‖c j‖^2) (fun j _ => sq_nonneg ‖c
      j‖) (Finset.mem_univ j)
  have : ‖c j‖^2 = 0 := le_antisymm (hj.trans hQ) (sq_nonneg _)
  exact norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using this))

/-- The subspace of L² consisting of transverse packets from the coefficient map. -/
def transverseSpan {a : ℝ} (ha : 0 < a) (M J : ℕ) : Submodule ℂ TransverseL2 :=
  LinearMap.range (transversePacketLp ha M J)

instance transverse_span_finiteDimensional {a : ℝ} (ha : 0 < a) (M J : ℕ) :
    FiniteDimensional ℂ (transverseSpan ha M J) :=
  LinearMap.finiteDimensional_range (transversePacketLp ha M J)

theorem transverse_span_finrank {a : ℝ} (ha : 0 < a) (M J : ℕ) :
    Module.finrank ℂ (transverseSpan ha M J) = J := by
  let e : (Fin J → ℂ) ≃ₗ[ℂ] transverseSpan ha M J :=
    LinearEquiv.ofInjective _ (transverse_packet_lp_injective ha M J)
  rw [← e.finrank_eq]
  simp

/-- An orthonormal basis for the transverse packet subspace indexed by the coefficients. -/
def transverseOrthobasis {a : ℝ} (ha : 0 < a) (M J : ℕ) :
    OrthonormalBasis (Fin J) ℂ (transverseSpan ha M J) :=
  (stdOrthonormalBasis ℂ _).reindex (finCongr (transverse_span_finrank ha M J))

private theorem transverseLp_energy (v : TransverseL2) :
    (∫ y, ‖v y‖^2) = ‖v‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) v, L2.inner_def, ← integral_re (L2.integrable_inner v v)]
  simp only [← norm_sq_eq_re_inner (𝕜 := ℂ)]

theorem transverse_span_leakage {a : ℝ} (ha : 0 < a) (M : ℕ) (v : transverseSpan ha M (M + 1)) :
    transverseEnergy (v.val : ℝ → ℂ) (transverseTail a) ≤ (16*a*transverseMass
        a)*(1/2:ℝ)^M*‖v.val‖^2 := by
  obtain ⟨c,hc⟩ := v.property
  have hrep : (v.val : ℝ → ℂ) =ᵐ[volume] transversePacket a M c := hc ▸ (transverse_packet_memLp
      ha M c).coeFn_toLp
  have he (A : Set ℝ) : transverseEnergy (v.val : ℝ → ℂ) A = transverseEnergy (transversePacket a
      M c) A := by
    unfold transverseEnergy
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hrep] with y hy
    rw [hy]
  rw [he _, ← transverseLp_energy v.val]
  apply (transverse_leakage_relative ha M c).trans
  have h0 : 0 ≤ transverseMass a := integral_nonneg fun _ => sq_nonneg _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← he]
  exact setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
      v.val)).mp
    (Lp.memLp v.val)) (ae_of_all _ (fun _ => sq_nonneg _))

theorem transverse_span_band {a B : ℝ} (ha : 0 < a) (M : ℕ) (hB : 5 * a * ((M : ℝ) + 1) ≤ B)
    (v : transverseSpan ha M (M + 1)) :
    ∃ f : ℝ → ℂ, Integrable f ∧ MemLp f 2 ∧ (∀ ξ ∉ Icc (-B) B, f ξ = 0) ∧
      ((v.val : ℝ → ℂ) =ᵐ[volume] (𝓕⁻ f : ℝ → ℂ)) := by
  obtain ⟨c,hc⟩ := v.property
  have hrep : (v.val : ℝ → ℂ) =ᵐ[volume] transversePacket a M c := hc ▸ (transverse_packet_memLp
      ha M c).coeFn_toLp
  have h := (actual_transverse_packets ha M hB).2 c
  exact ⟨transverseAmplitude a M c, h.1,h.2.1,h.2.2.1,
    hrep.trans (ae_of_all _ (fun y => (h.2.2.2.1 y).symm))⟩

end C182Rank
