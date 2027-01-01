/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Pauli.DirectionalMoments
import LeanPool.LatticeDiracDerivation.NativeCubicalCompression

/-! # Spin uncertainty for the cubical Dirac readout -/

@[expose] public section

noncomputable section
namespace C19Pauli
open LeanDirac C19Heisenberg
open Complex (I)
open scoped ComplexConjugate

/-- Cyclically ordered coordinate axes. -/
inductive Cyclic : Axis → Axis → Axis → Prop
  | xyz : Cyclic 0 1 2
  | yzx : Cyclic 1 2 0
  | zxy : Cyclic 2 0 1

theorem Cyclic.rotate {a b c : Axis} (h : Cyclic a b c) : Cyclic b c a := by
  cases h
  · exact .yzx
  · exact .zxy
  · exact .xyz

/-- The two embeddings into the eight corners, with true selecting the positive copy. -/
def embed (b : Bool) : CubicalCell4 → CubicalCell8 :=
  if b then cubicalDiracEmbedPlus else cubicalDiracEmbedMinus

theorem embed_linear (b : Bool) (c d : ℂ) (z w : CubicalCell4) :
    embed b (fun j => c*z j + d*w j) = fun j => c*embed b z j + d*embed b w j := by
  have embed_add (z w : CubicalCell4) :
      embed b (fun j => z j + w j) = fun j => embed b z j + embed b w j := by
    funext j
    cases b <;> fin_cases j <;>
      simp [embed, cubicalDiracEmbedMinus, cubicalDiracEmbedPlus, cubicalEmbedMinus,
        cubicalEmbedPlus, standardToCubicalMinus, standardToCubicalPlus] <;> ring
  rw [embed_add]
  cases b
  · simp [embed, cubical_dirac_embed_minus_scale]
  · simp [embed, cubical_dirac_embed_plus_scale]

/-- The readout comes from the same rotation on either corner sector. -/
theorem both_copies (a : Axis) (z : CubicalCell4) :
    cubicalSpin a (cubicalDiracEmbedMinus z) = cubicalDiracEmbedMinus (standardCubicalSpin a z) ∧
    cubicalSpin a (cubicalDiracEmbedPlus z) = cubicalDiracEmbedPlus (standardCubicalSpin a z) :=
  ⟨cubical_spin_intertwines_minus a z, cubical_spin_intertwines_plus a z⟩

private theorem cornerRule {a b c : Axis} (h : Cyclic a b c) (u : CubicalCell8) :
    (fun j => cubicalSpin a (cubicalSpin b u) j - cubicalSpin b (cubicalSpin a u) j) =
      fun j => I * cubicalSpin c u j := by
  cases h
  · exact cubical_spin_commutator_01 u
  · exact cubical_spin_commutator_12 u
  · exact cubical_spin_commutator_20 u

private theorem embed_sub (u v : CubicalCell4) :
    cubicalDiracEmbedMinus (fun j => u j - v j) =
      fun j => cubicalDiracEmbedMinus u j - cubicalDiracEmbedMinus v j := by
  simpa [embed, sub_eq_add_neg] using embed_linear false (1 : ℂ) (-1) u v

/-- Transport the signed corner commutator through an injective intertwiner. -/
theorem commutator {a b c : Axis} (h : Cyclic a b c) (z : CubicalCell4) :
    (fun j => standardCubicalSpin a (standardCubicalSpin b z) j -
      standardCubicalSpin b (standardCubicalSpin a z) j) =
      fun j => I * standardCubicalSpin c z j := by
  apply cubical_dirac_embed_minus_injective
  rw [embed_sub, cubical_dirac_embed_minus_scale]
  simpa only [cubical_spin_intertwines_minus] using cornerRule h (cubicalDiracEmbedMinus z)

/-- The square of the standard spin component is one quarter of the identity. -/
theorem component_square (a : Axis) (z : CubicalCell4) :
    standardCubicalSpin a (standardCubicalSpin a z) = fun j => (1/4 : ℂ) * z j :=
  standard_spin_component_square a z

/-- Total inner product in the same finite window as the scalar packet. -/
def pairing (p : Packet) (F G : SpinField) : ℂ :=
  ∑ x ∈ p.s, cubicalCell4Inner (F x) (G x)

/-- Apply the imported generator to all sites before taking a moment. -/
def act (a : Axis) (F : SpinField) : SpinField := fun x => standardCubicalSpin a (F x)

/-- Real mean in the common spinor norm. -/
def avg (p : Packet) (F : SpinField) (a : Axis) : ℝ :=
  (pairing p F (act a F)).re / intensity p.s F

/-- Center the spin component with a single mean over the whole packet. -/
def fluct (p : Packet) (F : SpinField) (a : Axis) : SpinField :=
  fun x j => act a F x j - (avg p F a : ℂ) * F x j

/-- Root mean square spread in natural units. -/
def sigma (p : Packet) (F : SpinField) (a : Axis) : ℝ :=
  Real.sqrt (intensity p.s (fluct p F a)) / Real.sqrt (intensity p.s F)

theorem self (p : Packet) (F : SpinField) :
    pairing p F F = (intensity p.s F : ℂ) := by
  simp only [pairing, inner_self, intensity_eq, Complex.ofReal_sum]

theorem adjoint (p : Packet) (F G : SpinField) (a : Axis) :
    pairing p (act a F) G = pairing p F (act a G) := by
  simp only [pairing, act, standard_cubical_spin_is_hermitian]

theorem exchange (p : Packet) (F G : SpinField) :
    pairing p G F = conj (pairing p F G) := by
  simp only [pairing, cubicalCell4Inner, map_sum, map_mul, Complex.star_def,
    Complex.conj_conj, mul_comm]

theorem pair_difference (p : Packet) (F G H : SpinField) (r : ℂ) :
    pairing p F (fun x j => G x j - r * H x j) = pairing p F G - r * pairing p F H := by
  simp only [pairing, cubicalCell4Inner, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem pair_scale (p : Packet) (F G : SpinField) (r : ℂ) :
    pairing p F (fun x j => r * G x j) = r * pairing p F G := by
  simp only [pairing, cubicalCell4Inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem pair_first (p : Packet) (F G H : SpinField) (r : ℝ) :
    pairing p (fun x j => G x j - (r : ℂ) * H x j) F =
      pairing p G F - (r : ℂ) * pairing p H F := by
  rw [exchange, pair_difference, map_sub, map_mul, Complex.conj_ofReal,
    ← exchange, ← exchange]

theorem second_moment (p : Packet) (F : SpinField) (a : Axis) :
    pairing p (act a F) (act a F) = (1/4 : ℂ) * intensity p.s F := by
  have hs : act a (act a F) = fun x j => (1/4 : ℂ) * F x j :=
    funext fun x => component_square a (F x)
  rw [adjoint, hs, pair_scale, self]

theorem mean_real (p : Packet) (F : SpinField) (a : Axis) :
    (pairing p F (act a F)).im = 0 := by
  have h := exchange p F (act a F)
  rw [adjoint] at h
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  linarith

theorem power_window (p : Packet) (G : SpinField) :
    power p.s G = intensity p.s G := (intensity_eq p.s G).symm

theorem intensity_nonneg (p : Packet) (F : SpinField) : 0 ≤ intensity p.s F := by
  rw [← power_window p F]
  exact power_nonneg p.s F

/-- Four-channel Cauchy bound from the scalar Heisenberg packet lemma. -/
theorem pair_bound (p : Packet) (F G : SpinField) :
    ‖pairing p F G‖ ≤ Real.sqrt (intensity p.s F) * Real.sqrt (intensity p.s G) := by
  have eq : pairing p F G = ∑ j, p.dot (channel F j) (channel G j) := by
    simp only [pairing, cubicalCell4Inner, Packet.dot, channel, Complex.star_def]
    rw [Finset.sum_comm]
  have size (U : SpinField) : ∑ j, (p.size (channel U j))^2 = intensity p.s U := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Real.sq_sqrt (show 0 ≤ massSq p.s (channel U j) from
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  rw [eq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun j _ => p.dot_bound (channel F j) (channel G j))).trans ?_)
  rw [← size F, ← size G]
  exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _

theorem centered_overlap (p : Packet) (F : SpinField) (a b : Axis) :
    (pairing p (fluct p F a) (fluct p F b)).im =
      (pairing p (act a F) (act b F)).im := by
  unfold fluct
  rw [pair_first, pair_difference, pair_difference, self, adjoint p F F a]
  simp [Complex.mul_im, mean_real]

theorem imaginary_part (p : Packet) (F : SpinField) {a b c : Axis} (h : Cyclic a b c) :
    (pairing p (fluct p F a) (fluct p F b)).im =
      (pairing p F (act c F)).re / 2 := by
  have op : (fun x j => act a (act b F) x j - (1 : ℂ) * act b (act a F) x j) =
      fun x j => I * act c F x j := by
    funext x j
    rw [one_mul]
    exact congrFun (commutator h (F x)) j
  have hp := congrArg (pairing p F) op
  rw [pair_difference, one_mul, pair_scale, ← adjoint, ← adjoint p F (act a F) b,
    exchange p (act a F) (act b F)] at hp
  have hi := congrArg Complex.im hp
  simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hi
  rw [centered_overlap]
  linarith

theorem mean_window (p : Packet) (G : SpinField) (a : Axis) :
    mean p.s G (axisDir a) = avg p G a := by
  simp only [mean, moment, entry, along_axis, power_window, avg, pairing, act, Complex.re_sum]

theorem var_window (p : Packet) (G : SpinField) (hn : 0 < intensity p.s G) (a : Axis) :
    varSpin p.s G (axisDir a) = sigma p G a ^ 2 := by
  have h (k : Site) : devSpin (axisDir a) (mean p.s G (axisDir a)) (G k) = fluct p G a k := by
    funext j
    simp only [devSpin, mean_window, along_axis, fluct, act, one_mul, neg_mul, sub_eq_add_neg]
  rw [varSpin, cov, sigma, div_pow, Real.sq_sqrt (intensity_nonneg p _),
    Real.sq_sqrt hn.le, power_window]
  simp only [h, inner_self, Complex.ofReal_re, ← intensity_eq]

theorem variance (p : Packet) (F : SpinField) (hn : 0 < intensity p.s F) (a : Axis) :
    sigma p F a ^ 2 = 1 / 4 - avg p F a ^ 2 := by
  have hp : 0 < power p.s F := by rwa [power_window]
  have h : (axisDir a).dot (axisDir a) = 1 := by
    fin_cases a <;> norm_num [axisDir, Direction.dot]
  rw [← var_window p F hn a, varSpin, cov_formula _ _ hp, mean_window, h, pow_two]

theorem sigma_nonneg (p : Packet) (F : SpinField) (a : Axis) : 0 ≤ sigma p F a :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The Pauli spin uncertainty relation, with no long-wave approximation. -/
theorem uncertainty (p : Packet) (F : SpinField) (hn : 0 < intensity p.s F)
    {a b c : Axis} (h : Cyclic a b c) :
    |avg p F c| / 2 ≤ sigma p F a * sigma p F b := by
  have hp : 0 < power p.s F := by rwa [power_window]
  have hcross : (axisDir a).cross (axisDir b) = axisDir c := by
    cases h <;> norm_num [axisDir, Direction.cross]
  simpa only [hcross, mean_window, var_window p F hn,
    Real.sqrt_sq (sigma_nonneg p F a), Real.sqrt_sq (sigma_nonneg p F b)]
    using directional_product p.s F hp (axisDir a) (axisDir b)

theorem half_of_zero (p : Packet) (F : SpinField) (hn : 0 < intensity p.s F)
    (a : Axis) (hz : avg p F a = 0) : sigma p F a = 1/2 := by
  have hv := variance p F hn a
  rw [hz] at hv
  nlinarith [sigma_nonneg p F a]

/-- Certainty on one coordinate forces zero mean and maximal spread on both others. -/
theorem transverse (p : Packet) (F : SpinField) (hn : 0 < intensity p.s F)
    {a b c : Axis} (h : Cyclic a b c) (hz : sigma p F a = 0) :
    |avg p F a| = 1/2 ∧ avg p F b = 0 ∧ avg p F c = 0 ∧
      sigma p F b = 1/2 ∧ sigma p F c = 1/2 := by
  have hc := uncertainty p F hn h
  have hb := uncertainty p F hn h.rotate.rotate
  rw [hz, zero_mul] at hc
  rw [hz, mul_zero] at hb
  have zc := abs_nonpos_iff.mp (show |avg p F c| ≤ 0 by linarith)
  have zb := abs_nonpos_iff.mp (show |avg p F b| ≤ 0 by linarith)
  refine ⟨?_, zb, zc, half_of_zero p F hn b zb, half_of_zero p F hn c zc⟩
  have hv := variance p F hn a
  rw [hz] at hv
  nlinarith [sq_abs (avg p F a), abs_nonneg (avg p F a)]

/-- Spin eigenfields give equality for the perpendicular pair. -/
theorem saturated (p : Packet) (F : SpinField) (hn : 0 < intensity p.s F)
    {a b c : Axis} (h : Cyclic a b c) (r : ℝ)
    (he : act a F = fun x j => (r : ℂ) * F x j) :
    avg p F a = r ∧ sigma p F a = 0 ∧ sigma p F b = 1/2 ∧ sigma p F c = 1/2 ∧
      sigma p F b * sigma p F c = |avg p F a| / 2 := by
  have hm : avg p F a = r := by
    rw [avg, he, pair_scale, self, Complex.re_ofReal_mul, Complex.ofReal_re,
      mul_div_cancel_right₀ _ hn.ne']
  have hz : sigma p F a = 0 := by
    simp [sigma, fluct, he, hm, intensity, massSq, channel]
  obtain ⟨ha, _, _, hb, hc⟩ := transverse p F hn h hz
  exact ⟨hm, hz, hb, hc, by rw [hb, hc, ha]; norm_num⟩

/-- The two input polarizations of the imported zero-momentum spectral map. -/
def basis (i : Fin 2) : UniformCell2 := fun j => if j = i then 1 else 0

theorem basis_live (p : Packet) (i : Fin 2) : 0 < intensity p.s (restPacket p (basis i)) := by
  rw [rest_eq, polarized_intensity]
  apply rest_nonzero
  fin_cases i <;> norm_num [uniformCell2Density, basis, Fin.sum_univ_two]

private theorem spin_zero_scale (r : ℂ) (z : CubicalCell4) :
    standardCubicalSpin 0 (fun j => r * z j) = fun j => r * standardCubicalSpin 0 z j := by
  simpa only [along_axis, zero_mul, add_zero] using along_linear (axisDir 0) r 0 z z

/-- The zero-momentum polarization inherits the standard basis spin eigenvalue. -/
theorem zero_momentum_basis_eigen (i : Fin 2) :
    standardCubicalSpin 0 (spinor 0 (basis i)) =
      fun j => ((if i = 0 then -1/2 else 1/2 : ℝ) : ℂ) * spinor 0 (basis i) j := by
  have hspinor : spinor 0 (basis i) =
      fun j => (positiveFrequencyScale chi0 (shellEnergy 0) : ℂ) *
        standardCell4Basis (Fin.castLE (by decide) i) j := by
    unfold spinor canonicalSpectralMomentumReadout
    rw [canonical_spectral_readout_positive_phase _ _ _ _ _ (shell_pos 0).ne']
    funext j
    fin_cases i <;> fin_cases j <;>
      norm_num [normalizedPositiveFrequencyEmbedding, positivePauliSpatial, basis,
        standardCell4Basis, Fin.castLE]
  have hspectrum : standardCubicalSpin 0 (standardCell4Basis (Fin.castLE (by decide) i)) =
      fun j => ((if i = 0 then -1/2 else 1/2 : ℝ) : ℂ) *
        standardCell4Basis (Fin.castLE (by decide) i) j := by
    fin_cases i
    · simpa [Fin.castLE] using standard_spin0_basis_spectrum.1
    · simpa [Fin.castLE] using standard_spin0_basis_spectrum.2.1
  rw [hspinor, spin_zero_scale, hspectrum]
  funext j
  ring

theorem rest_axis (p : Packet) (i : Fin 2) :
    act 0 (restPacket p (basis i)) =
      fun x j => ((if i = 0 then -1/2 else 1/2 : ℝ) : ℂ) * restPacket p (basis i) x j := by
  rw [rest_eq]
  funext x j
  change standardCubicalSpin 0 (polarized p (spinor 0 (basis i)) x) j = _
  have h : polarized p (spinor 0 (basis i)) x = fun k => p.f x * spinor 0 (basis i) k :=
    funext fun _ => mul_comm _ _
  rw [h, spin_zero_scale, zero_momentum_basis_eigen]
  ring

/-- Both signs saturate the transverse bound for every normalized finite envelope. -/
theorem both_spins (p : Packet) (i : Fin 2) :
    let F := restPacket p (basis i)
    avg p F 0 = (if i = 0 then -1/2 else 1/2) ∧ sigma p F 0 = 0 ∧
      sigma p F 1 = 1/2 ∧ sigma p F 2 = 1/2 ∧
      sigma p F 1 * sigma p F 2 = |avg p F 0| / 2 :=
  saturated p _ (basis_live p i) .xyz _ (rest_axis p i)

/-- No component spread can exceed the transverse value attained above. -/
theorem maximum_spread (p : Packet) (F : SpinField) (hn : 0 < intensity p.s F) (a : Axis) :
    sigma p F a ≤ 1/2 := by
  nlinarith [variance p F hn a, sq_nonneg (avg p F a)]

/-- Either polarized rest preparation excludes every larger coefficient. -/
theorem optimal_factor (p : Packet) (r : ℝ) :
    (∀ (F : SpinField), 0 < intensity p.s F →
      ∀ a b c, Cyclic a b c → r * |avg p F c| ≤ sigma p F a * sigma p F b) ↔ r ≤ 1/2 := by
  constructor
  · intro h
    have hb := h _ (basis_live p 1) 1 2 0 .yzx
    obtain ⟨havg, _, hu, hv, _⟩ := both_spins p 1
    rw [havg, hu, hv] at hb
    norm_num at hb
    linarith
  · intro h F hn a b c hc
    refine le_trans (mul_le_mul_of_nonneg_right h (abs_nonneg _)) ?_
    rw [one_div, inv_mul_eq_div]
    exact uncertainty p F hn hc

/-- Spin and position–momentum uncertainty use the identical localized
spectral field and positive total intensity, including interference. -/
theorem joint_packet {M : Type} [Fintype M] (p : Packet) (k : M → LatticeMomentum)
    (phase : M → UniformTwoChannelPhase) (hn : 0 < intensity p.s (localized p k phase))
    (d : Axis) :
    let F := localized p k phase
    (|1 - spinChange p.s F d / 24| / 2 ≤
      width p.s F (position d) * width p.s F (momentum d)) ∧
    (∀ a b c, Cyclic a b c → |avg p F c| / 2 ≤ sigma p F a * sigma p F b) ∧
    (∀ a, sigma p F a ^ 2 + avg p F a ^ 2 = 1/4) := by
  refine ⟨dirac_uncertainty p k phase hn d, fun _ _ _ h => uncertainty p _ hn h, ?_⟩
  intro a
  rw [variance p _ hn]
  ring

end C19Pauli
