/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Heisenberg.Readout
public import LeanPool.C19Heisenberg.Optimal

/-! # C19 uncertainty · Spin -/

@[expose] public section

noncomputable section

/- Four-component uncertainty with a single shared center and norm. -/
namespace C19Heisenberg
open LeanDirac Filter Topology
open scoped ComplexConjugate

/-- Total squared amplitude of a scalar channel on the window. -/
def massSq (s : Finset Site) (f : Field) : ℝ := ∑ x ∈ s, Complex.normSq (f x)

/-- Operator output measured about a specified common center. -/
def dev (A : Field → Field) (c : ℝ) (f : Field) : Field :=
  fun x => A f x - (c : ℂ) * f x

/-- Unnormalized axial difference energy of one scalar channel. -/
def rough (s : Finset Site) (a : Axis) (f : Field) : ℝ :=
  ∑ d, weight a d * massSq s (fun x => f (shift d x) - f x)

theorem mass_scale (s : Finset Site) (f : Field) (z : ℂ) :
    massSq s (fun x => z * f x) = Complex.normSq z * massSq s f := by
  simp only [massSq, map_mul, Finset.mul_sum]

theorem dev_scale (s : Finset Site) (a : Axis) (A : Field → Field)
    (hA : A = position a ∨ A = momentum a) (c : ℝ) (f : Field) (z : ℂ) :
    massSq s (dev A c (fun x => z * f x)) = Complex.normSq z * massSq s (dev A c f) := by
  rw [← mass_scale]
  congr 1
  funext x
  rcases hA with rfl | rfl
  · simp only [dev, position]
    ring
  · have e : response a (fun y => z * f y) x = z * response a f x := by
      rw [response_formula, response_formula, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [dev, momentum, e]
    ring

theorem rough_scale (s : Finset Site) (a : Axis) (f : Field) (z : ℂ) :
    rough s a (fun x => z * f x) = Complex.normSq z * rough s a f := by
  simp only [rough, ← mul_sub, mass_scale, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem component_bound (s : Finset Site) (f : Field)
    (hoff : ∀ x ∉ s, f x = 0) (hh : ∀ x ∉ s, ∀ d, f (shift d x) = 0)
    (a : Axis) (b c : ℝ) :
    |massSq s f - rough s a f / 24| / 2 ≤
      Real.sqrt (massSq s (dev (position a) b f)) *
      Real.sqrt (massSq s (dev (momentum a) c f)) := by
  have hn (g : Field) : 0 ≤ massSq s g :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rcases (hn f).eq_or_lt with h | h
  · have hz : f = 0 := by
      funext x
      by_cases hx : x ∈ s
      · have he := Finset.single_le_sum (s := s) (f := fun y => Complex.normSq (f y))
          (fun _ _ => Complex.normSq_nonneg _) hx
        exact Complex.normSq_eq_zero.mp (le_antisymm (he.trans_eq h.symm)
          (Complex.normSq_nonneg _))
      · exact hoff x hx
    rw [hz]
    simp only [massSq, rough, Pi.zero_apply, sub_zero, Complex.normSq_zero, mul_zero,
      Finset.sum_const_zero, zero_div, abs_zero]
    positivity
  let z : ℂ := ↑((Real.sqrt (massSq s f))⁻¹)
  have hq : Complex.normSq z = (massSq s f)⁻¹ := by
    unfold z
    rw [Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt h.le]
  let p : Packet :=
    ⟨fun x => z * f x, s, fun x hx => by simp [hoff x hx],
      fun x hx d => by simp [hh x hx d], by
        change massSq s (fun x => z * f x) = 1
        rw [mass_scale, hq, inv_mul_cancel₀ h.ne']⟩
  have hx := p.min_moment (position a) b
  have hy := p.min_moment (momentum a) c
  change _ ≤ massSq s (dev (position a) b (fun x => z * f x)) at hx
  change _ ≤ massSq s (dev (momentum a) c (fun x => z * f x)) at hy
  rw [dev_scale s a _ (Or.inl rfl), hq] at hx
  rw [dev_scale s a _ (Or.inr rfl), hq] at hy
  have hu := p.heisenberg a
  change |1 - rough s a (fun x => z * f x) / 24| / 2 ≤ _ at hu
  rw [rough_scale, hq, show 1 - (massSq s f)⁻¹ * rough s a f / 24 =
      (massSq s f)⁻¹ * (massSq s f - rough s a f / 24) by field_simp,
    abs_mul, abs_of_pos (inv_pos.mpr h), mul_div_assoc] at hu
  have hprod := hu.trans (mul_le_mul (le_of_sq_le_sq (hx.trans_eq
    (Real.sq_sqrt (mul_nonneg (inv_pos.mpr h).le (hn _))).symm) (Real.sqrt_nonneg _))
    (le_of_sq_le_sq (hy.trans_eq
    (Real.sq_sqrt (mul_nonneg (inv_pos.mpr h).le (hn _))).symm) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul (inv_pos.mpr h).le, Real.sqrt_mul (inv_pos.mpr h).le,
    mul_mul_mul_comm, ← sq, Real.sq_sqrt (inv_pos.mpr h).le] at hprod
  exact le_of_mul_le_mul_left hprod (inv_pos.mpr h)

/-- A complex four-component field on the lattice. -/
abbrev SpinField := Site → CubicalCell4

/-- Scalar field obtained by taking a fixed spinor component. -/
def channel (F : SpinField) (j : Fin 4) : Field := fun x => F x j

/-- Total squared norm across all sites and spinor components. -/
def intensity (s : Finset Site) (F : SpinField) : ℝ := ∑ j, massSq s (channel F j)

/-- Expectation computed with one normalization for all channels. -/
def center (s : Finset Site) (F : SpinField) (A : Field → Field) : ℝ :=
  (∑ j, ∑ x ∈ s, (conj (F x j) * A (channel F j) x).re) / intensity s F

/-- Root mean square deviation about the common spinor mean. -/
def width (s : Finset Site) (F : SpinField) (A : Field → Field) : ℝ :=
  Real.sqrt (∑ j, massSq s (dev A (center s F A) (channel F j))) /
    Real.sqrt (intensity s F)

/-- Axial difference energy divided by total spinor intensity. -/
def spinChange (s : Finset Site) (F : SpinField) (a : Axis) : ℝ :=
  (∑ j, rough s a (channel F j)) / intensity s F

theorem intensity_eq (s : Finset Site) (F : SpinField) :
    intensity s F = ∑ x ∈ s, cubicalCell4Density (F x) := by
  unfold intensity massSq channel cubicalCell4Density
  rw [Finset.sum_comm]

/-- All components use the same two means, even for interfering inputs. -/
theorem four_component (s : Finset Site) (F : SpinField)
    (hoff : ∀ x ∉ s, F x = 0) (hh : ∀ x ∉ s, ∀ d, F (shift d x) = 0)
    (hn : 0 < intensity s F) (a : Axis) :
    |1 - spinChange s F a / 24| / 2 ≤ width s F (position a) * width s F (momentum a) := by
  let u := fun j => massSq s (dev (position a) (center s F (position a)) (channel F j))
  let v := fun j => massSq s (dev (momentum a) (center s F (momentum a)) (channel F j))
  have hu (j) : 0 ≤ u j := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hv (j) : 0 ≤ v j := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have h :
      |intensity s F - (∑ j, rough s a (channel F j)) / 24| / 2 ≤
        Real.sqrt (∑ j, u j) * Real.sqrt (∑ j, v j) := by
    have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun j => Real.sqrt (u j)) (fun j => Real.sqrt (v j))
    simp only [Real.sq_sqrt (hu _), Real.sq_sqrt (hv _)] at cs
    unfold intensity
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine le_trans (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by norm_num)) ?_
    rw [Finset.sum_div]
    exact (Finset.sum_le_sum fun j _ => component_bound s (channel F j)
      (fun x hx => by simp [channel, hoff x hx])
      (fun x hx d => by simp [channel, hh x hx d]) a _ _).trans cs
  unfold width spinChange
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt hn.le,
    show 1 - (∑ j, rough s a (channel F j)) / intensity s F / 24 =
      (intensity s F - (∑ j, rough s a (channel F j)) / 24) / intensity s F by
        field_simp, abs_div, abs_of_pos hn, div_right_comm]
  exact div_le_div_of_nonneg_right h hn.le

variable {M : Type} [Fintype M]

/-- Form the full spectral wave before localization. Every difference acts
on the product, including the boundary of the envelope. -/
def localized (p : Packet) (k : M → LatticeMomentum) (phase : M → UniformTwoChannelPhase) :
    SpinField := fun x j => p.f x *
      finiteSpectralDiracField chi0 (fun i => shellEnergy (k i)) k phase x j

theorem dirac_uncertainty (p : Packet) (k : M → LatticeMomentum)
    (phase : M → UniformTwoChannelPhase) (hn : 0 < intensity p.s (localized p k phase))
    (a : Axis) :
    let F := localized p k phase
    |1 - spinChange p.s F a / 24| / 2 ≤
      width p.s F (position a) * width p.s F (momentum a) := by
  exact four_component p.s (localized p k phase)
    (fun x hx => by funext j; simp [localized, p.off x hx])
    (fun x hx d => by funext j; simp [localized, p.halo x hx d]) hn a

end C19Heisenberg

/- Sharpness on the same localized free rest spinor, for any polarization.
The envelope specifies a snapshot, with no claim of preserved localization. -/
namespace C19Heisenberg
open LeanDirac Filter Topology
open scoped ComplexConjugate

/-- Scalar envelope times a fixed four-component vector. -/
def polarized (p : Packet) (z : CubicalCell4) : SpinField :=
  fun x j => z j * p.f x

/-- Localized spectral rest mode with the given polarization. -/
def restPacket (p : Packet) (q : UniformCell2) : SpinField :=
  localized p (fun _ : Unit => 0)
    (fun _ => nativePhaseOfFrequencyAmplitudes (shellEnergy 0) q (fun _ => 0))

theorem rest_eq (p : Packet) (q : UniformCell2) :
    restPacket p q = polarized p (spinor 0 q) := by
  funext x j
  simp [restPacket, localized, finiteSpectralDiracField, finiteFourierSynthesis,
    cubicLatticeCharacter, latticePhase, polarized, spinor, mul_comm]

theorem polarized_intensity (p : Packet) (z : CubicalCell4) :
    intensity p.s (polarized p z) = cubicalCell4Density z := by
  unfold intensity cubicalCell4Density
  refine Finset.sum_congr rfl fun j _ => ?_
  change massSq p.s (fun x => z j * p.f x) = _
  rw [mass_scale, show massSq p.s p.f = 1 from p.unit, mul_one]

theorem polarized_center (p : Packet) (z : CubicalCell4) (hz : 0 < cubicalCell4Density z)
    (a : Axis) (A : Field → Field) (hA : A = position a ∨ A = momentum a) :
    center p.s (polarized p z) A = p.mean A := by
  rw [center, polarized_intensity, div_eq_iff hz.ne', mul_comm]
  have hh (j : Fin 4) (x : Site) : A (channel (polarized p z) j) x = z j * A p.f x := by
    rcases hA with rfl | rfl
    · simp only [position, channel, polarized]
      ring
    · have he : response a (channel (polarized p z) j) x = z j * response a p.f x := by
        rw [response_formula, response_formula, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp only [channel, polarized]
        ring
      rw [momentum, momentum, he]
      ring
  rw [cubicalCell4Density, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Packet.mean, Packet.dot, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hh]
  simp [polarized, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

theorem polarized_width (p : Packet) (z : CubicalCell4) (hz : 0 < cubicalCell4Density z)
    (a : Axis) (A : Field → Field) (hA : A = position a ∨ A = momentum a) :
    width p.s (polarized p z) A = p.spread A := by
  have h : (∑ j, massSq p.s (dev A (p.mean A) (channel (polarized p z) j))) =
      cubicalCell4Density z * p.spread A ^ 2 := by
    rw [cubicalCell4Density, Finset.sum_mul, p.spread_sq]
    exact Finset.sum_congr rfl fun j _ => dev_scale p.s a A hA _ p.f (z j)
  rw [width, polarized_center p z hz a A hA, h, polarized_intensity,
    Real.sqrt_mul hz.le, Real.sqrt_sq (show 0 ≤ p.spread A from Real.sqrt_nonneg _)]
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hz).ne'

theorem rest_nonzero (q : UniformCell2) (hq : 0 < uniformCell2Density q) :
    0 < cubicalCell4Density (spinor 0 q) := by
  rw [(spinor_readings 0 q 0).1]
  exact mul_pos (shell_pos 0) hq

theorem rest_change (p : Packet) (q : UniformCell2) (hq : 0 < uniformCell2Density q)
    (a : Axis) : spinChange p.s (restPacket p q) a = p.directional a := by
  rw [rest_eq, spinChange, polarized_intensity, div_eq_iff (rest_nonzero q hq).ne',
    mul_comm, cubicalCell4Density, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => rough_scale p.s a p.f (spinor 0 q j)

/-- Both the lower bound and the actual product converge on this same family. -/
theorem dirac_sharp (q : UniformCell2) (hq : 0 < uniformCell2Density q) (a : ℕ → Axis) :
    (∀ n, 0 < intensity (bells n).s (restPacket (bells n) q)) ∧
    Tendsto (fun n => |1 - spinChange (bells n).s (restPacket (bells n) q) (a n) / 24| / 2)
      atTop (𝓝 (1/2)) ∧
    Tendsto (fun n =>
      width (bells n).s (restPacket (bells n) q) (position (a n)) *
      width (bells n).s (restPacket (bells n) q) (momentum (a n))) atTop (𝓝 (1/2)) := by
  have hz := rest_nonzero q hq
  refine ⟨fun n => ?_, ?_, ?_⟩
  · rw [rest_eq, polarized_intensity]
    exact hz
  · simp_rw [rest_change _ q hq]
    exact bound_limit bell_long a
  · refine (sharp a).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [rest_eq, polarized_width _ _ hz (a n) _ (Or.inl rfl),
      polarized_width _ _ hz (a n) _ (Or.inr rfl)]
    rfl

end C19Heisenberg
