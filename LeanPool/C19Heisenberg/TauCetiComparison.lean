/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Heisenberg.Packets
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Uncertainty
public import Mathlib.Analysis.InnerProductSpace.PiL2

/- Source: https://github.com/gpartin/leanheisenbergderivation/blob/48704dff06ec4d68d14958d55cc5ba6e9f3e2129/LeanHeisenbergDerivation/TauCetiComparison.lean (MIT upstream; new pool contribution under Apache 2.0). -/

/-! # Independent finite-domain commutator uncertainty
The native compressed position and momentum really are symmetric on the entire
finite evaluation window. For the actual packet its one-step halo retains both
operator images, including in the expected composition commutator. The native
state-dependent correction is then supplied to Tau Ceti's independent Teschl
inequality, without assuming the canonical commutator at finite spacing. -/

@[expose] public section

noncomputable section
namespace C19Heisenberg.TauCetiComparison
open LeanDirac
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
open Filter Topology

/-- The finite-dimensional complex Hilbert space on the actual packet support. -/
abbrev Window (p : Packet) := EuclideanSpace ℂ ↥p.s

/-- Restrict the native field to the packet support. -/
def read (p : Packet) (f : Field) : Window p :=
  WithLp.toLp 2 (fun x => f x.val)

/-- Extend finite packet amplitudes to the native field representation. -/
def extend (p : Packet) (v : Window p) : Field :=
  fun x => if hx : x ∈ p.s then v ⟨x, hx⟩ else 0

@[simp] theorem read_apply (p : Packet) (f : Field) (x : ↥p.s) :
    read p f x = f x.val := rfl

theorem extend_read_state (p : Packet) : extend p (read p p.f) = p.f := by
  funext x
  by_cases hx : x ∈ p.s
  · simp [extend, hx]
  · simp [extend, hx, p.off x hx]

theorem extend_add (p : Packet) (v w : Window p) :
    extend p (v + w) = fun x => extend p v x + extend p w x := by
  funext x
  by_cases hx : x ∈ p.s <;> simp [extend, hx]

theorem extend_smul (p : Packet) (c : ℂ) (v : Window p) :
    extend p (c • v) = fun x => c * extend p v x := by
  funext x
  by_cases hx : x ∈ p.s <;> simp [extend, hx, smul_eq_mul]

theorem read_inner (p : Packet) (u v : Field) :
    ⟪read p u, read p v⟫_ℂ = p.dot u v := by
  rw [PiLp.inner_apply]
  simp only [read_apply, RCLike.inner_apply', Packet.dot, Finset.univ_eq_attach]
  exact Finset.sum_attach p.s (fun x => conj (u x) * v x)

theorem read_norm_sq (p : Packet) (u : Field) :
    ‖read p u‖ ^ 2 = massSq p.s u := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [read_apply, Complex.sq_norm, massSq, Finset.univ_eq_attach]
  exact Finset.sum_attach p.s (fun x => Complex.normSq (u x))

theorem normalized_state (p : Packet) : ‖read p p.f‖ = 1 := by
  have h := read_norm_sq p p.f
  rw [massSq, p.unit] at h
  nlinarith [norm_nonneg (read p p.f)]

/-- Select the native momentum or position operator on the chosen axis. -/
def observable (a : Axis) (isMomentum : Bool) : Field → Field :=
  if isMomentum then momentum a else position a

theorem observable_add (a : Axis) (b : Bool) (u v : Field) (x : Site) :
    observable a b (fun y => u y + v y) x =
      observable a b u x + observable a b v x := by
  cases b
  · simp [observable, position, mul_add]
  · simp [observable, Packet.momentum_sum, mul_add, Finset.sum_add_distrib]

theorem observable_mul (a : Axis) (b : Bool) (u : Field) (c : ℂ) (x : Site) :
    observable a b (fun y => c * u y) x = c * observable a b u x := by
  apply operator_mul a (observable a b) _ u c x
  cases b <;> simp [observable]

/-- Actual zero-extension followed by the native observable, then restriction.
No stencil wrap or replacement of the prepared packet is performed. -/
def compressed (p : Packet) (a : Axis) (b : Bool) : Window p →ₗ.[ℂ] Window p where
  domain := ⊤
  toFun := {
    toFun := fun v => read p (observable a b (extend p v.val))
    map_add' := by
      intro u v
      ext x
      simp only [Submodule.coe_add, read_apply, extend_add, observable_add]
      rfl
    map_smul' := by
      intro c v
      ext x
      simp only [Submodule.coe_smul, read_apply, extend_smul, observable_mul]
      rfl
  }

/-- The native packet readout regarded as an element of the compressed domain. -/
def state (p : Packet) (a : Axis) (b : Bool) : (compressed p a b).domain :=
  ⟨read p p.f, by exact Submodule.mem_top⟩

theorem image_eq (p : Packet) (a : Axis) (b : Bool) :
    compressed p a b (state p a b) = read p (observable a b p.f) := by
  change read p (observable a b (extend p (read p p.f))) = _
  rw [extend_read_state]

theorem extend_read_of_off (p : Packet) (f : Field) (hf : ∀ x ∉ p.s, f x = 0) :
    extend p (read p f) = f := by
  funext x
  by_cases hx : x ∈ p.s
  · simp [extend, hx]
  · simp [extend, hx, hf x hx]

theorem read_extend (p : Packet) (v : Window p) : read p (extend p v) = v := by
  ext x
  simp [extend, x.property]

theorem read_sub (p : Packet) (f g : Field) :
    read p (fun x => f x - g x) = read p f - read p g := by
  ext x
  rfl

/-- Actual native means are the real Hilbert expectation with the actual
compressed observable on the normalized prepared packet. -/
theorem mean_inner_eq (p : Packet) (a : Axis) (b : Bool) :
    (⟪read p p.f, compressed p a b (state p a b)⟫_ℂ).re = p.mean (observable a b) := by
  rw [image_eq, read_inner, Packet.mean]

/-- The centered independent-domain Hilbert vector is exactly the centered
native observable readout; real means come from the actual prepared packet. -/
theorem centered_vector_eq (p : Packet) (a : Axis) (b : Bool) :
    compressed p a b (state p a b) - (p.mean (observable a b) : ℂ) • read p p.f =
      read p (p.centered (observable a b)) := by
  rw [image_eq]
  ext x
  rfl

theorem read_centered_norm (p : Packet) (a : Axis) (b : Bool) :
    ‖compressed p a b (state p a b) - (p.mean (observable a b) : ℂ) • read p p.f‖ =
      p.spread (observable a b) := by
  rw [centered_vector_eq]
  unfold Packet.spread Packet.size
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [read_norm_sq]
  exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).symm

private theorem extend_off (p : Packet) (v : Window p) (x : Site) (hx : x ∉ p.s) :
    extend p v x = 0 := by simp [extend, hx]

/-- Bilinear shift transport uses zero extension on *both* test vectors,
not the physical packet's normalization or halo. -/
theorem shift_pair_window (p : Packet) (u v : Window p) (d : Dir) :
    (∑ x ∈ p.s, conj (extend p u x) * extend p v (shift d x)) =
      ∑ x ∈ p.s, conj (extend p u (shift (c19Reverse d) x)) * extend p v x := by
  let g := fun x => conj (extend p u x) * extend p v (shift d x)
  have h := (shift d).symm.tsum_eq g
  rw [tsum_eq_sum (s := p.s) (f := g) (fun x hx => by simp [g, extend_off p u x hx]),
      tsum_eq_sum (s := p.s) (f := fun x => g ((shift d).symm x))
        (fun x hx => by simp [g, extend_off p v x hx])] at h
  simp only [g, Equiv.apply_symm_apply] at h
  exact h.symm

theorem momentum_symmetric_window (p : Packet) (a : Axis) (u v : Window p) :
    p.dot (extend p u) (momentum a (extend p v)) =
      p.dot (momentum a (extend p u)) (extend p v) := by
  simp only [Packet.dot, Packet.momentum_sum, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := p.s)]
  apply Fintype.sum_equiv reverseDir
  intro d
  change _ = ∑ x ∈ p.s, conj (Packet.coeff a (c19Reverse d) *
    extend p u (shift (c19Reverse d) x)) * extend p v x
  simp only [map_mul, Packet.coeff_reverse, mul_assoc]
  rw [← Finset.mul_sum, ← shift_pair_window p u v d, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem position_symmetric_window (p : Packet) (a : Axis) (u v : Window p) :
    p.dot (extend p u) (position a (extend p v)) =
      p.dot (position a (extend p u)) (extend p v) := by
  unfold Packet.dot position
  apply Finset.sum_congr rfl
  intro x hx
  simp only [map_mul, map_intCast]
  ring

/-- The actual zero-extended C19 observables satisfy the independent library's
formal-adjoint condition on all finite Hilbert vectors. -/
theorem compressed_formalAdjoint (p : Packet) (a : Axis) (b : Bool) :
    (compressed p a b).IsFormalAdjoint (compressed p a b) := by
  intro u v
  change ⟪read p (observable a b (extend p u.val)), v.val⟫_ℂ =
    ⟪u.val, read p (observable a b (extend p v.val))⟫_ℂ
  calc
    _ = p.dot (observable a b (extend p u.val)) (extend p v.val) := by
      rw [← read_inner, read_extend]
    _ = p.dot (extend p u.val) (observable a b (extend p v.val)) := by
      cases b
      · exact (position_symmetric_window p a u.val v.val).symm
      · exact (momentum_symmetric_window p a u.val v.val).symm
    _ = _ := by rw [← read_inner, read_extend]

theorem observable_off (p : Packet) (a : Axis) (b : Bool) (x : Site) (hx : x ∉ p.s) :
    observable a b p.f x = 0 := by
  cases b <;> simp [observable, position, p.off x hx, Packet.momentum_sum, p.halo x hx]

/-- Products use the actual native one-step halo. No claim that the truncated
operators obey a state-independent canonical commutator is made. -/
theorem composed_image (p : Packet) (a : Axis) (b c : Bool) :
    compressed p a b ⟨compressed p a c (state p a c), Submodule.mem_top⟩ =
      read p (observable a b (observable a c p.f)) := by
  change read p (observable a b (extend p (compressed p a c (state p a c)))) = _
  rw [image_eq, extend_read_of_off p _ (observable_off p a c)]

theorem commutator_expectation (p : Packet) (a : Axis) :
    ⟪read p p.f,
      compressed p a false ⟨compressed p a true (state p a true), Submodule.mem_top⟩ -
      compressed p a true ⟨compressed p a false (state p a false), Submodule.mem_top⟩⟫_ℂ =
        I * ((1 - p.directional a / 24 : ℝ) : ℂ) := by
  rw [composed_image, composed_image, ← read_sub, read_inner]
  change p.dot p.f (fun x => position a (momentum a p.f) x -
    momentum a (position a p.f) x) = _
  simp_rw [commutator]
  have hh : p.dot p.f (fun x => I * overlap a a p.f x) = I * p.dot p.f (overlap a a p.f) := by
    unfold Packet.dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hh, p.exact_overlap]

/-- Exact native product from the independently proved commutator inequality
(Tau Ceti/Teschl). The finite state repair enters as an output of the stencil,
not a new premise. -/
theorem teschl_native_bound (p : Packet) (a : Axis) :
    |1 - p.directional a / 24| / 2 ≤ p.product a := by
  have h := LinearPMap.IsFormalAdjoint.commutator_uncertainty
    (compressed_formalAdjoint p a false) (compressed_formalAdjoint p a true)
    (p.mean (position a)) (p.mean (momentum a))
    (ψ := read p p.f) Submodule.mem_top Submodule.mem_top Submodule.mem_top Submodule.mem_top
  change (1 / 2 : ℝ) * ‖⟪read p p.f,
    compressed p a false ⟨compressed p a true (state p a true), Submodule.mem_top⟩ -
      compressed p a true ⟨compressed p a false (state p a false), Submodule.mem_top⟩⟫_ℂ‖ ≤
    ‖compressed p a false (state p a false) - (p.mean (position a) : ℂ) • read p p.f‖ *
      ‖compressed p a true (state p a true) - (p.mean (momentum a) : ℂ) • read p p.f‖ at h
  rw [commutator_expectation, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs] at h
  have hf := read_centered_norm p a false
  have ht := read_centered_norm p a true
  change ‖compressed p a false (state p a false) - (p.mean (position a) : ℂ) • read p p.f‖ = _ at hf
  change ‖compressed p a true (state p a true) - (p.mean (momentum a) : ℂ) • read p p.f‖ = _ at ht
  rw [hf, ht] at h
  change _ ≤ p.spread (position a) * p.spread (momentum a) at h
  unfold Packet.product
  linarith

/-- The actual centered-domain inner product recovers the native covariance
(in its real part), not a stipulated independent measurement statistic. -/
theorem centered_inner_eq (p : Packet) (a : Axis) :
    ⟪compressed p a false (state p a false) - (p.mean (position a) : ℂ) • read p p.f,
      compressed p a true (state p a true) - (p.mean (momentum a) : ℂ) • read p p.f⟫_ℂ =
      p.dot (p.centered (position a)) (p.centered (momentum a)) := by
  have h₁ := centered_vector_eq p a false
  have h₂ := centered_vector_eq p a true
  change compressed p a false (state p a false) - (p.mean (position a) : ℂ) • read p p.f =
    read p (p.centered (position a)) at h₁
  change compressed p a true (state p a true) - (p.mean (momentum a) : ℂ) • read p p.f =
    read p (p.centered (momentum a)) at h₂
  rw [h₁, h₂, read_inner]

/-- Centering preserves the actual expected commutator, with both products
retaining the halo and domain established above. -/
theorem centered_commutator_from_products (p : Packet) (a : Axis) :
    ⟪compressed p a false (state p a false) - (p.mean (position a) : ℂ) • read p p.f,
      compressed p a true (state p a true) - (p.mean (momentum a) : ℂ) • read p p.f⟫_ℂ -
    ⟪compressed p a true (state p a true) - (p.mean (momentum a) : ℂ) • read p p.f,
      compressed p a false (state p a false) - (p.mean (position a) : ℂ) • read p p.f⟫_ℂ =
    ⟪read p p.f,
      compressed p a false ⟨compressed p a true (state p a true), Submodule.mem_top⟩ -
      compressed p a true ⟨compressed p a false (state p a false), Submodule.mem_top⟩⟫_ℂ := by
  rw [commutator_expectation]
  have h₁ := centered_vector_eq p a false
  have h₂ := centered_vector_eq p a true
  change compressed p a false (state p a false) - (p.mean (position a) : ℂ) • read p p.f =
    read p (p.centered (position a)) at h₁
  change compressed p a true (state p a true) - (p.mean (momentum a) : ℂ) • read p p.f =
    read p (p.centered (momentum a)) at h₂
  rw [h₁, h₂, read_inner, read_inner, p.centered_identity, p.exact_overlap]

/-- Covariance-strengthened Robertson–Schrödinger inequality with the same
native packet hypotheses as the separate Teschl application. The real inner
part is the native covariance, while the imaginary part comes from the actual
compressed product commutator. Mathlib's independent Hilbert Cauchy–Schwarz
bound controls their combined square. No variance/covariance equality is assumed. -/
theorem robertson_schrodinger (p : Packet) (a : Axis) :
    (p.dot (p.centered (position a)) (p.centered (momentum a))).re ^ 2 +
      ((1 - p.directional a / 24) / 2) ^ 2 ≤ (p.product a) ^ 2 := by
  let u := compressed p a false (state p a false) - (p.mean (position a) : ℂ) • read p p.f
  let v := compressed p a true (state p a true) - (p.mean (momentum a) : ℂ) • read p p.f
  have hinner : ⟪u,v⟫_ℂ = p.dot (p.centered (position a)) (p.centered (momentum a)) :=
    centered_inner_eq p a
  have hc := centered_commutator_from_products p a
  rw [commutator_expectation] at hc
  change ⟪u,v⟫_ℂ - ⟪v,u⟫_ℂ = _ at hc
  rw [← inner_conj_symm (𝕜 := ℂ) v u] at hc
  have hi : (⟪u,v⟫_ℂ).im = (1 - p.directional a / 24) / 2 := by
    have him := congrArg Complex.im hc
    change (⟪u,v⟫_ℂ).im - (conj ⟪u,v⟫_ℂ).im =
      (I * ((1 - p.directional a / 24 : ℝ) : ℂ)).im at him
    simp only [Complex.conj_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] at him
    linarith
  have hu : ‖u‖ = p.spread (position a) := read_centered_norm p a false
  have hv : ‖v‖ = p.spread (momentum a) := read_centered_norm p a true
  have hsq := pow_le_pow_left₀ (norm_nonneg (⟪u,v⟫_ℂ)) (norm_inner_le_norm (𝕜 := ℂ) u v) 2
  rw [Complex.sq_norm, Complex.normSq_apply, hi, hinner, hu, hv] at hsq
  simpa [Packet.product, pow_two] using hsq

/-- The native directional correction to the commutator uncertainty lower bound. -/
def lowerBound (p : Packet) (a : Axis) : ℝ := |1 - p.directional a / 24| / 2

theorem cube_positive (a : Axis) : ∀ᶠ n : ℕ in atTop, (1/4 : ℝ) < lowerBound (cube (n+1)) a := by
  have hh : Tendsto (fun n => lowerBound (cube (n+1)) a) atTop (𝓝 (1/2 : ℝ)) := cube_bound_limit a
  exact hh.eventually (lt_mem_nhds (by norm_num : (1/4 : ℝ) < 1/2))

theorem nontrivial_witness (a : Axis) :
    ∃ p : Packet, (1/4 : ℝ) < lowerBound p a ∧ lowerBound p a ≤ p.product a := by
  obtain ⟨n, hn⟩ := (cube_positive a).exists
  exact ⟨cube (n+1), hn, teschl_native_bound (cube (n+1)) a⟩

end C19Heisenberg.TauCetiComparison
