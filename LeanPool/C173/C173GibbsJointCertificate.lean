/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173GibbsMoments
public import LeanPool.C173.C173JointCertificate

/-! The C173 joint certificate, integrated against the literal normalized Gibbs law. -/

@[expose] public section

open MeasureTheory MvPolynomial

namespace C173

variable {ι : Type*} [Fintype ι]

/-- Once onsite strengths are aligned, zero expectation of the squared joint certificate under the
printed Gibbs law is equivalent to simultaneous strength-preserving relabeling of the matrix and
field. -/
theorem jointCertificate_gibbs_integral_zero_iff (g h h' : ι → ℝ) (K K' : ι → ι → ℝ)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) :
    (∫ x, (eval x (jointCertificate g h h' K K')) ^ 2 ∂gibbsMeasure g h K T) = 0 ↔
      ∃ σ : Equiv.Perm ι, (∀ i, g (σ i) = g i) ∧
        (∀ i j, K' i j = K (σ i) (σ j)) ∧ (∀ i, h' i = h (σ i)) := by
  let := isOpenPosMeasure_gibbsMeasure g h K hg hT
  let p := jointCertificate g h h' K K'
  have heval : (fun x : ι → ℝ => eval x (p ^ 2)) = (fun x => (eval x p) ^ 2) :=
    funext (fun x => map_pow (eval x) p 2)
  have hint := integrable_gibbsPolynomial g h K hg hT (p ^ 2)
  rw [heval] at hint
  exact jointCertificate_integral_zero_iff g h h' K K' (fun i => (hg i).ne')
    (gibbsMeasure g h K T) hint

end C173
