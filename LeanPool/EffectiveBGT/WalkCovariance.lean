/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkMetric

/-! Second moment matrices of finite vector-valued laws. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral

namespace Law
variable {X Y : Type} (P : Law X)

/-- Sample from the first law and then from the law associated to the sampled value. -/
def bind [DecidableEq Y] (Q : X → Law Y) : Law Y where
  dom := P.dom.biUnion fun x => (Q x).dom
  avg f := P.avg fun x => (Q x).avg f
  const c := by simp
  add f g := by simp only [Law.add]
  mul c f := by simp only [Law.mul]
  mono h := P.mono fun x hx => (Q x).mono fun y hy => h y (mem_biUnion.mpr ⟨x, hx, hy⟩)
  strict h p := by
    obtain ⟨y, hy, hpos⟩ := p
    obtain ⟨x, hx, hm⟩ := mem_biUnion.mp hy
    have nonneg := fun a (ha : a ∈ P.dom) b (hb : b ∈ (Q a).dom) =>
      h b (mem_biUnion.mpr ⟨a, ha, hb⟩)
    exact P.strict (fun a ha => (Q a).ge (nonneg a ha))
      ⟨x, hx, (Q x).strict (nonneg x hx) ⟨y, hm, hpos⟩⟩

/-- The pushforward of a finite law under a function. -/
def push [DecidableEq Y] (f : X → Y) : Law Y := P.bind (fun x => point (f x))

theorem interchange (Q : Law Y) (f : X → Y → ℝ) :
    P.avg (fun x => Q.avg (f x)) = Q.avg (fun y => P.avg (fun x => f x y)) := by
  classical
  simp_rw [P.expand, Q.sum, Q.mul]

variable {ι : Type} [Fintype ι] (V W : Law (ι → ℝ))

/-- The uncentered second-moment matrix of a distribution of vectors. -/
def cov : Matrix ι ι ℝ := Matrix.of fun i j => V.avg fun v => v i * v j

omit [Fintype ι] in
theorem cov_apply (i j : ι) : V.cov i j = V.avg fun v => v i * v j := rfl

omit [Fintype ι] in
theorem cov_hermitian : V.cov.IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, cov_apply]
  exact V.congr fun v _ => mul_comm _ _

theorem cov_vec (v : ι → ℝ) :
    V.cov *ᵥ v = V.meanVec (fun w => (w ⬝ᵥ v) • w) := by
  funext i
  simp only [mulVec, dotProduct, cov_apply, meanVec, Pi.smul_apply, smul_eq_mul, sum_mul, V.sum]
  apply sum_congr rfl
  intro j _
  rw [← V.rmul]
  apply V.congr
  intro w _
  ring

theorem cov_form (v : ι → ℝ) : v ⬝ᵥ V.cov *ᵥ v = V.avg (fun w => (v ⬝ᵥ w) ^ 2) := by
  rw [V.cov_vec, V.dot_mean]
  apply V.congr
  intro w _
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm w v, sq]

/-- The entrywise inner product of two real matrices. -/
def pairing (M D : Matrix ι ι ℝ) := ∑ i, ∑ j, M i j * D i j

theorem pairing_self (M : Matrix ι ι ℝ) : pairing M M = mass M := by
  simp only [pairing, mass, sq]

theorem pairing_cov (M : Matrix ι ι ℝ) :
    pairing M V.cov = V.avg fun v => v ⬝ᵥ M *ᵥ v := by
  simp only [pairing, cov_apply, mulVec, dotProduct, mul_sum, V.sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← V.mul]
  apply V.congr
  intro v _
  ring

theorem overlap : pairing V.cov W.cov = W.avg fun w => V.avg fun v => (w ⬝ᵥ v) ^ 2 := by
  simp only [pairing_cov, cov_form]

theorem pairing_nn : 0 ≤ pairing V.cov W.cov := by
  rw [overlap]
  exact W.ge fun _ _ => V.ge fun _ _ => sq_nonneg _

theorem pairing_le : pairing V.cov W.cov ≤
    W.avg (fun w => len w ^ 2) * V.avg (fun v => len v ^ 2) := by
  rw [overlap, ← W.rmul]
  apply W.mono
  intro w _
  rw [← V.mul]
  apply V.mono
  intro v _
  rw [← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (dot_le w v) _

theorem cov_mass (en : V.avg (fun w => len w ^ 2) = 1) : mass V.cov ≤ 1 := by
  simpa only [pairing_self, en, mul_one] using V.pairing_le V

theorem cov_test (v : ι → ℝ) (small : len v ≤ 1)
    {t : ℝ} (pos : 0 ≤ t) (low : mass V.cov ≤ t ^ 2) :
    V.avg (fun w => (w ⬝ᵥ v) ^ 2) ≤ t := by
  have b := op_len pos (op_of_mass low) v
  have e : V.avg (fun w => (w ⬝ᵥ v) ^ 2) = v ⬝ᵥ V.cov *ᵥ v := by
    rw [V.cov_form]
    exact V.congr fun w _ => by rw [dotProduct_comm]
  rw [e]
  exact (le_abs_self _).trans ((dot_le _ _).trans
    ((mul_le_mul small (b.trans (mul_le_of_le_one_right pos small)) (len_nn _) zero_le_one).trans_eq
      (one_mul _)))

variable [DecidableEq ι]

theorem shift_energy (σ : Equiv.Perm ι) (M : Matrix ι ι ℝ) :
    mass (shift σ * M - M * shift σ) =
      2 * mass M - 2 * pairing M (Matrix.of fun i j => M (σ.symm i) (σ.symm j)) := by
  rw [shift_diff, ← Equiv.sum_comp σ.symm (fun i => ∑ j, (M i j - M (σ i) (σ j)) ^ 2)]
  have row (i : ι) : (∑ j, (M (σ.symm i) j - M (σ (σ.symm i)) (σ j)) ^ 2) =
      ∑ j, (M (σ.symm i) (σ.symm j) - M i j) ^ 2 := by
    rw [← Equiv.sum_comp σ.symm (fun j => (M (σ.symm i) j - M (σ (σ.symm i)) (σ j)) ^ 2)]
    simp
  simp_rw [row, sub_sq]
  have reindex : (∑ i, ∑ j, M (σ.symm i) (σ.symm j) ^ 2) = mass M := by
    unfold mass
    refine Eq.trans ?_ (Equiv.sum_comp σ.symm (fun i => ∑ j, M i j ^ 2))
    exact sum_congr rfl fun i _ => Equiv.sum_comp σ.symm (fun j => M (σ.symm i) j ^ 2)
  have terms (i j : ι) : 2 * M (σ.symm i) (σ.symm j) * M i j =
      2 * (M i j * M (σ.symm i) (σ.symm j)) := by ring
  simp only [terms, sum_add_distrib, sum_sub_distrib, reindex, ← mul_sum, pairing, Matrix.of_apply]
  unfold mass
  ring

theorem cov_shift_energy (σ : Equiv.Perm ι) :
    mass (shift σ * V.cov - V.cov * shift σ) = 2 * mass V.cov -
      2 * V.avg (fun v => (shift σ *ᵥ v) ⬝ᵥ V.cov *ᵥ (shift σ *ᵥ v)) := by
  classical
  rw [shift_energy]
  let W := V.push (fun v => shift σ *ᵥ v)
  have eq : (Matrix.of fun i j => V.cov (σ.symm i) (σ.symm j)) = W.cov := by
    ext i j
    change V.avg (fun v => v (σ.symm i) * v (σ.symm j)) =
      V.avg (fun v => (shift σ *ᵥ v) i * (shift σ *ᵥ v) j)
    simp only [Local.Paths.shift_apply]
  rw [eq, W.pairing_cov]
  rfl

end Law
end BGT.Walks
