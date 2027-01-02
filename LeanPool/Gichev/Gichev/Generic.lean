/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Split

/-!
# Perturbations with simple common zeros
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

/-- Difference of two pure powers used as a real perturbation direction. -/
def dir (n : ℕ) (i : Fin 3) : Form := X i ^ n - X 2 ^ n

theorem dir_degree (n : ℕ) (i : Fin 3) : (dir n i).IsHomogeneous n :=
  (isHomogeneous_X_pow _ _).sub (isHomogeneous_X_pow _ _)

/-- The one-parameter family obtained by adding a multiple of the grid direction to `f`. -/
def deform (n : ℕ) (i : Fin 3) (f : Form) := deformation f (dir n i)

theorem deform_zero (n : ℕ) (i : Fin 3) (f : Form) : deform n i f 0 = f :=
  deformation_zero _ _

theorem deform_cont (n : ℕ) (i : Fin 3) (f : Form) :
    Continuous (fun q : ℝ × Triple ℝ => eval q.2 (deform n i f q.1)) := by
  simp only [deform, deformation, map_add, map_mul, eval_C]
  exact ((MvPolynomial.continuous_eval _).comp continuous_snd).add
    (continuous_fst.mul ((MvPolynomial.continuous_eval _).comp continuous_snd))

variable {n : ℕ} {f g : Form} {t : ℝ}

theorem extend_deform (ht : t ≠ 0) (j : Fin 3) :
    extend (deform n j f t) = C (t : ℂ) * pencil n j (extend f) (t : ℂ)⁻¹ := by
  have he : extend (dir n j) = grid n j := by simp [extend, grid, dir]
  have h0 : (C (t : ℂ) : CForm) * C (t : ℂ)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (by simp [ht]), map_one]
  rw [deform, deformation, map_add, map_mul, he, pencil, mul_add, ← mul_assoc, h0,
    one_mul, add_comm]
  simp [extend]

theorem deform_root (ht : t ≠ 0) (z : CPoint) :
    (atC z (deform n 0 f t) = 0 ∧ atC z (deform n 1 g t) = 0) ↔
      Root n (extend f) (extend g) (t : ℂ)⁻¹ z := by
  simp [← atC_extend, extend_deform ht, Root, zeroAt, ht]

theorem deform_jac (ht : t ≠ 0) (z : CPoint) :
    jacC (deform n 0 f t) (deform n 1 g t) z =
       (t : ℂ) ^ 2 * eval (pt z) (jac (pencil n 0 (extend f) (t : ℂ)⁻¹)
        (pencil n 1 (extend g) (t : ℂ)⁻¹)) := by
  have he (q : Form) (i : Fin 3) : extend (pderiv i q) = pderiv i (extend q) :=
    pderiv_map.symm
  simp only [jacC, ← atC_extend, he, extend_deform ht, pderiv_C_mul, map_mul, eval_C, jac, map_sub]
  ring

/-- All sufficiently small positive real perturbations have n² simple
complex roots. The enumeration includes every real root. -/
theorem generic_simple (hn : 0 < n) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ S : Simple n (deform n 0 f t) (deform n 1 g t),
      ∀ p, onChart (deform n 0 f t) p = 0 → onChart (deform n 1 g t) p = 0 →
        ∃ i, S.real i = p := by
  have hF : (extend f).IsHomogeneous n := hf.map _
  have hG : (extend g).IsHomogeneous n := hg.map _
  let B := bad n (extend f) (extend g)
  let a := fun x : ℝ => (x : ℂ)⁻¹
  have he : (a ⁻¹' B).Finite :=
    (finite_exceptional hn hF hG).preimage (inv_injective.comp Complex.ofReal_injective).injOn
  have h0 : 0 ∉ a ⁻¹' B := by
    change a 0 ∉ B
    simpa [a, B] using zero_good hn (extend f) (extend g)
  have ht := he.isClosed.isOpen_compl.eventually_mem (Set.mem_compl h0)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hs hpos
  have ht : t ≠ 0 := (show 0 < t from hpos).ne'
  have hb : (t : ℂ)⁻¹ ∉ B := hs
  obtain ⟨r, hi, hr⟩ := enumerate hn hF hG hb
  apply split_roots r hi (fun z => (deform_root ht z).trans (hr z))
  intro z hz hq
  rw [deform_jac ht]
  exact mul_ne_zero (by simp [ht]) (regular hb ((deform_root ht z).mp ⟨hz, hq⟩))

end ForgetDB.Harmonics.Signed.Gichev
