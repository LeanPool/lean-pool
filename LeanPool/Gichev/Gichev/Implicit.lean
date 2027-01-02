/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Rays
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.Deriv.Prod
/-!
# Angular graphs from the implicit function theorem
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division
open Real Angular.Cartesian
open Angular (Coeff mode wave radialPart harmonic q signed_path along base_endpoint)
variable {n : ℕ} {f : Form} {A : Fin n → Coeff} {j : Fin n}

theorem poly_smooth (p : Polynomial ℝ) : ContDiff ℝ 1 (fun t => p.eval t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a => simp only [Polynomial.eval_monomial]; fun_prop

theorem profile_smooth (A : Fin n → Coeff) (j : Fin n) :
    ContDiff ℝ 1 (Function.uncurry (profile A j)) := by
  unfold Function.uncurry profile
  apply ContDiff.sum
  intro i _
  have he : ContDiff ℝ 1 (fun w : ℝ × ℝ => (q i).eval (cos w.1)) :=
    (poly_smooth _).comp (contDiff_cos.comp contDiff_fst)
  unfold mode
  fun_prop

theorem simple_mode (hj : First A j) {t : ℝ} (ht : mode (A j) (j.val + 1) t = 0) :
    ∃ b : ℝ, b ≠ 0 ∧ HasDerivAt (profile A j 0) b t := by
  let c := coefficient (A j)
  let k := j.val + 1
  let m := (q j).eval 1 * ‖c‖
  have hc : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr (coefficient_ne hj.1)
  have he : profile A j 0 = fun u => m * cos (k * u - c.arg) := by
    funext u
    rw [profile_zero hj, mode_phase, ← mul_assoc]
  have hcos : cos (k * t - c.arg) = 0 := by
    rw [mode_phase] at ht
    exact (mul_eq_zero.mp ht).resolve_left hc
  have hs : sin (k * t - c.arg) ≠ 0 := by
    intro hz; have := sin_sq_add_cos_sq (k * t - c.arg); simp [hz, hcos] at this
  have hm : m ≠ 0 := mul_ne_zero (base_endpoint _ _) hc
  rw [he]
  refine ⟨_, ?_, ((((hasDerivAt_id' t).const_mul (k : ℝ)).sub_const c.arg).cos.const_mul m)⟩
  exact mul_ne_zero hm (mul_ne_zero (neg_ne_zero.mpr hs) (by unfold k; positivity))

theorem invertible_scalar (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
  have he (x : ℝ) : L x = x * L 1 := by simpa using L.map_smul x (1 : ℝ)
  have hi : Function.Injective L := fun x y hxy =>
    mul_right_cancel₀ h (by rw [← he, ← he, hxy])
  have hs : Function.Surjective L := fun y => ⟨y / L 1, by rw [he, div_mul_cancel₀ _ h]⟩
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

/-- A signed polar graph: two half-arcs, with local uniqueness on both sides. -/
def Graph (H : ℝ → ℝ → ℝ) (t : ℝ) (φ : ℝ → ℝ) : Prop :=
  φ 0 = t ∧ DifferentiableAt ℝ φ 0 ∧
  ∀ᶠ w : ℝ × ℝ in 𝓝 (0, t), w.1 ≠ 0 → (H w.1 w.2 = 0 ↔ φ w.1 = w.2)

theorem graph_implicit (hj : First A j) {t : ℝ} (ht : mode (A j) (j.val + 1) t = 0) :
    ∃ φ, Graph (profile A j) t φ := by
  let F := Function.uncurry (profile A j)
  let L := fderiv ℝ F (0, t)
  have hd : HasStrictFDerivAt F L (0, t) := (profile_smooth A j).hasStrictFDerivAt one_ne_zero
  have h₀ : F (0, t) = 0 := by simp [F, profile_zero hj, ht]
  have hi : (L.comp (.inr ℝ ℝ ℝ)).IsInvertible := by
    apply invertible_scalar
    obtain ⟨b, hb, hb'⟩ := simple_mode hj ht
    have hu : HasDerivAt (fun x : ℝ => ((0 : ℝ), x)) (0, 1) t :=
      HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_id' t)
    have hv : HasDerivAt (profile A j 0) (L (0, 1)) t :=
      hd.hasFDerivAt.comp_hasDerivAt t hu
    exact (hv.unique hb').symm ▸ hb
  have he := hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
  refine ⟨hd.implicitFunctionOfProdDomain hi, he.self_of_nhds.mp rfl,
    (hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).hasFDerivAt.differentiableAt, ?_⟩
  rw [h₀] at he
  exact he.mono fun _ h _ => h

end ForgetDB.Harmonics.Signed.Gichev
