/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Analytic parametrizations of the nodal lines counted in the sphere bound -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open Real Angular.Cartesian
open Angular (Coeff mode wave radialPart harmonic q signed_path along base_endpoint)
open scoped ContDiff
variable {n : ℕ} {f : Form} {A : Fin n → Coeff} {j : Fin n}
variable {z : Sphere} {t : ℝ} {φ : ℝ → ℝ}
theorem poly_analytic (p : Polynomial ℝ) : ContDiff ℝ ω (fun t => p.eval t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a => simp only [Polynomial.eval_monomial]; fun_prop

theorem profile_analytic (A : Fin n → Coeff) (j : Fin n) :
    ContDiff ℝ ω (Function.uncurry (profile A j)) := by
  unfold Function.uncurry profile
  apply ContDiff.sum
  intro i _
  have he : ContDiff ℝ ω (fun w : ℝ × ℝ => (q i).eval (cos w.1)) :=
    (poly_analytic _).comp (contDiff_cos.comp contDiff_fst)
  unfold mode
  fun_prop

/-- Every local graph used in the count is real analytic in signed radius. -/
theorem analytic_angle (hf : Harmonic n f) (hfn : f ≠ 0) (hz : value f z = 0)
    (hφ : Graph (alongRay f z) t φ) : ContDiffAt ℝ ω φ 0 := by
  have hF := frame_harmonic frames z hf
  obtain ⟨A, hA⟩ := represents_of_zero hF (by rwa [frame_value])
  obtain ⟨j, hj⟩ := first_exists hF (frame_ne _ _ hfn) hA
  have ht := (graph_mode hA hj).mp ⟨φ, hφ⟩
  let F := Function.uncurry (profile A j)
  let L := fderiv ℝ F (0, t)
  have hs : ContDiffAt ℝ ω F (0, t) := (profile_analytic A j).contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hd := hs.hasStrictFDerivAt_fderiv hn
  have h₀ : F (0, t) = 0 := by simp [F, profile_zero hj, ht]
  have hi : (L.comp (.inr ℝ ℝ ℝ)).IsInvertible := by
    apply invertible_scalar
    obtain ⟨b, hb, hb'⟩ := simple_mode hj ht
    have hu : HasDerivAt (fun x : ℝ => ((0 : ℝ), x)) (0, 1) t :=
      HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_id' t)
    have hv : HasDerivAt (profile A j 0) (L (0, 1)) t :=
      hd.hasFDerivAt.comp_hasDerivAt t hu
    exact (hv.unique hb').symm ▸ hb
  have hh : Graph (profile A j) t (hs.implicitFunction hn hi) := by
    refine ⟨hs.implicitFunction_apply_self hn hi,
      (hs.contDiffAt_implicitFunction hn hi).differentiableAt hn, ?_⟩
    have hu := hs.eventually_apply_eq_iff_implicitFunction hn hi
    rw [h₀] at hu
    exact hu.mono fun _ h _ => h
  exact (hs.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq
    (graph_unique ((graph_profile hA hj).mp hφ) hh)

/-- A spherical curve in ambient coordinates with angle `φ s` at signed radius `s`. -/
def pathOf (z : Sphere) (φ : ℝ → ℝ) (s : ℝ) : Space := (ray z s (φ s)).val

/-- Unit tangent vector of angle `t` in the frame at `z`. -/
def tangentOf (z : Sphere) (t : ℝ) : Space :=
  (axesRotation frames z).symm (coords.symm ![cos t, sin t, 0])

theorem tangent_norm (z : Sphere) (t : ℝ) : ‖tangentOf z t‖ = 1 := by
  rw [tangentOf, LinearIsometryEquiv.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change cos t ^ 2 + sin t ^ 2 + (0 : ℝ) ^ 2 = 1 ^ 2
  simp [cos_sq_add_sin_sq]

theorem regular_path (hf : Harmonic n f) (hn : f ≠ 0) (hz : value f z = 0)
    (hφ : Graph (alongRay f z) t φ) :
    ContDiffAt ℝ ω (pathOf z φ) 0 ∧ HasDerivAt (pathOf z φ) (tangentOf z t) 0 := by
  have hc := analytic_angle hf hn hz hφ
  let R := (axesRotation frames z).symm.toContinuousLinearEquiv
  let Q : ℝ → Fin 3 → ℝ := fun s => polarPoint s (φ s)
  have he : pathOf z φ = R ∘ coords.symm ∘ Q := rfl
  rw [he]
  constructor
  · have hq : ContDiffAt ℝ ω Q 0 := by
      apply contDiffAt_pi.mpr
      intro i
      fin_cases i
      · change ContDiffAt ℝ ω (fun x => sin x * cos (φ x)) 0
        fun_prop
      · change ContDiffAt ℝ ω (fun x => sin x * sin (φ x)) 0
        fun_prop
      · exact contDiff_cos.contDiffAt
    exact R.contDiff.contDiffAt.comp _ (coords.symm.contDiff.contDiffAt.comp _ hq)
  · have hd := hφ.2.1.hasDerivAt
    have hq : HasDerivAt Q ![cos t, sin t, 0] 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · simpa [Q, polarPoint, hφ.1, Pi.mul_def] using (hasDerivAt_sin 0).mul hd.cos
      · simpa [Q, polarPoint, hφ.1, Pi.mul_def] using (hasDerivAt_sin 0).mul hd.sin
      · simpa [Q, polarPoint] using hasDerivAt_cos 0
    exact R.hasFDerivAt.comp_hasDerivAt _ (coords.symm.hasFDerivAt.comp_hasDerivAt _ hq)

/-- The two-sided parametrizations are analytic regular arcs. Each circle
meets each arc once on each side and has no other zeros of the form. -/
theorem smooth_cover (hf : Harmonic n f) (hn : f ≠ 0) (hz : value f z = 0) :
    ∃ φ : Directions f z → ℝ → ℝ,
      (∀ i, Graph (alongRay f z) i.val (φ i) ∧
        pathOf z (φ i) 0 = z.val ∧ AnalyticAt ℝ (pathOf z (φ i)) 0 ∧
        ‖deriv (pathOf z (φ i)) 0‖ = 1 ∧
        ∀ᶠ s in 𝓝 (0 : ℝ), alongRay f z s (φ i s) = 0) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), Function.Injective (halfArc φ s) ∧
        Set.range (halfArc φ s) = circleZeros f z s := by
  obtain ⟨φ, hφ, hc⟩ := full_cover hf hn hz
  refine ⟨φ, fun i => ?_, hc⟩
  obtain ⟨ha, hd⟩ := regular_path hf hn hz (hφ i)
  refine ⟨hφ i, ?_, ha.analyticAt, hd.deriv.symm ▸ tangent_norm z i.val, ?_⟩
  · rw [pathOf, ray_zero]
  · filter_upwards [graph_solution (hφ i)] with s hs
    by_cases h : s = 0
    · rw [h, alongRay, ray_zero]; exact hz
    exact hs h

/-- Without a finiteness hypothesis, separate the infinite case explicitly.
A finitely supported sum would be zero by convention on infinite support. -/
theorem gichev_all {g : Form} (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g) :
    Infinite (SphereZero f g) ∨
    (Finite (SphereZero f g) ∧
      2 * n ≤ ∑ᶠ z : SphereZero f g, branches f z.val * branches g z.val) := by
  rcases finite_or_infinite (SphereZero f g) with h|h
  · exact Or.inr ⟨h, gichev hn hf hg⟩
  · exact Or.inl h

/-- Count actual pairs of unoriented nodal directions at real points. -/
theorem incident_pairs {g : Form} (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    2 * n ≤ Nat.card (Σ z : SphereZero f g, Directions f z.val × Directions g z.val) := by
  classical
  obtain ⟨hfn, hgn, _⟩ := harmonic_coprime hf hg hn
  let : Fintype (SphereZero f g) := Fintype.ofFinite _
  let (z : SphereZero f g) : Fintype (Directions f z.val) :=
    (branches_order hf hfn z.property.1).1.fintype
  let (z : SphereZero f g) : Fintype (Directions g z.val) :=
    (branches_order hg hgn z.property.2).1.fintype
  have he := gichev hn hf hg
  rw [finsum_eq_sum_of_fintype] at he
  refine he.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.card_prod, branches, branches, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- At one-branch zeros the same lower bound counts distinct sphere points. -/
theorem one_branch {g : Form} (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)]
    (h : ∀ z : SphereZero f g, branches f z.val = 1 ∧ branches g z.val = 1) :
    2 * n ≤ Nat.card (SphereZero f g) := by
  let : Fintype (SphereZero f g) := Fintype.ofFinite _
  have he := gichev hn hf hg
  rw [finsum_eq_sum_of_fintype] at he
  simpa [fun z => (h z).1, fun z => (h z).2, Nat.card_eq_fintype_card] using he

end ForgetDB.Harmonics.Signed.Gichev
