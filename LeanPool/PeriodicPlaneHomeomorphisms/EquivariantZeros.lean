/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.UrysohnsLemma

/-!
# Equivariant functions on the plane with finitely many zeros

Let `g` be a homeomorphism of `ℂ` with `g^p = 1`, `ζ` a complex number with `ζ^p = 1`, and `f` a
continuous function with `f(g z) = ζ f(z)`. If the zeros of `f` in a closed invariant set `B` form a
compact set on which `g`, …, `g^{p-1}` have no fixed point, then `f` can be changed on a bounded
set, with the same relation, so that its zeros in `B` are finite in number and are not fixed by
`g`, …, `g^{p-1}`: `exists_finite_zeros`.

The proof covers the zeros by finitely many discs which are disjoint from their transforms, and
changes the function on one disc and its transforms at a time (`exists_step`). On a disc the new
function is the cone on its values on the boundary circle, on which it was first made nonzero.
-/

@[expose] public noncomputable section

namespace LeanPool.PeriodicPlaneHomeomorphisms

open Set Filter Topology Metric

/-! ### One disc -/

/-- A continuous function can be changed near its zeros on a circle, so as to have no zeros
there. -/
theorem exists_ne_on_sphere {f : ℂ → ℂ} (hf : Continuous f) (a : ℂ) {r : ℝ} {V : Set ℂ}
    (hV : IsOpen V) (h : ∀ z ∈ sphere a r, f z = 0 → z ∈ V) :
    ∃ f' : ℂ → ℂ, Continuous f' ∧ (∀ z ∉ V, f' z = f z) ∧ ∀ z ∈ sphere a r, f' z ≠ 0 := by
  -- a bound for `f` on the circle outside of `V`
  obtain ⟨δ, hδ, hb⟩ : ∃ δ > 0, ∀ z ∈ sphere a r, ‖f z‖ ≤ δ → z ∈ V := by
    rcases (sphere a r \ V).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz _ => by_contra fun h1 =>
        (eq_empty_iff_forall_notMem.1 he z ⟨hz, h1⟩).elim⟩
    · obtain ⟨z₀, hz₀, hm⟩ := ((isCompact_sphere a r).diff hV).exists_isMinOn hne
        hf.norm.continuousOn
      have h1 : 0 < ‖f z₀‖ := norm_pos_iff.2 fun h2 => hz₀.2 (h z₀ hz₀.1 h2)
      refine ⟨‖f z₀‖ / 2, half_pos h1, fun z hz h2 => by_contra fun h3 => ?_⟩
      have h4 : ‖f z₀‖ ≤ ‖f z‖ := hm ⟨hz, h3⟩
      linarith
  obtain ⟨χ, h1, h2, h3⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl
    (isClosed_sphere.inter (isClosed_le hf.norm (continuous_const (y := δ))))
    (disjoint_left.2 fun z hz hz' => hz (hb z hz'.1 hz'.2))
  obtain ⟨P, hP, hPf, -⟩ := hf.exists_contDiff_approx 1 (continuous_const (y := δ / 4))
    fun _ => by positivity
  let c (t : ℝ) : ℂ := P (circleMap a r t)
  have hc : Differentiable ℝ c :=
    (hP.differentiable (by simp)).comp (differentiable_circleMap a r)
  obtain ⟨e, he, he'⟩ := (hc.dense_compl_range_of_finrank_lt_finrank (by
    rw [Module.finrank_self, Complex.finrank_real_complex]
    exact one_lt_two)).exists_dist_lt 0
    (show 0 < δ / 4 by positivity)
  rw [dist_zero_left] at he'
  refine ⟨fun z => f z + χ z * (P z - e - f z), ?_, fun z hz => ?_, fun z hz h4 => ?_⟩
  · exact hf.add ((Complex.continuous_ofReal.comp χ.continuous).mul
      ((hP.continuous.sub continuous_const).sub hf))
  · have h4 : χ z = 0 := h1 hz
    simp [h4]
  · by_cases h5 : ‖f z‖ ≤ δ
    · have h6 : χ z = 1 := h2 ⟨hz, h5⟩
      obtain ⟨t, rfl⟩ : z ∈ range (circleMap a r) := by
        rwa [range_circleMap, abs_of_nonneg (nonneg_of_mem_sphere hz)]
      beta_reduce at h4
      rw [h6, Complex.ofReal_one, one_mul, add_sub_cancel, sub_eq_zero] at h4
      exact he ⟨t, h4⟩
    · have h6 : ‖(χ z : ℂ) * (P z - e - f z)‖ ≤ δ / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h3 z).1]
        have h7 : ‖P z - e - f z‖ ≤ δ / 4 + δ / 4 := by
          rw [show P z - e - f z = (P z - f z) - e by ring]
          refine (norm_sub_le _ _).trans (add_le_add ?_ he'.le)
          rw [← dist_eq_norm]
          exact (hPf z).le
        nlinarith [(h3 z).1, (h3 z).2, norm_nonneg (P z - e - f z)]
      have h7 : f z = -((χ z : ℂ) * (P z - e - f z)) := eq_neg_of_add_eq_zero_left h4
      rw [h7, norm_neg] at h5
      linarith

/-- The cone on the values on a circle: a continuous function without zeros on the circle with
centre `a` and radius `r` can be changed inside, so that `a` is its only zero there. -/
theorem exists_cone {f : ℂ → ℂ} (hf : Continuous f) (a : ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ sphere a r, f z ≠ 0) :
    ∃ f' : ℂ → ℂ, Continuous f' ∧ (∀ z ∉ closedBall a r, f' z = f z) ∧
      ∀ z ∈ closedBall a r, f' z = 0 → z = a := by
  classical
  let c (z : ℂ) : ℂ := (‖z - a‖ / r : ℝ) * f (a + (r / ‖z - a‖ : ℝ) * (z - a))
  have hs : ∀ z ≠ a, a + (r / ‖z - a‖ : ℝ) * (z - a) ∈ sphere a r := fun z hz => by
    have h1 := norm_pos_iff.2 (sub_ne_zero.2 hz)
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h1.ne']
  have hc : Continuous c := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z = a
    · subst hz
      obtain ⟨M, hM⟩ := ((isCompact_sphere z r).image hf).isBounded.exists_norm_le
      have h1 : ∀ w, ‖c w‖ ≤ ‖w - z‖ / r * M := fun w => by
        by_cases hw : w = z
        · simp [c, hw]
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hM _ ⟨_, hs w hw, rfl⟩) (by positivity)
      have h2 : c z = 0 := by simp [c]
      rw [ContinuousAt, h2]
      refine squeeze_zero_norm h1 ?_
      have h3 : Continuous fun w : ℂ => ‖w - z‖ / r * M := by fun_prop
      simpa using h3.tendsto z
    · have h1 : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
      refine ContinuousAt.mul (by fun_prop) (hf.continuousAt.comp ?_)
      refine continuousAt_const.add (ContinuousAt.mul ?_ (by fun_prop))
      exact Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div (by fun_prop) h1)
  have hcs : ∀ z ∈ sphere a r, c z = f z := fun z hz => by
    have h1 : ‖z - a‖ = r := mem_sphere_iff_norm.1 hz
    have h2 : (r : ℂ) / r = 1 := div_self (Complex.ofReal_ne_zero.2 hr.ne')
    simp [c, h1, h2]
  refine ⟨fun z => if dist z a ≤ r then c z else f z, ?_, fun z hz => ite_eq_right hz,
    fun z hz h1 => ?_⟩
  · exact Continuous.if_le hc hf (by fun_prop) continuous_const fun z hz => hcs z hz
  · replace h1 : c z = 0 := (ite_eq_left (c := dist z a ≤ r) hz).symm.trans h1
    by_contra hza
    refine mul_ne_zero ?_ (h _ (hs z hza)) h1
    rw [Complex.ofReal_ne_zero]
    exact (div_pos (norm_pos_iff.2 (sub_ne_zero.2 hza)) hr).ne'

/-! ### Equivariance -/

section Equivariant

variable {g : ℂ ≃ₜ ℂ} {p : ℕ} {ζ : ℂ}

/-- The sum of the transforms of a function under the powers of `g`. -/
def equivariantSum (g : ℂ ≃ₜ ℂ) (p : ℕ) (ζ : ℂ) (D : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range p, ζ⁻¹ ^ k * D (g^[k] z)

theorem continuous_iterate (g : ℂ ≃ₜ ℂ) (k : ℕ) : Continuous g^[k] := g.continuous.iterate k

theorem continuous_equivariantSum {D : ℂ → ℂ} (hD : Continuous D) :
Continuous (equivariantSum g p ζ D) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (hD.comp (continuous_iterate g k))

theorem equivariantSum_apply (hg : ∀ z, g^[p] z = z) (hζ : ζ ^ p = 1) (h0 : ζ ≠ 0) (D : ℂ → ℂ)
    (z : ℂ) : equivariantSum g p ζ D (g z) = ζ * equivariantSum g p ζ D z := by
  let h (k : ℕ) : ℂ := ζ⁻¹ ^ k * D (g^[k] z)
  have h1 : h p = h 0 := by simp [h, hg, hζ]
  have h2 : ∑ k ∈ Finset.range p, h (k + 1) = ∑ k ∈ Finset.range p, h k := by
    have h3 := Finset.sum_range_succ h p
    rw [Finset.sum_range_succ', h1] at h3
    exact add_right_cancel h3
  have h4 : ∀ k, ζ⁻¹ ^ k * D (g^[k] (g z)) = ζ * h (k + 1) := fun k => by
    simp only [h, ← Function.iterate_succ_apply, pow_succ]
    field_simp
  rw [equivariantSum, Finset.sum_congr rfl fun k _ => h4 k, ← Finset.mul_sum, h2]
  rfl

theorem equivariant_iterate {f : ℂ → ℂ} (h : ∀ z, f (g z) = ζ * f z) (k : ℕ) (z : ℂ) :
    f (g^[k] z) = ζ ^ k * f z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', h, ih, pow_succ]; ring

/-- The points some transform of which is in `X`. -/
def orbitSet (g : ℂ ≃ₜ ℂ) (X : Set ℂ) : Set ℂ := {z | ∃ k : ℕ, g^[k] z ∈ X}

theorem subset_orbitSet (X : Set ℂ) : X ⊆ orbitSet g X := fun _ h => ⟨0, h⟩

theorem mem_orbitSet_iff (hp : 0 < p) (hg : ∀ z, g^[p] z = z) {X : Set ℂ} {z : ℂ} :
    g z ∈ orbitSet g X ↔ z ∈ orbitSet g X := by
  refine ⟨fun ⟨k, hk⟩ => ⟨k + 1, hk⟩, fun ⟨k, hk⟩ => ⟨k + (p - 1), ?_⟩⟩
  rw [← Function.iterate_succ_apply, show (k + (p - 1)).succ = k + p by omega,
    Function.iterate_add_apply, hg]
  exact hk

theorem isOpen_orbitSet {X : Set ℂ} (hX : IsOpen X) : IsOpen (orbitSet g X) := by
  rw [show orbitSet g X = ⋃ k : ℕ, g^[k] ⁻¹' X by ext; simp [orbitSet]]
  exact isOpen_iUnion fun k => hX.preimage (continuous_iterate g k)

theorem iterate_mod (hg : ∀ z, g^[p] z = z) (k : ℕ) (z : ℂ) : g^[k % p] z = g^[k] z :=
  Function.IsPeriodicPt.iterate_mod_apply (hg z) k

theorem orbitSet_eq (hp : 0 < p) (hg : ∀ z, g^[p] z = z) (X : Set ℂ) :
    orbitSet g X = ⋃ k ∈ Finset.range p, g^[k] ⁻¹' X := by
  ext z
  simp only [orbitSet, mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_preimage, exists_prop]
  exact ⟨fun ⟨k, hk⟩ => ⟨k % p, Nat.mod_lt _ hp, by rwa [iterate_mod hg]⟩,
    fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩

theorem isClosed_orbitSet (hp : 0 < p) (hg : ∀ z, g^[p] z = z) {X : Set ℂ} (hX : IsClosed X) :
    IsClosed (orbitSet g X) := by
  rw [orbitSet_eq hp hg]
  exact (Finset.range p).finite_toSet.isClosed_biUnion fun k _ =>
    hX.preimage (continuous_iterate g k)

theorem finite_orbitSet (hp : 0 < p) (hg : ∀ z, g^[p] z = z) {X : Set ℂ} (hX : X.Finite) :
    (orbitSet g X).Finite := by
  rw [orbitSet_eq hp hg]
  exact (Finset.range p).finite_toSet.biUnion fun k _ =>
    hX.preimage (g.injective.iterate k).injOn

theorem isCompact_orbitSet (hp : 0 < p) (hg : ∀ z, g^[p] z = z) {X : Set ℂ} (hX : IsCompact X) :
    IsCompact (orbitSet g X) := by
  rw [orbitSet_eq hp hg]
  refine (Finset.range p).finite_toSet.isCompact_biUnion fun k hk => ?_
  clear hk
  induction k with
  | zero => exact hX
  | succ k ih =>
    rw [Function.iterate_succ, preimage_comp]
    exact g.isCompact_preimage.2 ih

/-- One step of the construction: `f` is changed on the transforms of a small disc, so as to have
finitely many zeros on the transforms of a smaller one, and still finitely many on `C`. -/
theorem exists_step (hp : 0 < p) (hg : ∀ z, g^[p] z = z) (hζ : ζ ^ p = 1) (h0 : ζ ≠ 0)
    {f : ℂ → ℂ} (hf : Continuous f) (hfg : ∀ z, f (g z) = ζ * f z) {a : ℂ} {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) (hd : ∀ k, 0 < k → k < p → ∀ z ∈ ball a R, g^[k] z ∉ ball a R)
    {W C : Set ℂ} (hW : IsOpen W) (hWg : ∀ z, g z ∈ W → z ∈ W) (haW : a ∈ W)
    (hfW : ∀ z, f z = 0 → z ∈ W) (hC : IsClosed C) (hCg : ∀ z ∈ C, g z ∈ C)
    (hfC : {z ∈ C | f z = 0}.Finite) :
    ∃ f' : ℂ → ℂ, Continuous f' ∧ (∀ z, f' (g z) = ζ * f' z) ∧ (∀ z, f' z = 0 → z ∈ W) ∧
      (∀ z ∉ orbitSet g (ball a R), f' z = f z) ∧
      {z ∈ C ∪ orbitSet g (closedBall a r) | f' z = 0}.Finite := by
  set T := {z ∈ C | f z = 0} with hT
  obtain ⟨ρ, ⟨hρ, hρR⟩, hρT⟩ : ∃ ρ ∈ Ioo r R, ρ ∉ (dist · a) '' T :=
    (Ioo_infinite hrR).exists_notMem_finite (hfC.image _)
  have hWk : ∀ (k : ℕ) (z : ℂ), g^[k] z ∈ W → z ∈ W := fun k => by
    induction k with
    | zero => exact fun _ h => h
    | succ k ih => exact fun z h => hWg _ (ih _ h)
  have hCk : ∀ (k : ℕ) (z : ℂ), z ∈ C → g^[k] z ∈ C := fun k => by
    induction k with
    | zero => exact fun _ h => h
    | succ k ih => exact fun z h => ih _ (hCg _ h)
  let V := W ∩ Cᶜ ∩ ball a R
  obtain ⟨F₁, hF₁, hF₁V, hF₁s⟩ := exists_ne_on_sphere hf a (r := ρ) (V := V)
    ((hW.inter hC.isOpen_compl).inter isOpen_ball) fun z hz h1 =>
      ⟨⟨hfW z h1, fun h2 => hρT ⟨z, ⟨h2, h1⟩, hz⟩⟩, by
        rw [mem_ball, mem_sphere.1 hz]; exact hρR⟩
  obtain ⟨F₂, hF₂, hF₂F, hF₂a⟩ := exists_cone hF₁ a (hr.trans hρ) hF₁s
  have hF₂f : ∀ z ∉ ball a R, F₂ z = f z := fun z hz => by
    rw [hF₂F z fun h1 => hz (closedBall_subset_ball hρR h1), hF₁V z fun h1 => hz h1.2]
  let f' (z : ℂ) : ℂ := f z + equivariantSum g p ζ (fun w => F₂ w - f w) z
  have hf'g : ∀ z, f' (g z) = ζ * f' z := fun z => by
    simp only [f']
    rw [hfg, equivariantSum_apply hg hζ h0]
    ring
  have hball : ∀ z ∈ ball a R, f' z = F₂ z := fun z hz => by
    have h1 : equivariantSum g p ζ (fun w => F₂ w - f w) z = F₂ z - f z := by
      rw [equivariantSum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hp)]
      · simp
      · intro k hk hk0
        rw [hF₂f _ (hd k (Nat.pos_of_ne_zero hk0) (Finset.mem_range.1 hk) z hz), sub_self,
          mul_zero]
    simp only [f']
    rw [h1, add_sub_cancel]
  have hoff : ∀ z ∉ orbitSet g (ball a R), f' z = f z := fun z hz => by
    have h1 : equivariantSum g p ζ (fun w => F₂ w - f w) z = 0 :=
      Finset.sum_eq_zero fun k _ => by
        beta_reduce
        rw [hF₂f _ fun h2 => hz ⟨k, h2⟩, sub_self, mul_zero]
    simp only [f']
    rw [h1, add_zero]
  -- the zeros on the transforms of the disc
  have hzero : ∀ z, f' z = 0 → ∀ k, g^[k] z ∈ ball a R →
      g^[k] z = a ∨ g^[k] z ∉ closedBall a ρ ∧ F₁ (g^[k] z) = 0 := fun z hz k hk => by
    have h1 : F₂ (g^[k] z) = 0 := by
      rw [← hball _ hk, equivariant_iterate hf'g, hz, mul_zero]
    by_cases h2 : g^[k] z ∈ closedBall a ρ
    · exact Or.inl (hF₂a _ h2 h1)
    · exact Or.inr ⟨h2, by rwa [← hF₂F _ h2]⟩
  refine ⟨f', hf.add (continuous_equivariantSum (hF₂.sub hf)), hf'g, fun z hz => ?_, hoff, ?_⟩
  · by_cases h1 : z ∈ orbitSet g (ball a R)
    · obtain ⟨k, hk⟩ := h1
      refine hWk k z ?_
      rcases hzero z hz k hk with h2 | ⟨-, h2⟩
      · rwa [h2]
      · by_cases h3 : g^[k] z ∈ V
        · exact h3.1.1
        · exact hfW _ (by rwa [← hF₁V _ h3])
    · exact hfW z (by rwa [← hoff z h1])
  · refine (hfC.union (finite_orbitSet hp hg (hfC.insert a))).subset ?_
    rintro z ⟨h1 | ⟨k, hk⟩, hz⟩
    · by_cases h2 : z ∈ orbitSet g (ball a R)
      · obtain ⟨k, hk⟩ := h2
        refine Or.inr ⟨k, ?_⟩
        rcases hzero z hz k hk with h2 | ⟨-, h2⟩
        · exact Or.inl h2
        · have h3 : g^[k] z ∉ V := fun h4 => h4.1.2 (hCk k z h1)
          exact Or.inr ⟨hCk k z h1, by rwa [← hF₁V _ h3]⟩
      · exact Or.inl ⟨h1, by rwa [← hoff z h2]⟩
    · refine Or.inr ⟨k, ?_⟩
      rcases hzero z hz k (closedBall_subset_ball hrR hk) with h2 | ⟨h2, -⟩
      · exact Or.inl h2
      · exact (h2 (closedBall_subset_closedBall hρ.le hk)).elim

/-- An equivariant function can be changed on a bounded set, so as to have finitely many zeros in
`B`. -/
theorem exists_finite_zeros (hp : 0 < p) (hg : ∀ z, g^[p] z = z) (hζ : ζ ^ p = 1) (h0 : ζ ≠ 0)
    {f : ℂ → ℂ} (hf : Continuous f) (hfg : ∀ z, f (g z) = ζ * f z) {B : Set ℂ} (hB : IsClosed B)
    (hBg : ∀ z, z ∈ B → g z ∈ B) (hK : IsCompact {z ∈ B | f z = 0})
    (hfix : ∀ z ∈ B, f z = 0 → ∀ k, 0 < k → k < p → g^[k] z ≠ z) :
    ∃ f' : ℂ → ℂ, Continuous f' ∧ (∀ z, f' (g z) = ζ * f' z) ∧ {z ∈ B | f' z = 0}.Finite ∧
      (∀ z ∈ B, f' z = 0 → ∀ k, 0 < k → k < p → g^[k] z ≠ z) ∧
      ∀ᶠ z in cocompact ℂ, f' z = f z := by
  have h1 : ∀ z ∈ {z ∈ B | f z = 0}, ∃ R > 0, ∀ k, 0 < k → k < p →
      ∀ w ∈ ball z R, g^[k] w ∉ ball z R := fun z hz => by
    have h2 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.range p, 0 < k →
        ∀ w ∈ ball z R, g^[k] w ∉ ball z R := by
      refine (Finset.eventually_all _).2 fun k hk => ?_
      by_cases hk0 : 0 < k
      · have hd := dist_pos.2 (hfix z hz.1 hz.2 k hk0 (Finset.mem_range.1 hk))
        obtain ⟨δ, hδ, h3⟩ := Metric.continuousAt_iff.1 (continuous_iterate g k).continuousAt _
          (half_pos hd)
        filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (half_pos hd))] with R hR _ w hw hw'
        have h4 := h3 (hw.trans (hR.2.trans_le (min_le_left _ _)))
        have h5 : dist (g^[k] w) z < dist (g^[k] z) z / 2 :=
          hw'.trans (hR.2.trans_le (min_le_right _ _))
        have h6 := dist_triangle_left (g^[k] z) z (g^[k] w)
        linarith
      · exact .of_forall fun R h => (hk0 h).elim
    obtain ⟨R, hR, hR'⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨R, hR', fun k hk hk' => hR k (Finset.mem_range.2 hk') hk⟩
  choose! R hR hRd using h1
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun z => ball z (R z / 2)) fun z hz =>
    ball_mem_nhds z (half_pos (hR z hz))
  let O : Set ℂ := ⋃ a ∈ t, orbitSet g (ball a (R a / 2))
  let W : Set ℂ := O ∪ Bᶜ
  have hO : IsOpen O := isOpen_biUnion fun a _ => isOpen_orbitSet isOpen_ball
  have hBg' : ∀ z, g z ∈ B → z ∈ B := fun z hz => by
    have h2 : ∀ k : ℕ, g^[k] (g z) ∈ B := fun k => by
      induction k with
      | zero => exact hz
      | succ k ih => rw [Function.iterate_succ_apply']; exact hBg _ ih
    have h3 := h2 (p - 1)
    rwa [← Function.iterate_succ_apply, show (p - 1).succ = p by omega, hg] at h3
  have hWg : ∀ z, g z ∈ W → z ∈ W := by
    rintro z (h2 | h2)
    · obtain ⟨a, ha, h3⟩ := mem_iUnion₂.1 h2
      exact Or.inl (mem_iUnion₂.2 ⟨a, ha, (mem_orbitSet_iff hp hg).1 h3⟩)
    · exact Or.inr fun h3 => h2 (hBg z h3)
  have hfW : ∀ z, f z = 0 → z ∈ W := fun z hz => by
    by_cases h2 : z ∈ B
    · obtain ⟨a, ha, h3⟩ := mem_iUnion₂.1 (ht ⟨h2, hz⟩)
      exact Or.inl (mem_iUnion₂.2 ⟨a, ha, subset_orbitSet _ h3⟩)
    · exact Or.inr h2
  -- the induction
  have key : ∀ s : Finset ℂ, s ⊆ t → ∃ f' : ℂ → ℂ, Continuous f' ∧
      (∀ z, f' (g z) = ζ * f' z) ∧ (∀ z, f' z = 0 → z ∈ W) ∧
      (∀ᶠ z in cocompact ℂ, f' z = f z) ∧
      {z ∈ ⋃ a ∈ s, orbitSet g (closedBall a (R a / 2)) | f' z = 0}.Finite := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨f, hf, hfg, hfW, .of_forall fun _ => rfl, by simp⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨f₁, k1, k2, k3, k4, k5⟩ := ih ((Finset.subset_insert _ _).trans hs)
      have hat : a ∈ t := hs (Finset.mem_insert_self _ _)
      have hRa := hR a (htK a hat)
      obtain ⟨f₂, m1, m2, m3, m4, m5⟩ := exists_step hp hg hζ h0 k1 k2 (half_pos hRa)
        (half_lt_self hRa) (hRd a (htK a hat)) (hO.union hB.isOpen_compl) hWg
        (Or.inl (mem_iUnion₂.2 ⟨a, hat, subset_orbitSet _ (mem_ball_self (half_pos hRa))⟩)) k3
        (s.finite_toSet.isClosed_biUnion fun a _ => isClosed_orbitSet hp hg isClosed_closedBall)
        (fun z hz => by
          obtain ⟨b, hb, h3⟩ := mem_iUnion₂.1 hz
          exact mem_iUnion₂.2 ⟨b, hb, (mem_orbitSet_iff hp hg).2 h3⟩) k5
      refine ⟨f₂, m1, m2, m3, ?_, ?_⟩
      · have h3 := (isCompact_orbitSet hp hg (isCompact_closedBall a (R a))).compl_mem_cocompact
        filter_upwards [k4, h3] with z hz hz'
        rw [← hz]
        exact m4 z fun ⟨k, h4⟩ => hz' ⟨k, ball_subset_closedBall h4⟩
      · rw [Finset.set_biUnion_insert, union_comm]
        exact m5
  obtain ⟨f', k1, k2, k3, k4, k5⟩ := key t subset_rfl
  have hzO : ∀ z ∈ B, f' z = 0 → z ∈ O := fun z hz h2 => (k3 z h2).resolve_right fun h3 => h3 hz
  refine ⟨f', k1, k2, k5.subset fun z hz => ⟨?_, hz.2⟩, fun z hz h2 k hk hk' h3 => ?_, k4⟩
  · obtain ⟨a, ha, k, h3⟩ := mem_iUnion₂.1 (hzO z hz.1 hz.2)
    exact mem_iUnion₂.2 ⟨a, ha, k, ball_subset_closedBall h3⟩
  · obtain ⟨a, ha, j, h4⟩ := mem_iUnion₂.1 (hzO z hz h2)
    have h5 : g^[j] z ∈ ball a (R a) := ball_subset_ball (half_le_self (hR a (htK a ha)).le) h4
    refine hRd a (htK a ha) k hk hk' _ h5 ?_
    rwa [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h3]

end Equivariant

end LeanPool.PeriodicPlaneHomeomorphisms
