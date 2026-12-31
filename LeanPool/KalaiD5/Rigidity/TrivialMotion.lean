/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import LeanPool.KalaiD5.Rigidity.Framework

/-!
# Equilibrium loads as an annihilator; trivial motions vanishing on hyperplanes

There are no new definitions. A *velocity* is a map `u : E → Module.Dual ℝ E`, paired with a load
`f` by `f.sum (fun y v => u y v)`. A *trivial motion* is explicit data: a linear map
`β : E →ₗ[ℝ] Module.Dual ℝ E` with `∀ y, β y y = 0` (alternating) and a functional
`b : Module.Dual ℝ E`; it acts by `y ↦ β y + b`. The set `M(Y)` is the set of
velocities `y ↦ β y + b + n y` with `(β, b)` trivial and `n y ∈ (vectorSpan ℝ Y)^0` for `y ∈ Y`.

* `mem_eqLoads_iff_forall_trivialMotion`: a load supported on `Y` is an equilibrium load iff it
  pairs to zero with every velocity in `M(Y)`;
* `exists_trivialMotion_of_forall_eqLoads`: for finite `Y`, every functional on the loads supported
  on `Y` that vanishes on `Eq(Y)` is the pairing with a velocity in `M(Y)`, that is,
  `Eq(Y)^0 ⊆ M(Y)` (the double-annihilator step);
* `trivialMotion_eq_zero_of_hyperplane` and `trivialMotion_eq_zero_of_three_hyperplanes`: a trivial
  motion vanishing on an affine hyperplane, or normal to three hyperplanes through a point with
  independent normals, is zero. These two need no finite dimension and no `dim E ≥ 2`.

No inner product is used: the dual pairing replaces orthogonal complements.
-/

@[expose] public section

open Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Alternating maps

The condition `∀ y, β y y = 0` on `β : E →ₗ[ℝ] Dual ℝ E` is `LinearMap.IsAlt β`; its
antisymmetry `-β y z = β z y` is `LinearMap.IsAlt.neg`. -/

/-- The pairing of a load of zero moment with an alternating `β : E → E*` vanishes. In a basis
`e_i` with coordinate functionals `e_i^*`, `2 β y v = ∑_i (e_i^*(y) β(e_i)(v) - β(e_i)(y)
e_i^*(v))`, a sum of moments. -/
private theorem finsuppSum_apply_eq_zero_of_isAlt [FiniteDimensional ℝ E]
    {β : E →ₗ[ℝ] Dual ℝ E} (hβ : β.IsAlt) {f : E →₀ E}
    (hM : ∀ φ ψ : Dual ℝ E, f.sum (fun x v => φ x * ψ v - ψ x * φ v) = 0) :
    f.sum (fun y v => β y v) = 0 := by
  set B := Module.finBasis ℝ E
  have hexp : ∀ y v : E, β y v = ∑ i, B.coord i y * β (B i) v := by
    intro y v
    calc β y v = β (∑ i, B.repr y i • B i) v := by rw [B.sum_repr]
      _ = ∑ i, B.coord i y * β (B i) v := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          Basis.coord_apply]
  have key : ∀ y v : E,
      β y v = (1 / 2) * ∑ i, (B.coord i y * β (B i) v - β (B i) y * B.coord i v) := by
    intro y v
    rw [Finset.sum_sub_distrib, ← hexp y v]
    simp_rw [mul_comm (β (B _) y)]
    rw [← hexp v y, ← LinearMap.IsAlt.neg hβ y v]
    ring
  have hsum : f.sum (fun y v => β y v) = (1 / 2) * ∑ i,
      f.sum (fun y v => B.coord i y * β (B i) v - β (B i) y * B.coord i v) := by
    simp only [Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [key, Finset.mul_sum]
  rw [hsum, Finset.sum_eq_zero fun i _ => hM (B.coord i) (β (B i)), mul_zero]

/-! ### Equilibrium loads as an annihilator -/

/-- The annihilator lemma for `Eq(Y)`, first part. A load `f` supported on `Y` is an equilibrium
load iff it pairs to zero with every velocity `y ↦ β y + b + n y` of `M(Y)`: `(β, b)` a trivial
motion and `n y ∈ (vectorSpan ℝ Y)^0` for `y ∈ Y`. -/
theorem mem_eqLoads_iff_forall_trivialMotion [FiniteDimensional ℝ E] {Y : Set E} {f : E →₀ E}
    (hf : ↑f.support ⊆ Y) :
    f ∈ eqLoads Y ↔ ∀ β : E →ₗ[ℝ] Module.Dual ℝ E, (∀ y, β y y = 0) →
      ∀ (b : Module.Dual ℝ E) (n : E → Module.Dual ℝ E),
        (∀ y ∈ Y, n y ∈ (vectorSpan ℝ Y).dualAnnihilator) →
          f.sum (fun y v => β y v + b v + n y v) = 0 := by
  classical
  constructor
  · rintro ⟨-, hW, hF, hM⟩ β hβ b n hn
    rw [Finsupp.sum_add, Finsupp.sum_add, finsuppSum_apply_eq_zero_of_isAlt hβ hM]
    have h2 : f.sum (fun _ v => b v) = 0 := by rw [← map_finsuppSum, hF, map_zero]
    have h3 : f.sum (fun y v => n y v) = 0 := Finset.sum_eq_zero fun y hy =>
      (Submodule.mem_dualAnnihilator _).1 (hn y (hf hy)) _ (hW y)
    rw [h2, h3, add_zero, add_zero]
  · intro h
    have h0 : ∀ y ∈ Y, (0 : E → Dual ℝ E) y ∈ (vectorSpan ℝ Y).dualAnnihilator :=
      fun _ _ => zero_mem _
    refine ⟨hf, fun x => ?_, ?_, fun φ ψ => ?_⟩
    · rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := vectorSpan ℝ Y),
        Submodule.mem_dualCoannihilator]
      intro g hg
      have := h 0 (fun _ => rfl) 0 (fun y => (if y = x then (1 : ℝ) else 0) • g)
        (fun y _ => Submodule.smul_mem _ _ hg)
      rw [Finsupp.sum, Finset.sum_eq_single x (fun y _ hyx => by simp [hyx])
        (fun hx => by simp [Finsupp.notMem_support_iff.1 hx])] at this
      simpa using this
    · rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
      intro b
      have := h 0 (fun _ => rfl) b 0 h0
      simpa [map_finsuppSum] using this
    · have := h (φ.smulRight ψ - ψ.smulRight φ) (fun y => by
        simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
          smul_eq_mul, mul_comm (φ y), sub_self]) 0 0 h0
      simpa using this

/-- The annihilator lemma for `Eq(Y)`, second part: `Eq(Y)^0 ⊆ M(Y)`. For finite `Y`, a functional
`l` on the loads supported on `Y` that vanishes on `Eq(Y)` is the pairing with a velocity `y ↦ β y +
b + n y` of `M(Y)`. With `mem_eqLoads_iff_forall_trivialMotion` this gives `Eq(Y)^0 = M(Y)`. -/
theorem exists_trivialMotion_of_forall_eqLoads [FiniteDimensional ℝ E] {Y : Set E}
    (hY : Y.Finite) (l : Module.Dual ℝ (Finsupp.supported E ℝ Y))
    (hl : ∀ (f : E →₀ E) (hf : f ∈ Finsupp.supported E ℝ Y), f ∈ eqLoads Y → l ⟨f, hf⟩ = 0) :
    ∃ β : E →ₗ[ℝ] Module.Dual ℝ E, (∀ y, β y y = 0) ∧
      ∃ (b : Module.Dual ℝ E) (n : E → Module.Dual ℝ E),
        (∀ y ∈ Y, n y ∈ (vectorSpan ℝ Y).dualAnnihilator) ∧
          ∀ f : Finsupp.supported E ℝ Y, l f = (f : E →₀ E).sum (fun y v => β y v + b v + n y v)
            := by
  classical
  have := hY.to_subtype
  have : FiniteDimensional ℝ (Finsupp.supported E ℝ Y) :=
    LinearEquiv.finiteDimensional (Finsupp.supportedEquivFinsupp (M := E) (R := ℝ) Y).symm
  -- `S` is `M(Y)`, as a set of functionals on the loads supported on `Y`.
  let S : Set (Dual ℝ (Finsupp.supported E ℝ Y)) := {φ | ∃ β : E →ₗ[ℝ] Dual ℝ E,
    (∀ y, β y y = 0) ∧ ∃ (b : Dual ℝ E) (n : E → Dual ℝ E),
      (∀ y ∈ Y, n y ∈ (vectorSpan ℝ Y).dualAnnihilator) ∧
        ∀ f : Finsupp.supported E ℝ Y, φ f = (f : E →₀ E).sum (fun y v => β y v + b v + n y v)}
  have hl' : l ∈ (Submodule.span ℝ S).dualCoannihilator.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro f hf
    rw [Submodule.mem_dualCoannihilator] at hf
    refine hl f f.property ((mem_eqLoads_iff_forall_trivialMotion
      ((Finsupp.mem_supported ℝ (f : E →₀ E)).1 f.property)).2 fun β hβ b n hn => ?_)
    have := hf ((Finsupp.lsum ℝ fun y => β y + b + n y) ∘ₗ (Finsupp.supported E ℝ Y).subtype)
      (Submodule.subset_span ⟨β, hβ, b, n, hn, fun g => by
        rw [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lsum_apply]
        exact Finsupp.sum_congr fun y _ => by simp only [LinearMap.add_apply]⟩)
    exact this
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hl'
  suffices hspan : ∀ φ ∈ Submodule.span ℝ S, φ ∈ S from hspan l hl'
  intro φ hφ
  induction hφ using Submodule.span_induction with
  | mem φ h => exact h
  | zero => exact ⟨0, fun _ => rfl, 0, 0, fun _ _ => zero_mem _, fun f => by simp⟩
  | add φ₁ φ₂ _ _ h₁ h₂ =>
    obtain ⟨β₁, hβ₁, b₁, n₁, hn₁, e₁⟩ := h₁
    obtain ⟨β₂, hβ₂, b₂, n₂, hn₂, e₂⟩ := h₂
    refine ⟨β₁ + β₂, fun y => by simp [hβ₁ y, hβ₂ y], b₁ + b₂, n₁ + n₂,
      fun y hy => add_mem (hn₁ y hy) (hn₂ y hy), fun f => ?_⟩
    rw [LinearMap.add_apply, e₁, e₂, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun y _ => ?_
    simp only [LinearMap.add_apply, Pi.add_apply]
    ring
  | smul c φ _ h =>
    obtain ⟨β, hβ, b, n, hn, e⟩ := h
    refine ⟨c • β, fun y => by simp [hβ y], c • b, c • n,
      fun y hy => Submodule.smul_mem _ c (hn y hy), fun f => ?_⟩
    rw [LinearMap.smul_apply, e, smul_eq_mul, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun y _ => ?_
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-! ### Trivial motions vanishing on hyperplanes -/

/-- A trivial motion `y ↦ β y + b` that vanishes on a nonempty
affine hyperplane `A` (direction `ker ν`, `ν ≠ 0`) is zero. No finite dimension and no `dim E ≥ 2`
are needed. The proof does not use `ν ≠ 0` either (for `ν = 0`, `A = E` and step (1) already gives
`β = 0`); the hypothesis is kept so that `A` is a hyperplane. -/
theorem trivialMotion_eq_zero_of_hyperplane {β : E →ₗ[ℝ] Module.Dual ℝ E} (hβ : ∀ y, β y y = 0)
    {b : Module.Dual ℝ E} {A : AffineSubspace ℝ E} (hA : (A : Set E).Nonempty)
    {ν : Module.Dual ℝ E} (_hν : ν ≠ 0) (hdir : A.direction = LinearMap.ker ν)
    (h : ∀ a ∈ A, β a + b = 0) : β = 0 ∧ b = 0 := by
  obtain ⟨a, ha⟩ := hA
  -- (1) `β` vanishes on the direction `ker ν`.
  have hK : ∀ k, ν k = 0 → β k = 0 := by
    intro k hk
    have hk' : k ∈ A.direction := by rw [hdir]; exact hk
    have h1 := h _ (AffineSubspace.vadd_mem_of_mem_direction hk' ha)
    rw [vadd_eq_add, map_add] at h1
    calc β k = (β k + β a + b) - (β a + b) := by abel
      _ = 0 := by rw [h1, h a ha, sub_zero]
  -- (2) For `ν y ≠ 0`, write `z = (z - t y) + t y` with `z - t y ∈ ker ν`.
  have hβ0 : β = 0 := by
    ext y z
    by_cases hy : ν y = 0
    · simp [hK y hy]
    · have hk : ν (z - (ν z / ν y) • y) = 0 := by
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hy, sub_self]
      have hz : β y z = β y (z - (ν z / ν y) • y) + (ν z / ν y) * β y y := by
        simp only [map_sub, map_smul, smul_eq_mul]
        ring
      rw [hz, hβ y, ← LinearMap.IsAlt.neg hβ _ y, hK _ hk]
      simp
  -- (3) Then `b = -β a = 0`.
  refine ⟨hβ0, ?_⟩
  have := h a ha
  rwa [hβ0, LinearMap.zero_apply, zero_add] at this

/-- For three linearly independent functionals there is a vector killed by `ν 0` and `ν 2` but
not by `ν 1`. -/
private theorem exists_apply_ne_zero_of_linearIndependent {ν : Fin 3 → Dual ℝ E}
    (hind : LinearIndependent ℝ ν) : ∃ w, ν 0 w = 0 ∧ ν 2 w = 0 ∧ ν 1 w ≠ 0 := by
  by_contra H
  push Not at H
  have hmem : ν 1 ∈ Submodule.span ℝ (Set.range fun i : {i : Fin 3 // i ≠ 1} => ν i) := by
    refine mem_span_of_iInf_ker_le_ker fun w hw => ?_
    rw [Submodule.mem_iInf] at hw
    exact H w (hw ⟨0, by decide⟩) (hw ⟨2, by decide⟩)
  have hrange : (Set.range fun i : {i : Fin 3 // i ≠ 1} => ν i) = ν '' {i | i ≠ 1} :=
    (Set.image_eq_range ν {i | i ≠ 1}).symm
  rw [hrange] at hmem
  exact hind.notMem_span_image (by simp) hmem

/-- Let `A 0, A 1, A 2` be affine hyperplanes through a common
point `p`, with `(A j).direction = ker (ν j)` and `ν` linearly independent. A trivial motion
`y ↦ β y + b` mapping each `A j` into `ℝ ν j` is zero. -/
theorem trivialMotion_eq_zero_of_three_hyperplanes {β : E →ₗ[ℝ] Module.Dual ℝ E}
    (hβ : ∀ y, β y y = 0) {b : Module.Dual ℝ E} {A : Fin 3 → AffineSubspace ℝ E} {p : E}
    (hp : ∀ j, p ∈ A j) {ν : Fin 3 → Module.Dual ℝ E} (hind : LinearIndependent ℝ ν)
    (hdir : ∀ j, (A j).direction = LinearMap.ker (ν j))
    (h : ∀ j, ∀ a ∈ A j, β a + b ∈ Submodule.span ℝ {ν j}) : β = 0 ∧ b = 0 := by
  -- (1) The motion vanishes on `A 0 ∩ A j` for `j ≠ 0`, since `ℝ ν 0 ∩ ℝ ν j = 0`.
  have hvan : ∀ j, j ≠ 0 → ∀ a, a ∈ A 0 → a ∈ A j → β a + b = 0 := by
    intro j hj a ha0 haj
    have hdisj := hind.disjoint_span_image (s := {0}) (t := {j})
      (Set.disjoint_singleton.2 (Ne.symm hj))
    rw [Set.image_singleton, Set.image_singleton, Submodule.disjoint_def] at hdisj
    exact hdisj _ (h 0 a ha0) (h j a haj)
  have hp0 : β p + b = 0 := hvan 1 (by decide) p (hp 0) (hp 1)
  have hkill : ∀ j, j ≠ 0 → ∀ k, ν 0 k = 0 → ν j k = 0 → β k = 0 := by
    intro j hj k hk0 hkj
    have hmem : ∀ i, ν i k = 0 → k +ᵥ p ∈ A i := fun i hki =>
      AffineSubspace.vadd_mem_of_mem_direction (by rw [hdir]; exact hki) (hp i)
    have := hvan j hj _ (hmem 0 hk0) (hmem j hkj)
    rw [vadd_eq_add, map_add, add_assoc, hp0, add_zero] at this
    exact this
  -- (2)-(3) `β` vanishes on `ker (ν 0) = (ker ν 0 ∩ ker ν 1) + (ker ν 0 ∩ ker ν 2)`.
  obtain ⟨w, hw0, hw2, hw1⟩ := exists_apply_ne_zero_of_linearIndependent hind
  have hK : ∀ k, ν 0 k = 0 → β k = 0 := by
    intro k hk
    set t := ν 1 k / ν 1 w
    have hk' : k = (k - t • w) + t • w := by abel
    rw [hk', map_add, map_smul, hkill 2 (by decide) w hw0 hw2, smul_zero, add_zero]
    refine hkill 1 (by decide) _ ?_ ?_
    · rw [map_sub, map_smul, hk, hw0, smul_zero, sub_zero]
    · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw1, sub_self]
  -- (4) So the motion vanishes on `A 0`; conclude by `trivialMotion_eq_zero_of_hyperplane`.
  refine trivialMotion_eq_zero_of_hyperplane hβ ⟨p, hp 0⟩ (hind.ne_zero 0) (hdir 0) fun a ha => ?_
  have hd : a -ᵥ p ∈ LinearMap.ker (ν 0) := hdir 0 ▸ AffineSubspace.vsub_mem_direction ha (hp 0)
  rw [vsub_eq_sub] at hd
  have : a = (a - p) + p := by abel
  rw [this, map_add, hK _ hd, zero_add, hp0]

end KalaiD5
