/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import Mathlib.Algebra.Lie.Prod
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RefilteredPointwiseSplitting
public import LeanPool.OrdinaryChowla.Progressions.Fourier.VerticalFrequencyIdentification
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Frequency kernels and spans on filtered Lie algebras -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open Module

theorem RationalHeightLE.inv {q : ℚ} {H : ℕ} (hq : RationalHeightLE q H) (hne : q ≠ 0) :
    RationalHeightLE q⁻¹ H := by
  have hn : q.num ≠ 0 := by
    intro hn
    apply hne
    rw [← q.num_div_den, hn, Int.cast_zero, zero_div]
  have h := rationalHeightLE_fraction (q.den : ℤ) q.num hn
    (by simpa only [Int.natAbs_natCast] using hq.2) hq.1
  have he : q⁻¹ = (q.den : ℚ) / q.num := by
    calc
      q⁻¹ = ((q.num : ℚ) / q.den)⁻¹ := congrArg Inv.inv q.num_div_den.symm
      _ = _ := inv_div _ _
  simpa only [he, Int.cast_natCast] using h

theorem exists_bounded_frequency_direction {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (η : V →ₗ[ℚ] ℚ) (hη : η ≠ 0)
    {H : ℕ} (hH : 1 ≤ H) (hheight : ∀ i, RationalHeightLE (η (b i)) H) :
    ∃ (v : V) (m : ℕ), 0 < m ∧ m ≤ H ∧ η v = 1 ∧
      (∀ i, RationalHeightLE (b.repr v i) H) ∧
      (fun i => b.repr v i) ∈ denominatorGrid m := by
  classical
  have hex : ∃ i, η (b i) ≠ 0 := by
    by_contra h
    push Not at h
    apply hη
    apply b.ext
    intro i
    exact h i
  obtain ⟨i, hi⟩ := hex
  let c := (η (b i))⁻¹
  let v := c • b i
  have hc : RationalHeightLE c H := (hheight i).inv hi
  have hcoord (j : ι) : b.repr v j = if i = j then c else 0 := by
    simp only [v, map_smul, smul_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
      eq_comm (a := j) (b := i)]
    split_ifs <;> simp
  refine ⟨v, c.den, c.den_pos, hc.2, ?_, ?_, ?_⟩
  · change η (c • b i) = 1
    rw [map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hi
  · intro j
    rw [hcoord]
    split_ifs
    · exact hc
    · exact rationalHeightLE_zero hH
  · refine ⟨fun j => if i = j then c.num else 0, ?_⟩
    intro j
    change (c.den : ℚ) * b.repr v j = ((if i = j then c.num else 0 : ℤ) : ℚ)
    rw [hcoord]
    by_cases hj : i = j
    · simp only [hj, ite_true]
      have hcden := (div_eq_iff (show (c.den : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr c.den_ne_zero)).mp
        c.num_div_den
      simpa only [mul_comm] using hcden.symm
    · simp only [hj, ite_false, mul_zero, Int.cast_zero]

end Erdos3

end

section

namespace Erdos3

theorem rationalLogHeight_nat_inv_mul (n : ℕ) (hn : 0 < n) {x : ℚ} {p : ℝ}
    (hx : rationalLogHeight x ≤ p) : rationalLogHeight ((n : ℚ)⁻¹ * x) ≤ p + n + 1 := by
  have hp : 0 ≤ p := (rationalLogHeight_nonneg x).trans hx
  have hnheight : RationalHeightLE (n : ℚ) (n + 1) := by simp [RationalHeightLE]
  have hinv := hnheight.inv (by exact_mod_cast hn.ne')
  apply rationalLogHeight_le_of_height (hinv.mul (rationalHeightLE_ceil_exp hx))
  calc
    (((n + 1) * ⌈Real.exp p⌉₊ : ℕ) : ℝ) = ((n : ℝ) + 1) * (⌈Real.exp p⌉₊ : ℝ) := by push_cast; rfl
    _ ≤ Real.exp (n : ℝ) * Real.exp (p + 1) :=
      mul_le_mul (Real.add_one_le_exp _) (ceil_exp_le_exp_add_one hp)
        (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (p + n + 1) := by rw [← Real.exp_add]; congr 1; ring

variable {L : Type*} [AddCommGroup L] [Module ℚ L]

/-- Scale the rational frequency `η` by the reciprocal of `n`. -/
noncomputable def dividedFrequency (n : ℕ) (η : L →ₗ[ℚ] ℚ) : L →ₗ[ℚ] ℚ := (n : ℚ)⁻¹ • η

theorem dividedFrequency_compensate (n : ℕ) (hn : 0 < n) (η : L →ₗ[ℚ] ℚ) :
    n • dividedFrequency n η = η := by
  ext x
  simp only [dividedFrequency, LinearMap.smul_apply, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0), one_mul]

theorem dividedFrequency_height (n : ℕ) (hn : 0 < n) (η : L →ₗ[ℚ] ℚ)
    {p : ℝ} (x : L) (hx : rationalLogHeight (η x) ≤ p) :
    rationalLogHeight (dividedFrequency n η x) ≤ p + n + 1 :=
  rationalLogHeight_nat_inv_mul n hn hx

end Erdos3

end

section

namespace Erdos3

open Module

variable {ι V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The map `x ↦ x - η x • v` projecting onto the kernel when `η v = 1`. -/
noncomputable def frequencyKernelProjection (η : V →ₗ[ℚ] ℚ) (v : V) : V →ₗ[ℚ] V :=
  LinearMap.id - η.smulRight v

@[simp] theorem frequencyKernelProjection_apply (η : V →ₗ[ℚ] ℚ) (v x : V) :
    frequencyKernelProjection η v x = x - η x • v := rfl

theorem frequencyKernelProjection_range (η : V →ₗ[ℚ] ℚ) (v : V) (hv : η v = 1) :
    LinearMap.range (frequencyKernelProjection η v) = LinearMap.ker η := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change η (y - η y • v) = 0
    simp only [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
  · intro hx
    refine ⟨x, ?_⟩
    change x - η x • v = x
    rw [show η x = 0 from hx, zero_smul, sub_zero]

theorem frequencyKernel_spanning (b : Basis ι ℚ V) (η : V →ₗ[ℚ] ℚ) (v : V) (hv : η v = 1) :
    Submodule.span ℚ (Set.range (fun i => b i - η (b i) • v)) = LinearMap.ker η := by
  change Submodule.span ℚ (Set.range (frequencyKernelProjection η v ∘ b)) = _
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
    frequencyKernelProjection_range η v hv]

theorem frequencyKernel_spanning_height (b : Basis ι ℚ V) (η : V →ₗ[ℚ] ℚ) (v : V)
    {H : ℕ} (hη : ∀ i, RationalHeightLE (η (b i)) H)
    (hv : ∀ i, RationalHeightLE (b.repr v i) H) :
    ∀ i j, RationalHeightLE (b.repr (b i - η (b i) • v) j) (2 * H ^ 2) := by
  classical
  intro i j
  rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
  have hbase : RationalHeightLE (b.repr (b i) j) 1 := by
    rw [Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact rationalHeightLE_one le_rfl
    · exact rationalHeightLE_zero le_rfl
  have h := hbase.sub ((hη i).mul (hv j))
  convert h using 1
  ring

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem realifyFunctional_eq_rid (η : V →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] V) :
    realifyFunctional η x = TensorProduct.rid ℚ ℝ (η.baseChange ℝ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r v =>
    simp only [realifyFunctional_tmul, LinearMap.baseChange_tmul, TensorProduct.rid_tmul,
      Rat.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem mem_realified_frequency_kernel_iff (η : V →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] V) :
    x ∈ (LinearMap.ker η).baseChange ℝ ↔ realifyFunctional η x = 0 := by
  rw [realification_ker, LinearMap.mem_ker, realifyFunctional_eq_rid]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    apply (TensorProduct.rid ℚ ℝ).injective
    simpa only [map_zero] using h

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

variable {V J : Type*} [AddCommGroup V] [Module ℚ V]

/-- Intersection of `P` with the kernels of the frequencies indexed by `js`. -/
def finiteFrequencyKernel (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ) :
    List J → Submodule ℚ V
  | [] => P
  | j :: js => LinearMap.ker (eta j) ⊓ finiteFrequencyKernel P eta js

theorem mem_finiteFrequencyKernel (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ)
    (js : List J) (v : V) :
    v ∈ finiteFrequencyKernel P eta js ↔ v ∈ P ∧ ∀ j ∈ js, eta j v = 0 := by
  induction js with
  | nil => simp [finiteFrequencyKernel]
  | cons j js ih =>
    simp only [finiteFrequencyKernel, Submodule.mem_inf, LinearMap.mem_ker, ih,
      List.forall_mem_cons]
    tauto

theorem finiteFrequencyKernel_le (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ) (js : List J) :
    finiteFrequencyKernel P eta js ≤ P := fun v hv =>
      (mem_finiteFrequencyKernel P eta js v).mp hv |>.1

theorem mem_real_finiteFrequencyKernel (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ)
    (js : List J) (v : ℝ ⊗[ℚ] V) :
    v ∈ (finiteFrequencyKernel P eta js).baseChange ℝ ↔
      v ∈ P.baseChange ℝ ∧ ∀ j ∈ js, realifyFunctional (eta j) v = 0 := by
  induction js with
  | nil => simp [finiteFrequencyKernel]
  | cons j js ih =>
    simp only [finiteFrequencyKernel, realification_inf, Submodule.mem_inf,
      mem_realified_frequency_kernel_iff, ih, List.forall_mem_cons]
    tauto

/-- Rational span of the listed frequencies restricted to `P`. -/
def restrictedFrequencySpan (P : Submodule ℚ V) (eta : J → V →ₗ[ℚ] ℚ) (js : List J) :
    Submodule ℚ (Module.Dual ℚ P) :=
  Submodule.span ℚ ((fun j => (eta j).comp P.subtype) '' {j | j ∈ js})

theorem mem_restrictedFrequencySpan_coannihilator (P : Submodule ℚ V)
    (eta : J → V →ₗ[ℚ] ℚ) (js : List J) (v : P) :
    v ∈ (restrictedFrequencySpan P eta js).dualCoannihilator ↔
      (v : V) ∈ finiteFrequencyKernel P eta js := by
  change v ∈ ((Submodule.span ℚ ((fun j => (eta j).comp P.subtype) ''
    {j | j ∈ js})).dualCoannihilator : Set P) ↔ _
  rw [Submodule.coe_dualCoannihilator_span, mem_finiteFrequencyKernel]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_image, LinearMap.comp_apply,
    Submodule.subtype_apply, v.property, true_and]

theorem mem_restrictedFrequencySpan_iff [FiniteDimensional ℚ V] (P : Submodule ℚ V)
    (eta : J → V →ₗ[ℚ] ℚ) (js : List J) (xi : V →ₗ[ℚ] ℚ) :
    xi.comp P.subtype ∈ restrictedFrequencySpan P eta js ↔
      ∀ v ∈ finiteFrequencyKernel P eta js, xi v = 0 := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := restrictedFrequencySpan P eta js),
    Submodule.mem_dualAnnihilator]
  constructor
  · intro h v hv
    let x : P := ⟨v, finiteFrequencyKernel_le P eta js hv⟩
    exact h x ((mem_restrictedFrequencySpan_coannihilator P eta js x).mpr hv)
  · intro h v hv
    exact h v ((mem_restrictedFrequencySpan_coannihilator P eta js v).mp hv)

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

theorem realifyFunctional_comp {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (eta : W →ₗ[ℚ] ℚ) (f : V →ₗ[ℚ] W) (x : ℝ ⊗[ℚ] V) :
    realifyFunctional (eta.comp f) x = realifyFunctional eta (f.baseChange ℝ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => simp only [realifyFunctional_tmul, LinearMap.baseChange_tmul, LinearMap.comp_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem projected_frequency_zero_on_kernel {V W Z J : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup Z] [Module ℚ Z]
    (P : Submodule ℚ V) (f : V →ₗ[ℚ] W) (g : V →ₗ[ℚ] Z)
    (eta : J → W →ₗ[ℚ] ℚ) (xi : J → Z →ₗ[ℚ] ℚ)
    (hzero : ∀ j x, x ∈ P → eta j (f x) + xi j (g x) = 0) :
    ∀ x ∈ P ⊓ LinearMap.ker g, ∀ j, eta j (f x) = 0 := by
  intro x hx j
  have h := hzero j x hx.1
  simpa only [show g x = 0 from hx.2, map_zero, add_zero] using h

theorem projected_real_frequency_zero_on_kernel {V W Z J : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup Z] [Module ℚ Z]
    (P : Submodule ℚ V) (f : V →ₗ[ℚ] W) (g : V →ₗ[ℚ] Z)
    (eta : J → W →ₗ[ℚ] ℚ) (xi : J → Z →ₗ[ℚ] ℚ)
    (hzero : ∀ j x, x ∈ P → eta j (f x) + xi j (g x) = 0) :
    ∀ x ∈ (P ⊓ LinearMap.ker g).baseChange ℝ, ∀ j,
      realifyFunctional (eta j) (f.baseChange ℝ x) = 0 := by
  intro x hx j
  have hle : P ⊓ LinearMap.ker g ≤ LinearMap.ker ((eta j).comp f) := by
    intro v hv
    exact projected_frequency_zero_on_kernel P f g eta xi hzero v hv j
  have h := (mem_realified_frequency_kernel_iff ((eta j).comp f) x).mp
    (Submodule.baseChange_mono ℝ hle hx)
  rwa [realifyFunctional_comp] at h

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem basisGradedSubmodule_iInf {ι J V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (w : ι → ℕ) (U : J → Submodule ℚ V)
    (hU : ∀ j, BasisGradedSubmodule b w (U j)) : BasisGradedSubmodule b w (⨅ j, U j) := by
  intro k x hx
  simp only [Submodule.mem_iInf] at hx ⊢
  exact fun j => hU j k x (hx j)

namespace NilpotentLieFiltration

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

theorem associatedGradedPieceMap_grade_fixed (j : ℕ) (x : F.layer j) :
    basisGradeProjection (F.associatedGradedBasis b w hF) w j (F.associatedGradedPieceMap j x) =
      F.associatedGradedPieceMap j x := by
  rw [← F.gradedPieceProjection_eq_pieceMap b w hF j x]
  apply (F.associatedGradedBasis b w hF).repr.injective
  ext i
  simp only [basisGradeProjection_repr, F.gradedPieceProjection_coordinate]
  split_ifs <;> rfl

theorem frequency_zero_on_refiltered_top (U : LieSubalgebra ℚ F.AssociatedGraded)
    (eta : L →ₗ[ℚ] ℚ)
    (hzero : ∀ x ∈ U, basisGradeProjection (F.associatedGradedBasis b w hF) w s x = x →
      F.gradedFrequency b w hF eta x = 0) :
    ∀ x ∈ F.gradedRefiltrationLayer U s, eta x = 0 := by
  intro x hx
  obtain ⟨hxs, hxU⟩ := (F.mem_gradedRefiltrationLayer U s x).mp hx
  rw [← F.gradedFrequency_top_piece b w hF eta ⟨x, hxs⟩]
  exact hzero _ hxU (F.associatedGradedPieceMap_grade_fixed b w hF s ⟨x, hxs⟩)

theorem real_frequency_zero_on_refiltered_top (U : LieSubalgebra ℚ F.AssociatedGraded)
    (eta : L →ₗ[ℚ] ℚ)
    (hzero : ∀ x ∈ U, basisGradeProjection (F.associatedGradedBasis b w hF) w s x = x →
      F.gradedFrequency b w hF eta x = 0) :
    ∀ x ∈ F.realGradedRefiltrationLayer U s, realifyFunctional eta x = 0 := by
  have hle : F.gradedRefiltrationLayer U s ≤ LinearMap.ker eta :=
    F.frequency_zero_on_refiltered_top b w hF U eta hzero
  intro x hx
  exact (mem_realified_frequency_kernel_iff eta x).mp (Submodule.baseChange_mono ℝ hle hx)

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3

open Module

variable {V I J : Type*} [AddCommGroup V] [Module ℚ V]

theorem finiteFrequencyKernel_eq_map_coannihilator (P : Submodule ℚ V)
    (eta : J → V →ₗ[ℚ] ℚ) (js : List J) :
    finiteFrequencyKernel P eta js =
      (restrictedFrequencySpan P eta js).dualCoannihilator.map P.subtype := by
  ext v
  constructor
  · intro hv
    let x : P := ⟨v, finiteFrequencyKernel_le P eta js hv⟩
    exact ⟨x, (mem_restrictedFrequencySpan_coannihilator P eta js x).mpr hv, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mem_restrictedFrequencySpan_coannihilator P eta js x).mp hx

theorem finiteFrequencyKernel_eq_of_span_eq (P : Submodule ℚ V)
    (eta : J → V →ₗ[ℚ] ℚ) (js : List J) (xi : I → V →ₗ[ℚ] ℚ) (is : List I)
    (hspan : restrictedFrequencySpan P eta js = restrictedFrequencySpan P xi is) :
    finiteFrequencyKernel P eta js = finiteFrequencyKernel P xi is := by
  rw [finiteFrequencyKernel_eq_map_coannihilator, finiteFrequencyKernel_eq_map_coannihilator, hspan]

theorem exists_restricted_frequency_basis [FiniteDimensional ℚ V] (P : Submodule ℚ V)
    (eta : J → V →ₗ[ℚ] ℚ) (js : List J) :
    ∃ m : ℕ, m ≤ finrank ℚ P ∧ ∃ indices : Fin m → J,
      (∀ i, indices i ∈ js) ∧
      LinearIndependent ℚ (fun i => (eta (indices i)).comp P.subtype) ∧
      Submodule.span ℚ (Set.range (fun i => (eta (indices i)).comp P.subtype)) =
        restrictedFrequencySpan P eta js := by
  classical
  let W := restrictedFrequencySpan P eta js
  obtain ⟨u, hu, hspan, hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    ((fun j => (eta j).comp P.subtype) '' {j | j ∈ js})
  have hex (i : Fin (finrank ℚ W)) :
      ∃ j, j ∈ js ∧ (eta j).comp P.subtype = u i := hu i
  choose indices hindices heq using hex
  have hfun : (fun i => (eta (indices i)).comp P.subtype) = u := funext heq
  refine ⟨finrank ℚ W, ?_, indices, hindices, ?_, ?_⟩
  · have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    omega
  · rw [hfun]
    exact hlin
  · rw [hfun]
    exact hspan

theorem restrictedFrequencySpan_finRange (P : Submodule ℚ V) {m : ℕ}
    (eta : Fin m → V →ₗ[ℚ] ℚ) :
    restrictedFrequencySpan P eta (List.finRange m) =
      Submodule.span ℚ (Set.range (fun i => (eta i).comp P.subtype)) := by
  unfold restrictedFrequencySpan
  congr 1
  ext x
  simp

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L W J : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing W] [LieAlgebra ℚ W]
  {s : ℕ} (F : NilpotentLieFiltration L s)
  (eta : J → L →ₗ[ℚ] ℚ) (js : List J) (partner : J → W →ₗ[ℚ] ℚ)

/-- Pairs in `F.layer s × W` on which each pivot frequency cancels its partner. -/
def joinedFrequencyTop : Submodule ℚ (L × W) :=
  finiteFrequencyKernel ((F.layer s).prod (⊤ : Submodule ℚ W))
    (fun j => (eta j).comp (LinearMap.fst ℚ L W) +
      (partner j).comp (LinearMap.snd ℚ L W)) js

theorem mem_joinedFrequencyTop (x : L × W) :
    x ∈ F.joinedFrequencyTop eta js partner ↔
      x.1 ∈ F.layer s ∧ ∀ j ∈ js, eta j x.1 + partner j x.2 = 0 := by
  rw [joinedFrequencyTop, mem_finiteFrequencyKernel]
  simp only [Submodule.mem_prod, Submodule.mem_top, and_true,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]

end Erdos3.NilpotentLieFiltration

end

end OAI
