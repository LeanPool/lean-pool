/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Expansion
public import LeanPool.LiYau.Vector.Bump

/-! # Inverting the parabolic principal symbol near compact sets -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm.Parabolic
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X}
local notation "P" => ℝ × (X →L[ℝ] ℝ)
variable {f g : (ℝ × X) → ℂ} {p : ℝ × (X →L[ℝ] ℝ)} {r : ℝ}

variable [Fintype ι]

/-- The condition that the field values have trivial common annihilator at the point. -/
def Spanning (Y : ι → Field J X) (x : X) :=
  ∀ l : X →L[ℝ] ℝ, (∀ i, l ((Y i).val x) = 0) → l = 0

/-- The unit space of parabolically normalized time and spatial covectors. -/
def directions (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (ℝ × (X →L[ℝ] ℝ)) :=
  {p | |p.1| + ‖p.2‖^2 = 1}

theorem nonzero (i : p ∈ directions X) {z : D} (h : Spanning Y z.2) :
    principal Y p z ≠ 0 := by
  have e : principal Y p z =
      Complex.I * p.1 - ((∑ j, (p.2 ((Y j).val z.2))^2 : ℝ) : ℂ) := by
    simp [principal,symbol,mul_pow,Complex.I_sq]
    ring
  rw [e]
  intro b
  have a : p.1 = 0 := by simpa [-Complex.ofReal_sum] using congrArg Complex.im b
  have t : ∑ j, (p.2 ((Y j).val z.2))^2 = 0 := by
    rw [a] at b
    simpa [-Complex.ofReal_sum] using b
  have l : p.2 = 0 := h p.2 fun j => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp t j
      (Finset.mem_univ _)
    simpa using this
  simp [directions,a,l] at i

theorem principal_smooth (Y : ι → Field J X) :
    ContDiff ℝ ∞ (Function.uncurry (principal Y)) := by
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_fst.comp contDiff_fst))).add (ContDiff.sum fun i _ => (symbol_smooth (Y i)).pow 2)

variable [FiniteDimensional ℝ X]

theorem compact_directions (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] : IsCompact (directions X) := by
  apply (isCompact_closedBall (0 : ℝ × (X →L[ℝ] ℝ)) 1).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  intro p h
  change |p.1| + ‖p.2‖^2 = 1 at h
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
  exact max_le (by nlinarith) (by nlinarith [abs_nonneg p.1])


theorem local_inverse {K : Set X} (k : IsCompact K) {a : X → ℂ} (c : ContDiff ℝ ∞ a)
    (s : K ⊆ {y | a y ≠ 0}) :
    ∃ B : X → ℂ, ContDiff ℝ ∞ B ∧ ∀ x ∈ K, a x * B x = 1 := by
  obtain ⟨χ,d,_,b,_,j⟩ := bump 𝓘(ℝ,X) k (isOpen_ne_fun c.continuous continuous_const) s
  refine ⟨fun y => (χ y : ℂ) * (a y)⁻¹,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases v : y ∈ tsupport χ
    · exact (Complex.ofRealCLM.contDiff.comp d.contDiff).contDiffAt.mul
        (c.contDiffAt.inv (b v))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp v] with z l
    simp [show χ z = 0 from l]
  intro x i
  have m : χ x = 1 := (j x i).eq_of_nhds
  change a x * ((χ x : ℂ) * (a x)⁻¹) = 1
  rw [m,Complex.ofReal_one,one_mul,mul_inv_cancel₀ (s i)]

theorem reciprocal {K : Set (ℝ × X)} (k : IsCompact K)
    (h : ∀ z ∈ K, Spanning Y z.2) :
    ∃ B : P → D → ℂ, ContDiff ℝ ∞ B.uncurry ∧
      ∀ p ∈ directions X, ∀ z ∈ K, principal Y p z * B p z = 1 := by
  let a := (principal Y).uncurry
  have c := principal_smooth Y
  have s : directions X ×ˢ K ⊆ {y | a y ≠ 0} :=
    fun y i => nonzero i.1 (h _ i.2)
  obtain ⟨B,d,j⟩ := local_inverse ((compact_directions X).prod k) c s
  exact ⟨Function.curry B,d,fun p i z l => j (p,z) ⟨i,l⟩⟩

end
end LiYau.VectorForm.Parabolic
