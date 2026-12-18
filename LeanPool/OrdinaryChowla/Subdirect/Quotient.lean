/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Bracket
public import LeanPool.OrdinaryChowla.Subdirect.Alternatives

/-! # A two-step quotient with an integral alternating form

The section, determinant clearing and factor of two use logarithmic
coordinates. In the group law the central cross term is exactly the
integral alternating form.
-/

@[expose] public section
noncomputable section

/-! ## Bounded splitting at the first two commutator layers -/

section

open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- In a nonabelian nilpotent Lie algebra the first two commutator
    layers are distinct. -/
theorem comm_not_le_next (hnil : layer L s = ⊥)
    (hna : ∃ x y : L, ⁅x, y⁆ ≠ 0) :
    ¬ comm L ≤ (layer L 2).toSubmodule := by
  intro he
  have hstep : layer L 1 ≤ layer L 2 := he
  have hle (n : ℕ) : layer L 1 ≤ layer L n := by
    induction n with
    | zero => exact le_top
    | succ n ih =>
      refine hstep.trans ?_
      change layer L (1 + 1) ≤ layer L (n + 1)
      rw [layer, layer, lowerCentralSeries_succ, lowerCentralSeries_succ _ _ _ n]
      exact LieSubmodule.mono_lie_right _ ih
  obtain ⟨x, y, hxy⟩ := hna
  have h := hle s (show ⁅x, y⁆ ∈ layer L 1 from mem_comm _ _)
  rw [hnil, LieSubmodule.mem_bot] at h
  exact hxy h

/-- In the basis b the first k coordinates describe the abelianization,
    and coordinate k vanishes on the third term of the lower central series. -/
structure Frame (L : Type*) [LieRing L] [LieAlgebra ℚ L] (m : ℕ) where
  /-- Basis adapted to the commutator subalgebra and the following layer. -/
  b : Basis (Fin m) ℚ L
  /-- Number of horizontal coordinates before the commutator tail of the basis. -/
  k : ℕ
  hk : k < m
  first : comm L = basisTail b k
  second : (layer L 2).toSubmodule ≤ basisTail b (k + 1)

theorem frame_exists (hnil : layer L s = ⊥) (hna : ∃ x y : L, ⁅x, y⁆ ≠ 0)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) :
    ∃ F : Frame L m, ∀ i, F.b i ∈ small e (lieCoordinateHeight m H 2) := by
  let P := fun i : Fin 2 => (layer L (i.val + 1)).toSubmodule
  have hP : Antitone P := by
    intro i j hij
    exact antitone_lowerCentralSeries ℚ L L (Nat.succ_le_succ hij)
  have hgen (i : Fin 2) : Generated e (P i) (lieCoordinateHeight m H 2) :=
    (layer_generated e hc (i.val + 1)).mono (lieCoordinateHeight_mono_length _ _ (by omega))
  obtain ⟨b, k, hb, hk, he⟩ := bounded_flag e (lieCoordinateHeight_pos _ _ _) P hP hgen
  have h₀ : comm L = basisTail b (k 0) := he 0
  have h₁ : (layer L 2).toSubmodule = basisTail b (k 1) := he 1
  have hlt : k 0 < k 1 := by
    by_contra! hn
    apply comm_not_le_next hnil hna
    rw [h₀, h₁]
    exact basisTail_antitone b hn
  refine ⟨⟨b, k 0, hlt.trans_le (hk 1), h₀, ?_⟩, hb⟩
  rw [h₁]
  exact basisTail_antitone b hlt

namespace Frame

variable (F : Frame L m)

/-- Index of the chosen commutator coordinate. -/
def central : Fin m := ⟨F.k, F.hk⟩

/-- Initial coordinates in the adapted basis. -/
def index (i : Fin F.k) : Fin m := i.castLE F.hk.le

/-- Projection to the coordinates preceding the commutator tail. -/
def horizontal : L →ₗ[ℚ] (Fin F.k → ℚ) :=
  LinearMap.pi fun i => F.b.coord (F.index i)

/-- Coordinate form at the chosen central basis index. -/
def vertical : L →ₗ[ℚ] ℚ := F.b.coord F.central

theorem horizontal_kernel : LinearMap.ker F.horizontal = comm L := by
  rw [F.first]
  ext x
  constructor
  · intro h i hi
    exact congrFun (show F.horizontal x = 0 from h) ⟨i.val, hi⟩
  · intro h
    apply LinearMap.mem_ker.mpr
    funext i
    exact h _ i.isLt

theorem horizontal_bracket (x y : L) : F.horizontal ⁅x, y⁆ = 0 := by
  rw [← LinearMap.mem_ker, F.horizontal_kernel]
  exact mem_comm _ _

theorem vertical_on_layer {x : L} (hx : x ∈ layer L 2) : F.vertical x = 0 :=
  F.second hx F.central (Nat.lt_succ_self _)

theorem vertical_mem : F.b F.central ∈ comm L := by
  rw [F.first]
  exact basis_mem_tail _ _ le_rfl

theorem vertical_self : F.vertical (F.b F.central) = 1 := by simp [vertical]

end Frame
end Chowla.Subdirect

end

/-! ## The alternating form through the abelianization -/

section

open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

namespace Frame

variable (F : Frame L m)

/-- Linear section of the horizontal projection. -/
def lift (x : Fin F.k → ℚ) : L := ∑ i, x i • F.b (F.index i)

theorem index_ne_central (i : Fin F.k) : F.index i ≠ F.central :=
  fun h => i.isLt.ne (congrArg Fin.val h)

theorem index_injective : Function.Injective F.index :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin m => i.val) h)

theorem horizontal_lift (x : Fin F.k → ℚ) : F.horizontal (F.lift x) = x := by
  funext j
  change F.b.coord (F.index j) (F.lift x) = x j
  simp only [lift, map_sum, map_smul, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, F.index_injective.eq_iff, smul_eq_mul]
  simp

theorem vertical_lift (x : Fin F.k → ℚ) : F.vertical (F.lift x) = 0 := by
  simp [lift, vertical, F.index_ne_central]

theorem remainder_mem (x : L) : x - F.lift (F.horizontal x) ∈ comm L := by
  rw [← F.horizontal_kernel, LinearMap.mem_ker, map_sub, horizontal_lift, sub_self]

theorem bracket_right (x y : L) :
    F.vertical ⁅x, y⁆ = F.vertical ⁅x, F.lift (F.horizontal y)⁆ := by
  have h := F.vertical_on_layer (bracket_mem (n := 1) x (F.remainder_mem y))
  rw [lie_sub, map_sub, sub_eq_zero] at h
  exact h

theorem bracket_left (x y : L) :
    F.vertical ⁅x, y⁆ = F.vertical ⁅F.lift (F.horizontal x), y⁆ := by
  rw [← lie_skew x y, ← lie_skew (F.lift _) y, map_neg, map_neg, F.bracket_right y x]

/-- The rational array before the single common denominator is cleared. -/
def coeff (i j : Fin F.k) : ℚ := F.vertical ⁅F.b (F.index i), F.b (F.index j)⁆

theorem coeff_skew (i j : Fin F.k) : F.coeff i j = - F.coeff j i := by
  unfold coeff
  rw [← map_neg, lie_skew]

theorem coeff_formula (x y : L) :
    F.vertical ⁅x, y⁆ =
      ∑ j, (∑ i, F.coeff i j * F.horizontal x i) * F.horizontal y j := by
  rw [F.bracket_left x y, F.bracket_right _ y]
  simp only [lift, lie_sum, sum_lie, lie_smul, smul_lie, map_sum, map_smul, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, coeff]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coeff_nonzero : ∃ i j, F.coeff i j ≠ 0 := by
  by_contra! hn
  have h : comm L ≤ LinearMap.ker F.vertical := by
    apply comm_le
    intro x y
    rw [LinearMap.mem_ker, F.coeff_formula]
    simp [hn]
  have he : F.vertical (F.b F.central) = 0 := h F.vertical_mem
  exact one_ne_zero (F.vertical_self.symm.trans he)

end Frame
end Chowla.Subdirect

end

open LieModule Module OAI.Erdos3 Chowla.PrimeTwist.Spectrum

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

namespace Frame

variable (F : Frame L m)

/-- Array of rational coefficients of the bracket. -/
def array (ij : Fin F.k × Fin F.k) : ℚ := F.coeff ij.1 ij.2

/-- Common denominator of the rational bracket array. -/
def den : ℕ := arrayDenominator F.array

theorem den_pos : 0 < F.den := arrayDenominator_pos _

/-- Integral bracket entry after clearing denominators. -/
def entry (i j : Fin F.k) : ℤ := clearedArray F.array (i, j)

theorem entry_cast (i j : Fin F.k) :
    (F.entry i j : ℚ) = (F.den : ℚ) * F.coeff i j :=
  clearedArray_cast F.array (i, j)

/-- Integer matrix of the induced bracket after clearing the common denominator. -/
def bracket : Chowla.PrimeTwist.Spectrum.Bracket (Fin F.k) where
  M := F.entry
  skew := by
    intro i j
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_neg, F.entry_cast, F.entry_cast, F.coeff_skew i j, mul_neg]
  nonzero := by
    obtain ⟨i, j, h⟩ := F.coeff_nonzero
    refine ⟨i, j, ?_⟩
    have h₀ : (F.den : ℚ) ≠ 0 := by exact_mod_cast F.den_pos.ne'
    intro he
    exact mul_ne_zero h₀ h ((F.entry_cast i j).symm.trans (by rw [he, Int.cast_zero]))

/-- Central coordinate scaled by twice the bracket denominator. -/
def scalar : L →ₗ[ℚ] ℚ := (2 * (F.den : ℚ)) • F.vertical

/-- Map reading the horizontal coordinates and the scaled central coordinate together. -/
def quotient : L →ₗ[ℚ] (Fin F.k → ℚ) × ℚ := F.horizontal.prod F.scalar

theorem scalar_apply (x : L) : F.scalar x = 2 * (F.den : ℚ) * F.vertical x := rfl

theorem scalar_bracket (x y : L) :
    F.scalar ⁅x, y⁆ =
      2 * ∑ j, (∑ i, (F.bracket.M i j : ℚ) * F.horizontal x i) * F.horizontal y j := by
  rw [F.scalar_apply, F.coeff_formula]
  simp only [bracket, F.entry_cast, mul_assoc, ← Finset.mul_sum]

theorem scalar_layer {x : L} (hx : x ∈ layer L 2) : F.scalar x = 0 := by
  rw [F.scalar_apply, F.vertical_on_layer hx, mul_zero]

theorem quotient_kills_third : (layer L 2).toSubmodule ≤ LinearMap.ker F.quotient := by
  intro x hx
  have hu := antitone_lowerCentralSeries ℚ L L (by decide : 1 ≤ 2) hx
  have hh : F.horizontal x = 0 := by
    rw [← LinearMap.mem_ker, F.horizontal_kernel]
    exact hu
  exact Prod.ext hh (F.scalar_layer hx)

theorem quotient_surjective : Function.Surjective F.quotient := by
  rintro ⟨x, t⟩
  let z := F.b F.central
  have hz : F.horizontal z = 0 := by
    rw [← LinearMap.mem_ker, F.horizontal_kernel]
    exact F.vertical_mem
  have hd : (F.den : ℚ) ≠ 0 := by exact_mod_cast F.den_pos.ne'
  let r : ℚ := t / (2 * F.den)
  refine ⟨F.lift x + r • z, Prod.ext ?_ ?_⟩
  · change F.horizontal (F.lift x + r • z) = x
    rw [map_add, F.horizontal_lift, map_smul, hz, smul_zero, add_zero]
  · change F.scalar (F.lift x + r • z) = t
    rw [F.scalar_apply, map_add, F.vertical_lift, map_smul, zero_add, smul_eq_mul]
    unfold z r
    rw [F.vertical_self, mul_one, mul_div_cancel₀ _ (by positivity : (2 : ℚ) * F.den ≠ 0)]

end Frame
end Chowla.Subdirect
