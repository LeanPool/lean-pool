/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.Cycles
public import Mathlib.Algebra.Order.Chebyshev

/-! # A small positive power near the identity

The powers of an isometry have operator norm at most one. In the
subspace supplied by Cayley–Hamilton, at most 41^d such operators
can be pairwise separated by 1/20. -/

@[expose] public section

namespace BabaiDiameter

-- HexRotationPower.lean
section

namespace HexRotation
open Module Finset RotationWord
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma gap_sub (U : Rot E) {i j : ℕ} (hi : i ≤ j) :
    gap (U ^ j) (U ^ i) = gap (U ^ (j-i)) 1 := by
  rw [← gap_right (U ^ (j-i)) 1 (U ^ i), one_mul,← pow_add, Nat.sub_add_cancel hi]

variable [FiniteDimensional ℝ E]

theorem short_power (U : Rot E) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 41 ^ finrank ℝ E ∧ gap (U ^ m) 1 < 1 / 20 := by
  obtain ⟨L, hd, hp⟩ := rotation_subspace U
  let N := 41 ^ finrank ℝ E
  let f (i : ℕ) : L := ⟨op (U ^ i), hp i⟩
  have hb (i : ℕ) : ‖f i‖ ≤ 1 := by
    change ‖op (U ^ i)‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(U ^ i) x‖ ≤ 1 * ‖x‖
    rw [LinearIsometryEquiv.norm_map, one_mul]
  by_contra! h
  have sep (i j : ℕ) (hj : j ∈ range (N + 1)) (hij : i < j) :
      1 / 20 ≤ ‖f j - f i‖ := by
    change 1 / 20 ≤ gap (U ^ j) (U ^ i)
    rw [gap_sub U hij.le]
    have hj' := mem_range.mp hj
    exact h (j-i) (by omega) (show j-i ≤ N by omega)
  have hs (i : ℕ) (hi : i ∈ range (N + 1)) (j : ℕ) (hj : j ∈ range (N + 1))
      (hij : i ≠ j) : 1 / 20 ≤ ‖f i - f j‖ := by
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · change 1 / 20 ≤ gap (U ^ i) (U ^ j)
      rw [gap_symm]
      exact sep i j hj hlt
    · exact sep j i hi hlt
  have hc := Rotation.pack_centers (range (N + 1)) f (fun i _ => hb i) hs
  rw [card_range] at hc
  exact (Nat.not_succ_le_self N) (hc.trans (Nat.pow_le_pow_right (by decide) hd))

end HexRotation

end

-- HexSymGraph.lean
section

/-! # Reducing the diameter of the symmetric group to the alternating group

Both Cayley graphs are undirected. The generating sets need not be
symmetric. The comparison of graph diameters is independent of the
growth rate used for the alternating group. -/
namespace HexSym
open SimpleGraph Equiv
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

theorem symm_graph {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    mulCayley (↑(S ∪ S⁻¹) : Set G) = mulCayley (S : Set G) := by
  rw [Finset.coe_union, Finset.coe_inv, mulCayley_union, mulCayley_inv, sup_idem]

theorem connected {G : Type*} [Group G] [Finite G] (A : Set G)
    (hA : Subgroup.closure A = ⊤) : (mulCayley A).Connected := by
  classical
  let _ := Fintype.ofFinite G
  have hg := (Diameter.closure_symmetric A.toFinset).trans
    (show Subgroup.closure (↑A.toFinset : Set G) = ⊤ by rwa [Set.coe_toFinset])
  have hc := GroupGrowth.cayley_connected (Diameter.symmetric A.toFinset) hg
  rwa [symm_graph, Set.coe_toFinset] at hc

/-- The new generators seen in the alternating subgroup. -/
def evenSet (S : Finset (Perm V)) : Set (alternatingGroup V) :=
  {a | a.val ∈ evenLetters S}

theorem evenSet_closure (hS : Subgroup.closure (S : Set (Perm V)) = ⊤) :
    Subgroup.closure (evenSet S) = ⊤ := by
  have he : (alternatingGroup V).subtype '' evenSet S = (evenLetters S : Set (Perm V)) := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hg
      exact ⟨⟨g, (mem_evenLetters.mp hg).2⟩, hg, rfl⟩
  apply top_unique
  rw [← Subgroup.map_subtype_le_map_subtype (G' := alternatingGroup V),
    ← MonoidHom.range_eq_map, Subgroup.range_subtype, MonoidHom.map_closure, he, generate hS]

/-- The final inequality of Section 16, with the two diameters in ℕ. -/
theorem diameter_reduction (hS : Subgroup.closure (S : Set (Perm V)) = ⊤) :
    (mulCayley (S : Set (Perm V))).diam ≤ 3 * (mulCayley (evenSet S)).diam + 1 := by
  have ha : (WordBall.cayleyGraph (evenLetters S)).Connected :=
    connected _ (evenSet_closure hS)
  have hw := (WordBall.cayleyGraph_coverage_iff (generate hS)).mpr ⟨ha, le_rfl⟩
  have hc := reduce_words hS hw
  have hg := (Diameter.closure_symmetric S).trans hS
  rw [← symm_graph S,← GroupGrowth.diameter_eq_cayley_diam (Diameter.symmetric S) hg,
    GroupGrowth.diameter_le_iff (Diameter.symmetric S) hg]
  exact fun x => GroupGrowth.mem_words.mpr (WordBall.mem_ball.mp (hc x))

end HexSym

end

-- HexFactorArray.lean
section

/-! # Arrays and their associated linear maps

The first index labels input coordinates. With this convention
the squared Hilbert–Schmidt norm is a sum over the first index
and then over the second. -/
namespace Hexagon.Factor
open Finset LowDegree
open scoped RealInnerProductSpace
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

/-- The unit vector given by `EuclideanSpace.basisFun I ℝ`. -/
abbrev unitVec (I : Type) [Fintype I] := EuclideanSpace.basisFun I ℝ
/-- The numerical as map used in the factor estimate. -/
def asMap (A : I → J → ℝ) : Rows I →ₗ[ℝ] Rows J where
  toFun u := WithLp.toLp 2 (fun j => ∑ i, u i * A i j)
  map_add' u v := by
    ext j
    change (∑ i, (u i + v i) * A i j) = (∑ i, u i * A i j) + ∑ i, v i * A i j
    simp only [add_mul, sum_add_distrib]
  map_smul' c u := by
    ext j
    change (∑ i, c * u i * A i j) = c*∑ i, u i * A i j
    simp only [mul_assoc, mul_sum]

omit [Fintype J] in
lemma as_apply (A : I → J → ℝ) (u : Rows I) (j : J) :
    asMap A u j = ∑ i, u i * A i j := rfl

/-- The entries given by `T (unitVec I i) j`. -/
def entries (T : Rows I →ₗ[ℝ] Rows J) (i : I) (j : J) : ℝ := T (unitVec I i) j

omit [Fintype J] in
lemma entries_map (A : I → J → ℝ) : entries (asMap A) = A := by
  classical
  funext i j
  simp only [entries, as_apply, unitVec, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  simp [ite_mul]

omit [Fintype J] in
lemma map_entries (T : Rows I →ₗ[ℝ] Rows J) : asMap (entries T) = T := by
  apply (unitVec I).toBasis.ext
  intro i
  ext j
  exact congrFun (congrFun (entries_map (entries T)) i) j

lemma rows_sq (x : Rows I) : ‖x‖^2 = ∑ i, x i ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

lemma mass_eq (T : Rows I →ₗ[ℝ] Rows J) : mass (unitVec I) T =
    ∑ i, ∑ j, entries T i j ^ 2 := by
  simp only [mass, rows_sq, entries]

lemma distance (T S : Rows I →ₗ[ℝ] Rows J) : mass (unitVec I) (T-S) =
    ∑ i, ∑ j, (entries T i j-entries S i j) ^ 2 := by
  rw [mass_eq]
  rfl

end
end Hexagon.Factor

end

-- HexFactorLip.lean
section

/-! # Lipschitz estimate for the positive part

In a pair of singular bases, the two mixed entries of T − S control
one entry of |T| − |S|. The two contractions in the polar
factorizations let us sum this inequality directly. -/
namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {I : Type} [Fintype I] {T S : E →ₗ[ℝ] F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma cross (A : Data T) (B : Data S) (i j : Idx E) :
    ⟪A.e i, (A.H-B.H) (B.e j)⟫^2 ≤
      ⟪A.lift (A.e i), (T-S) (B.e j)⟫^2 + ⟪B.lift (B.e j), (T-S) (A.e i)⟫^2 := by
  have h₁ : ⟪A.e i, (A.H-B.H) (B.e j)⟫ =
      A.s i * ⟪A.e i, B.e j⟫ - B.s j * ⟪A.e i, B.e j⟫ := by
    rw [LinearMap.sub_apply, inner_sub_right, B.eigen, real_inner_smul_right, Data.H, diag_entry]
  have h₂ : ⟪A.lift (A.e i), (T-S) (B.e j)⟫ =
      A.s i * ⟪A.e i, B.e j⟫ - B.s j * ⟪A.lift (A.e i), B.lift (B.e j)⟫ := by
    rw [LinearMap.sub_apply, inner_sub_right, A.entry, B.factor, real_inner_smul_right]
  have h₃ : ⟪B.lift (B.e j), (T-S) (A.e i)⟫ =
      A.s i * ⟪A.lift (A.e i), B.lift (B.e j)⟫ - B.s j * ⟪A.e i, B.e j⟫ := by
    rw [LinearMap.sub_apply, inner_sub_right, B.entry, A.factor, real_inner_smul_right,
      real_inner_comm (A.lift (A.e i)), real_inner_comm (A.e i)]
  rw [h₁, h₂, h₃]
  exact scalar _ _ _ _ (A.pos _) (B.pos _)

theorem lipschitz (e : OrthonormalBasis I ℝ E) (A : Data T) (B : Data S) :
    mass e (A.H-B.H) ≤ 2 * mass e (T-S) := by
  have h := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun i _ => cross A B i j
  simp only [A.e.sum_sq_inner_right, sum_add_distrib] at h
  have h₁ := sum_le_sum (s:=univ) fun j _ =>
    frame_bound A.e A.contract ((T-S) (B.e j))
  have h₂ := sum_le_sum (s:=univ) fun i _ =>
    frame_bound B.e B.contract ((T-S) (A.e i))
  rw [sum_comm] at h₂
  rw [same_mass e B.e, two_mul]
  exact h.trans (add_le_add (h₁.trans_eq (same_mass B.e e _))
    (h₂.trans_eq (same_mass A.e e _)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem approximation (e : OrthonormalBasis I ℝ E) (A : Data T) (M : E →ₗ[ℝ] E) :
    mass e (T-A.lift.comp M) ≤ mass e (A.H-M) := by
  refine sum_le_sum fun i _ => ?_
  rw [LinearMap.sub_apply, LinearMap.comp_apply,← A.preimage,← map_sub, LinearMap.sub_apply]
  exact A.contract _

end
end Hexagon.Factor

end

-- HexFactorRename.lean
section

/-! # Equivariance of the positive square root

Conjugate a singular basis, then apply the Lipschitz estimate at
distance zero. Eigenvectors can be chosen independently. -/
namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable {T S : E →ₗ[ℝ] F}

/-- The shift data in the data construction. -/
def Data.shift (A : Data T) (e : E ≃ₗᵢ[ℝ] E) (f : F ≃ₗᵢ[ℝ] F)
    (he : ∀ x, T (e x) = f (S x)) : Data S where
  e := A.e.map e.symm
  s := A.s
  pos := A.pos
  gram i x := by
    rw [← f.inner_map_map,← he,← he, OrthonormalBasis.map_apply, e.apply_symm_apply, A.gram,
      ← e.inner_map_map (e.symm (A.e i)) x, e.apply_symm_apply]

lemma Data.shift_H (A : Data T) (e : E ≃ₗᵢ[ℝ] E) (f : F ≃ₗᵢ[ℝ] F)
    (he : ∀ x, T (e x) = f (S x)) (x : E) :
    e ((A.shift e f he).H x) = A.H (e x) := by
  apply Polar.coordinates A.e
  intro i
  have hh (y : E) : ⟪A.e i, e y⟫ = ⟪(A.shift e f he).e i, y⟫ := by
    change _ = ⟪e.symm (A.e i), y⟫
    rw [← e.inner_map_map (e.symm (A.e i)) y, e.apply_symm_apply]
  rw [hh, Data.H, diag_entry, Data.H, diag_entry, hh]
  rfl

variable {I J : Type} [Fintype I] [Fintype J]

/-- The rename given by `(unitVec I).equiv (unitVec I) e`. -/
def rename (e : Equiv.Perm I) := (unitVec I).equiv (unitVec I) e

lemma rename_one (e : Equiv.Perm I) (i : I) : rename e (unitVec I i) = unitVec I (e i) :=
  (unitVec I).equiv_apply_basis (unitVec I) e i

lemma rename_get (e : Equiv.Perm I) (i : I) (x : LowDegree.Rows I) :
    rename e x (e i) = x i := by
  have h := (rename e).inner_map_map (unitVec I i) x
  rw [rename_one] at h
  simpa only [unitVec, EuclideanSpace.basisFun_inner] using h

lemma reindex (A : I → J → ℝ) (e : Equiv.Perm I) (f : Equiv.Perm J) (x : LowDegree.Rows I) :
    asMap A (rename e x) =
      rename f (asMap (fun i j => A (e i) (f j)) x) := by
  ext j
  obtain ⟨b, rfl⟩ := f.surjective j
  rw [rename_get, as_apply, as_apply,← Equiv.sum_comp e (fun i => rename e x i * A i (f b))]
  exact sum_congr rfl fun i _ => by rw [rename_get]

theorem after_rename (A B : I → J → ℝ) (e : Equiv.Perm I) (f : Equiv.Perm J) :
    ∑ i, ∑ j, (entries (make (asMap A)).H i j-entries (make (asMap B)).H (e i) (e j)) ^ 2 ≤
      2*∑ i, ∑ j, (A i j-B (e i) (f j)) ^ 2 := by
  let C := make (asMap B)
  let D := C.shift (rename e) (rename f) (reindex B e f)
  have he (i j : I) : entries D.H i j = entries C.H (e i) (e j) := by
    rw [entries,← rename_get e j]
    unfold D
    rw [Data.shift_H, rename_one]
    rfl
  have h := lipschitz (unitVec I) (make (asMap A)) D
  rw [distance, distance, entries_map, entries_map] at h
  simp only [he] at h
  exact h

end
end Hexagon.Factor

end

-- HexLast.lean
section

/-! # Proposition 5 after the single-step alternative

The general estimate needs only nine-transitivity for the final reduction
of support. Specialization to `δ = 1 / log (log n)` gives the last range
used in Proposition 6.
-/
namespace Hexagon.Last
open Real WordBall Equiv Diameter

variable {V : Type} [Fintype V] [DecidableEq V]
  {S : Finset (Perm V)} {W : ℕ} {δ c : ℝ}

theorem of_gain_exp (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Sixteen.Nine S)
    (hn : 10 ^ 16 ≤ Fintype.card V) (hw : 1 ≤ W) (hc : 0 < c)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 2)
    (hT : (Fintype.card V : ℝ) ^ δ ≤ exponent S W) (hg : GainExp S W δ c) :
    Covers S ⌊(W : ℝ) * exp (cost c * log (Fintype.card V) * log (1 / δ))⌋₊ := by
  have hn' : (9 : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (by omega : 9 ≤ Fintype.card V)
  have hL : 1 ≤ log (Fintype.card V) :=
    (le_log_iff_exp_le (by linarith only [hn'])).mpr
      (by linarith only [hn', exp_one_lt_three])
  obtain ⟨j, hj, a, ha, hne, hsize⟩ :=
    find_small (by omega) hc hd (by linarith only [hd']) hT hg
  exact Covers.mono
    (proposition_three hs h9 hn (12 * (19 ^ j * W)) (show 0 < 12 * (19 ^ j * W) by positivity) a
      ha hne hsize)
    (radius W hL hd hd' hj)

end Hexagon.Last

end

-- HexLastStep.lean
section

/-! # Proposition 5 from the prefix and centralizer estimates

Only when both alternatives at radii `12R` and `9R` fail do we ask for
the tuple-image bound and the lower bound (26).
-/
namespace Hexagon.Last
open Real WordBall Equiv Diameter

variable {V : Type} [Fintype V] [DecidableEq V]
  {S : Finset (Perm V)} {W : ℕ} {δ c₀ : ℝ}

/-- A sufficient form of the combinatorial input. The orbit count may
have any cost up to `(log n)^2` in the base-`n` logarithm. -/
def Counts (S : Finset (Perm V)) (W : ℕ) (δ c₀ : ℝ) : Prop :=
  let n := Fintype.card V
  ∀ R, W ≤ R → (n : ℝ) ^ δ ≤ exponent S R → ¬ Small S (12 * R) →
    let T := exponent S R
    let η := (log T / log n) / 100000000
    let k := ⌊(1-η) * T⌋₊
    ((ball S (9 * R)).card : ℝ) < ((ball S R).card : ℝ) ^ (1 + c₀ * η) →
      ∃ (M : ℕ) (b : ℝ), b ≤ (log n) ^ 2 ∧ (n : ℝ) ^ ((1-η) * k) ≤ M ∧
        (M : ℝ) * (M / (n.choose k : ℝ) / (n : ℝ) ^ b) ^ ((1 : ℝ) / 100000) ≤ (ball S (19 * R)).card

/-- The coefficient given by `min (c₀ / 100000000) (1 / 400000)`. -/
noncomputable def coefficient (c₀ : ℝ) : ℝ := min (c₀ / 100000000) (1 / 400000)

theorem coefficient_pos (hc : 0 < c₀) : 0 < coefficient c₀ := by
  unfold coefficient
  positivity

end Hexagon.Last

end

-- HexObserveFinal.lean
section

/-! # Largest atom of the separated law

This is the last part of Lemma 2. The exponent constant and the errors
in the hypotheses are independent of all the probability spaces.
-/
namespace Hexagon.Observe
open Finset Equiv Law Real Four.Dist

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {ξ ν : Prob V} {t θ : ℝ} {m : ℕ} {w : I → ℝ}
    {U : I → Finset V} {c : I → V → Test V → V → ℝ}
    {P : I → Perm V → Fin m → V} {A : Predictor V m}

theorem Input.moments (D : Input ξ ν t θ w U c P A) (i : I)
    (hu : ((U i).card : ℝ) ≤ 2 * t) :
    ξ.E (fun h => ∑ x, moment (signal (U i) (c i) h) x) ≤
      10 ^ 36 * Fintype.card V * (t * θ) ^ 2 := by
  have h (x : V) : ξ.E (fun g => moment (signal (U i) (c i) g) x) ≤
      10 ^ 36 * (t * θ) ^ 2 := by
    unfold moment
    rw [e_sum ξ univ (fun b g => uniform V b * signal (U i) (c i) g x b ^ 4)]
    have hh := sum_le_sum (s := univ) fun b _ => mul_le_mul_of_nonneg_left
      (fourth D.degree D.strong D.scale D.lower _ hu _ (D.zero i x b)
        (D.bound i x b) (D.squares i x b)) (uniform_nn b)
    rw [← sum_mul, uniform_total (lt_of_lt_of_le (by decide) D.degree), one_mul] at hh
    simp_rw [Prob.E_mul]
    exact hh
  rw [e_sum ξ univ (fun x g => moment (signal (U i) (c i) g) x)]
  refine (sum_le_sum fun x _ => h x).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- A universal largest-atom estimate. Only a 10⁻²⁰ relative prediction
error is needed. The lower bound on the scale is 10⁻¹². -/
theorem Input.atom (D : Input ξ ν t θ w U c P A) :
    ∃ g, exp (-(10 : ℝ) ^ 66 * (log (Fintype.card V)) ^ 2) ≤ ν.w g := by
  obtain ⟨i, h, hs, hfour, hprice⟩ := D.choose D.moments
  exact recover_atom (le_trans (by decide) D.degree) D.large D.separated
    (lt_of_lt_of_le (by norm_num) D.lower) (P i h) A _ D.length hs hfour hprice

end Hexagon.Observe

end

-- HexObserveMatrix.lean
section

/-! # From the matrix estimates to pointwise kernels

An array has one row for each ordered pair and one column for each
triple. Rows omitted in the restricted matrix are extended by zero.
-/
namespace Hexagon.Observe
open Finset Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The uniform condition on operator used in the observe argument. -/
def Operator (K : Kernel V) (θ : ℝ) : Prop :=
  ∀ u : V → V → ℝ,
    (∑ b, (∑ x, ∑ z, u x z * K x b z) ^ 2) ≤
      16 * (Fintype.card V : ℝ) ^ 3 * θ * (∑ x, ∑ z, u x z ^ 2)

omit [DecidableEq V] in
lemma uniform_cube (b : Test V) : uniform V b = ((Fintype.card V : ℝ) ^ 3)⁻¹ := by
  simp [uniform, Test]

omit [DecidableEq V] in
theorem Operator.control {K : Kernel V} {θ : ℝ} (hk : Operator K θ)
    (hn : 0 < Fintype.card V) : Control K θ := by
  classical
  intro d
  let n := (Fintype.card V : ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have h (x : V) :
      (∑ b, (∑ z, d z * K x b z) ^ 2) ≤ 16 * n ^ 3 * θ * (∑ z, d z ^ 2) := by
    let u (y z : V) := if y = x then d z else 0
    have he (b : Test V) : (∑ y, ∑ z, u y z * K y b z) = ∑ z, d z * K x b z := by
      rw [sum_eq_single x]
      · simp [u]
      · intro y _ hy
        simp [u, hy]
      · simp
    have hf : (∑ y, ∑ z, u y z ^ 2) = ∑ z, d z ^ 2 := by
      rw [sum_eq_single x]
      · simp [u]
      · intro y _ hy
        simp [u, hy]
      · simp
    simpa only [he, hf] using hk u
  simp_rw [uniform_cube]
  rw [← mul_sum, sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun x _ => h x)
    (inv_nonneg.mpr (pow_nonneg hn'.le 3))).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  change (n ^ 3)⁻¹ * (n * (16 * n ^ 3 * θ*∑ z, d z ^ 2)) = 16 * n * θ*∑ z, d z ^ 2
  field_simp

/-- The mean given by `(Fintype.card V : ℝ)⁻¹ * ∑ z, f z`. -/
def mean (f : V → ℝ) := (Fintype.card V : ℝ)⁻¹ * ∑ z, f z

/-- The center given by `fun x b z => G x b z - mean (G x b)`. -/
def center (G : Kernel V) : Kernel V :=
  fun x b z => G x b z - mean (G x b)

omit [DecidableEq V] in
lemma sum_center (G : Kernel V) (x : V) (b : Test V) : ∑ z, center G x b z = 0 := by
  have hp : (Fintype.card V : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)).ne'
  unfold center mean
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, mul_inv_cancel_left₀ hp, sub_self]

omit [DecidableEq V] in
lemma center_bound {G : Kernel V} (hg : ∀ x b z, |G x b z| ≤ 1)
    (x : V) (b : Test V) (z : V) : |center G x b z| ≤ 2 := by
  have hp : 0 < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hm : |mean (G x b)| ≤ 1 := by
    unfold mean
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_one]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum (s := univ) fun t _ => hg x b t).trans_eq (by simp)
  exact (abs_sub _ _).trans (by linarith only [hg x b z, hm])

omit [DecidableEq V] in
lemma center_contraction (G : Kernel V) (x : V) (b : Test V)
    (f : V → ℝ) (hf : ∑ z, f z = 0) :
    (∑ z, (center G x b z - f z) ^ 2) ≤ ∑ z, (G x b z - f z) ^ 2 := by
  let a := mean (G x b)
  let d z := center G x b z - f z
  have hz : ∑ z, d z = 0 := by unfold d; rw [sum_sub_distrib, sum_center, hf, sub_zero]
  have he (z : V) : (G x b z - f z) ^ 2 = d z ^ 2 + 2 * a * d z + a ^ 2 := by
    unfold d center a
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib,← mul_sum, hz, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq V] in
lemma center_squares (G : Kernel V) (x : V) (b : Test V) :
    (∑ z, center G x b z ^ 2) ≤ ∑ z, G x b z ^ 2 := by
  simpa only [sub_zero] using center_contraction G x b (fun _ => 0) (by simp)

end
end Hexagon.Observe

end

-- HexObservePrediction.lean
section

/-! # The prediction estimate for a fixed prefix

The first error is a sample of a centered matrix discrepancy. The
second error is a change in the encoded set, so the operator estimate
applies. The prefix need not be random at this stage.
-/
namespace Hexagon.Observe
open Finset Equiv Four Law Four.Dist
noncomputable section
variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R] {θ : ℝ}
    {ξ ν : Prob V}

/-- The sum over `b` of `uniform V b * ∑ x, ∑ z, (c x b z - K (g x) (g ∘ b) (g z)) ^ 2`. -/
def discrepancy (c K : Kernel V) (g : Perm V) :=
  ∑ b, uniform V b * ∑ x, ∑ z, (c x b z - K (g x) (g ∘ b) (g z)) ^ 2

/--
The sum over `b` of `uniform V b * ∑ x, (∑ z ∈ U, (c x b (h z) - K (g x) (g ∘ b) (g (h z))))
^ 2`.
-/
def sampled (c K : Kernel V) (g : Perm V) (U : Finset V) (h : Perm V) :=
  ∑ b, uniform V b * ∑ x, (∑ z ∈ U, (c x b (h z) - K (g x) (g ∘ b) (g (h z)))) ^ 2

/-- The uniform condition `∀ x b, ∑ z, c x b z = 0`. -/
def Centered (c : Kernel V) : Prop := ∀ x b, ∑ z, c x b z = 0

theorem sampled_bound (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    {c K : Kernel V} (hc : Centered c) (hk : Centered K) (g : Perm V) (U : Finset V) :
    ξ.E (sampled c K g U) ≤ (2 * U.card / (Fintype.card V : ℝ)) * discrepancy c K g := by
  let d (b : Test V) (x z : V) := c x b z - K (g x) (g ∘ b) (g z)
  have hd (b : Test V) (x : V) : ∑ z, d b x z = 0 := by
    unfold d
    rw [sum_sub_distrib, Equiv.sum_comp g (K (g x) (g ∘ b)), hc, hk, sub_self]
  let a := 2 * U.card / (Fintype.card V : ℝ)
  let f (b : Test V) (x : V) (h : Perm V) := (∑ z ∈ U, d b x (h z)) ^ 2
  change ξ.E (fun h => ∑ b, uniform V b * ∑ x, f b x h) ≤
    a * ∑ b, uniform V b * ∑ x, ∑ z, d b x z ^ 2
  rw [avg_weights _ _ (fun b h => ∑ x, f b x h), mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [mul_left_comm a, e_sum ξ univ (f b)]
  apply mul_le_mul_of_nonneg_left _ (uniform_nn b)
  rw [mul_sum]
  exact sum_le_sum fun x _ => second hn hξ U (d b x) (hd b x)

lemma price_fixed (S : Scheme V) (K : (R → V) → Kernel V)
    (c : Kernel V) (X : R → V) (i : S.I) (h : Perm V)
    (hk : ∀ Y, Control (K Y) θ) :
    price ν (pack S X i h) (predict S K) (signal (S.U i) c h) ≤
      2 * ν.E (fun g => sampled c (K (g ∘ X)) g (S.U i) h) +
        32 * Fintype.card V * θ * ν.E (fun g => setChange (S.U i) (S.W (move S h i) g) (g * h)) :=
          by
  let U := S.U i
  let W (g : Perm V) := S.W (move S h i) g
  let err (g : Perm V) (x : V) (b : Test V) :=
    (signal U c h x b - predict S K (g ∘ pack S X i h) (g x) (g ∘ b)) ^ 2
  unfold price error
  rw [← avg_weights ν (uniform V) (fun b g => ∑ x, err g x b),
    ← ν.E_mul,← ν.E_mul,← avg_add]
  refine e_mono ν fun g => ?_
  let M := K (g ∘ X)
  let D (x : V) (b : Test V) :=
    ∑ z ∈ U, (c x b (h z) - M (g x) (g ∘ b) (g (h z)))
  let T (x : V) (b : Test V) :=
    (∑ z ∈ U, M (g x) (g ∘ b) ((g * h) z)) - ∑ z ∈ W g, M (g x) (g ∘ b) z
  have h₁ (x : V) (b : Test V) : err g x b ≤ 2 * D x b ^ 2 + 2 * T x b ^ 2 := by
    have he : err g x b = (D x b + T x b) ^ 2 := by
      unfold err D T M U W signal
      rw [predict_image, sum_sub_distrib]
      simp only [Perm.mul_apply]
      ring
    rw [he]
    linarith only [sq_nonneg (D x b - T x b)]
  have h₂ : (∑ b, uniform V b * ∑ x, T x b ^ 2) ≤
      16 * Fintype.card V * θ * setChange U (W g) (g * h) :=
    (hk (g ∘ X)).change g (g * h) U (W g)
  refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun x _ => h₁ x b) (uniform_nn b)).trans ?_
  simp_rw [sum_add_distrib,← mul_sum, mul_add]
  change _ ≤ 2 * (∑ b, uniform V b * ∑ x, D x b ^ 2) +
    32 * Fintype.card V * θ * setChange U (W g) (g * h)
  have h₃ (f : V → Test V → ℝ) :
      ∑ b, uniform V b * (2 * ∑ x, f x b ^ 2) = 2 * ∑ b, uniform V b * ∑ x, f x b ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [sum_add_distrib, h₃ D, h₃ T]
  linarith only [h₂]

theorem price_average (S : Scheme V) (K : (R → V) → Kernel V)
    (c : Kernel V) (X : R → V) (i : S.I)
    (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (hc : Centered c) (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ) :
    ξ.E (fun h => price ν (pack S X i h) (predict S K) (signal (S.U i) c h)) ≤
      (4 * (S.U i).card / (Fintype.card V : ℝ)) *
          ν.E (fun g => discrepancy c (K (g ∘ X)) g) +
        32 * Fintype.card V * θ * combined S ξ ν i := by
  refine (e_mono ξ (fun h => price_fixed (ν := ν) S K c X i h hK)).trans ?_
  rw [avg_add, ξ.E_mul, ξ.E_mul,
    avg_swap ξ ν (fun h g => sampled c (K (g ∘ X)) g (S.U i) h)]
  refine add_le_add ?_ le_rfl
  have hx := e_mono ν (fun g => sampled_bound hn hξ hc (hk (g ∘ X)) g (S.U i))
  rw [ν.E_mul] at hx
  exact (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end
end Hexagon.Observe

end

-- HexOrderCorrelations.lean
section

/-! # Comparing two exponents in a short interval

Coincident images under distinct powers are fixed points of a
difference power. There is no need to average around complete cycles.
-/
namespace HexOrder
open Finset Equiv
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {U Y : Finset X}
  {ε : ℝ} {w : Perm X → ℝ} {u v : X} {a : Perm X} {k m : ℕ}

omit [Fintype X] [DecidableEq X] in
lemma pow_at (h : a u = u) (j : ℕ) : (a ^ j) u = u := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, Perm.mul_apply, h, ih]

lemma pow_rest (hu : a u = u) (hv : a v = v) (j : ℕ) {z : X}
    (hz : z ∈ rest u v) : (a ^ j) z ∈ rest u v := by
  rw [in_rest] at hz ⊢
  exact ⟨fun h => hz.1 ((a ^ j).injective (h.trans (pow_at hu j).symm)),
    fun h => hz.2 ((a ^ j).injective (h.trans (pow_at hv j).symm))⟩

lemma agreements (a : Perm X) (U : Finset X)
    (hb : ∀ j : ℕ, 1 ≤ j → ((a ^ j).supportFinsetᶜ).card ≤ j * m)
    (r s : Fin (k + 1)) (h : r ≠ s) :
    (U.filter fun x => (a ^ r.val) x = (a ^ s.val) x).card ≤ k * m := by
  have lower (i j : ℕ) (hi : i < j) (hj : j ≤ k) :
      (U.filter fun x => (a ^ i) x = (a ^ j) x).card ≤ k * m := by
    refine le_trans (card_le_card ?_) ((hb (j-i) (by omega)).trans
      (Nat.mul_le_mul_right _ (by omega)))
    intro x hx
    obtain ⟨_, he⟩ := mem_filter.mp hx
    refine mem_compl.mpr (Perm.notMem_supportFinset_iff.mpr ((a ^ i).injective ?_))
    rw [← Perm.mul_apply,← pow_add, Nat.add_sub_of_le hi.le, he]
  rcases lt_or_gt_of_ne h with hh|hh
  · exact lower _ _ hh (by omega)
  · have he : (U.filter fun x => (a ^ r.val) x = (a ^ s.val) x) =
        (U.filter fun x => (a ^ s.val) x = (a ^ r.val) x) := by
      ext x
      rw [mem_filter, mem_filter]
      exact and_congr_right fun _ => eq_comm
    rw [he]
    exact lower _ _ hh (by omega)

theorem Sample.corr (s : Sample U Y ε w) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hn : 1 < (Y.card : ℝ)) (hcard : U.card = Y.card)
    (ha : ∀ j : ℕ, ∀ z ∈ U, (a ^ j) z ∈ U)
    (hb : ∀ j : ℕ, 1 ≤ j → ((a ^ j).supportFinsetᶜ).card ≤ j * m)
    (f : X → ℝ) (hf : ∑ z ∈ Y, f z = 0) (r t : Fin (k + 1)) :
    avg w (fun g => ∑ z ∈ U, f (g ((a ^ r.val) z)) * f (g ((a ^ t.val) z))) ≤
      ((if r = t then 1 else (k : ℝ) * m / Y.card) + 2 * ε) * energy Y f := by
  let D := U.filter fun z => (a ^ r.val) z = (a ^ t.val) z
  have hp := zero_lt_one.trans hn
  have hd : (D.card : ℝ) ≤ Y.card * (if r = t then 1 else (k : ℝ) * m / Y.card) := by
    by_cases h : r = t
    · rw [ite_eq_left h, mul_one]
      exact Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq hcard)
    rw [ite_eq_right h, mul_div_cancel₀ _ hp.ne']
    exact_mod_cast agreements a U hb r t h
  have hc := sum_le_sum (s:=U) fun z hz =>
    s.cov hn he he' hf (ha r.val z hz) (ha t.val z hz)
  rw [← mul_sum,← sum_mul, sum_add_distrib,← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, hcard] at hc
  apply le_of_mul_le_mul_left _ hp
  rw [avg_sum]
  refine hc.trans ?_
  rw [← mul_assoc (Y.card : ℝ) _ (energy Y f), mul_add]
  exact mul_le_mul_of_nonneg_right (add_le_add hd le_rfl) (energy_nn _ _)

end
end HexOrder

end

-- HexOrderEscape.lean
section

/-! # From escape on triples to a polynomial ball

Use a power of a = h^Q itself for the exceptional set. Every point fixed
by a has period one, while a long power of a need only be simulated on
three other points and one distinguished endpoint. -/
namespace HexOrder
open Finset Equiv WordBall Seventeen Sixteen

variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {a h : Perm X} {C B : Finset X}
    {R K W d m Q E : ℕ} {x y : X}

/-- At most three points have to be moved simultaneously. -/
def Escapes (A : Finset (Perm X)) (a : Perm X) (m : ℕ) (x : X)
    (C B : Finset X) (W : ℕ) : Prop :=
  ∀ Z : Finset X, Z.card ≤ 3 → Disjoint Z B → Disjoint Z C →
    ∃ v ∈ ball A W, v x = x ∧ v ((a ^ m) x) = (a ^ m) x ∧
      (∀ z ∈ C, v z = z) ∧ ∀ z ∈ Z, v z ∉ (a ^ m).supportFinset

theorem adjust (hs : ∀ g ∈ A, g⁻¹ ∈ A) (ha : a ∈ ball A W)
    (hc : C.Nonempty) (hC : ∀ z ∈ C, a z = z)
    (he : Escapes A a m x C B W)
    (T : Finset X) (ht : Disjoint T B) (hu : (T \ C).card ≤ 3) :
    ∃ b ∈ ball A (W + W * (Fintype.card X) ^ 5 + W), b x = (a ^ m) x ∧ ∀ z ∈ T, b z = z := by
  obtain ⟨v, hv, vx, vy, vf, ve⟩ :=
    he (T \ C) hu (ht.mono_left sdiff_subset) sdiff_disjoint
  have hp (z : X) (hz : z ∈ C) : orderOf (a.cycleOf z) = 1 := by
    rw [(a.cycleOf_eq_one_iff).mpr (hC z hz), orderOf_one]
  have hdis : Disjoint (T.map v.toEmbedding) (a ^ m).supportFinset := by
    refine disjoint_left.mpr fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
    change v u ∉ (a ^ m).supportFinset
    by_cases hc' : u ∈ C
    · rw [vf u hc', Perm.notMem_supportFinset_iff, power_fixes, hp u hc']
      exact one_dvd _
    exact ve u (mem_sdiff.mpr ⟨hu, hc'⟩)
  have ht' : (T.map v.toEmbedding \ C).card ≤ 3 := by
    have sub : T.map v.toEmbedding \ C ⊆ (T \ C).map v.toEmbedding := by
      intro z hz
      obtain ⟨hz, hz'⟩ := mem_sdiff.mp hz
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
      exact mem_map.mpr ⟨u, mem_sdiff.mpr ⟨hu, fun h => hz' ((vf u h).symm ▸ h)⟩, rfl⟩
    exact (card_le_card sub).trans (by rwa [card_map])
  obtain ⟨b, hb, bx, bf⟩ := short_move ha m x hc hp hdis ht'
  refine ⟨v⁻¹ * b * v, mul_mem (mul_mem (inv_mem hs hv) hb) hv,?_,?_⟩
  · change v.symm (b (v x)) = _
    rw [vx, bx]
    exact v.symm_apply_eq.mpr vy.symm
  · intro z hz
    change v.symm (b (v z)) = _
    rw [bf (v z) (mem_map.mpr ⟨z, hz, rfl⟩), v.symm_apply_apply]

/-- The exact output of averaging needed for the tuple argument. The
forbidden set B includes both endpoints and may omit all points of C. -/
def Prepared (A : Finset (Perm X)) (a : Perm X) (K d W : ℕ) : Prop :=
  ∀ m : ℕ, a ^ m ≠ 1 → 100 * (a ^ m).supportFinset.card < Fintype.card X →
    ∃ (x : X) (C B : Finset X), (a ^ m) x ≠ x ∧ K ≤ C.card ∧
      (∀ z ∈ C, a z = z) ∧ Disjoint C B ∧ x ∈ B ∧ (a ^ m) x ∈ B ∧
      (3 * B.card) ^ d * (Fintype.card X) ^ 3 < (Fintype.card X - K) ^ d ∧
      Escapes A a m x C B W

omit [DecidableEq X] in
theorem order_after_power (hq : 0 < Q) (hu : Q ≤ (Fintype.card X) ^ E)
    (ho : (Fintype.card X) ^ (E + 100) < orderOf h) :
    (Fintype.card X) ^ 100 < orderOf (h ^ Q) := by
  have hh : orderOf h ∣ Q * orderOf (h ^ Q) :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_mul, pow_orderOf_eq_one])
  by_contra! he
  apply ho.not_ge
  rw [pow_add]
  exact (Nat.le_of_dvd (Nat.mul_pos hq (orderOf_pos _)) hh).trans (Nat.mul_le_mul hu he)

theorem routes (hs : ∀ g ∈ A, g⁻¹ ∈ A) (h9 : Nine A)
    (hn : 9 ≤ Fintype.card X) (hr : 1 ≤ W) (hk : 1 ≤ K)
    (ha : a ∈ ball A W) (ho : (Fintype.card X) ^ 100 < orderOf a)
    (hp : Prepared A a K d W) :
    Routes A K (W * (Fintype.card X) ^ 100 * (4 + 2 * d) ^ K) := by
  obtain ⟨m, _, hm, hm'⟩ := small_support_power a 100 (by omega) ho
  obtain ⟨x, C, B, hx, hc, hC, hd, hb, hb', hsize, he⟩ := hp m hm hm'
  have hw : (Fintype.card X) ^ 3 ≤ W * (Fintype.card X) ^ 100 :=
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ (100 : ℕ))).trans
      (le_mul_of_one_le_left (Nat.zero_le _) hr)
  refine HexOrder.iterate_moves hs h9 hn hw hsize hc hd hb hb' hx.symm ?_
  intro T _ ht hu
  obtain ⟨b, hb₀, h₁, h₂⟩ := adjust hs ha (card_pos.mp (hk.trans hc)) hC he T ht hu
  refine ⟨b, ball_mono ?_ hb₀, h₁, h₂⟩
  have hpow : 1 ≤ (Fintype.card X) ^ 5 := one_le_pow₀ (by omega)
  have ht₀ := Nat.mul_le_mul_left ((Fintype.card X) ^ 5) hn
  have hh : 1 + (Fintype.card X) ^ 5 + 1 ≤ (Fintype.card X) ^ 100 := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ (100 : ℕ)))
    rw [pow_succ _ 5]
    omega
  simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left W hh

end HexOrder

end

-- HexOrderExtreme.lean
section

/-! # The very large order range of Proposition 7

If the order exceeds n^(6r), with r^e ≥ n, the exceptionally small
support of a power is enough by itself. There is no averaging or sieve
assumption here. The exponent depends on C and e. -/
namespace HexOrder
open Finset WordBall Seventeen Equiv Real Sixteen

theorem ratio_of_sparsity {n K b r e : ℕ} (hn : 2 ≤ n) (hk : 2 * K ≤ n)
    (hr : n ≤ r ^ e) (hb : 6 * r * b < n) :
    (3 * b) ^ (e * 4) * n ^ 3 < (n-K) ^ (e * 4) := by
  have he : e ≠ 0 := by intro he; rw [he, pow_zero] at hr; omega
  have h₁ : n ^ 3 ≤ r ^ (e * 4) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ (4 : ℕ))).trans
      (Nat.pow_le_pow_left hr 4)
  have h₂ : (3 * b) * r < n-K := by
    rw [show 6 * r * b = 2 * (3 * b * r) by ring] at hb
    omega
  calc
    _ ≤ (3 * b) ^ (e * 4) * r ^ (e * 4) := Nat.mul_le_mul_left _ h₁
    _ = (3 * b * r) ^ (e * 4) := (mul_pow _ _ _).symm
    _ < _ := Nat.pow_lt_pow_left h₂ (by omega)

theorem extreme_order {X : Type*} [Fintype X] [DecidableEq X]
    {S : Finset (Perm X)} {g : Perm X} {R r e : ℕ} {C : ℝ}
    (hs : ∀ a ∈ S, a⁻¹ ∈ S) (h9 : Nine S)
    (hL : 100000000 ≤ log (Fintype.card X)) (hc : 0 < C)
    (hu : C + 1 ≤ log (Fintype.card X)) (hR : 1 ≤ R) (hg : g ∈ ball S R)
    (hr : Fintype.card X ≤ r ^ e) (ho : (Fintype.card X) ^ (6 * r) < orderOf g) :
    Routes S ⌈C * log (Fintype.card X)⌉₊
      (R * (Fintype.card X) ^ (5 + (4 + 2 * (e * 4)) * ⌈C + 1⌉₊)) := by
  let n := Fintype.card X
  let K := ⌈C * log n⌉₊
  have hn : 9 ≤ n := le_trans (by decide : 9 ≤ 100000000) (Five.n_of_log _ hL)
  have h₁ : 2 * K ^ 2 ≤ n := tuple_room hL hc hu
  have h₂ : K ≤ K ^ 2 := by nlinarith
  have h₃ : r ≠ 0 := by
    intro hh
    cases e with
    | zero => rw [pow_zero] at hr; exact (by omega : n ≤ 1 → False) hr
    | succ e => rw [hh, zero_pow (by omega : e + 1 ≠ 0)] at hr; exact (by omega : n ≤ 0 → False) hr
  obtain ⟨m, _, hm, hv⟩ := small_support_power g (6 * r) (show 2 ≤ n by omega) ho
  have hsup : (g ^ m).supportFinset.card ≤ r * (g ^ m).supportFinset.card :=
    le_mul_of_one_le_left (Nat.zero_le _) (by omega)
  have ht : K ^ 2 < n - (g ^ m).supportFinset.card := by
    change 6 * r * (g ^ m).supportFinset.card < n at hv
    rw [Nat.mul_assoc] at hv
    omega
  obtain ⟨c, _, _, _, U, hk, hU⟩ := equal_periods g m K ht
  obtain ⟨x, hx⟩ : ∃ x, (g ^ m) x ≠ x := by
    by_contra! he
    exact hm (Equiv.ext he)
  have hx' := Perm.mem_supportFinset_iff.mpr hx
  have hy : (g ^ m) x ∈ (g ^ m).supportFinset :=
    Perm.mem_supportFinset_iff.mpr (fun he => hx ((g ^ m).injective he))
  have hd : Disjoint U (g ^ m).supportFinset :=
    disjoint_left.mpr fun z hz => (hU z hz).1
  have hsize := ratio_of_sparsity (show 2 ≤ n by omega) (show 2 * K ≤ n by omega) hr hv
  have hw : n ^ 3 ≤ R * n ^ 5 := (Nat.pow_le_pow_right (by omega)
    (by decide : 3 ≤ (5 : ℕ))).trans (le_mul_of_one_le_left (Nat.zero_le _) hR)
  have hmove (T : Finset X) (_ : T.card < K) (hdis : Disjoint T (g ^ m).supportFinset)
      (hT : (T \ U).card ≤ 3) :=
    short_move hg m x (card_pos.mp (by omega : 0 < U.card)) (c := c)
      (fun z hz => (hU z hz).2) hdis hT
  refine (HexOrder.iterate_moves hs h9 hn hw hsize hk.le hd hx' hy hx.symm hmove).mono ?_
  rw [pow_add,← Nat.mul_assoc R]
  exact Nat.mul_le_mul_left _ (polynomial (by linarith only [hL] : 1 ≤ log (Fintype.card X))
    hc (e * 4))

end HexOrder

end

-- HexOrderFrame.lean
section

/-! # Keeping prescribed fixed points while decreasing an auxiliary cost -/
namespace HexOrder
open Finset Equiv WordBall
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X]

/--
The frame data used by `HexOrder`, carrying `degree`, `positive`, `threshold`, `enough`,
`upper`.
-/
structure Frame (a : Perm X) (K k : ℕ) (T : ℝ) : Prop where
  degree : 100000000 ≤ Fintype.card X
  positive : 1 ≤ K
  threshold : 10000 ≤ T
  enough : 10000 * (K : ℝ) * Fintype.card X ≤ T ^ 2
  upper : T ^ 4 ≤ (Fintype.card X : ℝ) ^ 3
  lower : T ≤ ((a.supportFinsetᶜ).card : ℝ)
  half : 2 * (a.supportFinsetᶜ).card ≤ Fintype.card X
  multiples : ∀ j : ℕ, 1 ≤ j → ((a ^ j).supportFinsetᶜ).card ≤ j * (a.supportFinsetᶜ).card
  index : 1 ≤ k
  window : k ^ 2 * (a.supportFinsetᶜ).card ≤ Fintype.card X
  maximal : Fintype.card X < (k + 1) ^ 2 * (a.supportFinsetᶜ).card

variable {a : Perm X} {K k : ℕ} {T : ℝ} {x y u v : X} {C : Finset X}

/-- The pool given by `((a.supportFinsetᶜ).erase u).erase v`. -/
def pool (a : Perm X) (u v : X) := ((a.supportFinsetᶜ).erase u).erase v

lemma pool_sub (a : Perm X) (u v : X) : pool a u v ⊆ rest u v := by
  intro i hi
  obtain ⟨hv, ht⟩ := mem_erase.mp hi
  exact in_rest.mpr ⟨(mem_erase.mp ht).1, hv⟩

lemma pool_fix (a : Perm X) (u v : X) : pool a u v ⊆ a.supportFinsetᶜ :=
  (erase_subset _ _).trans (erase_subset _ _)

namespace Frame
variable (H : Frame a K k T)
include H

lemma fixed_pos : 2 ≤ (a.supportFinsetᶜ).card := by
  have h : (2 : ℝ) ≤ (a.supportFinsetᶜ).card := by linarith only [H.threshold, H.lower]
  exact_mod_cast h

lemma endpoints (hx : x ≠ y) :
    (↑(rest x y).card : ℝ) = (Fintype.card X : ℝ)-2 ∧ 100000 ≤ (↑(rest x y).card : ℝ) := by
  have hn := H.degree
  rw [rest_card hx, Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hn' : (100000000 : ℝ) ≤ Fintype.card X := by exact_mod_cast hn
  exact ⟨rfl, by linarith only [hn']⟩

lemma pool_lower (u v : X) : ((a.supportFinsetᶜ).card : ℝ) ≤ 2 * (pool a u v).card := by
  have hc : 4 ≤ (a.supportFinsetᶜ).card := by
    have h : (4 : ℝ) ≤ (a.supportFinsetᶜ).card := by linarith only [H.threshold, H.lower]
    exact_mod_cast h
  have hh : (a.supportFinsetᶜ).card-1 ≤ ((a.supportFinsetᶜ).erase u).card := pred_card_le_card_erase
  have hi : ((a.supportFinsetᶜ).erase u).card-1 ≤ (pool a u v).card := pred_card_le_card_erase
  exact_mod_cast (show (a.supportFinsetᶜ).card ≤ 2 * (pool a u v).card by omega)

theorem choose (hx : x ≠ y) (s : Perm X → ℝ)
    (hs : Sample (rest u v) (rest x y) (1 / (Fintype.card X : ℝ)) s)
    (hc : C ⊆ rest x y) (hsize : T ≤ (C.card : ℝ))
    (G : Perm X → ℝ) (B : ℝ) (hg : ∀ g, 0 ≤ G g) (hb : 0 ≤ B)
    (hG : avg s G ≤ 9 / 10 * B) :
    ∃ g : Perm X, s g ≠ 0 ∧ G g ≤ B ∧
      ∃ D ⊆ kept (pool a u v) C g, D.card < C.card ∧ K ≤ D.card ∧
        ((a.supportFinsetᶜ).card : ℝ) * C.card ≤ 4 * Fintype.card X * D.card := by
  let U := pool a u v
  let Y := rest x y
  let n := Fintype.card X
  let μ := (U.card : ℝ) * C.card / Y.card
  have hn : (100000000 : ℝ) ≤ n := by exact_mod_cast H.degree
  have hn₀ : 0 < (n : ℝ) := by linarith only [hn]
  have hy : 100000 ≤ (Y.card : ℝ) := (H.endpoints hx).2
  have hy₀ : 0 < (Y.card : ℝ) := by linarith only [hy]
  have hyt : 1 < (Y.card : ℝ) := by linarith only [hy]
  have hmu : (Y.card : ℝ) * μ = U.card * (C.card : ℝ) := mul_div_cancel₀ _ hy₀.ne'
  have hp : 0 ≤ μ := by unfold μ; positivity
  have he : 1 / (n : ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [hn])
  have ht : 0 < T := by linarith only [H.threshold]
  have hm : ((a.supportFinsetᶜ).card : ℝ) * C.card ≤ 2 * n * μ := by
    have h₁ := mul_le_mul_of_nonneg_right (H.pool_lower u v) (Nat.cast_nonneg (α:=ℝ) C.card)
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ Y)) hp
    change ((a.supportFinsetᶜ).card : ℝ) * C.card ≤ 2 * (U.card : ℝ) * C.card at h₁
    change (Y.card : ℝ) * μ ≤ n * μ at h₂
    linarith only [h₁, hmu, h₂]
  have hk : 5000 * (K : ℝ) ≤ μ := by
    apply le_of_mul_le_mul_left _ hn₀
    have hh : 10000 * (K : ℝ) * n ≤ T ^ 2 := H.enough
    have h := mul_le_mul H.lower hsize ht.le (Nat.cast_nonneg _)
    linarith only [h, hm, hh]
  have hk' : (1 : ℝ) ≤ K := by exact_mod_cast H.positive
  have ht' := pool_sub a u v
  obtain ⟨g, hw, hg', hg''⟩ := hs.select he hy (by linarith only [hk, hk'] : 1000 ≤ μ)
    (hits U C) G hg hb (hs.first ht' hc hy₀ hmu)
      (hs.second (by positivity) hyt ht' hc hmu) hG
  rw [← kept_card] at hg'
  have hle : μ ≤ C.card := by
    apply le_of_mul_le_mul_left _ hy₀
    rw [hmu]
    have hu : U.card ≤ Y.card := by
      rw [show Y = rest x y by rfl, rest_card hx]
      have ha := H.half
      unfold U
      have h₁ := card_le_card (pool_fix a u v)
      have h₂ := H.degree
      omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)
  obtain ⟨D, hd, hcard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hg')
  have h₁ : μ / 2 ≤ (D.card : ℝ) := by rw [hcard]; exact Nat.le_ceil _
  have h₂ : (D.card : ℝ) < μ / 2 + 1 := by rw [hcard]; exact Nat.ceil_lt_add_one (by positivity)
  refine ⟨g, hw, hg'', D, hd,?_,?_,?_⟩
  · exact Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [h₂, hle, hk, hk'])
  · exact Nat.cast_le (α:=ℝ) |>.mp (by linarith only [h₁, hk, hk'])
  · change ((a.supportFinsetᶜ).card : ℝ) * C.card ≤ 4 * (n : ℝ) * D.card
    linarith only [hm, mul_le_mul_of_nonneg_left h₁ hn₀.le]

end Frame
end
end HexOrder

end

-- HexOrderInvariant.lean
section

/-! # Comparing the remaining variance with the size of the fixed set

After the first step we maintain
    n (energy / n)^260 ≤ |C|.
The iteration stops when |C|⁴ ≤ n³. Clearing the rounding constants
then gives a fixed exponent in the displacement bound.
-/
namespace HexOrder
open Real
variable {n k b : ℕ} {C D E F m : ℝ}

theorem first_energy (hn : 0 < (n : ℝ))
    (hr : rate k ^ 130 * n ≤ m / 8)
    (hd : m * m ≤ 4 * n * D) (he : E ≤ n) (hf : 0 ≤ F) (hu : F ≤ rate k * E) :
    (F / n) ^ 260 * n ≤ D := by
  have hr' := rate_pos k
  have ha : F / n ≤ rate k :=
    (div_le_iff₀ hn).mpr (hu.trans (mul_le_mul_of_nonneg_left he hr'.le))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 260) hn.le).trans ?_
  apply le_of_mul_le_mul_right _ hn
  have hh := pow_le_pow_left₀ (by positivity) hr 2
  rw [mul_pow,← pow_mul] at hh
  change (rate k) ^ 260 * (n : ℝ) ^ 2 ≤ (m / 8) ^ 2 at hh
  linarith only [hh, hd, sq_nonneg m]

theorem next_energy (hn : 0 < (n : ℝ)) (hc : 0 ≤ C) (hm : 0 ≤ m)
    (hr : rate k ^ 130 * n ≤ m / 8)
    (hd : m * C ≤ 4 * n * D) (he : (E / n) ^ 260 * n ≤ C) (hf : 0 ≤ F)
    (hu : F ≤ rate k * E) : (F / n) ^ 260 * n ≤ D := by
  have hr' := rate_pos k
  have ha : F / n ≤ rate k * (E / n) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hu hn.le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 260) hn.le).trans ?_
  rw [mul_pow, mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  have hb : rate k ^ 260 ≤ rate k ^ 130 :=
    pow_le_pow_of_le_one hr'.le ((rate_le _).trans (by norm_num)) (by decide)
  refine (mul_le_mul_of_nonneg_right hb hc).trans ?_
  apply le_of_mul_le_mul_right _ hn
  linarith only [hd, mul_le_mul_of_nonneg_right hr hc, mul_nonneg hm hc]

theorem finish_energy (hn : 0 < (n : ℝ))
    (he : (E / n) ^ 260 * n ≤ C) (ht : C ^ 4 ≤ (n : ℝ) ^ 3) :
    E ^ 1040 * n ≤ (n : ℝ) ^ 1040 := by
  have hx := (pow_le_pow_left₀ (by positivity) he 4).trans ht
  rw [mul_pow,← pow_mul] at hx
  have hs : (E / n) ^ 1040 * n ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pow_pos hn 3)
    rw [mul_assoc,← pow_succ', one_mul]
    exact hx
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul] at hs
  exact hs

theorem round_energy (hn : 0 < n) (hl : 210 ^ 2080 ≤ n) (hp : 0 ≤ E)
    (he : E ^ 1040 * n ≤ (n : ℝ) ^ 1040) :
    ∃ b : ℕ, E ≤ (b : ℝ) / 32 ∧ (6 * (b + 2)) ^ 2080 * n ≤ n ^ 2080 := by
  let b := ⌈32 * E⌉₊
  have h₁ : 32 * E ≤ (b : ℝ) := Nat.le_ceil _
  have h₂ : (b : ℝ) < 32 * E + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨b, by linarith only [h₁],?_⟩
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL : (210 : ℝ) ^ 2080 ≤ n := by exact_mod_cast hl
  have h' : (1 : ℝ) ^ 1040 * n ≤ (n : ℝ) ^ 1040 := by
    rw [one_pow, one_mul]
    exact le_self_pow₀ (by exact_mod_cast (show 1 ≤ n from hn)) (by decide)
  have ht : (max E 1) ^ 1040 * n ≤ (n : ℝ) ^ 1040 := by
    rcases le_total E 1 with h|h
    · rw [max_eq_right h]; exact h'
    · rw [max_eq_left h]; exact he
  have h3 : 6 * ((b : ℝ) + 2) ≤ 210 * max E 1 := by
    linarith only [h₂, le_max_left E 1, le_max_right E 1]
  suffices hh : (6 * ((b : ℝ) + 2)) ^ 2080 * n ≤ (n : ℝ) ^ 2080 by exact_mod_cast hh
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 2080) hN.le).trans ?_
  rw [mul_pow]
  have hs := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,← pow_mul,← pow_mul] at hs
  calc
    _ ≤ (n : ℝ) * (max E 1) ^ 2080 * n := by gcongr
    _ = (max E 1) ^ 2080 * (n : ℝ) ^ 2 := by rw [sq]; ac_rfl
    _ ≤ _ := hs

end HexOrder

end

-- HexOrderSeven.lean
section

/-! # A sufficient input for Proposition 7

This isolates the choice of an initial power and the averaging over
its conjugates. All displacement and tuple costs are explicit. -/
namespace HexOrder
open Hexagon Finset WordBall Seventeen Equiv Real

/-- The uniform condition on escape input used in the hex order argument. -/
def EscapeInput (C : ℝ) (E d n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → ∀ R : ℕ, 1 ≤ R →
      ∀ h ∈ ball S R, n ^ (E + 100) < orderOf h → ¬ Small S (R * n ^ E) →
        ∃ Q : ℕ, 0 < Q ∧ Q ≤ n ^ E ∧ Prepared S (h ^ Q) ⌈C * log n⌉₊ d (R * n ^ E)

/-- The exponent given by `E + 100 + (4 + 2 * d) * ⌈C + 1⌉₊`. -/
noncomputable def exponent (C : ℝ) (E d : ℕ) : ℕ :=
  E + 100 + (4 + 2 * d) * ⌈C + 1⌉₊

end HexOrder

end

-- HexOrderSieveCap.lean
section

/-! # A sieve bound with a cap on the multiplicity of each cofactor -/
namespace HexOrder.Sieve
open Finset Real
noncomputable section
variable {x y z : ℝ} {T : Finset ℕ} {r : ℕ}

open scoped Classical in
theorem top_exists {d : ℕ} (hd : 1 ≤ d) (hx : (d : ℝ) ≤ x) (he : d ∉ free x y z) :
    ∃ a p : ℕ, 1 ≤ a ∧ d = a * p ∧ (d : ℝ) ≤ x ∧ z ≤ p ∧ (p : ℝ) ≤ y ∧
      ∀ q : ℕ, q.Prime → (p : ℝ) < q → (q : ℝ) ≤ y → ¬ q ∣ a := by
  let S := d.primeFactors.filter fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) ≤ y
  have hs : S.Nonempty := by
    by_contra hn
    apply he
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, Nat.le_floor hx⟩, fun p hp hz hy hpd => ?_⟩
    exact hn ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩, hz, hy⟩⟩
  obtain ⟨p, hp, hm⟩ := exists_max_image S id hs
  obtain ⟨hp, hz, hy⟩ := mem_filter.mp hp
  obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨d / p, p, Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos, (Nat.div_mul_cancel hpd).symm,
    hx, hz, hy, fun q hq hl hu hqa => ?_⟩
  have hqp : q ≤ p := hm q (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hq, hqa.trans (Nat.div_dvd_of_dvd hpd), by omega⟩, hz.trans hl.le, hu⟩)
  exact hl.not_ge (by exact_mod_cast hqp)

open scoped Classical in
/--
The uniform condition `∀ U ⊆ T, ∀ (a : ℕ) (p : ℕ → ℕ), 1 ≤ a → (∀ d ∈ U, d = a * p d ∧ (p d :
ℝ) ≤ y) → U.card ≤ r`.
-/
def Cap (T : Finset ℕ) (r : ℕ) (y : ℝ) : Prop :=
  ∀ U ⊆ T, ∀ (a : ℕ) (p : ℕ → ℕ), 1 ≤ a →
    (∀ d ∈ U, d = a * p d ∧ (p d : ℝ) ≤ y) → U.card ≤ r

open scoped Classical in
theorem sieve_cap (hy : 2 ≤ y) (hz : 2 ≤ z) (hx : y * y ≤ x)
    (ha : ∀ d ∈ T, 1 ≤ d ∧ (d : ℝ) ≤ x)
    (hc : Cap T r y) :
    (T.card : ℝ) * log y ≤ 640 * x * log (2 * z) + 2560 * r * (x / z) * log (4 * z) := by
  let S := T \ free x y z
  have ex (d : ℕ) (hd : d ∈ S) := top_exists
    (ha _ (mem_sdiff.mp hd).1).1 (ha _ (mem_sdiff.mp hd).1).2 (mem_sdiff.mp hd).2
  choose! a p hap using ex
  have ht : ∀ d ∈ S, TopFactor x y z a p d := hap
  have hr (b : ℕ) : (S.filter fun d => a d = b).card ≤ r := by
    by_cases hb : 1 ≤ b
    · refine hc _ ((filter_subset _ S).trans sdiff_subset) b p hb ?_
      intro d hd
      obtain ⟨hd, he⟩ := mem_filter.mp hd
      obtain ⟨_, h, _, _, h', _⟩ := ht d hd
      exact ⟨by rw [← he]; exact h, h'⟩
    have he : S.filter (fun d => a d = b) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
      obtain ⟨hd, he⟩ := mem_filter.mp hd
      exact hb (he ▸ (ht d hd).1)
    rw [he, card_empty]
    omega
  have hf : T.card ≤ (free x y z).card + S.card := by
    have hsub : T ⊆ free x y z ∪ S := by
      intro d hd
      by_cases h : d ∈ free x y z
      · exact mem_union.mpr (Or.inl h)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hd, h⟩))
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hxy := (le_mul_of_one_le_right (by linarith : 0 ≤ y) (by linarith : 1 ≤ y)).trans hx
  refine le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hf : (T.card : ℝ) ≤ (free x y z).card + (S.card : ℝ))
    (log_nonneg (by linarith : 1 ≤ y))) ?_
  rw [add_mul]
  exact add_le_add (free_bound hxy hy hz) (top_bound hy hz hx ht hr)

end
end HexOrder.Sieve

end

-- HexOrderSmear.lean
section

/-! # The mean square after averaging over a short interval of powers -/
namespace HexOrder
open Finset Equiv
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {U Y : Finset X}
  {w : Perm X → ℝ} {a : Perm X} {k m n : ℕ}

/-- The smear given by `(∑ r : Fin (k + 1), f (g ((a ^ r.val) (g⁻¹ z)))) / ((k : ℝ) + 1)`. -/
def smear (k : ℕ) (a : Perm X) (f : X → ℝ) (g : Perm X) (z : X) : ℝ :=
  (∑ r : Fin (k + 1), f (g ((a ^ r.val) (g⁻¹ z)))) / ((k : ℝ) + 1)

omit [Fintype X] [DecidableEq X] in
lemma smear_square (k : ℕ) (a : Perm X) (f : X → ℝ) (g : Perm X) (z : X) :
    (smear k a f g (g z)) ^ 2 * ((k : ℝ) + 1) ^ 2 =
      ∑ r : Fin (k + 1), ∑ t : Fin (k + 1),
        f (g ((a ^ r.val) z)) * f (g ((a ^ t.val) z)) := by
  rw [← mul_pow]
  unfold smear
  rw [div_mul_cancel₀ _ (by positivity)]
  rw [show g⁻¹ (g z) = z from g.symm_apply_apply z, sq, sum_mul_sum]

omit [Fintype X] [DecidableEq X] in
lemma smear_energy (k : ℕ) (a : Perm X) (f : X → ℝ) (g : Perm X)
    (hm : ∀ z ∈ U, g z ∈ Y) (hc : U.card = Y.card) :
    energy Y (smear k a f g) * ((k : ℝ) + 1) ^ 2 =
      ∑ r : Fin (k + 1), ∑ t : Fin (k + 1), ∑ z ∈ U,
        f (g ((a ^ r.val) z)) * f (g ((a ^ t.val) z)) := by
  classical
  have h : U.image g = Y := eq_of_subset_of_card_le
    (image_subset_iff.mpr hm) (by rw [card_image_of_injective _ g.injective, hc])
  rw [energy,← h, sum_image g.injective.injOn, sum_mul]
  simp_rw [smear_square]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma collapse (k : ℕ) (x e E : ℝ) :
    (∑ r : Fin (k + 1), ∑ t : Fin (k + 1), ((if r = t then 1 else x) + 2 * e) * E) =
      ((k : ℝ) + 1) * (1 + k * x + ((k : ℝ) + 1) * (2 * e)) * E := by
  have he (r t : Fin (k + 1)) : (if r = t then (1 : ℝ) else x) =
      (if r = t then 1-x else 0) + x := by
    split <;> ring
  simp only [he,← sum_mul, sum_add_distrib, sum_ite_eq, mem_univ,↓reduceIte,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem Sample.smear_bound (s : Sample U Y (1 / (n : ℝ)) w) (hn : 100000000 ≤ n)
    (hN : (Y.card : ℝ) = (n : ℝ) - 2) (hcard : U.card = Y.card)
    (ha : ∀ j : ℕ, ∀ z ∈ U, (a ^ j) z ∈ U)
    (hb : ∀ j : ℕ, 1 ≤ j → ((a ^ j).supportFinsetᶜ).card ≤ j * m)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (h₁ : k ^ 2 * m ≤ n) (h₂ : 2 * m ≤ n)
    (f : X → ℝ) (hf : ∑ z ∈ Y, f z = 0) :
    avg w (fun g => energy Y (smear k a f g)) ≤ 9 / 10 * (rate k * energy Y f) := by
  have hn' : (100000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : 1 < (Y.card : ℝ) := by linarith only [hn', hN]
  have he : 1 / (n : ℝ) ≤ 1 := (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (by linarith only [hn'] : (1 : ℝ) ≤ n)).trans (by norm_num)
  have ha' := sum_le_sum (s:=univ) fun (r : Fin (k + 1)) _ =>
    sum_le_sum (s:=univ) fun (t : Fin (k + 1)) _ => s.corr (by positivity) he hu hcard ha hb f hf
      r t
  rw [collapse] at ha'
  have hmain : avg w (fun g => energy Y (smear k a f g)) * ((k : ℝ) + 1) ^ 2 =
      avg w (fun g => ∑ r : Fin (k + 1), ∑ t : Fin (k + 1), ∑ z ∈ U,
        f (g ((a ^ r.val) z)) * f (g ((a ^ t.val) z))) := by
    rw [avg, avg, sum_mul]
    refine sum_congr rfl fun g _ => ?_
    by_cases hw : w g = 0
    · simp [hw]
    rw [mul_assoc, smear_energy k a f g (s.maps g hw) hcard]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((k : ℝ) + 1) ^ 2)
  rw [hmain]
  simp_rw [avg_sum w (univ : Finset (Fin (k + 1)))]
  refine ha'.trans ?_
  have h := rate_bound hn hN hk hm h₁ h₂
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k : ℝ) + 1)
  exact (mul_le_mul_of_nonneg_right h' (energy_nn Y f)).trans_eq (by ring)

end
end HexOrder

end

-- HexOrderStep.lean
section

/-! # One conjugate costs a controlled fraction of the common fixed set -/
namespace HexOrder
open Finset Equiv WordBall
variable {X : Type} [Fintype X] [DecidableEq X] {S : Finset (Perm X)}
    {W K k : ℕ} {x y : X} {T : ℝ} {C : Finset X} {a : Perm X}

/-- The uniform condition `∀ g ∈ ball S ((Fintype.card X) ^ 40), g * a * g⁻¹ ∈ ball S W`. -/
def ShortTurns (S : Finset (Perm X)) (W : ℕ) (a : Perm X) : Prop :=
  ∀ g ∈ ball S ((Fintype.card X) ^ 40), g * a * g⁻¹ ∈ ball S W

theorem Frame.step (H : Frame a K k T) (s : Hexagon.Ready S) (ha : ShortTurns S W a)
    (hx : x ≠ y) (hc : C ⊆ rest x y) (ht : T ≤ (C.card : ℝ))
    (f : X → ℝ) (hf : ∑ z ∈ rest x y, f z = 0) :
    ∃ (g : Perm X) (D : Finset X), D ⊆ C ∧ D.card < C.card ∧ K ≤ D.card ∧
      ((a.supportFinsetᶜ).card : ℝ) * C.card ≤ 4 * Fintype.card X * D.card ∧
      g * a * g⁻¹ ∈ ball S W ∧ (∀ z ∈ insert x (insert y D), (g * a * g⁻¹) z = z) ∧
      energy (rest x y) (smear k a f g) ≤ rate k * energy (rest x y) f := by
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp H.fixed_pos
  have hu' := Perm.notMem_supportFinset_iff.mp (mem_compl.mp hu)
  have hv' := Perm.notMem_supportFinset_iff.mp (mem_compl.mp hv)
  obtain ⟨w, hs, hw⟩ := sample s huv hx
  have hcard : (rest u v).card = (rest x y).card := by rw [rest_card huv, rest_card hx]
  have h := hs.smear_bound H.degree (H.endpoints hx).1 hcard
    (fun j z hz => pow_rest hu' hv' j hz) H.multiples H.index
    ((by decide : 1 ≤ 2).trans H.fixed_pos) H.window H.half f hf
  obtain ⟨g, hg, hg', D, hd, h₁, h₂, h₃⟩ := H.choose hx w hs hc ht
    (fun g => energy (rest x y) (smear k a f g)) _ (fun _ => energy_nn _ _)
      (mul_nonneg (rate_pos k).le (energy_nn _ _)) h
  obtain ⟨hm, hx', hy'⟩ := hw g hg
  have hfix (z : X) (hz : a z = z) : (g * a * g⁻¹) (g z) = g z := by
    rw [Perm.mul_apply, Perm.mul_apply, show g⁻¹ (g z) = z from g.symm_apply_apply z, hz]
  refine ⟨g, D,?_, h₁, h₂, h₃, ha g hm,?_, hg'⟩
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (hd hz)
    exact (mem_filter.mp ht).2
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · rw [← hx']
      exact hfix _ hu'
    rcases mem_insert.mp hz with rfl | hz
    · rw [← hy']
      exact hfix _ hv'
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (hd hz)
    exact hfix _
      (Perm.notMem_supportFinset_iff.mp (mem_compl.mp (pool_fix a u v (mem_filter.mp ht).1)))

end HexOrder

end

-- HexOrderTriple.lean
section

/-! # Compress an arbitrary stabilizer element on three specified points

A shortest path on triples replaces reducing many exponents individually.
The length of the sampled word and the number of generators do not enter
the estimate. -/
namespace HexOrder
open Finset Equiv WordBall Seventeen Sixteen LowDegree
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A D : Finset (Perm X)} {C Z : Finset X} {W R : ℕ} {g : Perm X}

/-- Replacing each letter of a word preserves the fixed points. -/
theorem replace_letters (hD : ∀ a ∈ D, a ∈ ball A W ∧ ∀ z ∈ C, a z = z)
    (hg : g ∈ ball D R) :
    g ∈ ball A (W * R) ∧ ∀ z ∈ C, g z = z := by
  obtain ⟨l, hl, hw, rfl⟩ := mem_ball.mp hg
  have aux (w : List (Perm X)) (ha : ∀ f ∈ w, f ∈ D) :
      w.prod ∈ ball A (W * w.length) ∧ ∀ z ∈ C, w.prod z = z := by
    induction w with
    | nil => exact ⟨one_mem _ _, fun _ _ => rfl⟩
    | cons f w ih =>
      obtain ⟨hf, he⟩ := hD f (ha _ List.mem_cons_self)
      obtain ⟨hw, hfix⟩ := ih (fun a h => ha a (List.mem_cons_of_mem f h))
      rw [List.prod_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
      refine ⟨mul_mem hf hw, fun z hz => ?_⟩
      rw [Perm.mul_apply, hfix z hz, he z hz]
  obtain ⟨hb, hc⟩ := aux l hl
  exact ⟨ball_mono (Nat.mul_le_mul_left _ hw) hb, hc⟩

theorem triple (hs : ∀ a ∈ D, a⁻¹ ∈ D)
    (hD : ∀ a ∈ D, a ∈ ball A W ∧ ∀ z ∈ C, a z = z)
    (hn : 1 ≤ Fintype.card X) (hz : Z.card ≤ 3)
    (hg : g ∈ Subgroup.closure (D : Set (Perm X))) :
    ∃ b ∈ ball A (W * (Fintype.card X) ^ 3), (∀ z ∈ C, b z = z) ∧
      ∀ z ∈ Z, b z = g z := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe Z)).symm
  let x : Tuple X Z.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨b, hb, he⟩ := short_path hs x g hg
  have hN := Fintype.card_le_of_injective (fun u : Tuple X Z.card => (u : Fin Z.card → X))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
  rw [Fintype.card_fun, Fintype.card_fin] at hN
  obtain ⟨hb', hf⟩ := replace_letters hD
    (ball_mono (hN.trans (Nat.pow_le_pow_right hn hz)) hb)
  refine ⟨b, hb', hf, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
  have hu : b (e i).val = g (e i).val := DFunLike.congr_fun he i
  rwa [hi] at hu

end HexOrder

end

end BabaiDiameter

namespace BabaiDiameter

-- HexOrderVariance.lean
section

/-! # A scalar variance criterion for the escape input

Only a single set V matters. A weighted family in the subgroup generated
by short stabilizer words suffices, with no bound on the sampled word lengths.
The criterion uses the value 1/5 as in the manuscript. -/
namespace HexOrder
open Finset Equiv WordBall
noncomputable section

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    {A D : Finset (Perm X)} {C Z V : Finset X} {W m b d K : ℕ}
    {a : Perm X} {x : X} {w : I → ℝ} {g : I → Perm X} {p : ℝ}

/-- The sum over `i` of `if g i z ∈ V then w i else 0`. -/
def load (w : I → ℝ) (g : I → Perm X) (V : Finset X) (z : X) : ℝ :=
  ∑ i, if g i z ∈ V then w i else 0

omit [Fintype X] in
theorem three_avoid (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hz : Z.card ≤ 3) (hl : ∀ z ∈ Z, load w g V z ≤ 1 / 5) :
    ∃ i, ∀ z ∈ Z, g i z ∉ V := by
  by_contra! h
  have lower (i : I) : w i ≤ ∑ z ∈ Z, if g i z ∈ V then w i else 0 := by
    obtain ⟨z, hz, hg⟩ := h i
    have he := single_le_sum (s := Z) (f := fun y => if g i y ∈ V then w i else (0 : ℝ))
      (fun y _ => by split <;> first | exact hw i | exact le_rfl) hz
    simpa [hg] using he
  have hu : (1 : ℝ) ≤ Z.card * (1 / 5 : ℝ) := by
    calc
      _ = ∑ i, w i := ht.symm
      _ ≤ ∑ i, ∑ z ∈ Z, if g i z ∈ V then w i else 0 := sum_le_sum fun i _ => lower i
      _ = ∑ z ∈ Z, load w g V z := sum_comm
      _ ≤ ∑ _z ∈ Z, (1 / 5 : ℝ) := sum_le_sum hl
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  linarith only [hu, show (Z.card : ℝ) ≤ 3 by exact_mod_cast hz]

/-- The filtered set `Y.filter fun z => 1 / 5 < load w g V z` used by `HexOrder`. -/
def excess (w : I → ℝ) (g : I → Perm X) (V Y : Finset X) : Finset X :=
  Y.filter fun z => 1 / 5 < load w g V z

omit [Fintype X] in
theorem excess_bound {Y : Finset X} (hp : p ≤ 1 / 50)
    (hv : (∑ z ∈ Y, (load w g V z - p) ^ 2) ≤ (b : ℝ) / 32) :
    (excess w g V Y).card ≤ b := by
  have hd : (excess w g V Y).card * (1 / 32 : ℝ) ≤ (b : ℝ) / 32 := by
    calc
      _ = ∑ _z ∈ excess w g V Y, (1 / 32 : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ excess w g V Y, (load w g V z - p) ^ 2 := by
        refine sum_le_sum fun z hz => ?_
        have hl := (mem_filter.mp hz).2
        have h : 9 / 50 ≤ load w g V z - p := by linarith only [hp, hl]
        linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 50) h 2]
      _ ≤ ∑ z ∈ Y, (load w g V z - p) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ _ := hv
  exact_mod_cast (show ((excess w g V Y).card : ℝ) ≤ b by linarith only [hd])

/-- A concentrated average on the complement of the two endpoints,
with all sampled words in the chosen short stabilizer subgroup. -/
theorem variance_escape {y : X} (hy : (a ^ m) x = y)
    (hn : 1 ≤ Fintype.card X)
    (hx : x ∉ C) (hy' : y ∉ C)
    (hs : ∀ u ∈ D, u⁻¹ ∈ D)
    (hD : ∀ u ∈ D, u ∈ ball A W ∧ ∀ z ∈ insert x (insert y C), u z = z)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hg : ∀ i, g i ∈ Subgroup.closure (D : Set (Perm X)))
    (hp : p ≤ 1 / 50)
    (hv : (∑ z ∈ ({x, y} : Finset X)ᶜ, (load w g (a ^ m).supportFinset z - p) ^ 2) ≤ (b : ℝ) / 32) :
    ∃ B : Finset X, B.card ≤ b + 2 ∧ Disjoint C B ∧ x ∈ B ∧ y ∈ B ∧
      Escapes A a m x C B (W * (Fintype.card X) ^ 3) := by
  let E := excess w g (a ^ m).supportFinset ({x, y} : Finset X)ᶜ
  let B := insert x (insert y (E \ C))
  have he : E.card ≤ b := excess_bound hp hv
  have hb : B.card ≤ b + 2 := by
    have h₁ := card_insert_le x (insert y (E \ C))
    have h₂ := card_insert_le y (E \ C)
    have h₃ : (E \ C).card ≤ E.card := card_le_card sdiff_subset
    unfold B
    omega
  have hd : Disjoint C B := by
    refine disjoint_left.mpr fun z hz h => ?_
    simp only [B, mem_insert, mem_sdiff] at h
    rcases h with h|h|h
    · exact hx (h ▸ hz)
    · exact hy' (h ▸ hz)
    · exact h.2 hz
  refine ⟨B, hb, hd, by simp [B], by simp [B],?_⟩
  intro T hT hTB hTC
  have hl (z : X) (hz : z ∈ T) : load w g (a ^ m).supportFinset z ≤ 1 / 5 := by
    have h := disjoint_left.mp hTB hz
    by_contra! hu
    refine h (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨?_, disjoint_left.mp hTC hz⟩)))
    refine mem_filter.mpr ⟨?_, hu⟩
    have hnx : z ≠ x := fun e => h (e ▸ mem_insert_self _ _)
    have hny : z ≠ y := fun e => h (e ▸ mem_insert_of_mem (mem_insert_self _ _))
    simp [hnx, hny]
  obtain ⟨i, hi⟩ := three_avoid hw ht hT hl
  obtain ⟨v, hh, hf, hr⟩ := triple hs hD hn hT (hg i)
  refine ⟨v, hh, hf _ (mem_insert_self _ _),?_,?_,?_⟩
  · rw [hy]
    exact hf _ (mem_insert_of_mem (mem_insert_self _ _))
  · exact fun z hz => hf _ (mem_insert_of_mem (mem_insert_of_mem hz))
  · exact fun z hz => (hr z hz).symm ▸ hi z hz

end
end HexOrder

end

-- HexQuadratic.lean
section

/-! # Bounded orders at a single pair of times

The input concerns a short block on a subspace of rank d ≤ 2/h.
Its largest directional second moment is allowed to be of order L h².
All choices of times and the diffuse alternative are discharged here.
-/
namespace Hexagon
open WordBall Walk Real Equiv Five Module RotationWord Diameter
open scoped RealInnerProductSpace

/-- The uniform condition on quadratic exit used in the hexagon argument. -/
def QuadraticExit : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Finset (Perm V)} {D s t T : ℕ} {h : ℝ}
    (M : Walk.Model S E T) (U : Submodule ℝ E),
    let n := Fintype.card V
    Schedule n D T s t h → (∀ x ∈ S, x⁻¹ ∈ S) →
    1 ≤ finrank ℝ U → (finrank ℝ U : ℝ) ≤ 2 / h →
    (∑ q : Fin s → S, trials M.w q * defectNorm U (M.ρ (Walk.value s q)) ^ 2) ≤ 1 / (D : ℝ) ^ 1999 →
    (finrank ℝ U : ℝ) * h / 2 - 3*√(s : ℝ) * M.eps ≤
      ∑ q : Fin s → S, trials M.w q * ‖U.starProjection (M.block s q)‖^2 →
    (∀ x : E, (∑ q : Fin s → S, trials M.w q * ⟪x, M.block s q⟫^2) ≤
      (6 * (2 * log n * h ^ 2) + 3*√(s : ℝ) * M.eps)*‖x‖^2) →
    ∃ g ∈ ball S T, n ^ 2 < orderOf g

end Hexagon

end

-- HexRotationAffine.lean
section

/-! # Affine commutation in Lemma 16

First interchange powers in the linear parts. Then apply the small
rotation test to the complete pair of words. This gives a uniform
translation error without accumulating one error per interchange. -/
namespace HexRotation
open RotationWord
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Action J E) {n D : ℕ}

lemma commute_power_left (X Y : Rot E) (i : ℕ) :
    gap (X ^ i * Y) (Y * X ^ i) ≤ i * gap (X * Y) (Y * X) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    have h := gap_triangle (X ^ i * X * Y) (X ^ i * Y * X) (Y * (X ^ i * X))
    have h₁ : gap (X ^ i * X * Y) (X ^ i * Y * X) = gap (X * Y) (Y * X) := by
      rw [mul_assoc, mul_assoc, gap_left]
    have h₂ : gap (X ^ i * Y * X) (Y * (X ^ i * X)) = gap (X ^ i * Y) (Y * X ^ i) := by
      rw [← mul_assoc Y, gap_right]
    rw [h₁, h₂] at h
    exact h.trans (by linarith only [ih])

lemma commute_powers (X Y : Rot E) (i j : ℕ) :
    gap (X ^ i * Y ^ j) (Y ^ j * X ^ i) ≤ (i : ℝ) * j * gap (X * Y) (Y * X) := by
  have h := commute_power_left Y X j
  rw [gap_symm, gap_symm (Y * X)] at h
  rw [mul_assoc]
  exact (commute_power_left X (Y ^ j) i).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg i))

lemma commute_range (hn : 2 ≤ n) (hD : n ≤ D) :
    8 * D ^ 5 ≤ D ^ 10 ∧ (n : ℝ) ^ 4 * (2 / (D : ℝ) ^ 200) < cutoff n := by
  have hd : 2 ≤ D := hn.trans hD
  have h8 := (by decide : 8 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left hd 5)
  refine ⟨(Nat.mul_le_mul_right (D ^ 5) h8).trans_eq (by ring),?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (n : ℝ) ≤ D := by exact_mod_cast hD
  have hp : (0 : ℝ) < n := by linarith only [hn']
  have hp' := hp.trans_le hd'
  rw [cutoff,← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ = (n : ℝ) ^ 6 * 2 := by ring
    _ < (n : ℝ) ^ 6 * n ^ 2 := mul_lt_mul_of_pos_left
      (by nlinarith only [hn']) (by positivity)
    _ = (n : ℝ) ^ 8 := by ring
    _ ≤ (D : ℝ) ^ 8 := pow_le_pow_left₀ hp.le hd' _
    _ ≤ _ := pow_le_pow_right₀ (by linarith only [hp', hd', hn']) (by decide)

theorem affine_powers (hn : 2 ≤ n) (hD : n ≤ D)
    (hP : A.PowerBound (D ^ 10) n (error D))
    (u v : List J) (hu : u.length ≤ 2 * D ^ 3) (hv : v.length ≤ 2 * D ^ 3)
    (hx : gap (A.rot u) 1 ≤ 1 / 10) (hy : gap (A.rot v) 1 ≤ 1 / 10)
    {i j : ℕ} (hi : i ≤ n ^ 2) (hj : j ≤ n ^ 2) :
    gap (A.rot (repeatWord u i ++ repeatWord v j))
      (A.rot (repeatWord v j ++ repeatWord u i)) ≤ 2 * error D ∧
    ‖A.shift (repeatWord u i ++ repeatWord v j) -
      A.shift (repeatWord v j ++ repeatWord u i)‖ ≤ 4 * error D := by
  obtain ⟨hl, hb⟩ := commute_range hn hD
  have hlen {w : List J} (hw : w.length ≤ 2 * D ^ 3) {k : ℕ} (hk : k ≤ n ^ 2) :
      (repeatWord w k).length ≤ 2 * D ^ 5 := by
    rw [repeat_length]
    exact (Nat.mul_le_mul hw (hk.trans (Nat.pow_le_pow_left hD _))).trans_eq (by ring)
  have ha := hlen hu hi
  have hc := hlen hv hj
  apply A.close_estimates hP (by rw [List.length_append]; omega)
    (by rw [List.length_append, List.length_append]; omega)
  rw [Action.close, A.rot_append, A.rot_append,
    show A.rot (repeatWord u i) = A.rot u ^ i from repeat_eval A.letter u i,
    show A.rot (repeatWord v j) = A.rot v ^ j from repeat_eval A.letter v j]
  have h := A.approximate_commute hn hD hP u v hu hv hx hy
  rw [comm_gap] at h
  have hmul : (i : ℝ) * j ≤ (n : ℝ) ^ 4 := by
    have h₁ : (i : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hi
    have h₂ : (j : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hj
    exact (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  exact (commute_powers _ _ i j).trans_lt
    ((mul_le_mul hmul h (gap_nonneg _ _) (by positivity)).trans_lt hb)

end HexRotation

end

-- HexRotationCodes.lean
section

/-! # An operator norm cover for an arbitrary family of rotations

A bound on the size of every finite separated set suffices to find
a maximal separated set, even for an infinite alphabet. -/
namespace HexRotation
open Module Finset RotationWord
variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d k : ℕ}

theorem operator_dimension :
    finrank ℝ (E →L[ℝ] E) = (finrank ℝ E) ^ 2 := by
  let e : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E) := LinearMap.toContinuousLinearMap
  rw [← e.finrank_eq, Module.finrank_linearMap, sq]

theorem rotation_centers (W : I → Rot E) (hd : finrank ℝ E ≤ d) :
    ∃ C : Finset I, C.card ≤ 41 ^ (d ^ 2) ∧ ∀ i, ∃ j : ↥C, gap (W i) (W j.val) < 1 / 20 := by
  classical
  let sep (C : Finset I) := ∀ i ∈ C, ∀ j ∈ C, i ≠ j → 1 / 20 ≤ gap (W i) (W j)
  have bound (C : Finset I) (hc : sep C) : C.card ≤ 41 ^ (d ^ 2) := by
    have hb (i : I) (_ : i ∈ C) : ‖op (W i)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      change ‖W i x‖ ≤ 1 * ‖x‖
      rw [LinearIsometryEquiv.norm_map, one_mul]
    have hs := Rotation.pack_centers C (fun i => op (W i)) hb hc
    rw [operator_dimension] at hs
    exact hs.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hd _))
  let P (n : ℕ) := ∃ C : Finset I, C.card = n ∧ sep C
  have h0 : P 0 := ⟨∅, card_empty, by simp [sep]⟩
  obtain ⟨C, hc, hs⟩ := Nat.findGreatest_spec (Nat.zero_le (41 ^ (d ^ 2))) h0
  refine ⟨C, bound C hs,?_⟩
  intro i
  by_contra! h
  have he (j : I) (hj : j ∈ C) : 1 / 20 ≤ gap (W i) (W j) := h ⟨j, hj⟩
  have hi : i ∉ C := by
    intro hi
    have hh := he i hi
    norm_num at hh
  have hn : sep (insert i C) := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl|hxc
    · exact he y ((mem_insert.mp hy).resolve_left (Ne.symm hxy))
    rcases mem_insert.mp hy with rfl|hyc
    · rw [gap_symm]
      exact he x hxc
    · exact hs x hxc y hyc hxy
  have hle := Nat.le_findGreatest (bound _ hn) (show P (insert i C).card from ⟨_, rfl, hn⟩)
  rw [card_insert_of_notMem hi,← hc] at hle
  exact Nat.not_succ_le_self _ hle

theorem rotation_codes (W : I → Rot E) (hd : finrank ℝ E ≤ d) (hk : 41 ^ (d ^ 2) ≤ k) :
    ∃ c : I → Fin k, ∀ i j, c i = c j → gap (W i) (W j) < 1 / 10 := by
  obtain ⟨C, hc, h⟩ := rotation_centers W hd
  choose p hp using h
  obtain ⟨f⟩ : Nonempty (↥C ↪ Fin k) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hc.trans hk
  refine ⟨fun i => f (p i),?_⟩
  intro i j he
  have hi := hp i
  rw [f.injective he] at hi
  have hj := hp j
  rw [gap_symm] at hj
  exact (gap_triangle _ (W (p j).val) _).trans_lt (by linarith only [hi, hj])

end HexRotation

end

-- HexRotationMean.lean
section

/-! # Cyclic averages of powers

All estimates use finite sums over a complete period. The endpoint
error bounds the displacement of the average under every partial
power, by telescoping. -/
namespace HexRotation
open Finset Module RotationWord
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {ε : ℝ}

/-- The average given by `(m : ℝ)⁻¹ • ∑ i ∈ range m, f i`. -/
def avg (m : ℕ) (f : ℕ → E) : E := (m : ℝ)⁻¹ • ∑ i ∈ range m, f i

lemma avg_constant (hm : 1 ≤ m) (x : E) : avg m (fun _ => x) = x := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [avg, sum_const, card_range,← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hp.ne']

lemma avg_sub (m : ℕ) (f g : ℕ → E) :
    avg m f - avg m g = avg m (fun i => f i - g i) := by
  rw [avg, avg, avg,← smul_sub, sum_sub_distrib]

lemma avg_add (m : ℕ) (f g : ℕ → E) :
    avg m f + avg m g = avg m (fun i => f i + g i) := by
  rw [avg, avg, avg,← smul_add, sum_add_distrib]

lemma avg_const_add (hm : 1 ≤ m) (x : E) (f : ℕ → E) :
    x + avg m f = avg m (fun i => x + f i) := by
  exact (congrArg (fun y => y + avg m f) (avg_constant hm x).symm).trans (avg_add _ _ _)

lemma avg_map (A : E →ₗ[ℝ] F) (m : ℕ) (f : ℕ → E) :
    A (avg m f) = avg m (fun i => A (f i)) := by
  rw [avg, map_smul, map_sum, avg]

lemma avg_swap (m n : ℕ) (f : ℕ → ℕ → E) :
    avg m (fun i => avg n (f i)) = avg n (fun j => avg m (fun i => f i j)) := by
  simp only [avg,← smul_sum]
  rw [smul_comm, sum_comm]

lemma norm_avg_le (hm : 1 ≤ m) (f : ℕ → E) (h : ∀ i < m, ‖f i‖ ≤ ε) :
    ‖avg m f‖ ≤ ε := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [avg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
  exact (norm_sum_le _ _).trans ((sum_le_sum (s := range m)
    (fun i hi => h i (mem_range.mp hi))).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]))

lemma norm_orbit_le (U : Rot E) (m : ℕ) (x : E) : ‖orbitSum U m x‖ ≤ m*‖x‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [LinearIsometryEquiv.norm_map, sum_const, card_range, nsmul_eq_mul, le_refl]

/-- The numerical cycle used in the hex rotation estimate. -/
def cycle (U : Rot E) (m : ℕ) : End ℝ E where
  toFun x := avg m (fun i => (U ^ i) x)
  map_add' x y := by simp only [map_add, avg_add]
  map_smul' r x := by
    simp only [RingHom.id_apply, map_smul, avg,← smul_sum]
    rw [smul_comm]

lemma cycle_apply (U : Rot E) (m : ℕ) (x : E) :
    cycle U m x = avg m (fun i => (U ^ i) x) := rfl

lemma cycle_shrinks (U : Rot E) (hm : 1 ≤ m) (x : E) :
    ‖cycle U m x‖ ≤ ‖x‖ := by
  rw [cycle_apply]
  exact norm_avg_le hm _ fun _ _ => (LinearIsometryEquiv.norm_map _ _).le

lemma cycle_move (U : Rot E) (m : ℕ) (x : E) :
    U (cycle U m x) - cycle U m x = (m : ℝ)⁻¹ • ((U ^ m) x - x) := by
  have h (i : ℕ) : U ((U ^ i) x) = (U ^ i) (U x) := by
    rw [← rot_mul,← rot_mul,← pow_succ',← pow_succ]
  rw [cycle_apply, avg, map_smul, map_sum,← smul_sub,← telescope]
  simp only [h, orbitSum, map_sub, sum_sub_distrib]

lemma cycle_invariant (U : Rot E) (hm : 1 ≤ m) (h : gap (U ^ m) 1 ≤ ε)
    (x : E) {i : ℕ} (hi : i ≤ m) :
    ‖(U ^ i) (cycle U m x) - cycle U m x‖ ≤ ε*‖x‖ := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [← telescope]
  refine (norm_orbit_le _ _ _).trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hi) (norm_nonneg _)).trans ?_)
  rw [cycle_move, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    mul_inv_cancel_left₀ hp.ne']
  exact (apply_gap _ 1 x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

end
end HexRotation

end

-- HexRotationProducts.lean
section

/-! # Ordered products of nearly commuting averages

The condition on the bilinear form measures A* A − A. Under
multiplication, commuting one factor through the tail costs twice
the commutation error. This avoids sorting a doubled list. -/
namespace HexRotation
open Module
open scoped RealInnerProductSpace
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B T : End ℝ E} {ε δ η : ℝ}

/-- The uniform condition `∀ x, ‖A x‖ ≤ ‖x‖`. -/
def Shrinks (A : End ℝ E) : Prop := ∀ x, ‖A x‖ ≤ ‖x‖

/-- The uniform condition `∀ x y, |⟪A x, A y⟫ - ⟪x, A y⟫| ≤ ε*‖x‖*‖y‖`. -/
def Stable (A : End ℝ E) (ε : ℝ) : Prop :=
  ∀ x y, |⟪A x, A y⟫ - ⟪x, A y⟫| ≤ ε*‖x‖*‖y‖

/-- The uniform condition `∀ x, ‖A (B x) - B (A x)‖ ≤ δ*‖x‖`. -/
def Swaps (A B : End ℝ E) (δ : ℝ) : Prop :=
  ∀ x, ‖A (B x) - B (A x)‖ ≤ δ*‖x‖

lemma Stable.gram [FiniteDimensional ℝ E] (h : Stable A ε) (he : 0 ≤ ε) (x : E) :
    ‖A.adjoint (A x) - A x‖ ≤ ε*‖x‖ := by
  let y := A.adjoint (A x) - A x
  have hh := h y x
  rw [← A.adjoint_inner_right,← inner_sub_right] at hh
  change |⟪y, y⟫| ≤ ε*‖y‖*‖x‖ at hh
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq, mul_right_comm] at hh
  change ‖y‖ ≤ _
  by_cases hy : 0 < ‖y‖
  · exact le_of_mul_le_mul_right hh hy
  exact (not_lt.mp hy).trans (mul_nonneg he (norm_nonneg x))

lemma Shrinks.mul (ha : Shrinks A) (hb : Shrinks B) : Shrinks (A * B) :=
  fun x => (ha _).trans (hb x)

lemma Swaps.mul (ha : Shrinks A) (hb : Shrinks B)
    (hu : Swaps T A ε) (hv : Swaps T B δ) (he : 0 ≤ ε) :
    Swaps T (A * B) (ε + δ) := by
  intro x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A (T (B x))) _).trans (add_le_add ?_ ?_)
  · exact (hu _).trans (mul_le_mul_of_nonneg_left (hb _) he)
  rw [← map_sub]
  exact (ha _).trans (hv _)

lemma Stable.mul (ha : Shrinks A) (hb : Shrinks B)
    (hu : Stable A ε) (hv : Stable B η) (hc : Swaps A B δ)
    (he : 0 ≤ ε) (hh : 0 ≤ η) :
    Stable (A * B) (ε + η + 2 * δ) := by
  intro x y
  have h₁ := (hu (B x) (B y)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hb x) he) (hb y) (norm_nonneg _) (by positivity))
  have h₂ := (hv x (A y)).trans (mul_le_mul_of_nonneg_left (ha y) (by positivity))
  have h₃ := (abs_real_inner_le_norm (B x-x) (A (B y)-B (A y))).trans
    (mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hb x) le_rfl)) (hc y)
      (norm_nonneg _) (by positivity))
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at h₃
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).1, (abs_le.mp h₃).1],
    by linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).2, (abs_le.mp h₃).2]⟩

/-- The chain given by `(L.map F).prod`. -/
noncomputable def chain (F : I → End ℝ E) (L : List I) := (L.map F).prod

variable {F : I → End ℝ E}

lemma chain_shrinks (h : ∀ i, Shrinks (F i)) (L : List I) : Shrinks (chain F L) := by
  induction L with
  | nil => exact fun _ => le_rfl
  | cons i L ih =>
    rw [chain, List.map_cons, List.prod_cons]
    exact (h i).mul ih

lemma chain_swaps (h : ∀ i, Shrinks (F i)) (hc : ∀ i, Swaps T (F i) δ)
    (hd : 0 ≤ δ) (L : List I) : Swaps T (chain F L) (L.length * δ) := by
  induction L with
  | nil => intro x; simp [chain]
  | cons i L ih =>
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm, chain, List.map_cons,
      List.prod_cons]
    exact (hc i).mul (h i) (chain_shrinks h L) ih hd

theorem chain_stable (h : ∀ i, Shrinks (F i)) (hs : ∀ i, Stable (F i) ε)
    (hc : ∀ i j, Swaps (F i) (F j) δ) (he : 0 ≤ ε) (hd : 0 ≤ δ) (L : List I) :
    Stable (chain F L) (L.length * ε + (L.length : ℝ) ^ 2 * δ) := by
  induction L with
  | nil => intro x y; simp [chain]
  | cons i L ih =>
    have hx := (hs i).mul (h i) (chain_shrinks h L) ih (chain_swaps h (hc i) hd L) he
      (by positivity)
    intro x y
    rw [List.length_cons, Nat.cast_succ, chain, List.map_cons, List.prod_cons]
    refine (hx x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))
    linarith only [hd]

end HexRotation

end

-- HexRotationRanks.lean
section

/-! # Detecting a rank decrease without sorting the factors

If Q is close to B P for projections P and Q, it is small on the
kernel of P. By duality the range of Q is close to that of P.
When the rank has not dropped, B nearly fixes the old range. -/
namespace HexRotation
open Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} {P Q : Submodule ℝ E} {B : End ℝ E}

lemma range_close (he : 0 ≤ ε)
    (h : ∀ x, ‖B (P.starProjection x) - Q.starProjection x‖ ≤ ε * ‖x‖)
    {x : E} (hx : x ∈ Q) : ‖x - P.starProjection x‖ ≤ ε*‖x‖ := by
  let z := x - P.starProjection x
  have hz : P.starProjection z = 0 := by
    unfold z
    rw [map_sub, P.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _), sub_self]
  have hh := h z
  rw [hz, map_zero, zero_sub, norm_neg] at hh
  have ident : ‖z‖^2 = ⟪Q.starProjection z, x⟫ := by
    rw [Q.inner_starProjection_left_eq_right, Q.starProjection_eq_self_iff.mpr hx,
      ← real_inner_self_eq_norm_sq]
    calc
      ⟪z, z⟫ = ⟪z, x - P.starProjection x⟫ := rfl
      _ = _ := by rw [inner_sub_right,← P.inner_starProjection_left_eq_right, hz,
        inner_zero_left, sub_zero]
  change ‖z‖ ≤ _
  by_cases hc : 0 < ‖z‖
  · apply le_of_mul_le_mul_right _ hc
    rw [← sq, ident, mul_right_comm ε]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
  exact (not_lt.mp hc).trans (mul_nonneg he (norm_nonneg _))

theorem fixed_of_rank (he : 0 ≤ ε) (he' : ε ≤ 1 / 2)
    (h : ∀ x, ‖B (P.starProjection x) - Q.starProjection x‖ ≤ ε * ‖x‖)
    (hr : finrank ℝ P ≤ finrank ℝ Q) {y : E} (hy : y ∈ P) :
    ‖B y - y‖ ≤ 4 * ε*‖y‖ := by
  let f : Q →ₗ[ℝ] P := P.orthogonalProjectionOnto.toLinearMap.comp Q.subtype
  have hf (x : Q) : (f x).val = P.starProjection x.val := rfl
  have hn (x : Q) : ‖x.val‖ ≤ 2*‖(f x).val‖ := by
    have hc := range_close he h x.property
    rw [hf]
    linarith only [hc, norm_sub_norm_le x.val (P.starProjection x.val),
      mul_le_mul_of_nonneg_right he' (norm_nonneg x.val)]
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hh := hn x
    rw [hx, Submodule.coe_zero, norm_zero, mul_zero] at hh
    exact Subtype.ext (norm_le_zero_iff.mp hh)
  have hsurj : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj]
    exact (LinearMap.finrank_le_finrank_of_injective hinj).antisymm hr
  obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
  have hp : P.starProjection x.val = y := (hf _).symm.trans (congrArg Subtype.val hx)
  have hu := hn x
  rw [hf, hp] at hu
  have hc := range_close he h x.property
  rw [hp] at hc
  have hb := h x.val
  rw [hp, Q.starProjection_eq_self_iff.mpr x.property] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ x.val _).trans
    (by linarith only [hc, hb, mul_le_mul_of_nonneg_left hu he])

end HexRotation

end

-- HexRotationShift.lean
section

/-! # Affine cyclic averages in Lemma 16

A single small-period relation bounds the drift of each average on
its own translation. On pairs, interchange whole powers and then
average the resulting translation error. -/
namespace HexRotation
open Finset Module RotationWord
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Action J E) {m k n D : ℕ} {ε M : ℝ}

/-- The center given by `avg m (fun i => A.shift (repeatWord w i))`. -/
noncomputable def center (w : List J) (m : ℕ) : E :=
  avg m (fun i => A.shift (repeatWord w i))

lemma center_bound (w : List J) (hm : 1 ≤ m) (hM : 0 ≤ M) (hs : ∀ a, ‖A.step a‖ ≤ M) :
    ‖center A w m‖ ≤ w.length * (m : ℝ) * M := by
  refine norm_avg_le hm _ fun i hi => (A.shift_bound hs _).trans ?_
  rw [repeat_length, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hi.le) (Nat.cast_nonneg _)) hM

lemma cycle_orbit (U : Rot E) (m i : ℕ) (x : E) :
    cycle U m (orbitSum U i x) = orbitSum U i (cycle U m x) := by
  have hh (a b : ℕ) : (U ^ a) ((U ^ b) x) = (U ^ b) ((U ^ a) x) := by
    rw [← rot_mul,← rot_mul,← pow_add,← pow_add, add_comm]
  unfold orbitSum
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [cycle_apply, cycle_apply, avg, avg, map_smul, map_sum]
  exact congrArg _ (sum_congr rfl fun _ _ => hh _ _)

theorem center_small (w : List J) (hm : 1 ≤ m) (h : ‖A.shift (repeatWord w m)‖ ≤ ε) :
    ‖cycle (A.rot w) m (center A w m)‖ ≤ ε := by
  unfold center
  rw [avg_map]
  refine norm_avg_le hm _ fun i hi => ?_
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [A.shift_repeat, cycle_orbit]
  refine (norm_orbit_le _ _ _).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le)
    (norm_nonneg _)).trans ?_)
  rw [cycle_apply, avg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    mul_inv_cancel_left₀ hp.ne']
  rwa [A.shift_repeat] at h

lemma centers_comp (u v : List J) (m : ℕ) (hk : 1 ≤ k) :
    center A u m + cycle (A.rot u) m (center A v k) =
      avg m (fun i => avg k (fun j => A.shift (repeatWord u i ++ repeatWord v j))) := by
  rw [center, center, cycle_apply, avg_add]
  congr 1
  funext i
  rw [show A.rot u ^ i = A.rot (repeatWord u i) from (repeat_eval A.letter u i).symm]
  simp only [A.shift_append,← avg_const_add hk]
  simp only [avg, map_smul, map_sum]

theorem centers_swaps (hn : 2 ≤ n) (hD : n ≤ D)
    (hP : A.PowerBound (D ^ 10) n (error D))
    (u v : List J) (hu : u.length ≤ 2 * D ^ 3) (hv : v.length ≤ 2 * D ^ 3)
    (hx : gap (A.rot u) 1 ≤ 1 / 10) (hy : gap (A.rot v) 1 ≤ 1 / 10)
    (hm : 1 ≤ m) (hm' : m ≤ n ^ 2) (hk : 1 ≤ k) (hk' : k ≤ n ^ 2) :
    ‖(center A u m + cycle (A.rot u) m (center A v k)) -
      (center A v k + cycle (A.rot v) k (center A u m))‖ ≤ 4 * error D := by
  rw [centers_comp A u v m hk, centers_comp A v u k hm,
    avg_swap k m (fun j i => A.shift (repeatWord v j ++ repeatWord u i)), avg_sub]
  refine norm_avg_le hm _ fun i hi => ?_
  rw [avg_sub]
  exact norm_avg_le hk _ fun j hj => (affine_powers A hn hD hP u v hu hv hx hy
    (hi.le.trans hm') (hj.le.trans hk')).2

end HexRotation

end

-- HexRotationTransport.lean
section

/-! # Transport of averages across a letter

With formal inverse letters, the rotations satisfy the conjugation
identities exactly. Compare the translations of the two words with
the same rotation using the short relation estimate. Thus no inverse
identity for the translations is required.
-/
namespace HexRotation
open RotationWord
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Action J E) {m n H : ℕ} {δ : ℝ}

/-- The conjugated given by `s ++ w ++ A.invert s`. -/
def conjugated (w s : List J) := s ++ w ++ A.invert s

lemma conjugated_length (w s : List J) :
    (conjugated A w s).length = s.length + w.length + s.length := by
  rw [conjugated, List.length_append, List.length_append, A.invert_length]

lemma conjugated_rot (w s : List J) :
    A.rot (conjugated A w s) = A.rot s * A.rot w * (A.rot s)⁻¹ := by
  rw [conjugated, A.rot_append, A.rot_append, A.rot_invert]

lemma conjugated_power (w s : List J) (i : ℕ) :
    A.rot (conjugated A w s) ^ i = A.rot s * (A.rot w) ^ i * (A.rot s)⁻¹ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ih, conjugated_rot, pow_succ]
    simp only [mul_assoc, inv_mul_cancel_left]

lemma conjugated_gap (w s : List J) (i : ℕ) :
    gap (A.rot (conjugated A w s) ^ i) 1 = gap (A.rot w ^ i) 1 := by
  rw [conjugated_power,← gap_right _ _ (A.rot s), inv_mul_cancel_right, one_mul]
  simpa only [mul_one] using gap_left (A.rot s) (A.rot w ^ i) 1

lemma conjugated_swap (w s : List J) (a : J) (i : ℕ) :
    A.rot (conjugated A w s) ^ i * A.letter a =
      A.letter a * A.rot (conjugated A w (A.rev a::s)) ^ i := by
  rw [conjugated_power, conjugated_power,
    show A.rot (A.rev a::s) = (A.letter a)⁻¹ * A.rot s by simp [Action.rot, A.undo],
    mul_inv_rev, inv_inv]
  simp only [mul_assoc, mul_inv_cancel_left]

lemma cycle_transport (u v : List J) (a : J)
    (h : ∀ i, A.rot u ^ i * A.letter a = A.letter a * A.rot v ^ i)
    (m : ℕ) (x : E) :
    cycle (A.rot u) m (A.letter a x) = A.letter a (cycle (A.rot v) m x) := by
  rw [cycle_apply, cycle_apply, avg, avg, map_smul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← rot_mul, h, rot_mul]

theorem center_transport (hn : 0 < n) (hP : A.PowerBound H n δ)
    (u v : List J) (a : J)
    (h : ∀ i, A.rot u ^ i * A.letter a = A.letter a * A.rot v ^ i)
    (hm : 1 ≤ m)
    (hu : 2 * (u.length * m + 1) ≤ H) (hv : 2 * (v.length * m + 1) ≤ H) :
    ‖center A u m + cycle (A.rot u) m (A.step a) -
      (A.step a + A.letter a (center A v m))‖ ≤ 4 * δ := by
  have he : A.letter a (center A v m) =
      avg m (fun i => A.letter a (A.shift (repeatWord v i))) := by
    rw [center, avg, map_smul, map_sum, avg]
  rw [he, center, cycle_apply, avg_add, avg_const_add hm, avg_sub]
  refine norm_avg_le hm _ fun i hi => ?_
  let r := repeatWord u i ++ [a]
  let t := a :: repeatWord v i
  have hr : 2 * r.length ≤ H := by
    simp only [r, List.length_append, repeat_length, List.length_cons, List.length_nil]
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi.le) _)).trans hu
  have ht : 2 * t.length ≤ H := by
    simp only [t, List.length_cons, repeat_length]
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi.le) _)).trans hv
  have hc : A.close n r t := by
    have he' : A.rot r = A.rot t := by
      rw [show A.rot r = A.rot (repeatWord u i) * A.letter a by simp [r, Action.rot],
        show A.rot t = A.letter a * A.rot (repeatWord v i) by simp [t, Action.rot],
        show A.rot (repeatWord u i) = A.rot u ^ i from repeat_eval A.letter u i,
        show A.rot (repeatWord v i) = A.rot v ^ i from repeat_eval A.letter v i, h]
    rw [Action.close, he', gap_self]
    exact cutoff_pos hn
  have hh := (A.close_estimates hP (show r.length + r.length ≤ H by omega)
    (show r.length + t.length ≤ H by omega) hc).2
  unfold r t at hh
  rw [A.shift_append, Action.shift, Action.shift, Action.shift, map_zero, add_zero,
    show A.rot (repeatWord u i) = A.rot u ^ i from repeat_eval A.letter u i] at hh
  exact hh

theorem affine_transport (hn : 0 < n) (hP : A.PowerBound H n δ)
    (u v : List J) (a : J)
    (h : ∀ i, A.rot u ^ i * A.letter a = A.letter a * A.rot v ^ i)
    (hm : 1 ≤ m)
    (hu : 2 * (u.length * m + 1) ≤ H) (hv : 2 * (v.length * m + 1) ≤ H)
    (x : E) :
    ‖center A u m + cycle (A.rot u) m (A.step a + A.letter a x) -
      (A.step a + A.letter a (center A v m + cycle (A.rot v) m x))‖ ≤ 4 * δ := by
  rw [map_add, map_add, cycle_transport A u v a h,← add_assoc,← add_assoc (A.step a),
    add_sub_add_right_eq_sub]
  exact center_transport A hn hP u v a h hm hu hv

end HexRotation

end

-- HexLastPrefix.lean
section

/-! # Proposition 5 from a good prefix and its short orbits

The reduction below starts with the two conclusions on the same prefix
that precede the counting argument. There is no growth assumption at
radius `19R`. Everything after selecting the prefix and the orbits is
deduced from the actual word balls.
-/
namespace Hexagon.Last
open Equiv Real WordBall LowDegree Eleven Twelve Diameter
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W : ℕ} {δ c₀ : ℝ}

/-- The conclusion of Lemma 10 with an explicit allowance for the number
of representatives. The covered set need not exhaust the complement of P. -/
def ShortOrbits (S : Finset (Perm V)) (R : ℕ) {k : ℕ} (P : Tuple V k) : Prop :=
  let n := Fintype.card V
  ∃ b : ℕ, (b : ℝ) ≤ (log n) ^ 2 ∧
    ∃ H : List (Perm V), H.length = 100000 ∧
      (∀ h ∈ H, h ∈ ball S (4 * R) ∧ ∀ i, h (P i) = P i) ∧
      ∃ (r : Fin b → V) (Y : Finset V), 99 * (n-k) ≤ 100 * Y.card ∧
        ∀ y ∈ Y, ∃ i, (orbits H).r (r i) y

/-- The tuple image lower bound and Lemma 10 are needed only if the
two earlier tests for small support and fast volume growth have failed. -/
def PrefixInput (S : Finset (Perm V)) (W : ℕ) (δ c₀ : ℝ) : Prop :=
  let n := Fintype.card V
  ∀ R, W ≤ R → (n : ℝ) ^ δ ≤ exponent S R → ¬ Small S (12 * R) →
    let T := exponent S R
    let η := (log T / log n) / 100000000
    let k := ⌊(1-η) * T⌋₊
    ((ball S (9 * R)).card : ℝ) < ((ball S R).card : ℝ) ^ (1 + c₀ * η) →
      ∃ P : Tuple V k, (n : ℝ) ^ ((1-η) * k) ≤ (imagesOf S (3 * R) P).card ∧ ShortOrbits S R P

end Hexagon.Last

end

-- HexObserveData.lean
section

/-! # Matrix hypotheses for the last part of Lemma 2

All row pairs are used, including repeated labels. Extend the matrices
by zero where needed. Squared Frobenius norms are unnormalized.
-/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

/-- The sum over `b` of `∑ x, ∑ z, (G x b z - H x b z) ^ 2`. -/
def frob (G H : Kernel V) := ∑ b, ∑ x, ∑ z, (G x b z - H x b z) ^ 2

/-- The pull given by `fun x b z => H (g x) (g ∘ b) (g z)`. -/
def pull (H : Kernel V) (g : Perm V) : Kernel V :=
  fun x b z => H (g x) (g ∘ b) (g z)

/-- The pair op functions of type `V → V → V → V → ℝ`. -/
abbrev PairOp (V : Type) := V → V → V → V → ℝ

/-- The sum over `x` of `∑ z, H i j x z * u x z`. -/
def act (H : PairOp V) (u : V → V → ℝ) (i j : V) :=
  ∑ x, ∑ z, H i j x z * u x z

/--
The model given by `fun i j x z => (if i = x ∧ j = z then a else 0) + (if i = z ∧ j = x then
b else 0)`.
-/
def model (a b : ℝ) : PairOp V := fun i j x z =>
  (if i = x ∧ j = z then a else 0) + (if i = z ∧ j = x then b else 0)

/-- The sum over `i` of `∑ j, ∑ x, ∑ z, (H i j x z - model a b i j x z) ^ 2`. -/
def defect (H : PairOp V) (a b : ℝ) :=
  ∑ i, ∑ j, ∑ x, ∑ z, (H i j x z - model a b i j x z) ^ 2

/-- The prefix weight given by `(Fintype.card (Tuple V r) : ℝ)⁻¹`. -/
def prefixWeight (_ : Tuple V r) := (Fintype.card (Tuple V r) : ℝ)⁻¹

/--
The uniform condition `∀ u : V → V → ℝ, (∑ i, ∑ j, act H u i j ^ 2) = ∑ b, (∑ x, ∑ z, u x z *
G x b z) ^ 2`.
-/
def Represents (G : Kernel V) (H : PairOp V) : Prop :=
  ∀ u : V → V → ℝ, (∑ i, ∑ j, act H u i j ^ 2) =
    ∑ b, (∑ x, ∑ z, u x z * G x b z) ^ 2

/--
The matrix input data used by `Observe`, carrying `entries`, `squares`, `centered`,
`bounded`, `clip`.
-/
structure MatrixInput (ν : Prob V) (θ a b : ℝ) (G K : (Fin r → V) → Kernel V)
    (H : Tuple V r → PairOp V) : Prop where
  entries : ∀ Y x p z, |G Y x p z| ≤ 1
  squares : ∀ Y x p, ∑ z, G Y x p z ^ 2 ≤ 10 * (Fintype.card V : ℝ) * θ
  centered : ∀ Y x p, ∑ z, K Y x p z = 0
  bounded : ∀ Y, Operator (K Y) θ
  clip : (∑ X : Tuple V r, prefixWeight X * frob (G X) (K X)) ≤
    (Fintype.card V : ℝ) ^ 5 * θ / 10 ^ 27
  moved : (∑ X : Tuple V r, prefixWeight X * ν.E (fun g => frob (G X) (pull (G (g ∘ X)) g))) ≤
    (Fintype.card V : ℝ) ^ 5 * θ / 10 ^ 27
  represents : ∀ X : Tuple V r, Represents (G X) (H X)
  lower : (Fintype.card V : ℝ) ^ 3 * θ / 4 ≤ a ^ 2 + b ^ 2
  approximation : (∑ X : Tuple V r, prefixWeight X * defect (H X) a b) ≤
    (Fintype.card V : ℝ) ^ 5 * θ / 10 ^ 27

end
end Hexagon.Observe

end

-- HexObserveGeometry.lean
section

/-! # A test vector for a pair of rows

On the full ordered-pair space the inner product with the transpose
vanishes exactly when the centered indicator has equal coordinates.
-/
namespace Hexagon.Observe
open Finset Equiv Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {x y : V}

/-- The delta given by `(if z = x then 1 else 0) - (if z = y then 1 else 0)`. -/
def delta (x y z : V) : ℝ := (if z = x then 1 else 0) - (if z = y then 1 else 0)

/-- The pair given by `delta x y i * u j`. -/
def pair (x y : V) (u : V → ℝ) (i j : V) := delta x y i * u j

lemma sum_delta (x y : V) (f : V → ℝ) : ∑ i, delta x y i * f i = f x - f y := by
  simp only [delta, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    sum_ite_eq', mem_univ,↓reduceIte]

lemma sum_pair (x y : V) (u : V → ℝ) (B : V → V → ℝ) :
    ∑ i, ∑ j, pair x y u i j * B i j =
      (∑ j, u j * B x j) - ∑ j, u j * B y j := by
  simp only [pair, mul_assoc,← mul_sum]
  exact sum_delta x y (fun i => ∑ j, u j * B i j)

lemma pair_sq (hxy : x ≠ y) (u : V → ℝ) :
    ∑ i, ∑ j, pair x y u i j ^ 2 = 2 * ∑ i, u i ^ 2 := by
  have he : ∑ i, delta x y i ^ 2 = 2 := by
    simp only [sq, sum_delta]
    norm_num [delta, hxy, hxy.symm]
  simp only [pair, mul_pow,← mul_sum,← sum_mul, he]

lemma pair_cross (x y : V) (u : V → ℝ) (he : u x = u y) :
    ∑ i, ∑ j, pair x y u i j * pair x y u j i = 0 := by
  rw [sum_pair x y u (fun i j => pair x y u j i)]
  simp only [pair, he, sub_self]

lemma act_model (a b : ℝ) (f : V → V → ℝ) (i j : V) :
    act (model a b) f i j = a * f i j + b * f j i := by
  have h (a : ℝ) (i j : V) : (∑ x, ∑ z, (if i = x ∧ j = z then a else 0) * f x z) =
      a * f i j := by
    rw [sum_eq_single i]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  unfold act model
  simp only [add_mul, sum_add_distrib]
  rw [h]
  exact congrArg (_ + ·) (by simpa only [and_comm] using h b j i)

lemma model_size (a b : ℝ) (hxy : x ≠ y) (u : V → ℝ) (he : u x = u y) :
    (∑ i, ∑ j, act (model a b) (pair x y u) i j ^ 2) =
      (a ^ 2 + b ^ 2) * (2*∑ i, u i ^ 2) := by
  let p := pair x y u
  have h (i j : V) : act (model a b) p i j ^ 2 =
      a ^ 2 * (p i j) ^ 2 + b ^ 2 * (p j i) ^ 2 + (2 * a * b) * (p i j * p j i) := by
    rw [act_model]
    ring
  change (∑ i, ∑ j, act (model a b) p i j ^ 2) = _
  simp only [h, sum_add_distrib,← mul_sum]
  rw [sum_comm (f := fun i j => p j i ^ 2)]
  unfold p
  rw [pair_cross _ _ _ he, pair_sq hxy]
  ring

/-- The vector given by `bit (U.map g.toEmbedding) z - (U.card : ℝ) * (Fintype.card V : ℝ)⁻¹`. -/
def vec (U : Finset V) (g : Perm V) (z : V) :=
  bit (U.map g.toEmbedding) z - (U.card : ℝ) * (Fintype.card V : ℝ)⁻¹

lemma vec_test (U : Finset V) (g : Perm V) (f : V → ℝ) :
    (∑ z, vec U g z * f z) = ∑ z ∈ U, (f (g z) - mean f) := by
  unfold vec mean
  rw [show (∑ z, (bit (U.map g.toEmbedding) z - (U.card : ℝ) * (Fintype.card V : ℝ)⁻¹) * f z) =
      (∑ z ∈ U.map g.toEmbedding, f z) -
        (U.card : ℝ) * (Fintype.card V : ℝ)⁻¹ * (∑ z, f z) by
    simp only [sub_mul, sum_sub_distrib,← mul_sum, bit, ite_mul, one_mul, zero_mul,
      ← sum_filter, filter_mem_eq_inter, univ_inter]]
  rw [sum_map, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_assoc]
  rfl

lemma vec_equal {U : Finset V} {g : Perm V}
    (hx : x ∉ U.map g.toEmbedding) (hy : y ∉ U.map g.toEmbedding) :
    vec U g x = vec U g y := by simp only [vec, bit, hx, hy,↓reduceIte]

lemma vec_size {t : ℝ} {U : Finset V} (g : Perm V) (hn : 0 < Fintype.card V)
    (hl : t / 2 ≤ (U.card : ℝ)) (hu : (U.card : ℝ) ≤ t)
    (ht : t ≤ (Fintype.card V : ℝ) / 10 ^ 9) :
    t / 4 ≤ ∑ z, vec U g z ^ 2 := by
  have hd : (U.card : ℝ) * (Fintype.card V : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Nat.cast_pos.mpr hn)]
    linarith only [hu, ht, Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
  have h (z : V) (hz : z ∈ U.map g.toEmbedding) : (1 : ℝ) / 2 ≤ vec U g z ^ 2 := by
    simp only [vec, bit, ite_eq_left hz]
    nlinarith only [hd]
  have hh := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, card_map] at hh
  exact (le_trans (by linarith only [hl]) hh).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)

end
end Hexagon.Observe

end

-- HexObserveMean.lean
section

/-! # Averaging the two contributions to the prediction error

The sampled set and the prefix are independent. The matrix error
therefore costs the mean set size divided by the degree. All constants
are uniform over the choices of the label spaces.
-/
namespace Hexagon.Observe
open Finset Equiv Four Law Four.Dist
noncomputable section
variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R]
    {θ t : ℝ} {ξ ν : Prob V}

lemma factor_sum (w f : J → ℝ) (a : ℝ) :
    (∑ j, w j * (a * f j)) = a * ∑ j, w j * f j := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq V] in
lemma discrepancy_nn (c K : Kernel V) (g : Perm V) : 0 ≤ discrepancy c K g :=
  sum_nonneg fun b _ => mul_nonneg (uniform_nn b)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem price_prefix (S : Scheme V) (K : (R → V) → Kernel V)
    (c : Kernel V) (X : R → V)
    (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6) (hθ : 0 ≤ θ)
    (hc : Centered c) (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ)
    (hsize : (∑ i, S.w i * ((S.U i).card : ℝ)) ≤ 2 * t) :
    (∑ i, S.w i * ξ.E (fun h =>
      price ν (pack S X i h) (predict S K) (signal (S.U i) c h))) ≤
        (8 * t / (Fintype.card V : ℝ)) * ν.E (fun g => discrepancy c (K (g ∘ X)) g) +
        32 * Fintype.card V * θ * (S.transport ξ + S.transport ν) := by
  let n := (Fintype.card V : ℝ)
  let B := ν.E fun g => discrepancy c (K (g ∘ X)) g
  have hb : 0 ≤ B := e_nn ν fun _ => discrepancy_nn _ _ _
  have h (i : S.I) : ξ.E (fun h =>
      price ν (pack S X i h) (predict S K) (signal (S.U i) c h)) ≤
        4 / n * B * ((S.U i).card : ℝ) + 32 * n * θ * combined S ξ ν i := by
    refine (price_average S K c X i hn hξ hc hk hK).trans_eq ?_
    change (4 * (S.U i).card / n) * B + 32 * n * θ * combined S ξ ν i = _
    ring
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (S.nn i)).trans ?_
  simp_rw [mul_add (S.w _)]
  rw [sum_add_distrib, factor_sum, factor_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (combined_bound S ξ ν) (by positivity))
  change _ ≤ 8 * t / n * B
  exact (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 4 / n * B)).trans_eq (by ring)

/-- The pair weight given by `w p.1 * S.w p.2`. -/
def pairWeight (S : Scheme V) (w : J → ℝ) (p : J × S.I) := w p.1 * S.w p.2

omit [Fintype V] [DecidableEq V] in
lemma pair_total (S : Scheme V) (w : J → ℝ) (hw : ∑ j, w j = 1) :
    ∑ p, pairWeight S w p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pairWeight,← mul_sum, S.total, mul_one, hw]

theorem price_total (S : Scheme V) (w : J → ℝ) (X : J → R → V)
    (c : J → Kernel V) (K : (R → V) → Kernel V)
    (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hw : ∀ j, 0 ≤ w j) (htot : ∑ j, w j = 1)
    (hc : ∀ j, Centered (c j)) (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ)
    (hsize : (∑ i, S.w i * ((S.U i).card : ℝ)) ≤ 2 * t)
    (hmove : S.transport ξ + S.transport ν ≤ t / 10 ^ 25)
    (hmat : (∑ j, w j * ν.E (fun g => discrepancy (c j) (K (g ∘ X j)) g)) ≤
      (Fintype.card V : ℝ) ^ 2 * θ / 10 ^ 25) :
    (∑ p, pairWeight S w p * ξ.E (fun h =>
      price ν (pack S (X p.1) p.2 h) (predict S K) (signal (S.U p.2) (c p.1) h))) ≤
      Fintype.card V * (t * θ) / 10 ^ 20 := by
  let n := (Fintype.card V : ℝ)
  have hpos : 0 < n := Nat.cast_pos.mpr (by omega)
  rw [Fintype.sum_prod_type]
  simp only [pairWeight, mul_assoc (w _) (S.w _),← mul_sum]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (price_prefix (ν := ν) S K (c j) (X j) hn hξ hθ (hc j) hk hK hsize) (hw j)).trans ?_
  simp_rw [mul_add (w _)]
  rw [sum_add_distrib, factor_sum,← sum_mul, htot, one_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hmat (by positivity))
    (mul_le_mul_of_nonneg_left hmove (by positivity))).trans ?_
  change 8 * t / n * (n ^ 2 * θ / 10 ^ 25) + 32 * n * θ * (t / 10 ^ 25) ≤ n * (t * θ) / 10 ^ 20
  field_simp
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg n) ht) hθ,
    mul_nonneg (mul_nonneg hpos.le ht) hθ, mul_nonneg ht hθ]

end
end Hexagon.Observe

end

-- HexObserveProjection.lean
section

/-! # Centering a clipped matrix

The constant row and the centered row are orthogonal, so their two
squared contributions add in the Frobenius error.
-/
namespace Hexagon.Observe
open Finset Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {θ a b : ℝ} {K : Kernel V}

/-- The squared Frobenius norm of the positive part. -/
def pairMass (H : PairOp V) := ∑ i, ∑ j, ∑ x, ∑ z, H i j x z ^ 2

/-- The sum over `p` of `∑ x, ∑ z, G x p z ^ 2`. -/
def kernelMass (G : Kernel V) := ∑ p, ∑ x, ∑ z, G x p z ^ 2

omit [DecidableEq V] in
lemma Represents.mass {G : Kernel V} {H : PairOp V} (h : Represents G H) :
    pairMass H = kernelMass G := by
  classical
  have pick (x z : V) (B : V → V → ℝ) :
      (∑ i, ∑ j, model 1 0 x z i j * B i j) = B x z := by
    simpa only [act, one_mul, zero_mul, add_zero] using act_model 1 0 B x z
  have he (x z i j : V) : act H (model 1 0 x z) i j = H i j x z := by
    unfold act
    simp_rw [mul_comm (H i j _ _) (model 1 0 x z _ _)]
    exact pick x z (H i j)
  have h₁ (x z : V) : (∑ i, ∑ j, H i j x z ^ 2) = ∑ p, G x p z ^ 2 := by
    have hp (p : Test V) := pick x z (fun i j => G i p j)
    have hx := h (model 1 0 x z)
    simp_rw [he, hp] at hx
    exact hx
  calc
    pairMass H = ∑ u : V × V, ∑ v : V × V, H u.1 u.2 v.1 v.2 ^ 2 := by
      simp only [pairMass, Fintype.sum_prod_type]
    _ = ∑ x, ∑ z, ∑ p, G x p z ^ 2 := by
      rw [sum_comm]
      simp only [Fintype.sum_prod_type, h₁]
    _ = kernelMass G := by
      unfold kernelMass
      rw [sum_comm (f := fun p x => ∑ z, G x p z ^ 2)]
      exact sum_congr rfl fun _ _ => sum_comm

lemma model_mass (V : Type) [Fintype V] [DecidableEq V] (a b : ℝ) :
    pairMass (model (V := V) a b) = (Fintype.card V : ℝ) ^ 2 * (a ^ 2 + b ^ 2) +
      Fintype.card V * (2 * a * b) := by
  have h (i j : V) : (∑ x, ∑ z, model a b i j x z ^ 2) =
      (a ^ 2 + b ^ 2) + (if i = j then 2 * a * b else 0) := by
    simp only [sq]
    rw [show (∑ x, ∑ z, model a b i j x z * model a b i j x z) =
      a * model a b i j i j + b * model a b i j j i from act_model a b (model a b i j) i j]
    by_cases he : i = j
    · subst j; simp [model]; ring
    simp [model, he, Ne.symm he]
  unfold pairMass
  simp only [h, sum_add_distrib, sum_ite_eq, mem_univ,↓reduceIte,
    sum_const, card_univ, nsmul_eq_mul]
  ring

lemma mass_compare (G : Kernel V) (H : PairOp V) (a b : ℝ) (h : Represents G H) :
    4 * kernelMass G ≤ 5 * pairMass (model (V := V) a b) + 20 * defect H a b ∧
    pairMass (model (V := V) a b) ≤ 2 * kernelMass G + 2 * defect H a b := by
  rw [← h.mass]
  unfold pairMass defect
  simp only [mul_sum,← sum_add_distrib]
  constructor
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ =>
      sum_le_sum fun z _ => ?_
    linarith only [sq_nonneg (4 * H i j x z-5 * model a b i j x z)]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ =>
    sum_le_sum fun z _ => ?_
  linarith only [sq_nonneg (2 * H i j x z-model a b i j x z)]

end
end Hexagon.Observe

end

-- HexObserveRows.lean
section

/-! # Mean square separation from the approximation by aI + bJ

The term from the transpose vanishes for points outside the sampled
set. Test the remaining matrix discrepancy one row at a time.
-/
namespace Hexagon.Observe
open Finset Equiv Law Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {x y : V}
    {ξ : Prob V} {t θ a b : ℝ} {H : PairOp V}

/-- The sum over `i` of `∑ j, (∑ z, u z * (H i j x z - model a b i j x z)) ^ 2`. -/
def row (H : PairOp V) (a b : ℝ) (u : V → ℝ) (x : V) :=
  ∑ i, ∑ j, (∑ z, u z * (H i j x z - model a b i j x z)) ^ 2

lemma row_nn (H : PairOp V) (a b : ℝ) (u : V → ℝ) (x : V) :
    0 ≤ row H a b u x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma vector_second (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (U : Finset V) (f : V → ℝ) (x : V) :
    ξ.E (fun h => (∑ z, vec U h z * f z) ^ 2) ≤
      (2 * U.card / (Fintype.card V : ℝ)) * (∑ z, f z ^ 2) := by
  let G : Kernel V := fun _ _ => f
  let p : Test V := fun _ => x
  simp_rw [vec_test]
  exact (second hn hξ U _ (sum_center G x p)).trans
    (mul_le_mul_of_nonneg_left (center_squares G x p) (by positivity))

omit [DecidableEq V] in
lemma sum_reorder (f : V → V → V → ℝ) :
    (∑ x, ∑ i, ∑ j, f i j x) = ∑ i, ∑ j, ∑ x, f i j x := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem row_mean (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (U : Finset V) (H : PairOp V) (a b : ℝ) :
    ξ.E (fun h => ∑ x, row H a b (vec U h) x) ≤
      (2 * U.card / (Fintype.card V : ℝ)) * defect H a b := by
  let f (i j x z : V) := H i j x z - model a b i j x z
  let C := 2 * U.card / (Fintype.card V : ℝ)
  have h (x : V) : ξ.E (fun h => row H a b (vec U h) x) ≤
      C * (∑ i, ∑ j, ∑ z, f i j x z ^ 2) := by
    let q (i j : V) (h : Perm V) := (∑ z, vec U h z * f i j x z) ^ 2
    change ξ.E (fun h => ∑ i, ∑ j, q i j h) ≤ _
    rw [e_sum ξ univ (fun i h => ∑ j, q i j h), mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [e_sum ξ univ (q i), mul_sum]
    exact sum_le_sum fun j _ => vector_second hn hξ U (f i j x) x
  rw [e_sum ξ univ (fun x h => row H a b (vec U h) x)]
  refine (sum_le_sum fun x _ => h x).trans_eq ?_
  rw [← mul_sum]
  exact congrArg (C * ·) (sum_reorder (fun i j x => ∑ z, f i j x z ^ 2))

lemma pair_action (H : PairOp V) (x y : V) (u : V → ℝ) (i j : V) :
    act H (pair x y u) i j =
      (∑ z, u z * H i j x z) - ∑ z, u z * H i j y z := by
  unfold act
  simp_rw [mul_comm (H i j _ _) (pair x y u _ _)]
  exact sum_pair x y u (H i j)

lemma pair_error (H : PairOp V) (a b : ℝ) (x y : V) (u : V → ℝ) :
    (∑ i, ∑ j, act (model a b) (pair x y u) i j ^ 2) ≤
      2 * (∑ i, ∑ j, act H (pair x y u) i j ^ 2) +
        4 * row H a b u x + 4 * row H a b u y := by
  unfold row
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let E r := ∑ z, u z * (H i j r z - model a b i j r z)
  have he : act (model a b) (pair x y u) i j =
      act H (pair x y u) i j - E x + E y := by
    unfold E
    simp only [pair_action, mul_sub, sum_sub_distrib]
    ring
  rw [he]
  change _ ≤ 2 * (act H (pair x y u) i j) ^ 2 + 4 * (E x) ^ 2 + 4 * (E y) ^ 2
  linarith only [sq_nonneg (act H (pair x y u) i j + E x - E y), sq_nonneg (E x + E y)]

theorem separated_rows {G : Kernel V} {U : Finset V} {g : Perm V}
    (hn : 0 < Fintype.card V) (ht : 1 ≤ t) (hθ : 0 ≤ θ)
    (hl : t / 2 ≤ (U.card : ℝ)) (hu : (U.card : ℝ) ≤ t)
    (ht' : t ≤ (Fintype.card V : ℝ) / 10 ^ 9)
    (hG : Represents G H) (hab : (Fintype.card V : ℝ) ^ 3 * θ / 4 ≤ a ^ 2 + b ^ 2)
    (hxy : x ≠ y) (hx : x ∉ U.map g.toEmbedding) (hy : y ∉ U.map g.toEmbedding)
    (hex : row H a b (vec U g) x ≤ (Fintype.card V : ℝ) ^ 3 * (t * θ) / 1000)
    (hey : row H a b (vec U g) y ≤ (Fintype.card V : ℝ) ^ 3 * (t * θ) / 1000) :
    t * θ / 100 ≤ ∑ p, uniform V p *
      (signal U (center G) g x p - signal U (center G) g y p) ^ 2 := by
  let u := vec U g
  let n := (Fintype.card V : ℝ)
  let D (p : Test V) := signal U (center G) g x p - signal U (center G) g y p
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hl' : n ^ 3 * θ / 4 * (2 * (t / 4)) ≤ (a ^ 2 + b ^ 2) * (2*∑ i, u i ^ 2) :=
    mul_le_mul hab (mul_le_mul_of_nonneg_left (vec_size g hn hl hu ht') (by norm_num))
      (by positivity) (by positivity)
  have he (p : Test V) : (∑ i, ∑ j, pair x y u i j * G i p j) = D p := by
    rw [sum_pair x y u (fun i j => G i p j)]
    unfold u D signal center
    rw [vec_test, vec_test]
  have hm := pair_error H a b x y u
  rw [model_size a b hxy u (vec_equal hx hy), hG (pair x y u)] at hm
  simp_rw [he] at hm
  simp_rw [uniform_cube]
  rw [← mul_sum, le_inv_mul_iff₀ (pow_pos hn' 3)]
  change n ^ 3 * (t * θ / 100) ≤ ∑ p, D p ^ 2
  change row H a b u x ≤ n ^ 3 * (t * θ) / 1000 at hex
  change row H a b u y ≤ n ^ 3 * (t * θ) / 1000 at hey
  linarith only [hl', hm, hex, hey, mul_nonneg (pow_nonneg hn'.le 3)
    (mul_nonneg (zero_le_one.trans ht) hθ)]

end
end Hexagon.Observe

end

-- HexOrderCycleBand.lean
section

/-! # Counting one group of cycle lengths

Take the prime interval [r, exp(log n/(8r))]. The cofactor multiplicity
2r is paid for by the factor 1/r from the lower endpoint. -/
namespace HexOrder
open Real Finset

theorem band_size {n r : ℕ} {U : Finset ℕ} {W : ℝ}
    (hL : 100 ≤ log n) (hw : exp (log n / 2) ≤ W) (hr : 2 ≤ r)
    (hu : ∀ d ∈ U, 1 ≤ d ∧ (d : ℝ) ≤ W / r)
    (hc : Sieve.Cap U (2 * r) (exp (log n / (8 * r)))) :
    (U.card : ℝ) * log n ≤ 46080 * W * log (4 * r) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0 : ℝ) < r := by linarith
  have hwp : 0 < W := lt_of_lt_of_le (exp_pos _) hw
  have hl : 1 / 2 ≤ log (4 * r) :=
    (show (1 : ℝ) / 2 ≤ log 2 by simpa using Sieve.half_log (by decide : 2 ≤ (2 : ℕ))).trans
      (log_le_log (by norm_num) (by linarith))
  let y := exp (log n / (8 * r))
  have he : log y = log n / (8 * r) := log_exp _
  by_cases hy : 2 ≤ y
  · have hx : y * y ≤ W / r := by
      have h₂ : 1 / 2 ≤ log y :=
        (show (1 : ℝ) / 2 ≤ log 2 by simpa using Sieve.half_log (by decide : 2 ≤ (2 : ℕ))).trans
          (log_le_log (by norm_num) hy)
      rw [he, le_div_iff₀ (by positivity)] at h₂
      have hr₁ : (r : ℝ) ≤ exp (log n / 4) :=
        le_trans (by linarith only [h₂]) (add_one_le_exp _)
      have hr₂ : y * y ≤ exp (log n / 4) := by
        unfold y
        rw [← exp_add, exp_le_exp,← two_mul,← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith only [hL, mul_le_mul_of_nonneg_left hr' (by linarith only [hL] : 0 ≤ log n)]
      rw [le_div_iff₀ hp]
      exact (mul_le_mul hr₂ hr₁ hp.le (exp_pos _).le).trans (by
        rw [← exp_add, show log n / 4 + log n / 4 = log n / 2 by ring]
        exact hw)
    have hs := Sieve.sieve_cap hy hr' hx hu hc
    rw [he, Nat.cast_mul, Nat.cast_ofNat] at hs
    have hh := log_le_log (by positivity : (0 : ℝ) < 2 * r) (by linarith : (2 : ℝ) * r ≤ 4 * r)
    have hh' := hs.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 640 * (W / r))) _)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hh'
    refine hh'.trans_eq ?_
    field_simp
    ring
  · have hb : log n ≤ 8 * r := by
      have h := (log_le_log (by unfold y; positivity : 0 < y) (lt_of_not_ge hy).le).trans
        (log_le_sub_one_of_pos (by norm_num))
      rw [he, div_le_iff₀ (by positivity)] at h
      linarith only [h]
    have hsub : U ⊆ Icc 1 ⌊W / r⌋₊ := fun d hd =>
      mem_Icc.mpr ⟨(hu d hd).1, Nat.le_floor (hu d hd).2⟩
    have hcard : U.card ≤ ⌊W / r⌋₊ :=
      (card_le_card hsub).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    have h₁ : (U.card : ℝ) ≤ W / r := (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
    refine (mul_le_mul h₁ hb (by linarith only [hL]) (by positivity)).trans ?_
    rw [mul_comm (8 : ℝ) (r : ℝ),← mul_assoc, div_mul_cancel₀ _ hp.ne']
    linarith only [mul_le_mul_of_nonneg_left hl hwp.le, hwp]

end HexOrder

end

end BabaiDiameter

namespace BabaiDiameter

-- HexOrderCycleCap.lean
section

/-! # A collection of cycle lengths with a common cofactor

If 2r lengths share the same cofactor after removing a prime at most y,
their common multiple divides a product of size at most n y^(2r). -/
namespace HexOrder.Limited
open Finset Real
variable {n R r : ℕ} {W : ℝ} {D U : Finset ℕ} {w : ℕ → ℕ}

theorem cap (H : Limited n R W D w) (hr : 2 ≤ r)
    (hs : U ⊆ D) (hw : ∀ d ∈ U, W ≤ ((2 * r : ℕ) : ℝ) * w d) :
    Sieve.Cap U (2 * r) (exp (log n / (8 * r))) := by
  intro V hv a p ha he
  by_contra! hc
  obtain ⟨T, ht, hcard, hweight⟩ :=
    HexOrder.Limited.choose (by omega : 1 ≤ 2 * r) (U := V) (fun d h => hw d (hv h)) hc.le
  have hd := ht.trans (hv.trans hs)
  have hp (d : ℕ) (h : d ∈ T) : 0 < p d := by
    have h₁ := H.pos d (hd h)
    rw [(he d (ht h)).1] at h₁
    by_contra! hn
    rw [show p d = 0 by omega, Nat.mul_zero] at h₁
    omega
  have hu : a ≤ n := by
    obtain ⟨d, h⟩ := card_pos.mp (by omega : 0 < T.card)
    exact (Nat.le_mul_of_pos_right _ (hp _ h)).trans
      (((he d (ht h)).1.symm.le).trans (H.bounded d (hd h)))
  have hn := H.degree
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hprod : ∏ d ∈ T, p d ≤ n := by
    suffices hh : (∏ d ∈ T, (p d : ℝ)) ≤ n by exact_mod_cast hh
    calc
      _ ≤ ∏ _d ∈ T, exp (log n / (8 * r)) :=
        prod_le_prod₀ (fun _ _ => by positivity) fun d h => (he _ (ht h)).2
      _ = exp (log n / 4) := by
        rw [prod_const, hcard,← exp_natCast_mul, Nat.cast_mul, Nat.cast_ofNat]
        congr 1
        field_simp
        ring
      _ ≤ n := (exp_le_exp.mpr (by linarith only [log_nonneg hn₁] : log n / 4 ≤ log n)).trans_eq
        (exp_log hn₀)
  have h₁ : 0 < a*∏ d ∈ T, p d := Nat.mul_pos ha (prod_pos hp)
  have h₂ : a * (∏ d ∈ T, p d) ≤ n ^ R :=
    (Nat.mul_le_mul hu hprod).trans ((sq n).symm.le.trans
      (Nat.pow_le_pow_right (by omega) H.scale))
  apply hweight.not_gt
  refine H.short T hd _ h₁ h₂ fun d h => ?_
  rw [(he d (ht h)).1]
  exact Nat.mul_dvd_mul_left a (dvd_prod_of_mem p h)

end HexOrder.Limited

end

-- HexOrderFamily.lean
section

/-! # Realizing the successive averages by short generators

Every new letter fixes the surviving points and both prescribed
endpoints. Its powers may be long, but only membership in the
subgroup generated by the short letters is needed.
-/
namespace HexOrder
open Finset Equiv WordBall
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {S : Finset (Perm X)}
    {W k : ℕ} {x y : X} {V C D : Finset X} {p : ℝ} {f : X → ℝ}
    {a g : Perm X}

/--
The filtered set `(ball S W).filter fun b => ∀ z ∈ insert x (insert y C), b z = z` used by
`HexOrder`.
-/
def letters (S : Finset (Perm X)) (W : ℕ) (x y : X) (C : Finset X) :=
  (ball S W).filter fun b => ∀ z ∈ insert x (insert y C), b z = z

lemma letters_inv (hs : ∀ u ∈ S, u⁻¹ ∈ S) (b : Perm X) (hb : b ∈ letters S W x y C) :
    b⁻¹ ∈ letters S W x y C := by
  obtain ⟨hm, h⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨WordBall.inv_mem hs hm, fun z hz => ?_⟩
  exact (congrArg b.symm (h z hz).symm).trans (b.symm_apply_apply z)

lemma letters_mono (hd : D ⊆ C) : letters S W x y C ⊆ letters S W x y D := by
  intro b hb
  obtain ⟨hm, h⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hm, fun z hz => h z (insert_subset_insert x (insert_subset_insert y hd) hz)⟩

/-- The existence condition on realized used in the hex order argument. -/
def Realized (S : Finset (Perm X)) (W : ℕ) (x y : X) (C V : Finset X) (p : ℝ)
    (f : X → ℝ) : Prop :=
  ∃ (I : Type) (_i : Fintype I) (w : I → ℝ) (q : I → Perm X),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∀ i, q i ∈ Subgroup.closure (letters S W x y C : Set (Perm X))) ∧
    ∀ z, f z = load w q V z - p

theorem first_law (S : Finset (Perm X)) (W : ℕ) (x y : X) (C V : Finset X) (p : ℝ) :
    Realized S W x y C V p (fun z => mark V z - p) := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, fun _ => zero_le_one,
    by simp, fun _ => Subgroup.one_mem _, fun z => ?_⟩
  by_cases h : z ∈ V <;> simp [load, mark, h]

omit [Fintype X] [DecidableEq X] in
lemma turn_power (g a : Perm X) (j : ℕ) : (g * a * g⁻¹) ^ j = g * a ^ j * g⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, pow_succ]; simp only [mul_assoc, inv_mul_cancel_left]

omit [Fintype X] [DecidableEq X] in
lemma turn_apply (g a : Perm X) (j : ℕ) (z : X) :
    ((g * a * g⁻¹) ^ j) z = g ((a ^ j) (g⁻¹ z)) := by
  rw [turn_power, Perm.mul_apply, Perm.mul_apply]

theorem Realized.advance (h : Realized S W x y C V p f) (hd : D ⊆ C)
    (ha : g * a * g⁻¹ ∈ letters S W x y D) (k : ℕ) :
    Realized S W x y D V p (smear k a f g) := by
  obtain ⟨I, i, w, q, h₁, h₂, h₃, h₄⟩ := h
  let A := g * a * g⁻¹
  let M := (k : ℝ) + 1
  have hp : 0 < M := by unfold M; positivity
  refine ⟨Fin (k + 1) × I, inferInstance, fun r => w r.2 / M,
    fun r => q r.2 * A ^ r.1.val, fun r => div_nonneg (h₁ _) hp.le,?_,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← sum_div, h₂, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel_left₀ _ hp.ne'
  · intro r
    refine Subgroup.mul_mem _ ?_ (Subgroup.pow_mem _ (Subgroup.subset_closure ha) _)
    exact Subgroup.closure_mono (show (letters S W x y C : Set (Perm X)) ⊆
      (letters S W x y D : Set (Perm X)) from letters_mono hd) (h₃ _)
  · intro z
    have hconst : (∑ _r : Fin (k + 1), p) / M = p := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact mul_div_cancel_left₀ _ hp.ne'
    unfold smear
    simp_rw [h₄]
    rw [sum_sub_distrib, sub_div]
    change _ - (∑ _r : Fin (k + 1), p) / M = _
    rw [hconst]
    congr 1
    simp only [load, Fintype.sum_prod_type, Perm.mul_apply, A, turn_apply]
    change _ / M = _
    simp only [sum_div, ite_div, zero_div]

theorem smear_zero (hx : (g * a * g⁻¹) x = x) (hy : (g * a * g⁻¹) y = y)
    (hf : ∑ z ∈ rest x y, f z = 0) (k : ℕ) :
    ∑ z ∈ rest x y, smear k a f g z = 0 := by
  have hz (r : Fin (k + 1)) : ∑ z ∈ rest x y, f (g ((a ^ r.val) (g⁻¹ z))) = 0 := by
    let b := (g * a * g⁻¹) ^ r.val
    have h : (rest x y).image b = rest x y := eq_of_subset_of_card_le
      (image_subset_iff.mpr (fun z hz => pow_rest hx hy r.val hz))
      (by rw [card_image_of_injective _ b.injective])
    have hs := (sum_image (f := f) (s := rest x y) b.injective.injOn).symm.trans
      ((congrArg (fun A : Finset X => ∑ z ∈ A, f z) h).trans hf)
    simpa only [b, turn_apply] using hs
  unfold smear
  rw [← sum_div, sum_comm]
  simp only [hz, sum_const_zero, zero_div]

end
end HexOrder

end

-- HexOrderManyFixed.lean
section

/-! # Many fixed points of a polynomial power

The sum over all light multiplicities is geometric after extracting
one prime. The heavy multiplicities cost at most R times the desired
number of fixed points.
-/
namespace HexOrder
open Finset Equiv Real
noncomputable section

theorem sieve_scale (A : ℝ) (ha : 1 ≤ A) :
    ∃ R : ℕ, 2 ≤ R ∧ 1000000 * A * log (4 * R) ≤ R := by
  let b := ⌈4000000 * A⌉₊
  have hb : 4000000 * A ≤ (b : ℝ) := Nat.le_ceil _
  have hb' : 2 ≤ (b : ℝ) := by linarith only [ha, hb]
  have hb₀ : 0 < (b : ℝ) := by linarith only [hb']
  have h₂ : 2 ≤ b := by exact_mod_cast hb'
  refine ⟨b ^ 2, h₂.trans (le_self_pow₀ (by omega : 1 ≤ b) (by decide : 2 ≠ 0)),?_⟩
  rw [Nat.cast_pow, show 4 * (b : ℝ) ^ 2 = (2 * b) ^ 2 by ring, log_pow, Nat.cast_ofNat]
  have hh : log (2 * b) ≤ 2 * b := (log_le_sub_one_of_pos (by positivity)).trans
    (sub_le_self _ zero_le_one)
  linarith only [mul_le_mul_of_nonneg_left hh (zero_le_one.trans ha),
    mul_le_mul_of_nonneg_right hb hb₀.le]

theorem large_fixed {X : Type} [Fintype X] [DecidableEq X] (a : Perm X)
    {R : ℕ} {A T : ℝ} (hr : 2 ≤ R) (hs : 1000000 * A * log (4 * R) ≤ R)
    (hn : 2 ≤ Fintype.card X) (hl : 100 ≤ log (Fintype.card X))
    (ht : exp (log (Fintype.card X) / 2) ≤ T)
    (he : T ^ 2 = A * Fintype.card X * log (Fintype.card X))
    (hu : 4 * R * T ≤ Fintype.card X) :
    ∃ Q : ℕ, 1 ≤ Q ∧ Q ≤ (Fintype.card X) ^ R ∧ T ≤ (((a ^ Q).supportFinsetᶜ).card : ℝ) := by
  let n := Fintype.card X
  have h₀ : 0 < T := (exp_pos _).trans_le ht
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl' : 0 < log n := by linarith only [hl]
  by_contra! h
  obtain ⟨D, w, H⟩ := limited a hn hr h
  have hb : (n : ℝ) * log n ≤ R * T * log n + 184320 * T ^ 2 * log (4 * R) / R := by
    apply H.sum_bound h₀
    intro r hr U hd hu hw
    apply band_size hl ht hr _ (H.cap hr hd hw)
    intro d h
    refine ⟨H.pos d (hd h), (le_div_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < r)).mpr ?_⟩
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (H.weight d (hd h)))
      (Nat.cast_nonneg _)).trans (hu d h).le
  have hr' : 0 < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 184320 * T ^ 2 * log (4 * R) / R ≤ (n : ℝ) * log n / 4 := by
    rw [he, div_le_iff₀ hr']
    change 184320 * (A * n * log n) * log (4 * R) ≤ _
    linarith only [mul_le_mul_of_nonneg_right hs (mul_pos hn' hl').le,
      mul_pos (mul_pos hn' hl') hr']
  change 4 * R * T ≤ (n : ℝ) at hu
  linarith only [ha, hb, mul_le_mul_of_nonneg_right hu hl'.le, mul_pos hn' hl']

theorem threshold {n R : ℕ} {A : ℝ} (hn : 0 < n) (ha : 1 ≤ A)
    (hL : 100 ≤ log n) (h₁ : 16 * A ≤ log n) (h₂ : 64 * (R : ℝ) ^ 2 ≤ log n) :
    ∃ T : ℝ, exp (log n / 2) ≤ T ∧ T ^ 2 = A * n * log n ∧
      4 * R * T ≤ (n : ℝ) ∧ T ^ 4 ≤ (n : ℝ) ^ 3 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl : 1 ≤ log n := by linarith only [hL]
  have hl' := zero_lt_one.trans_le hl
  have h₀ := zero_lt_one.trans_le ha
  let T := √(A * n * log n)
  have he : T ^ 2 = A * n * log n := sq_sqrt (by positivity)
  have hx : exp (log n / 2) ^ 2 = n := by rw [sq,← exp_add, add_halves, exp_log hn']
  have hy : A * log n ≤ exp (log n / 2) := by
    rw [show log n / 2 = log n / 4 + log n / 4 by ring, exp_add,← sq]
    have hb : log n / 4 ≤ exp (log n / 4) := by linarith only [add_one_le_exp (log n / 4)]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right h₁ hl'.le])
      (pow_le_pow_left₀ (by positivity) hb 2)
  refine ⟨T,?_, he,?_,?_⟩
  · apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [hx, he]
    linarith only [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le ha hl) hn'.le]
  · apply le_of_sq_le_sq _ hn'.le
    have hb : (4 * (R : ℝ)) ^ 2 ≤ exp (log n / 2) := by
      linarith only [h₂, hL, add_one_le_exp (log n / 2)]
    have hc := (mul_le_mul hb hy (by positivity) (exp_pos _).le).trans_eq
      ((sq _).symm.trans hx)
    rw [mul_pow, he]
    linarith only [mul_le_mul_of_nonneg_right hc hn'.le]
  · have hs := (pow_le_pow_left₀ (by positivity) hy 2).trans_eq hx
    rw [show T ^ 4 = (T ^ 2) ^ 2 by ring, he]
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (n : ℝ))]

end
end HexOrder

end

-- HexOrderRun.lean
section

/-! # Iterating the power average

Stop as soon as the retained set has size less than T. Until that
point the two-moment choice applies, and each step strictly decreases
the size of the set. All powers act in a common short-letter subgroup.
-/
namespace HexOrder
open Finset Equiv WordBall
variable {X : Type} [Fintype X] [DecidableEq X] {S : Finset (Perm X)}
    {W K k : ℕ} {x y : X} {T : ℝ} {a : Perm X}

/-- The numerical stage used in the hex order estimate. -/
def stage (a : Perm X) (x y : X) (K : ℕ) (C : Finset X) (f : X → ℝ) : Prop :=
  let n := Fintype.card X
  let E := energy (rest x y) f
  (C = a.supportFinsetᶜ ∧ E ≤ n) ∨ (K ≤ C.card ∧ (E / n) ^ 260 * n ≤ C.card)

theorem Frame.run (H : Frame a K k T) (s : Hexagon.Ready S) (ha : ShortTurns S W a)
    (hx : x ≠ y) (V : Finset X) (p : ℝ) (C : Finset X) (f : X → ℝ)
    (hc : C ⊆ rest x y) (hfix : C ⊆ a.supportFinsetᶜ)
    (hf : ∑ z ∈ rest x y, f z = 0) (hr : Realized S W x y C V p f)
    (hs : stage a x y K C f) :
    ∃ D ⊆ a.supportFinsetᶜ, K ≤ D.card ∧ ∃ F : X → ℝ, Realized S W x y D V p F ∧
      energy (rest x y) F ^ 1040 * Fintype.card X ≤ (Fintype.card X : ℝ) ^ 1040 := by
  have hn : 0 < (Fintype.card X : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) H.degree)
  by_cases ht : T ≤ (C.card : ℝ)
  · obtain ⟨g, D, hd, hlt, hk, hl, hw, hg, he⟩ := H.step s ha hx hc ht f hf
    have hz := smear_zero (hg x (mem_insert_self _ _))
      (hg y (mem_insert_of_mem (mem_insert_self _ _))) hf k
    have hr' := hr.advance hd (show g * a * g⁻¹ ∈ letters S W x y D from mem_filter.mpr ⟨hw, hg⟩) k
    refine H.run s ha hx V p D (smear k a f g) (hd.trans hc) (hd.trans hfix) hz hr' ?_
    refine Or.inr ⟨hk,?_⟩
    have hq := rate_power H.maximal
    rcases hs with ⟨rfl, he₀⟩|⟨_, he₀⟩
    · exact first_energy hn hq hl he₀ (energy_nn _ _) he
    · exact next_energy hn (Nat.cast_nonneg _) (Nat.cast_nonneg _) hq hl he₀
        (energy_nn _ _) he
  rcases hs with ⟨rfl, _⟩|⟨hk, he⟩
  · exact False.elim (ht H.lower)
  refine ⟨C, hfix, hk, f, hr, finish_energy hn he ?_⟩
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (lt_of_not_ge ht).le _).trans H.upper
termination_by C.card
decreasing_by exact hlt

end HexOrder

end

-- HexOrderSparse.lean
section

/-! # The scalar averaging estimate needed in Proposition 7 -/
namespace HexOrder
open Finset Equiv WordBall

/-- A polynomial saving in the exceptional-set estimate gives a constant
number of displacement steps. -/
theorem sparse {n b B K e : ℕ} (hn : 2 ≤ n) (hk : 2 * K ≤ n) (hb : 1 ≤ B)
    (hB : B ≤ b + 2) (hs : (6 * (b + 2)) ^ e * n ≤ n ^ e) :
    (3 * B) ^ (e * 4) * n ^ 3 < (n-K) ^ (e * 4) := by
  have h : (3 * B) ^ e * n ≤ (n-K) ^ e := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ e by positivity)
    calc
      _ = (2 * (3 * B)) ^ e * n := by rw [mul_pow 2 (3 * B), Nat.mul_assoc]
      _ ≤ (6 * (b + 2)) ^ e * n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ n ^ e := hs
      _ ≤ (2 * (n-K)) ^ e := Nat.pow_le_pow_left (by omega) _
      _ = _ := mul_pow _ _ _
  have h' : n ^ 3 < n ^ 4 := Nat.pow_lt_pow_right hn (by decide)
  rw [pow_mul, pow_mul]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h' (show 0 < ((3 * B) ^ e) ^ 4 by positivity))
    ((mul_pow _ _ _).symm.le.trans (Nat.pow_le_pow_left h 4))

variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {a : Perm X} {e W K : ℕ}

/-- A law on an arbitrary finite index type, supported on a subgroup
generated by words in a short ball. Only one scalar second moment enters. -/
def Averaged (A : Finset (Perm X)) (a : Perm X) (K e W : ℕ) : Prop :=
  ∀ m : ℕ, a ^ m ≠ 1 → 100 * (a ^ m).supportFinset.card < Fintype.card X →
  ∃ (x : X) (C : Finset X) (D : Finset (Perm X)) (b : ℕ) (p : ℝ)
    (I : Type) (_i : Fintype I) (w : I → ℝ) (g : I → Perm X),
    let y := (a ^ m) x
    y ≠ x ∧ K ≤ C.card ∧ (∀ z ∈ C, a z = z) ∧
    (∀ u ∈ D, u⁻¹ ∈ D) ∧
    (∀ u ∈ D, u ∈ ball A W ∧ ∀ z ∈ insert x (insert y C), u z = z) ∧
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∀ i, g i ∈ Subgroup.closure (D : Set (Perm X))) ∧
    p ≤ 1 / 50 ∧
    (∑ z ∈ ({x, y} : Finset X)ᶜ, (load w g (a ^ m).supportFinset z - p) ^ 2) ≤ (b : ℝ) / 32 ∧
    (6 * (b + 2)) ^ e * Fintype.card X ≤ (Fintype.card X) ^ e

theorem Averaged.prepared (h : Averaged A a K e W)
    (hn : 2 ≤ Fintype.card X) (hk : 2 * K ≤ Fintype.card X) :
    Prepared A a K (e * 4) (W * (Fintype.card X) ^ 3) := by
  intro m hm hm'
  obtain ⟨x, C, D, b, p, I, i, w, g, hx, hc, hf, hs, hD, hw, ht, hg, hp, hv, hb⟩ := h m hm hm'
  have hfix (z : X) (hz : z ∈ C) : (a ^ m) z = z :=
    (Seventeen.power_fixes a z m).mpr (by
      rw [(a.cycleOf_eq_one_iff).mpr (hf z hz), orderOf_one]
      exact one_dvd _)
  have hx' : x ∉ C := fun hz => hx (hfix _ hz)
  have hy : (a ^ m) x ∉ C := fun hz => hx ((a ^ m).injective (hfix _ hz))
  obtain ⟨B, hB, hd, h₁, h₂, he⟩ :=
    variance_escape (a := a) (m := m) (x := x) rfl (by omega) hx' hy hs hD hw ht hg hp hv
  exact ⟨x, C, B, hx, hc, hf, hd, h₁, h₂, sparse hn hk (card_pos.mpr ⟨x, h₁⟩) hB hb, he⟩

end HexOrder

end

-- HexRotationClasses.lean
section

/-! # The classes of short words in Lemma 19

Apply (41) to both u⁻¹v and u⁻¹u. Their translations differ by an
isometric image of the difference of the translations of v and u.
This avoids any inverse assumption on the translations themselves. -/
namespace HexRotation
open Module RotationWord

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Action J E) {D d k : ℕ} {δ : ℝ}

/--
The uniform condition `∀ w : List J, w.length ≤ 2 * D → gap (A.rot w) 1 ≤ 1 / 10 → gap (A.rot
w) 1 + ‖A.shift w‖ ≤ δ`.
-/
def Relations (D : ℕ) (δ : ℝ) : Prop :=
  ∀ w : List J, w.length ≤ 2 * D → gap (A.rot w) 1 ≤ 1 / 10 →
    gap (A.rot w) 1 + ‖A.shift w‖ ≤ δ

theorem near_estimates (h41 : Relations A D δ) {u v : List J}
    (hu : u.length ≤ D) (hv : v.length ≤ D) (h : gap (A.rot u) (A.rot v) ≤ 1 / 10) :
    gap (A.rot u) (A.rot v) ≤ δ ∧ ‖A.shift u - A.shift v‖ ≤ 2 * δ := by
  have hq (x : List J) :
      gap (A.rot (A.invert u ++ x)) 1 = gap (A.rot u) (A.rot x) := by
    rw [A.rot_append, A.rot_invert,← gap_left (A.rot u), mul_inv_cancel_left, mul_one, gap_symm]
  have ha := h41 (A.invert u ++ v) (by rw [List.length_append, A.invert_length]; omega)
    (by rwa [hq])
  have hb := h41 (A.invert u ++ u) (by rw [List.length_append, A.invert_length]; omega)
    (by rw [hq, gap_self]; norm_num)
  rw [hq] at ha
  rw [hq, gap_self, zero_add] at hb
  have hd := norm_sub_le (A.shift (A.invert u ++ u)) (A.shift (A.invert u ++ v))
  have he : A.shift (A.invert u ++ u) - A.shift (A.invert u ++ v) =
      A.rot (A.invert u) (A.shift u) - A.rot (A.invert u) (A.shift v) := by
    rw [A.shift_append, A.shift_append, add_sub_add_left_eq_sub]
  rw [he, norm_difference] at hd
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans ha,
    by linarith only [ha, hb, hd, gap_nonneg (A.rot u) (A.rot v)]⟩

variable [FiniteDimensional ℝ E]

theorem classes_of_budget (hd : finrank ℝ E ≤ d) (hk : 41 ^ (d ^ 2) ≤ k)
    (h41 : Relations A D δ) :
    ∃ c : {w : List J // w.length ≤ D} → Fin k, ∀ u v, c u = c v →
      gap (A.rot u) (A.rot v) ≤ δ ∧ ‖A.shift u - A.shift v‖ ≤ 2 * δ := by
  let W (w : {w : List J // w.length ≤ D}) := A.rot w
  obtain ⟨c, hc⟩ := rotation_codes W hd hk
  exact ⟨c, fun u v huv => near_estimates A h41 u.property v.property (hc u v huv).le⟩

theorem classes (hd : finrank ℝ E ≤ d) (h41 : Relations A D δ) :
    ∃ c : {w : List J // w.length ≤ D} → Fin (128 ^ (d ^ 2)), ∀ u v, c u = c v →
      gap (A.rot u) (A.rot v) ≤ δ ∧ ‖A.shift u - A.shift v‖ ≤ 2 * δ :=
  classes_of_budget A hd (Nat.pow_le_pow_left (by decide) _) h41

end HexRotation

end

-- HexRotationCycles.lean
section

/-! # Projection onto the nearly fixed directions

The cyclic averages can be multiplied before rounding. In particular,
no intermediate spectral subspaces have to be compared. -/
namespace HexRotation
open Module RotationWord Finset
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m k : ℕ} {ε δ : ℝ}

theorem cycle_stable (U : Rot E) (hm : 1 ≤ m) (h : gap (U ^ m) 1 ≤ ε) :
    Stable (cycle U m) ε := by
  intro x y
  let z := cycle U m y
  have h₁ (i : ℕ) (hi : i < m) :
      ‖⟪(U ^ i) x, z⟫ - ⟪x, z⟫‖ ≤ ε*‖x‖*‖y‖ := by
    rw [Real.norm_eq_abs,← (U ^ i).inner_map_map x z,← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left (cycle_invariant U hm h y hi.le)
      (norm_nonneg x)).trans_eq (by ring)
  have hb := norm_avg_le hm _ h₁
  rw [← avg_sub m (fun i => ⟪(U ^ i) x, z⟫) (fun _ => ⟪x, z⟫), avg_constant hm,
    Real.norm_eq_abs] at hb
  change |⟪cycle U m x, z⟫ - ⟪x, z⟫| ≤ _
  rw [cycle_apply, avg, real_inner_smul_left, sum_inner]
  simpa only [avg, smul_eq_mul] using hb

theorem cycle_swaps (U V : Rot E) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (h : ∀ i < m, ∀ j < k, gap (U ^ i * V ^ j) (V ^ j * U ^ i) ≤ δ) :
    Swaps (cycle U m) (cycle V k) δ := by
  intro x
  have he (X Y : Rot E) (a b : ℕ) :
      cycle X a (cycle Y b x) = avg a (fun i => avg b (fun j => (X ^ i * Y ^ j) x)) := by
    rw [cycle_apply, cycle_apply]
    simp only [avg, map_smul, map_sum, rot_mul]
  rw [he, he, avg_swap k m (fun j i => (V ^ j * U ^ i) x), avg_sub]
  refine norm_avg_le hm _ fun i hi => ?_
  rw [avg_sub]
  exact norm_avg_le hk _ fun j hj =>
    (apply_gap _ _ _).trans (mul_le_mul_of_nonneg_right (h i hi j hj) (norm_nonneg x))

variable [FiniteDimensional ℝ E]

theorem cycles_projection (R : I → Rot E) (r : I → ℕ)
    (hr : ∀ i, 1 ≤ r i) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hp : ∀ i, gap (R i ^ r i) 1 ≤ ε)
    (hc : ∀ i j, ∀ a < r i, ∀ b < r j, gap (R i ^ a * R j ^ b) (R j ^ b * R i ^ a) ≤ δ)
    (L : List I) :
    ∃ P : Submodule ℝ E, ∀ x,
      ‖chain (fun i => cycle (R i) (r i)) L x - P.starProjection x‖ ≤
        5 * (L.length * ε + (L.length : ℝ) ^ 2 * δ) * ‖x‖ := by
  let F := fun i => cycle (R i) (r i)
  have hh (i : I) : Shrinks (F i) := cycle_shrinks _ (hr i)
  have hs (i : I) : Stable (F i) ε := cycle_stable _ (hr i) (hp i)
  have hswap (i j : I) : Swaps (F i) (F j) δ := cycle_swaps _ _ (hr i) (hr j) (hc i j)
  exact round_projection (chain F L) (by positivity) (chain_shrinks hh L)
    ((chain_stable hh hs hswap he hd L).gram (by positivity))

end HexRotation

end

-- HexRotationPrices.lean
section

/-! # Error margins for the cyclic averages

Write tau P k for P to the power −k. The rotation error is initially
tau P 1700. Reserve 50 powers for the commutation of powers and another
50 for rounding a product to a projection. The estimates on translations
need only tau P 700.
-/
namespace HexRotation
open RotationWord
noncomputable section

/-- The tau given by `1 / (P : ℝ) ^ k`. -/
def tau (P k : ℕ) : ℝ := 1 / (P : ℝ) ^ k

namespace Scale
variable {n P k j r : ℕ}

lemma positive (hp : 100 ≤ P) (k : ℕ) : 0 < tau P k := by
  have ha : 0 < P := by omega
  unfold tau
  positivity

lemma large (hp : 100 ≤ P) : (100 : ℝ) ≤ P := by exact_mod_cast hp
lemma one (hp : 100 ≤ P) : (1 : ℝ) ≤ P := by linarith only [large hp]

lemma spare (hp : 100 ≤ P) (hi : r + j ≤ k) :
    (P : ℝ) ^ r * tau P k ≤ tau P j := by
  have ha : (0 : ℝ) < P := zero_lt_one.trans_le (one hp)
  rw [tau, tau,← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_add]
  exact pow_le_pow_right₀ (one hp) hi

lemma mono (hp : 100 ≤ P) (hi : j ≤ k) : tau P k ≤ tau P j := by
  simpa only [pow_zero, one_mul] using spare hp (r := 0) (j := j) (k := k) (by omega)

lemma upper (hp : 100 ≤ P) (k : ℕ) : tau P k ≤ 1 := by
  simpa only [tau, pow_zero, div_one] using mono hp (k := k) (j := 0) (by omega)

lemma drift (hp : 100 ≤ P) : 4 * error (P ^ 4) ≤ tau P 700 := by
  have he : error (P ^ 4) = tau P 800 := by rw [error, Nat.cast_pow,← pow_mul, tau]
  rw [he]
  have ha : (4 : ℝ) ≤ (P : ℝ) ^ 1 := by rw [pow_one]; linarith only [large hp]
  exact (mul_le_mul_of_nonneg_right ha (positive hp _).le).trans (spare hp (by decide))

lemma quarter (hp : 100 ≤ P) : tau P 1600 ≤ 1 / 4 := by
  have ha : (4 : ℝ) ≤ (P : ℝ) ^ 1 := by rw [pow_one]; linarith only [large hp]
  have hb := (mul_le_mul_of_nonneg_right ha (positive hp 1600).le).trans
    (spare hp (j := 0) (by decide))
  linarith only [hb, upper hp 0]

lemma separation (hp : 100 ≤ P) (hn : 2 ≤ n) (hnp : n ≤ P) :
    2 * tau P 1600 + tau P 1650 < cutoff n := by
  have ha : (4 : ℝ) ≤ (P : ℝ) ^ 1 := by rw [pow_one]; linarith only [large hp]
  have hb := (mul_le_mul_of_nonneg_right ha (positive hp 1600).le).trans
    (spare hp (j := 2) (by decide))
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc : tau P 2 ≤ cutoff n := one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ) ^ 2)
    (pow_le_pow_left₀ hn'.le (Nat.cast_le.mpr hnp) _)
  linarith only [hb, hc, positive hp 1600, mono hp (j := 1600) (k := 1650) (by decide)]

lemma commute (hp : 100 ≤ P) (hnp : n ≤ P) {a b : ℕ} (ha : a ≤ n ^ 2) (hb : b ≤ n ^ 2) :
    (a : ℝ) * b * tau P 1700 ≤ tau P 1650 := by
  have hc : (a : ℝ) ≤ (P : ℝ) ^ 2 := by exact_mod_cast ha.trans (Nat.pow_le_pow_left hnp 2)
  have hd : (b : ℝ) ≤ (P : ℝ) ^ 2 := by exact_mod_cast hb.trans (Nat.pow_le_pow_left hnp 2)
  have he := mul_le_mul hc hd (Nat.cast_nonneg _) (by positivity)
  rw [← pow_add] at he
  exact (mul_le_mul_of_nonneg_right he (positive hp _).le).trans (spare hp (by decide))

lemma rounding (hp : 100 ≤ P) {l : ℕ} (hl : l ≤ P + 1) :
    5 * ((l : ℝ) * tau P 1650 + (l : ℝ) ^ 2 * tau P 1650) ≤ tau P 1600 := by
  have h₁ : (l : ℝ) ≤ (P : ℝ) + 1 := by exact_mod_cast hl
  have h₂ : (l : ℝ) ≤ (P : ℝ) ^ 2 := by nlinarith only [h₁, large hp]
  have h₃ : (l : ℝ) ^ 2 ≤ (P : ℝ) ^ 4 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 2).trans_eq (by rw [← pow_mul])
  have h₄ := h₂.trans (pow_le_pow_right₀ (one hp) (by decide : 2 ≤ 4))
  have he : 5 * ((l : ℝ) + (l : ℝ) ^ 2) ≤ (P : ℝ) ^ 5 := by
    rw [pow_succ (P : ℝ) 4]
    linarith only [h₃, h₄, mul_le_mul_of_nonneg_left (large hp) (by positivity : 0 ≤ (P : ℝ) ^ 4),
      show 0 ≤ (P : ℝ) ^ 4 by positivity]
  rw [← add_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he (positive hp _).le).trans (spare hp (by decide))

lemma permitted (hp : 100 ≤ P) (hnp : n ≤ P)
    {l m : ℕ} (hl : l ≤ 4 * P) (hm : m ≤ n ^ 2) :
    2 * (l * m + 1) ≤ (P ^ 4) ^ 10 ∧ l ≤ 2 * (P ^ 4) ^ 3 ∧ (l : ℝ) * m * P ≤ (P : ℝ) ^ 5 := by
  have h₀ : 0 < P := by omega
  have h₁ : l ≤ P ^ 2 := hl.trans (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
  have h₂ := Nat.mul_le_mul h₁ (hm.trans (Nat.pow_le_pow_left hnp 2))
  rw [← pow_add] at h₂
  change l * m ≤ P ^ 4 at h₂
  refine ⟨?_,?_,?_⟩
  · rw [← pow_mul]
    have h : 1 ≤ P ^ 4 := one_le_pow₀ h₀
    refine le_trans (b := 4 * P ^ 4) (by omega) ?_
    exact (Nat.mul_le_mul_right _ (by omega : 4 ≤ P)).trans
      ((pow_succ' P 4).symm.le.trans (Nat.pow_le_pow_right h₀ (by decide)))
  · rw [← pow_mul]
    exact h₁.trans ((Nat.pow_le_pow_right h₀ (by decide : 2 ≤ 4 * 3)).trans (by omega))
  · have he := Nat.mul_le_mul_right P h₂
    rw [← pow_succ] at he
    exact_mod_cast he

end Scale
end
end HexRotation

end

-- HexRotationSelection.lean
section

/-! # Selecting a product of conjugate averages

After each strict drop of rank, increase the permitted word length
by one immediately. If the initial rank is below d, at most d indices
are ever used. -/
namespace HexRotation
open RotationWord Module
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {ε : ℝ}

theorem pick_list (r : List I → ℕ) (depth : I → ℕ) (i₀ : I)
    (hzero : depth i₀ = 0) (h : r [i₀] < d) :
    ∃ L : List I, L.length ≤ d ∧ r L < d ∧ (∀ i ∈ L, depth i < L.length) ∧
      ∀ i, depth i ≤ L.length → r L ≤ r (i::L) := by
  suffices ∀ k : ℕ, ∀ L : List I, L.length + k ≤ d ∧ r L ≤ k →
      r L < d → (∀ i ∈ L, depth i < L.length) →
      ∃ T : List I, T.length ≤ d ∧ r T < d ∧ (∀ i ∈ T, depth i < T.length) ∧
        ∀ i, depth i ≤ T.length → r T ≤ r (i::T) by
    exact this (r [i₀]) [i₀] ⟨by simp; omega, le_rfl⟩ h (by simp [hzero])
  intro k
  induction k with
  | zero =>
    intro L hL hr ht
    exact ⟨L, by omega, hr, ht, fun _ _ => by omega⟩
  | succ k ih =>
    intro L hL hr ht
    by_cases ha : ∀ i, depth i ≤ L.length → r L ≤ r (i::L)
    · exact ⟨L, by omega, hr, ht, ha⟩
    push Not at ha
    obtain ⟨i, hi, hr'⟩ := ha
    refine ih (i::L) ⟨by rw [List.length_cons]; omega, by omega⟩ (hr'.trans hr) ?_
    intro j hj
    rw [List.length_cons]
    rcases List.mem_cons.mp hj with rfl|hj
    · omega
    exact (ht j hj).trans (Nat.lt_succ_self _)

theorem first_drop (R : Rot E) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (h : gap (R ^ m) 1 ≤ δ) (hu : 2 * ε + δ < gap R 1)
    (he : 0 ≤ ε) (P : Submodule ℝ E)
    (hp : ∀ x, ‖cycle R m x - P.starProjection x‖ ≤ ε * ‖x‖) :
    finrank ℝ P < finrank ℝ E := by
  by_contra! hdim
  have htop := Submodule.eq_top_of_finrank_eq (P.finrank_le.antisymm hdim)
  have hd := (gap_nonneg _ _).trans h
  apply hu.not_ge
  apply gap_le (by positivity)
  intro x
  have hh := hp x
  rw [P.starProjection_eq_self_iff.mpr (by rw [htop]; trivial)] at hh
  have hi := cycle_invariant R hm h x hm
  rw [pow_one] at hi
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (R x) (R (cycle R m x)) x
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (R (cycle R m x)) (cycle R m x) x
  rw [norm_difference, norm_sub_rev x] at h₁
  rw [rot_one]
  linarith only [h₁, h₂, hi, hh]

end HexRotation

end

-- HexRotationShort.lean
section

/-! # The small-dimensional case of Lemma 19

A word can be shortened when two prefixes have the same code.
Condition (41) keeps all the accumulated errors bounded, even if
many segments have been deleted. -/
namespace HexRotation
open Module RotationWord

section Short
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Action J E) {D d : ℕ} {M δ : ℝ}

theorem close_equivalence (h41 : Relations A D δ) (he : δ ≤ 1 / 100) :
    Equivalence (fun u v : {w : List J // w.length ≤ D} => A.close 4 u v) := by
  have hk : cutoff 4 = 1 / 16 := by norm_num [cutoff]
  constructor
  · intro u
    rw [Action.close, gap_self, hk]
    norm_num
  · intro u v hu
    unfold Action.close at *
    rwa [gap_symm]
  · intro u v w huv hvw
    have hsmall : cutoff 4 ≤ 1 / 10 := by rw [hk]; norm_num
    have h₁ := (near_estimates A h41 u.property v.property (huv.le.trans hsmall)).1
    have h₂ := (near_estimates A h41 v.property w.property (hvw.le.trans hsmall)).1
    rw [Action.close, hk]
    exact (gap_triangle _ (A.rot v.val) _).trans_lt (by linarith only [h₁, h₂, he])

variable [FiniteDimensional ℝ E]

theorem short_displacement (hd : finrank ℝ E ≤ d) (h41 : Relations A D δ)
    (he : δ ≤ 1 / 100) (hM : 0 ≤ M) (hs : ∀ a, ‖A.step a‖ ≤ M)
    (w : List J) (hw : w.length ≤ D) :
    ‖A.shift w‖ ≤ ((41 ^ (d ^ 2) : ℕ) : ℝ) * M + 2 * δ := by
  obtain ⟨c, hc⟩ := classes_of_budget A hd le_rfl h41
  have hclose (u v : {w : List J // w.length ≤ D}) (h : c u = c v) : A.close 4 u v := by
    have hx : (1 : ℝ) / 100 < cutoff 4 := by norm_num [cutoff]
    exact (hc u v h).1.trans_lt (he.trans_lt hx)
  obtain ⟨v, hv, hvr, hvw⟩ := A.short_representative c hclose (close_equivalence A h41 he) hw
  have hgap : gap (A.rot v) (A.rot w) ≤ 1 / 10 :=
    hvw.le.trans (by norm_num [cutoff])
  have hu := (A.shift_bound hs v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv.le) hM)
  have hh := norm_sub_le (A.shift v) (A.shift v - A.shift w)
  rw [sub_sub_cancel] at hh
  exact hh.trans (add_le_add hu (near_estimates A h41 hvr hw hgap).2)

end Short

section Small
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (A : Action J E) (p : J → ℝ) {D d : ℕ} {M δ : ℝ}

end Small
end HexRotation

end

-- HexSparseOutside.lean
section

/-! # Residual mass of a row

Under relabelling away from the prefix and the other three labels, all
entries are equal on the remaining coordinates. Bound the total square
there by the square of the row sum, plus an error proportional to the
fraction of exceptional labels. -/
namespace Hexagon.Sparse
open Finset Equiv Law LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

theorem away (F G : V → ℝ) (Y : Finset V) (q : ℝ)
    (hq : (Y.card : ℝ) ≤ q) (hn : 2 * q ≤ Fintype.card V)
    (hc : ∀ x ∉ Y, ∀ y ∉ Y, G x = G y) :
    (Fintype.card V : ℝ) * (∑ x ∈ univ \ Y, F x ^ 2) ≤
      16 * (∑ x, F x) ^ 2 + 16 * q * (∑ x, F x ^ 2) +
        16 * Fintype.card V * (∑ x, (F x-G x) ^ 2) := by
  let Z := univ \ Y
  have hs : (Fintype.card V : ℝ) ≤ 2 * Z.card := by
    unfold Z
    rw [card_sdiff_of_subset (subset_univ _), card_univ,
      Nat.cast_sub (card_le_univ _)]
    linarith only [hn, hq]
  have hg : (Z.card : ℝ) * (∑ x ∈ Z, G x ^ 2) = (∑ x ∈ Z, G x) ^ 2 := by
    rcases Z.eq_empty_or_nonempty with h|⟨x, hx⟩
    · simp [h]
    have he : ∀ y ∈ Z, G y = G x :=
      fun y hy => hc _ (mem_sdiff.mp hy).2 _ (mem_sdiff.mp hx).2
    rw [sum_congr rfl he, sum_congr rfl (show ∀ y ∈ Z, G y ^ 2 = G x ^ 2
      from fun y hy => congrArg (· ^ 2) (he y hy)), sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul]
    ring
  have h₂ : (∑ x ∈ Y, F x) ^ 2 ≤ q*∑ x, F x ^ 2 :=
    (sq_sum_le_card_mul_sum_sq (s:=Y) (f:=F)).trans
      (mul_le_mul hq (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)
        (le_trans (Nat.cast_nonneg _) hq))
  have h₃ : (∑ x ∈ Z, (F x-G x)) ^ 2 ≤ (Fintype.card V : ℝ)*∑ x, (F x-G x) ^ 2 :=
    (sq_sum_le_card_mul_sum_sq (s:=Z) (f:=fun x => F x-G x)).trans
      (mul_le_mul (Nat.cast_le.mpr (card_le_univ _))
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
        (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  have h₄ : (∑ x ∈ Z, G x) ^ 2 ≤ 4 * ((∑ x, F x) ^ 2 + (∑ x ∈ Y, F x) ^ 2) +
      2 * (∑ x ∈ Z, (F x-G x)) ^ 2 := by
    rw [sum_sub_distrib,← sum_sdiff (subset_univ Y)]
    change _ ≤ 4 * (((∑ x ∈ Z, F x) + (∑ x ∈ Y, F x)) ^ 2 + _) + _
    linarith only [sq_nonneg ((∑ x ∈ Z, G x) - 2*∑ x ∈ Z, F x),
      sq_nonneg ((∑ x ∈ Z, F x) + 2*∑ x ∈ Y, F x)]
  have h₅ := sum_le_sum (s:=Z) (fun x _ =>
    (show F x ^ 2 ≤ 2 * G x ^ 2 + 2 * (F x-G x) ^ 2 by linarith only [sq_nonneg (F x-2 * G x)]))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h₅
  have h₆ : (∑ x ∈ Z, (F x-G x) ^ 2) ≤ ∑ x, (F x-G x) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h₇ := mul_le_mul (Nat.cast_le.mpr (card_le_univ Z)) h₆
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  change _ * (∑ x ∈ Z, F x ^ 2) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hs
    (sum_nonneg (s:=Z) fun x _ => sq_nonneg (F x)), hg, h₂, h₃, h₄, h₇,
    sq_nonneg (∑ x ∈ Z, (F x-G x)),
    mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α:=ℝ) Z.card)]

lemma outside (U : Finset V) (h f : V → ℝ)
    (hc : ∃ c, ∀ z ∉ U, f z = c) (hn : 0 < Fintype.card V)
    (hu : 2 * U.card ≤ Fintype.card V) :
    let n := (Fintype.card V : ℝ)
    (∑ z, if z ∈ U then 0 else h z ^ 2) ≤ 30 * (∑ z, (h z-f z) ^ 2) +
      30 / n * (∑ z, h z) ^ 2 + 30 * U.card / n * (∑ z, h z ^ 2) := by
  intro n
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  obtain ⟨c, hc⟩ := hc
  have ha := away h f U U.card le_rfl (by exact_mod_cast hu)
    (fun i hi j hj => (hc i hi).trans (hc j hj).symm)
  have he : (∑ z, if z ∈ U then 0 else h z ^ 2) = ∑ z ∈ univ \ U, h z ^ 2 := by
    simp_rw [show ∀ z : V, (if z ∈ U then 0 else h z ^ 2) = if z ∉ U then h z ^ 2 else 0 by
      intro z; by_cases hz : z ∈ U <;> simp [hz]]
    rw [← sum_filter]
    exact sum_congr (by ext z; simp) (fun _ _ => rfl)
  rw [he]
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_add, mul_add,← mul_assoc n (30 / n), mul_div_cancel₀ _ hn'.ne',
    ← mul_assoc n (30 * U.card / n), mul_div_cancel₀ _ hn'.ne']
  change n * _ ≤ _ at ha
  linarith only [ha, sq_nonneg (∑ z, h z),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) U.card) (sum_nonneg (s:=univ) fun z _ => sq_nonneg (h z)),
    mul_nonneg hn'.le (sum_nonneg (s:=univ) fun z _ => sq_nonneg (h z-f z))]

end
end Hexagon.Sparse

end

-- HexSpread.lean
section

/-! # Small-ball estimate with distinct trace and directional bounds -/
namespace Hexagon
open RotationWord
open Finset Real Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Action J E} {w : J → ℝ} {n D d p : ℕ} {h k u : ℝ}

/-- The letter law is restricted to its support. -/
structure Spread (A : Action J E) (w : J → ℝ) (D d : ℕ) (u h k : ℝ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  jump : ∀ a, ‖A.step a‖ ≤ u
  mean : ‖∑ a, w a • A.step a‖ ≤ 1 / (D : ℝ) ^ 8
  variance : 2 / 5 * ((d : ℝ) * h) ≤ ∑ a, w a * ‖A.step a‖^2
  direction : ∀ x : E, (∑ a, w a * ⟪x, A.step a⟫^2) ≤ 7 * k*‖x‖^2

end
end Hexagon

end

-- HexStage.lean
section

/-! # A local formulation of removal of small rotations

P is the observation time after compression. The initial walk allows
relations through P^100. We reserve a factor of two in the error at
each dimension drop. The directional estimate is preserved by a
contractive projection, so no repeated normalization is necessary.
-/
namespace Hexagon
open RotationWord Module Real Finset
open scoped RealInnerProductSpace
noncomputable section

/-- The room given by `1 / ((P : ℝ) ^ k * 2 ^ r)`. -/
def room (P k r : ℕ) := 1 / ((P : ℝ) ^ k * 2 ^ r)

/-- The stage data used by `Hexagon`, carrying `rank`, `nn`, `total`, `jump`, `mean`. -/
structure Stage {J E : Type} [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Action J E) (w : J → ℝ) (n P d : ℕ) (u h : ℝ) : Prop where
  rank : finrank ℝ E ≤ d
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  jump : ∀ a, ‖A.step a‖ ≤ u
  mean : ‖∑ a, w a • A.step a‖ ≤ room P 20 (finrank ℝ E)
  variance : 2 / 5 * ((d : ℝ) * (h / 2)) + (finrank ℝ E : ℝ) * h / 10 ≤ ∑ a, w a * ‖A.step a‖^2
  direction : ∀ x : E, (∑ a, w a * ⟪x, A.step a⟫^2) ≤ 7 * (2 * log n * h ^ 2)*‖x‖^2
  powers : ∀ v : List J, v.length ≤ (P ^ 10) ^ 10 →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧
      gap (A.rot v ^ m) 1 ≤ room P 1850 (finrank ℝ E) ∧
      ‖A.shift (repeatWord v m)‖ ≤ room P 800 (finrank ℝ E)

/--
The existence condition `∃ v : List J, v.length ≤ 2 * P ∧ cutoff n ≤ gap (A.rot v) 1 ∧ gap
(A.rot v) 1 ≤ 1 / 10`.
-/
def Middle {J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Action J E) (n P : ℕ) : Prop :=
  ∃ v : List J, v.length ≤ 2 * P ∧ cutoff n ≤ gap (A.rot v) 1 ∧ gap (A.rot v) 1 ≤ 1 / 10

/-- Only one strict decrease in rank under a witnessed intermediate
rotation is required. The letter probabilities are unchanged. -/
def RankDrop : Prop :=
  ∀ {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n P d : ℕ} {u h : ℝ} (A : Action J E) (w : J → ℝ),
    100000000 ≤ log n → P = n ^ 100000000000 → u = (n : ℝ) ^ 1000000000 →
    1 ≤ d → 1 / log n ≤ h → (d : ℝ) ≤ 2 / h → Stage A w n P d u h → Middle A n P →
    ∃ U : Submodule ℝ E, finrank ℝ U < finrank ℝ E ∧
      ∃ B : Action J U, Stage B w n P d u h

variable {n P d k r : ℕ} {h : ℝ}

theorem room_le (hp : (2 : ℝ) ≤ P) {i : ℕ} (hi : i ≤ k) :
    room P k r ≤ 1 / (P : ℝ) ^ i := by
  have h₁ : (1 : ℝ) ≤ P := by linarith only [hp]
  exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le h₁) _)
    ((pow_le_pow_right₀ h₁ hi).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))

theorem rank_factor (hn : 0 < (n : ℝ)) (hh : 1 / log n ≤ h)
    (hl : 0 < log n) (hd : (d : ℝ) ≤ 2 / h) :
    (2 : ℝ) ^ d ≤ (n : ℝ) ^ 2 := by
  have h₀ : 0 < h := (one_div_pos.mpr hl).trans_le hh
  have h₁ : (d : ℝ) ≤ 2 * log n := by
    apply le_of_mul_le_mul_right _ h₀
    linarith only [(div_le_iff₀ hl).mp hh, (le_div_iff₀ h₀).mp hd]
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, Nat.cast_ofNat]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [log_two_lt_d9])).trans h₁

theorem reserve (hp : (2 : ℝ) ≤ P) (hr : (2 : ℝ) ^ r ≤ (P : ℝ) ^ 2) {i : ℕ}
    (hi : k + 2 ≤ 10 * i) : 1 / (((P ^ 10 : ℕ) : ℝ) ^ i) ≤ room P k r := by
  have h₁ : (1 : ℝ) ≤ P := by linarith only [hp]
  rw [Nat.cast_pow,← pow_mul]
  unfold room
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans
    ((pow_add (P : ℝ) k 2).symm.le.trans (pow_le_pow_right₀ h₁ hi))

end
end Hexagon

end

-- HexVarianceDefs.lean
section

/-! # Invariance and dispersion for the matrices on pairs -/
namespace Hexagon.Variance
open Law Finset Equiv LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

/--
The uniform condition `∀ (g : Perm V) X i j x z, f (onTuple r g X) (g i) (g j) (g x) (g z) =
f X i j x z`.
-/
def invariant (f : Tuple V r → PairOp V) : Prop :=
  ∀ (g : Perm V) X i j x z, f (onTuple r g X) (g i) (g j) (g x) (g z) = f X i j x z

/-- The fringe given by `insert x (insert i (insert j (univ.map X)))`. -/
def fringe (X : Tuple V r) (i j x : V) : Finset V :=
  insert x (insert i (insert j (univ.map X)))

/--
The symm given by `fun i j x z => (Prob.unif V).E (fun g => H (onTuple r g X) (g i) (g j) (g
x) (g z))`.
-/
def symm (H : Tuple V r → PairOp V) (X : Tuple V r) : PairOp V :=
  fun i j x z => (Prob.unif V).E (fun g => H (onTuple r g X) (g i) (g j) (g x) (g z))

/-- The sum over `i` of `∑ j, ∑ x, ∑ z, (H i j x z - F i j x z) ^ 2`. -/
def dist (H F : PairOp V) :=
  ∑ i, ∑ j, ∑ x, ∑ z, (H i j x z - F i j x z) ^ 2

/--
The sum over `x` of `∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0 : ℝ) else ∑ p,
G x p z ^ 2`.
-/
def bad (X : Tuple V r) (G : Kernel V) :=
  ∑ x, ∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0 : ℝ) else ∑ p, G x p z ^ 2

/-- The sum over `p` of `∑ z, (∑ x, G x p z) ^ 2`. -/
def lines (G : Kernel V) :=
  ∑ p, ∑ z, (∑ x, G x p z) ^ 2

end
end Hexagon.Variance

end

-- HexVarianceLines.lean
section

/-! # Reading column sums and exceptional entries through the root -/
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {G : Kernel V} {H : PairOp V}

omit [DecidableEq V] in
lemma single (h : Represents G H) (x z : V) :
    (∑ i, ∑ j, H i j x z ^ 2) = ∑ p, G x p z ^ 2 := by
  classical
  have pick (B : V → V → ℝ) :
      (∑ i, ∑ j, model 1 0 x z i j * B i j) = B x z := by
    simpa only [act, one_mul, zero_mul, add_zero] using act_model 1 0 B x z
  have he (i j : V) : act H (model 1 0 x z) i j = H i j x z := by
    unfold act
    simp_rw [mul_comm (H i j _ _) (model 1 0 x z _ _)]
    exact pick (H i j)
  have hp (p : Test V) := pick (fun i j => G i p j)
  have hx := h (model 1 0 x z)
  simp_rw [he, hp] at hx
  exact hx

omit [DecidableEq V] in
lemma right_sums (h : Represents G H) (hz : ∀ x p, ∑ z, G x p z = 0) :
    (∑ i, ∑ j, ∑ x, (∑ z, H i j x z) ^ 2) = 0 := by
  classical
  have aux (x : V) : (∑ i, ∑ j, (∑ z, H i j x z) ^ 2) = 0 := by
    have he := h (fun y _ => if x = y then 1 else 0)
    simp only [act,← sum_mul,← mul_sum, hz] at he
    simpa [ite_mul, mul_ite] using he
  have hh : (∑ p : V × V, ∑ x, (∑ z, H p.1 p.2 x z) ^ 2) = 0 := by
    rw [sum_comm]
    simp only [Fintype.sum_prod_type, aux, sum_const_zero]
  simpa only [Fintype.sum_prod_type] using hh

omit [DecidableEq V] in
lemma left_sums (h : Represents G H) :
    (∑ i, ∑ j, ∑ z, (∑ x, H i j x z) ^ 2) = lines G := by
  classical
  have aux (z : V) : (∑ i, ∑ j, (∑ x, H i j x z) ^ 2) = ∑ p, (∑ x, G x p z) ^ 2 := by
    have he := h (fun _ y => if z = y then 1 else 0)
    simpa [act, ite_mul, mul_ite] using he
  have hh : (∑ p : V × V, ∑ z, (∑ x, H p.1 p.2 x z) ^ 2) = lines G := by
    rw [sum_comm]
    simp only [Fintype.sum_prod_type, aux]
    exact sum_comm
  simpa only [Fintype.sum_prod_type] using hh

/--
The sum over `i` of `∑ j, ∑ x, ∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0 : ℝ)
else H i j x z ^ 2`.
-/
def invalid (X : Tuple V r) (H : PairOp V) :=
  ∑ i, ∑ j, ∑ x, ∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0 : ℝ) else H i j x z ^ 2

lemma invalid_eq (X : Tuple V r) (H : PairOp V) :
    invalid X H =
      ∑ x, ∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0 : ℝ) else
        ∑ i, ∑ j, H i j x z ^ 2 := by
  let t (p q : V × V) := if q.1 ≠ q.2 ∧ q.1 ∉ Set.range X ∧ q.2 ∉ Set.range X
                           then (0 : ℝ) else H p.1 p.2 q.1 q.2 ^ 2
  have he : (∑ p, ∑ q, t p q) = ∑ q, ∑ p, t p q := sum_comm
  simp only [Fintype.sum_prod_type, t] at he
  refine he.trans (sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_)
  split <;> simp_all only [sum_const_zero]

lemma invalid_root (X : Tuple V r) (h : Represents G H) : invalid X H = bad X G := by
  rw [invalid_eq]
  simp only [single h, bad]

end
end Hexagon.Variance

end

end BabaiDiameter
