/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors, Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Tactic.Group

/-!
# Opposite Borel subgroups of `GL_n` and flags in general position

Over a field `K`, the Borel subgroups of `GL_n(K)` are taken to be the stabilisers of complete
flags of `Kⁿ` (`flagStabilizer`, `IsCompleteFlag`): the upper triangular group `upperBorel` is
the stabiliser of the standard flag `F_m = ⟨e₀, …, e_{m-1}⟩` (`standardFlag`, `mem_upperBorel_iff`)
and `lowerBorel` that of the opposite flag `F⁻_k = ⟨e_{n-k}, …, e_{n-1}⟩` (`oppositeFlag`). Two
subgroups are opposite Borel subgroups (`AreOppositeBorels`) if they are `g B g⁻¹` and `g B⁻ g⁻¹`
for one `g`. This file compares a complete flag with a translate of the standard flag, including
every coordinate flag. Their stabilisers are opposite exactly when the flags are in general
position.

* `isOppositeUpperBorel_flagStabilizer_iff`: the stabiliser of a complete flag `V` is
  `b B⁻ b⁻¹` for an upper triangular `b` if and only if `V_k ∩ F_{n-k} = 0` for every `k`. The
  proof is the big cell: the lines `V_{n-j} ∩ F_{j+1}` are the columns of an upper unitriangular
  matrix carrying `F⁻` to `V`; conversely, the lower transvections force a complete flag fixed by
  `B⁻` to be `F⁻`.
* `not_areOppositeBorels_of_rankOneUnipotent_mem`: a nonzero `N = x ⊗ λ` with `λ(x) = 0` gives a
  unipotent `1 + N`; if it lies in both subgroups they are not opposite, since `g⁻¹ N g` would be
  diagonal of square zero.
* `areOppositeBorels_iff_inf_eq_bot`: for complete flags `W = g F` and `V`, the stabilisers of `W`
  and `V` are opposite Borel subgroups if and only if `V_k ∩ W_{n-k} = 0` for every `k`. If
  `V_k ∩ W_{n-k}` contains `x ≠ 0`, a linear form `λ ≠ 0` vanishing on `V_k + W_{n-k}` gives a
  unipotent `1 + x ⊗ λ` fixing both flags.
* `areOppositeBorels_coordinateFlag_iff`: the same for the coordinate flags
  `E^π_k = ⟨e_{π 0}, …, e_{π (k-1)}⟩` (`coordinateFlag`), whose stabilisers are the Borel
  subgroups through the diagonal torus.

Adapted from GrothendieckArchivesProofs (Kostant's question as transmitted by Grothendieck, folder
123; hexagon:2612.01515, AI-produced and checked by no person): the [flag
criterion][borel] and the [obstruction by a common unipotent][opposite].

[borel]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/4b3486bb4992dd7c799e2f1fa0aadcf2411817ae/Grothendieck/RepresentationTheory/Folder123KostantBorel.lean
[opposite]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/4b3486bb4992dd7c799e2f1fa0aadcf2411817ae/Literature/RepresentationTheory/Alderliefste2612_01515OppositeBorels.lean
-/

@[expose] public section

namespace Matrix.GeneralLinearGroup

open Module

variable {K : Type*} [Field K] {n : ℕ}

/-! ### Coordinate subspaces and the standard flags -/

/-- The vectors vanishing on the coordinates of `J`. -/
def coordinateSubspace (J : Set (Fin n)) : Submodule K (Fin n → K) :=
  ⨅ i ∈ J, LinearMap.ker (LinearMap.proj i)

theorem mem_coordinateSubspace {J : Set (Fin n)} {v : Fin n → K} :
    v ∈ coordinateSubspace J ↔ ∀ i ∈ J, v i = 0 := by
  simp [coordinateSubspace, Submodule.mem_iInf]

theorem finrank_coordinateSubspace (J : Set (Fin n)) [DecidablePred (· ∈ Jᶜ)] :
    finrank K (coordinateSubspace (K := K) J) = Fintype.card (Jᶜ : Set (Fin n)) := by
  unfold coordinateSubspace
  rw [(LinearMap.iInfKerProjEquiv K (fun _ : Fin n => K) (I := Jᶜ) (J := J)
    disjoint_compl_left (by simp)).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- The standard flag: `F_m = ⟨e₀, …, e_{m-1}⟩`, the vectors vanishing at the indices `≥ m`. -/
def standardFlag (m : ℕ) : Submodule K (Fin n → K) :=
  coordinateSubspace {j | m ≤ (j : ℕ)}

/-- The opposite flag: `F⁻_k = ⟨e_{n-k}, …, e_{n-1}⟩`, the vectors vanishing at the indices
`< n - k`. -/
def oppositeFlag (k : ℕ) : Submodule K (Fin n → K) :=
  coordinateSubspace {j : Fin n | (j : ℕ) < n - k}

theorem mem_standardFlag {m : ℕ} {v : Fin n → K} :
    v ∈ standardFlag m ↔ ∀ j : Fin n, m ≤ j → v j = 0 :=
  mem_coordinateSubspace

theorem mem_oppositeFlag {k : ℕ} {v : Fin n → K} :
    v ∈ oppositeFlag k ↔ ∀ j : Fin n, (j : ℕ) < n - k → v j = 0 :=
  mem_coordinateSubspace

theorem finrank_standardFlag {m : ℕ} (hm : m ≤ n) :
    finrank K (standardFlag (K := K) (n := n) m) = m := by
  classical
  rw [standardFlag, finrank_coordinateSubspace]
  simp [Fintype.card_subtype, Fin.card_filter_val_lt]
  omega

theorem finrank_oppositeFlag {k : ℕ} (hk : k ≤ n) :
    finrank K (oppositeFlag (K := K) (n := n) k) = k := by
  classical
  rw [oppositeFlag, finrank_coordinateSubspace, Fintype.card_compl_set]
  simp [Fintype.card_subtype, Fin.card_filter_val_lt]
  omega

theorem single_eq_smul_single_one (i : Fin n) (a : K) :
    (Pi.single i a : Fin n → K) = a • Pi.single i 1 := by
  ext l; by_cases hl : l = i <;> simp [hl]

/-! ### The action on subspaces and stabilisers -/

/-- The image of a subspace under an element of `GL_n`. -/
def mapSubmodule (g : GL (Fin n) K) (W : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  W.map (Matrix.toLin' (g : Matrix (Fin n) (Fin n) K))

theorem mem_mapSubmodule {g : GL (Fin n) K} {W : Submodule K (Fin n → K)} {v : Fin n → K} :
    v ∈ mapSubmodule g W ↔ ∃ w ∈ W, (g : Matrix (Fin n) (Fin n) K) *ᵥ w = v := by
  simp [mapSubmodule]

theorem mapSubmodule_mul (g h : GL (Fin n) K) (W : Submodule K (Fin n → K)) :
    mapSubmodule (g * h) W = mapSubmodule g (mapSubmodule h W) := by
  simp [mapSubmodule, Submodule.map_comp, Matrix.mulVecLin_mul]

theorem mapSubmodule_one (W : Submodule K (Fin n → K)) : mapSubmodule 1 W = W := by
  simp [mapSubmodule]

theorem mapSubmodule_inv_mapSubmodule (g : GL (Fin n) K) (W : Submodule K (Fin n → K)) :
    mapSubmodule g⁻¹ (mapSubmodule g W) = W := by
  rw [← mapSubmodule_mul, inv_mul_cancel, mapSubmodule_one]

theorem mapSubmodule_mapSubmodule_inv (g : GL (Fin n) K) (W : Submodule K (Fin n → K)) :
    mapSubmodule g (mapSubmodule g⁻¹ W) = W := by
  rw [← mapSubmodule_mul, mul_inv_cancel, mapSubmodule_one]

theorem finrank_mapSubmodule (g : GL (Fin n) K) (W : Submodule K (Fin n → K)) :
    finrank K (mapSubmodule g W) = finrank K W := by
  have : mapSubmodule g W = W.map ((Matrix.GeneralLinearGroup.toLin g).toLinearEquiv :
      (Fin n → K) →ₗ[K] (Fin n → K)) := by
    rfl
  rw [this, LinearEquiv.finrank_map_eq]

theorem mapSubmodule_eq_of_le {g : GL (Fin n) K} {W : Submodule K (Fin n → K)}
    (h : mapSubmodule g W ≤ W) : mapSubmodule g W = W :=
  Submodule.eq_of_le_of_finrank_eq h (finrank_mapSubmodule g W)

/-- The stabiliser of a family of subspaces (a flag). -/
def flagStabilizer {ι : Type*} (V : ι → Submodule K (Fin n → K)) : Subgroup (GL (Fin n) K) where
  carrier := {g | ∀ i, mapSubmodule g (V i) = V i}
  mul_mem' {a b} ha hb i := by rw [mapSubmodule_mul, hb i, ha i]
  one_mem' i := mapSubmodule_one _
  inv_mem' {g} hg i := by
    conv_lhs => rw [← hg i]
    exact mapSubmodule_inv_mapSubmodule g (V i)

theorem mem_flagStabilizer_iff {ι : Type*} {V : ι → Submodule K (Fin n → K)} {g : GL (Fin n) K} :
    g ∈ flagStabilizer V ↔ ∀ i, ∀ v ∈ V i, (g : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ V i := by
  refine ⟨fun h i v hv => ?_, fun h i => mapSubmodule_eq_of_le ?_⟩
  · rw [← h i]; exact mem_mapSubmodule.2 ⟨v, hv, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact h i w hw

theorem mem_flagStabilizer_mapSubmodule {ι : Type*} {V : ι → Submodule K (Fin n → K)}
    {g b : GL (Fin n) K} :
    g ∈ flagStabilizer (fun i => mapSubmodule b (V i)) ↔ b⁻¹ * g * b ∈ flagStabilizer V := by
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · rw [mapSubmodule_mul, mapSubmodule_mul, h i, mapSubmodule_inv_mapSubmodule]
  · rw [← mapSubmodule_mul, show g * b = b * (b⁻¹ * g * b) by group, mapSubmodule_mul, h i]

theorem flagStabilizer_mapSubmodule {ι : Type*} (V : ι → Submodule K (Fin n → K))
    (b : GL (Fin n) K) :
    flagStabilizer (fun i => mapSubmodule b (V i)) =
      (flagStabilizer V).map (MulAut.conj b).toMonoidHom := by
  ext g
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_flagStabilizer_mapSubmodule]

/-! ### The upper and lower triangular Borel subgroups -/

variable (K n) in
/-- The standard Borel subgroup: the stabiliser of the standard flag `F`. -/
def upperBorel : Subgroup (GL (Fin n) K) :=
  flagStabilizer fun k : Fin (n + 1) => standardFlag (K := K) (n := n) k

variable (K n) in
/-- The opposite Borel subgroup: the stabiliser of the opposite flag `F⁻`. -/
def lowerBorel : Subgroup (GL (Fin n) K) :=
  flagStabilizer fun k : Fin (n + 1) => oppositeFlag (K := K) (n := n) k

/-- **The standard Borel is the upper triangular group.** -/
theorem mem_upperBorel_iff {g : GL (Fin n) K} :
    g ∈ upperBorel K n ↔ ∀ i j : Fin n, j < i → (g : Matrix (Fin n) (Fin n) K) i j = 0 := by
  rw [upperBorel, mem_flagStabilizer_iff]
  refine ⟨fun h i j hij => ?_, fun h k v hv => ?_⟩
  · have hj : Pi.single j 1 ∈ standardFlag (K := K) (n := n) ((j : ℕ) + 1) := by
      rw [mem_standardFlag]; intro l hl
      exact Pi.single_eq_of_ne (by rintro rfl; omega) _
    have := mem_standardFlag.1 (h ⟨(j : ℕ) + 1, by omega⟩ _ hj) i (by
      simp only [Order.add_one_le_iff, Fin.val_fin_lt]; exact hij)
    simpa [mulVec_single_one] using this
  · rw [mem_standardFlag] at hv ⊢
    intro i hi
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases lt_or_ge j i with hji | hji
    · rw [h i j hji, zero_mul]
    · rw [hv j (by rw [Fin.le_def] at hji; omega), mul_zero]

theorem mem_lowerBorel_of {g : GL (Fin n) K}
    (h : ∀ i j : Fin n, i < j → (g : Matrix (Fin n) (Fin n) K) i j = 0) :
    g ∈ lowerBorel K n := by
  rw [lowerBorel, mem_flagStabilizer_iff]
  intro k v hv
  rw [mem_oppositeFlag] at hv ⊢
  intro i hi
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases lt_or_ge i j with hij | hij
  · rw [h i j hij, zero_mul]
  · rw [hv j (by rw [Fin.le_def] at hij; omega), mul_zero]

/-- The lower triangular Borel `B⁻` is lower triangular. -/
theorem apply_eq_zero_of_mem_lowerBorel {g : GL (Fin n) K} (hg : g ∈ lowerBorel K n)
    {i j : Fin n} (hij : i < j) : (g : Matrix (Fin n) (Fin n) K) i j = 0 := by
  rw [lowerBorel, mem_flagStabilizer_iff] at hg
  have hj : Pi.single j 1 ∈ oppositeFlag (K := K) (n := n) (n - j) := by
    rw [mem_oppositeFlag]; intro l hl
    exact Pi.single_eq_of_ne (by rintro rfl; omega) _
  have := mem_oppositeFlag.1 (hg ⟨n - j, by omega⟩ _ hj) i (by
    have := j.isLt; rw [Fin.lt_def] at hij; change (i : ℕ) < n - (n - (j : ℕ)); omega)
  simpa [mulVec_single_one] using this

/-- A subgroup of `GL_n` is *opposite to the upper triangular Borel* if it is `b B⁻ b⁻¹` for some
upper triangular `b`. -/
def IsOppositeUpperBorel (H : Subgroup (GL (Fin n) K)) : Prop :=
  ∃ b ∈ upperBorel K n, H = (lowerBorel K n).map (MulAut.conj b).toMonoidHom

/-- A complete flag is a monotone family `V_0 ⊆ … ⊆ V_n` with `dim V_k = k`. -/
def IsCompleteFlag (V : Fin (n + 1) → Submodule K (Fin n → K)) : Prop :=
  Monotone V ∧ ∀ k, finrank K (V k) = k

theorem isCompleteFlag_standardFlag :
    IsCompleteFlag fun k : Fin (n + 1) => standardFlag (K := K) (n := n) k :=
  ⟨fun _ _ hab _ hv => mem_standardFlag.2 fun j hj =>
    mem_standardFlag.1 hv j (le_trans (Fin.le_def.1 hab) hj),
    fun k => finrank_standardFlag (by omega)⟩

theorem IsCompleteFlag.map {V : Fin (n + 1) → Submodule K (Fin n → K)} (hV : IsCompleteFlag V)
    (g : GL (Fin n) K) : IsCompleteFlag fun k => mapSubmodule g (V k) :=
  ⟨fun _ _ hab => Submodule.map_mono (hV.1 hab), fun k => by rw [finrank_mapSubmodule, hV.2]⟩

/-! ### The big cell -/

/-- `b F⁻` is transversal to `F` when `b` is upper triangular. -/
theorem mapSubmodule_oppositeFlag_inf_standardFlag {b : GL (Fin n) K} (hb : b ∈ upperBorel K n)
    (k : Fin (n + 1)) : mapSubmodule b (oppositeFlag k) ⊓ standardFlag (n - k) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hv1, hv2⟩
  obtain ⟨x, hx, rfl⟩ := mem_mapSubmodule.1 hv1
  have hbinv : b⁻¹ ∈ upperBorel K n := inv_mem hb
  have hx2 : x ∈ standardFlag (K := K) (n := n) (n - k) := by
    have := mem_flagStabilizer_iff.1 hbinv ⟨n - k, by omega⟩ _ hv2
    simpa [mulVec_mulVec] using this
  have hx0 : x = 0 := by
    funext j
    rcases lt_or_ge (j : ℕ) (n - k) with h | h
    · exact mem_oppositeFlag.1 hx j h
    · exact mem_standardFlag.1 hx2 j h
  simp [hx0]

/-- The transvection `1 + c E_{ij}` as an element of `GL_n`. -/
noncomputable def elementaryTransvection (i j : Fin n) (hij : i ≠ j) (c : K) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mk'' (transvection i j c) (by
    rw [det_transvection_of_ne i j hij]; exact isUnit_one)

theorem elementaryTransvection_mulVec (i j : Fin n) (hij : i ≠ j) (c : K) (v : Fin n → K) :
    ((elementaryTransvection i j hij c : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v =
      v + (c * v j) • Pi.single i 1 := by
  simp only [elementaryTransvection, Matrix.GeneralLinearGroup.val_mk'', transvection,
    add_mulVec, one_mulVec, single_mulVec]
  congr 1
  funext l
  simp [Function.update_apply, Pi.single_apply]

theorem elementaryTransvection_mem_lowerBorel {i j : Fin n} (hij : j < i) (c : K) :
    elementaryTransvection i j hij.ne' c ∈ lowerBorel K n := by
  refine mem_lowerBorel_of fun a b hab => ?_
  change (1 : Matrix (Fin n) (Fin n) K) a b + single i j c a b = 0
  rw [one_apply_ne hab.ne, single_apply, zero_add, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩
  exact absurd (hab.trans hij) (lt_irrefl _)

/-- A complete flag stable under `lowerBorel` is the opposite flag. -/
theorem eq_oppositeFlag_of_le_flagStabilizer {W : Fin (n + 1) → Submodule K (Fin n → K)}
    (hdim : ∀ k, finrank K (W k) = k) (h : lowerBorel K n ≤ flagStabilizer W)
    (k : Fin (n + 1)) : W k = oppositeFlag k := by
  have hstab : ∀ g ∈ lowerBorel K n, ∀ v ∈ W k, (g : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W k :=
    fun g hg => mem_flagStabilizer_iff.1 (h hg) k
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [hdim, finrank_oppositeFlag (by omega)])
  intro v hv
  rw [mem_oppositeFlag]
  by_contra hcon
  push Not at hcon
  obtain ⟨j₁, hj₁, hvj₁⟩ := hcon
  classical
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => v j ≠ 0)
    (fun j : Fin n => (j : ℕ)) ⟨j₁, by simp [hvj₁]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀ hmin
  have hj₀lt : (j₀ : ℕ) < n - k := lt_of_le_of_lt (hmin j₁ hvj₁) hj₁
  -- every `e_i` with `i > j₀` lies in `W k`
  have hsingle : ∀ i : Fin n, j₀ < i → Pi.single i 1 ∈ W k := by
    intro i hi
    have := hstab _ (elementaryTransvection_mem_lowerBorel hi (v j₀)⁻¹) v hv
    rw [elementaryTransvection_mulVec, inv_mul_cancel₀ hj₀, one_smul] at this
    simpa using (W k).sub_mem this hv
  -- so `F⁻_{n - j₀} ≤ W k`
  have hle : oppositeFlag (K := K) (n := n) (n - j₀) ≤ W k := by
    intro x hx
    rw [mem_oppositeFlag] at hx
    set y := x - (x j₀ / v j₀) • v with hy
    have hy0 : ∀ i : Fin n, (i : ℕ) ≤ j₀ → y i = 0 := by
      intro i hi
      rcases lt_or_eq_of_le hi with hi | hi
      · have hvi : v i = 0 := by
          by_contra hne; exact absurd (hmin i hne) (by omega)
        simp [hy, hx i (by omega), hvi]
      · have : i = j₀ := Fin.ext hi
        subst this
        simp [hy, div_mul_cancel₀ _ hj₀]
    have hyW : y ∈ W k := by
      rw [← Finset.univ_sum_single y]
      refine Submodule.sum_mem _ fun i _ => ?_
      rcases le_or_gt (i : ℕ) j₀ with hi | hi
      · rw [hy0 i hi, Pi.single_zero]; exact zero_mem _
      · rw [single_eq_smul_single_one]
        exact Submodule.smul_mem _ _ (hsingle i hi)
    have : x = y + (x j₀ / v j₀) • v := by simp [hy]
    rw [this]
    exact Submodule.add_mem _ hyW (Submodule.smul_mem _ _ hv)
  have := Submodule.finrank_mono hle
  rw [finrank_oppositeFlag (by omega), hdim] at this
  omega

/-- The column vectors of the big cell: if `V` is transversal to `F`, the line
`V_{n-j} ∩ F_{j+1}` contains a vector `w` with `w_j = 1`. -/
theorem exists_column {V : Fin (n + 1) → Submodule K (Fin n → K)} (hV : IsCompleteFlag V)
    (htr : ∀ k : Fin (n + 1), V k ⊓ standardFlag (n - k) = ⊥) (j : Fin n) :
    ∃ w : Fin n → K, w ∈ V ⟨n - j, by omega⟩ ∧
      w ∈ standardFlag (K := K) (n := n) ((j : ℕ) + 1) ∧ w j = 1 := by
  set k : Fin (n + 1) := ⟨n - j, by omega⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (V k)
    (standardFlag (K := K) (n := n) ((j : ℕ) + 1))
  have htop := Submodule.finrank_le (V k ⊔ standardFlag (K := K) (n := n) ((j : ℕ) + 1))
  rw [hV.2, finrank_standardFlag (by omega)] at hdim
  rw [Module.finrank_fin_fun] at htop
  have hpos : 0 < finrank K ↥(V k ⊓ standardFlag (K := K) (n := n) ((j : ℕ) + 1)) := by
    have hk : (k : ℕ) = n - j := rfl
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 hpos)
  have hwj : w j ≠ 0 := by
    intro hwj
    refine hw0 ?_
    have hmem : w ∈ V k ⊓ standardFlag (n - k) := by
      refine ⟨hw.1, mem_standardFlag.2 fun l hl => ?_⟩
      rcases eq_or_lt_of_le (show (j : ℕ) ≤ l by simp [k] at hl; omega) with h | h
      · rw [show l = j from Fin.ext h.symm]; exact hwj
      · exact mem_standardFlag.1 hw.2 l h
    rw [htr k] at hmem
    exact hmem
  exact ⟨(w j)⁻¹ • w, (V k).smul_mem _ hw.1, Submodule.smul_mem _ _ hw.2,
    by simp [inv_mul_cancel₀ hwj]⟩

/-- The matrix whose columns are `w₀, …, w_{n-1}`. -/
def columnMatrix (w : Fin n → Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => w j i

theorem columnMatrix_isUpperTriangular {w : Fin n → Fin n → K}
    (hwF : ∀ j : Fin n, w j ∈ standardFlag (K := K) (n := n) ((j : ℕ) + 1)) :
    (columnMatrix w).IsUpperTriangular := fun i j hij => by
  simp only [columnMatrix, of_apply]
  exact mem_standardFlag.1 (hwF j) i (by simpa using hij)

theorem det_columnMatrix {w : Fin n → Fin n → K}
    (hwF : ∀ j : Fin n, w j ∈ standardFlag (K := K) (n := n) ((j : ℕ) + 1))
    (hwj : ∀ j, w j j = 1) : (columnMatrix w).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (columnMatrix_isUpperTriangular hwF)]
  simp [columnMatrix, hwj]

/-- The matrix of columns `w_j`, for `w_j ∈ F_{j+1}` with `w_j(j) = 1`: upper unitriangular, so
in `GL_n`. -/
noncomputable def columnUnit (w : Fin n → Fin n → K)
    (hwF : ∀ j : Fin n, w j ∈ standardFlag (K := K) (n := n) ((j : ℕ) + 1))
    (hwj : ∀ j, w j j = 1) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mk'' (columnMatrix w) (by
    rw [det_columnMatrix hwF hwj]; exact isUnit_one)

section columnUnit

variable {w : Fin n → Fin n → K}
    {hwF : ∀ j : Fin n, w j ∈ standardFlag (K := K) (n := n) ((j : ℕ) + 1)}
    {hwj : ∀ j, w j j = 1}

theorem coe_columnUnit : (columnUnit w hwF hwj : Matrix (Fin n) (Fin n) K) = columnMatrix w :=
  rfl

theorem columnUnit_mem_upperBorel : columnUnit w hwF hwj ∈ upperBorel K n :=
  mem_upperBorel_iff.2 (columnMatrix_isUpperTriangular hwF)

/-- If `w_j ∈ V_{n-j}`, the matrix of columns `w_j` carries `F⁻` to `V`. -/
theorem eq_mapSubmodule_columnUnit {V : Fin (n + 1) → Submodule K (Fin n → K)}
    (hV : IsCompleteFlag V) (hwV : ∀ j : Fin n, w j ∈ V ⟨n - j, by omega⟩) (k : Fin (n + 1)) :
    V k = mapSubmodule (columnUnit w hwF hwj) (oppositeFlag k) := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_mapSubmodule.1 hv
    rw [← Finset.univ_sum_single x, mulVec_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rcases lt_or_ge (j : ℕ) (n - k) with h | h
    · rw [mem_oppositeFlag.1 hx j h, Pi.single_zero, mulVec_zero]; exact zero_mem _
    · rw [single_eq_smul_single_one, mulVec_smul, mulVec_single_one]
      refine Submodule.smul_mem _ _
        (hV.1 (show (⟨n - j, by omega⟩ : Fin (n + 1)) ≤ k from ?_) ?_)
      · simp only [Fin.le_def]; omega
      · convert hwV j using 1
        exact funext fun i => rfl
  · rw [finrank_mapSubmodule, finrank_oppositeFlag (by omega), hV.2]

end columnUnit

/-- **Transversal flags are in the big cell**: if `V_k ∩ F_{n-k} = 0` for every `k`, then
`V = b F⁻` for some upper unitriangular `b`. -/
theorem exists_upperBorel_mapSubmodule_oppositeFlag {V : Fin (n + 1) → Submodule K (Fin n → K)}
    (hV : IsCompleteFlag V) (htr : ∀ k : Fin (n + 1), V k ⊓ standardFlag (n - k) = ⊥) :
    ∃ b ∈ upperBorel K n, ∀ k, V k = mapSubmodule b (oppositeFlag k) := by
  choose w hwV hwF hwj using exists_column hV htr
  exact ⟨columnUnit w hwF hwj, columnUnit_mem_upperBorel, eq_mapSubmodule_columnUnit hV hwV⟩

/-- **Opposite Borel subgroups and transversal flags.** The stabiliser of a complete flag `V` is
opposite to the upper triangular Borel if and only if `V_k ∩ F_{n-k} = 0` for every `k`. -/
theorem isOppositeUpperBorel_flagStabilizer_iff {V : Fin (n + 1) → Submodule K (Fin n → K)}
    (hV : IsCompleteFlag V) :
    IsOppositeUpperBorel (flagStabilizer V) ↔
      ∀ k : Fin (n + 1), V k ⊓ standardFlag (n - k) = ⊥ := by
  constructor
  · rintro ⟨b, hb, hH⟩
    have hle : lowerBorel K n ≤ flagStabilizer fun k => mapSubmodule b⁻¹ (V k) := by
      intro g hg
      rw [mem_flagStabilizer_mapSubmodule, inv_inv, hH, Subgroup.mem_map_equiv,
        MulAut.conj_symm_apply]
      simpa [mul_assoc] using hg
    have hW := eq_oppositeFlag_of_le_flagStabilizer (hV.map b⁻¹).2 hle
    intro k
    have : V k = mapSubmodule b (oppositeFlag k) := by
      rw [← hW k, mapSubmodule_mapSubmodule_inv]
    rw [this]
    exact mapSubmodule_oppositeFlag_inf_standardFlag hb k
  · intro htr
    obtain ⟨b, hb, hVb⟩ := exists_upperBorel_mapSubmodule_oppositeFlag hV htr
    refine ⟨b, hb, ?_⟩
    rw [lowerBorel, ← flagStabilizer_mapSubmodule]
    congr 1
    funext k
    exact hVb k

/-! ### Opposite pairs of Borel subgroups -/

/-- Two subgroups of `GL_n(K)` are *opposite Borel subgroups* if they are `g B g⁻¹` and
`g B⁻ g⁻¹` for one `g`, with `B` upper and `B⁻` lower triangular: both Borels may vary, unlike
`IsOppositeUpperBorel`, where the first one is `B`. -/
def AreOppositeBorels (H₁ H₂ : Subgroup (GL (Fin n) K)) : Prop :=
  ∃ g : GL (Fin n) K, H₁ = (upperBorel K n).map (MulAut.conj g).toMonoidHom ∧
    H₂ = (lowerBorel K n).map (MulAut.conj g).toMonoidHom

theorem conj_mem_upperBorel_iff {b : GL (Fin n) K} (hb : b ∈ upperBorel K n)
    (x : GL (Fin n) K) : b⁻¹ * x * b ∈ upperBorel K n ↔ x ∈ upperBorel K n := by
  refine ⟨fun h => ?_, fun h => (upperBorel K n).mul_mem ((upperBorel K n).mul_mem
    (inv_mem hb) h) hb⟩
  simpa [mul_assoc] using (upperBorel K n).mul_mem ((upperBorel K n).mul_mem hb h) (inv_mem hb)

/-- `IsOppositeUpperBorel H` (`H` opposite to the upper triangular Borel) implies
`AreOppositeBorels B H`. -/
theorem IsOppositeUpperBorel.areOppositeBorels {H : Subgroup (GL (Fin n) K)}
    (h : IsOppositeUpperBorel H) : AreOppositeBorels (upperBorel K n) H := by
  obtain ⟨b, hb, rfl⟩ := h
  refine ⟨b, ?_, rfl⟩
  ext g
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, conj_mem_upperBorel_iff hb]

/-- The square of `x ⊗ λ` is `λ(x) · x ⊗ λ`: zero when `λ(x) = 0`. -/
theorem vecMulVec_mul_self_eq_zero {x l : Fin n → K} (h : l ⬝ᵥ x = 0) :
    vecMulVec x l * vecMulVec x l = 0 := by
  rw [vecMulVec_mul_vecMulVec, h, zero_smul]
  ext i j
  simp [vecMulVec_apply]

/-- The unipotent element `1 + t N`, `N = x ⊗ λ`, when `λ(x) = 0` (so `N² = 0`); its inverse is
`1 - t N`. -/
def rankOneUnipotent (x l : Fin n → K) (h : l ⬝ᵥ x = 0) (t : K) : GL (Fin n) K where
  val := 1 + t • vecMulVec x l
  inv := 1 - t • vecMulVec x l
  val_inv := by
    rw [mul_sub, mul_one, add_mul, one_mul, smul_mul_smul_comm, vecMulVec_mul_self_eq_zero h,
      smul_zero, add_zero, add_sub_cancel_right]
  inv_val := by
    rw [mul_add, mul_one, sub_mul, one_mul, smul_mul_smul_comm, vecMulVec_mul_self_eq_zero h,
      smul_zero, sub_zero, sub_add_cancel]

theorem coe_rankOneUnipotent (x l : Fin n → K) (h : l ⬝ᵥ x = 0) (t : K) :
    (rankOneUnipotent x l h t : Matrix (Fin n) (Fin n) K) = 1 + t • vecMulVec x l :=
  rfl

theorem rankOneUnipotent_mulVec (x l : Fin n → K) (h : l ⬝ᵥ x = 0) (t : K) (v : Fin n → K) :
    (rankOneUnipotent x l h t : Matrix (Fin n) (Fin n) K) *ᵥ v = v + (t * (l ⬝ᵥ v)) • x := by
  rw [coe_rankOneUnipotent, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, smul_smul]

/-- `1 + t (x ⊗ λ)` stabilises a family of subspaces each of which lies in `ker λ` or contains
`x`. -/
theorem rankOneUnipotent_mem_flagStabilizer {ι : Type*} {x l : Fin n → K} (h : l ⬝ᵥ x = 0)
    (t : K) {W : ι → Submodule K (Fin n → K)}
    (hW : ∀ i, (∀ v ∈ W i, l ⬝ᵥ v = 0) ∨ x ∈ W i) :
    rankOneUnipotent x l h t ∈ flagStabilizer W := by
  rw [mem_flagStabilizer_iff]
  intro i v hv
  rw [rankOneUnipotent_mulVec]
  rcases hW i with hl | hx
  · rw [hl v hv, mul_zero, zero_smul, add_zero]; exact hv
  · exact add_mem hv ((W i).smul_mem _ hx)

/-- **A common unipotent obstructs opposition.** If `N = x ⊗ λ ≠ 0` with `λ(x) = 0` and `1 + N`
lies in both `H₁` and `H₂`, they are not opposite Borel subgroups: `g⁻¹ (1 + N) g` would be
upper and lower triangular, so `g⁻¹ N g` diagonal of square zero, hence zero. -/
theorem not_areOppositeBorels_of_rankOneUnipotent_mem {x l : Fin n → K} (h : l ⬝ᵥ x = 0)
    (hN : vecMulVec x l ≠ 0) {H₁ H₂ : Subgroup (GL (Fin n) K)}
    (h₁ : rankOneUnipotent x l h 1 ∈ H₁) (h₂ : rankOneUnipotent x l h 1 ∈ H₂) :
    ¬ AreOppositeBorels H₁ H₂ := by
  rintro ⟨g, rfl, rfl⟩
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at h₁ h₂
  set N := vecMulVec x l
  set G : Matrix (Fin n) (Fin n) K := (g : Matrix (Fin n) (Fin n) K)
  set Gi : Matrix (Fin n) (Fin n) K := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hGiG : Gi * G = 1 := Units.inv_mul g
  have hGGi : G * Gi = 1 := Units.mul_inv g
  set A : Matrix (Fin n) (Fin n) K := Gi * N * G with hA
  have hu : ((g⁻¹ * rankOneUnipotent x l h 1 * g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      1 + A := by
    rw [Units.val_mul, Units.val_mul, coe_rankOneUnipotent, one_smul, mul_add, add_mul, mul_one]
    exact congrArg (· + A) hGiG
  have hoff : ∀ i j, i ≠ j → A i j = 0 := by
    intro i j hij
    have h1 : (1 + A) i j = A i j := by
      rw [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add]
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rw [← h1, ← hu]; exact apply_eq_zero_of_mem_lowerBorel h₂ hlt
    · rw [← h1, ← hu]; exact (mem_upperBorel_iff.1 h₁) i j hlt
  have hAA : A * A = 0 := by
    have : A * A = Gi * (N * (G * Gi) * N) * G := by
      simp only [hA, mul_assoc]
    rw [this, hGGi, mul_one, vecMulVec_mul_self_eq_zero h, mul_zero, zero_mul]
  have hA0 : A = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have := congrFun (congrFun hAA i) i
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [hoff i k (Ne.symm hk),
        zero_mul]) (by simp), Matrix.zero_apply] at this
      rw [Matrix.zero_apply]
      exact mul_self_eq_zero.1 this
    · exact hoff i j hij
  apply hN
  calc N = G * A * Gi := by
        simp only [hA, ← mul_assoc, hGGi, one_mul]
        rw [mul_assoc, hGGi, mul_one]
    _ = 0 := by rw [hA0, mul_zero, zero_mul]

/-! ### Flags in general position -/

/-- A linear form on `Kⁿ` is the dot product with the vector of its values on the basis. -/
theorem dotProduct_apply_single_one (f : (Fin n → K) →ₗ[K] K) (v : Fin n → K) :
    (fun i => f (Pi.single i 1)) ⬝ᵥ v = f v := by
  conv_rhs => rw [← Finset.univ_sum_single v]
  simp only [map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single_eq_smul_single_one i (v i), map_smul, smul_eq_mul, mul_comm]

/-- **Flags not in general position have no opposite stabilisers.** If `V_k ∩ W_{n-k} ≠ 0` for
complete flags `V`, `W` and some `k`, a linear form `λ ≠ 0` vanishing on `V_k + W_{n-k}` and a
vector `x ≠ 0` of `V_k ∩ W_{n-k}` give a unipotent `1 + x ⊗ λ` fixing both flags. -/
theorem not_areOppositeBorels_of_inf_ne_bot {V W : Fin (n + 1) → Submodule K (Fin n → K)}
    (hV : IsCompleteFlag V) (hW : IsCompleteFlag W) (k : Fin (n + 1))
    (h : V k ⊓ W k.rev ≠ ⊥) : ¬ AreOppositeBorels (flagStabilizer W) (flagStabilizer V) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (V k) (W k.rev)
  rw [hV.2, hW.2, Fin.val_rev] at hdim
  have hk := k.isLt
  have hpos := Submodule.one_le_finrank_iff.2 h
  have hU : V k ⊔ W k.rev < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    rw [htop, finrank_top, Module.finrank_fin_fun] at hdim
    omega
  obtain ⟨f, hf0, hUf⟩ := (V k ⊔ W k.rev).exists_le_ker_of_lt_top hU
  set l : Fin n → K := fun i => f (Pi.single i 1)
  have hlv : ∀ v, l ⬝ᵥ v = f v := dotProduct_apply_single_one f
  have hfU : ∀ v ∈ V k ⊔ W k.rev, l ⬝ᵥ v = 0 := fun v hv => by
    rw [hlv]; exact LinearMap.mem_ker.1 (hUf hv)
  have hlx : l ⬝ᵥ x = 0 := hfU x (Submodule.mem_sup_left hx.1)
  have hl0 : l ≠ 0 := fun h0 => hf0 (LinearMap.ext fun v => by
    rw [← hlv, h0, zero_dotProduct, LinearMap.zero_apply])
  have hN : vecMulVec x l ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hl0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
    simp only [Pi.zero_apply] at hi hj
    intro hN0
    have := congrFun (congrFun hN0 j) i
    simp only [vecMulVec_apply, Matrix.zero_apply, mul_eq_zero] at this
    exact this.elim hj hi
  refine not_areOppositeBorels_of_rankOneUnipotent_mem hlx hN
    (rankOneUnipotent_mem_flagStabilizer hlx 1 fun j => ?_)
    (rankOneUnipotent_mem_flagStabilizer hlx 1 fun j => ?_)
  · by_cases hj : j ≤ k.rev
    · exact Or.inl fun v hv => hfU v (Submodule.mem_sup_right (hW.1 hj hv))
    · exact Or.inr (hW.1 (le_of_lt (not_le.1 hj)) hx.2)
  · by_cases hj : j ≤ k
    · exact Or.inl fun v hv => hfU v (Submodule.mem_sup_left (hV.1 hj hv))
    · exact Or.inr (hV.1 (le_of_lt (not_le.1 hj)) hx.1)

/-- **Flags in general position have opposite stabilisers.** If `V_k ∩ g F_{n-k} = 0` for every
`k`, the stabilisers of `g F` and of `V` are opposite Borel subgroups. -/
theorem areOppositeBorels_of_inf_eq_bot {V : Fin (n + 1) → Submodule K (Fin n → K)}
    (hV : IsCompleteFlag V) (g : GL (Fin n) K)
    (h : ∀ k : Fin (n + 1), V k ⊓ mapSubmodule g (standardFlag (n - k)) = ⊥) :
    AreOppositeBorels (flagStabilizer fun k : Fin (n + 1) => mapSubmodule g (standardFlag k))
      (flagStabilizer V) := by
  let W : Fin (n + 1) → Submodule K (Fin n → K) := fun k => mapSubmodule g⁻¹ (V k)
  have hW : IsCompleteFlag W := hV.map g⁻¹
  have htr : ∀ k : Fin (n + 1), W k ⊓ standardFlag (n - k) = ⊥ := by
    intro k
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    obtain ⟨w, hw, rfl⟩ := mem_mapSubmodule.1 hv1
    have hw' : w ∈ mapSubmodule g (standardFlag (n - k)) := by
      refine mem_mapSubmodule.2 ⟨_, hv2, ?_⟩
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    have := (h k).le ⟨hw, hw'⟩
    rw [Submodule.mem_bot] at this ⊢
    rw [this, mulVec_zero]
  obtain ⟨b, hb, hWb⟩ := (isOppositeUpperBorel_flagStabilizer_iff hW).2 htr
  have hconj : ∀ x : GL (Fin n) K, (g * b)⁻¹ * x * (g * b) = b⁻¹ * (g⁻¹ * x * g) * b :=
    fun x => by group
  refine ⟨g * b, ?_, ?_⟩
  · ext x
    have hF : x ∈ flagStabilizer (fun k : Fin (n + 1) =>
        mapSubmodule g (standardFlag (K := K) (n := n) k)) ↔ g⁻¹ * x * g ∈ upperBorel K n :=
      mem_flagStabilizer_mapSubmodule (V := fun k : Fin (n + 1) => standardFlag (K := K) (n := n) k)
    rw [hF, Subgroup.mem_map_equiv, MulAut.conj_symm_apply, hconj, conj_mem_upperBorel_iff hb]
  · ext x
    have hVW : V = fun k => mapSubmodule g (W k) :=
      funext fun k => (mapSubmodule_mapSubmodule_inv g (V k)).symm
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, hVW, mem_flagStabilizer_mapSubmodule,
      hWb, Subgroup.mem_map_equiv, MulAut.conj_symm_apply, hconj]

/-- **Opposite Borel subgroups and flags in general position.** For a complete flag `V` and
`g ∈ GL_n`, the stabilisers of `g F` and of `V` are opposite Borel subgroups if and only if
`V_k ∩ g F_{n-k} = 0` for every `k`. -/
theorem areOppositeBorels_iff_inf_eq_bot {V : Fin (n + 1) → Submodule K (Fin n → K)}
    (hV : IsCompleteFlag V) (g : GL (Fin n) K) :
    AreOppositeBorels (flagStabilizer fun k : Fin (n + 1) => mapSubmodule g (standardFlag k))
        (flagStabilizer V) ↔
      ∀ k : Fin (n + 1), V k ⊓ mapSubmodule g (standardFlag (n - k)) = ⊥ := by
  refine ⟨fun hop k => ?_, areOppositeBorels_of_inf_eq_bot hV g⟩
  by_contra hk
  have hrev : ((k.rev : Fin (n + 1)) : ℕ) = n - k := by rw [Fin.val_rev]; omega
  refine not_areOppositeBorels_of_inf_ne_bot hV (isCompleteFlag_standardFlag.map g) k ?_ hop
  simpa only [hrev] using hk

/-! ### Coordinate flags -/

variable (K) in
/-- The permutation matrix `e_j ↦ e_{π j}`, in `GL_n`. -/
noncomputable def permutationUnit (π : Equiv.Perm (Fin n)) : GL (Fin n) K where
  val := π⁻¹.permMatrix K
  inv := π.permMatrix K
  val_inv := by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  inv_val := by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]

theorem permutationUnit_mulVec (π : Equiv.Perm (Fin n)) (v : Fin n → K) :
    (permutationUnit K π : Matrix (Fin n) (Fin n) K) *ᵥ v = v ∘ π.symm := by
  simp [permutationUnit, permMatrix_mulVec]

/-- The coordinate flag of the ordering `π`: `E^π_k = ⟨e_{π 0}, …, e_{π (k-1)}⟩`, the image of
the standard flag under `e_j ↦ e_{π j}`. Its stabiliser is a Borel subgroup through the diagonal
torus, and every one is of this form. -/
noncomputable def coordinateFlag (π : Equiv.Perm (Fin n)) (k : ℕ) : Submodule K (Fin n → K) :=
  mapSubmodule (permutationUnit K π) (standardFlag k)

theorem mem_coordinateFlag {π : Equiv.Perm (Fin n)} {k : ℕ} {v : Fin n → K} :
    v ∈ coordinateFlag π k ↔ ∀ j : Fin n, k ≤ (j : ℕ) → v (π j) = 0 := by
  rw [coordinateFlag, mem_mapSubmodule]
  constructor
  · rintro ⟨w, hw, rfl⟩ j hj
    rw [permutationUnit_mulVec, Function.comp_apply, Equiv.symm_apply_apply]
    exact mem_standardFlag.1 hw j hj
  · intro h
    refine ⟨v ∘ π, mem_standardFlag.2 fun j hj => h j hj, ?_⟩
    rw [permutationUnit_mulVec]
    funext i
    simp

theorem isCompleteFlag_coordinateFlag (π : Equiv.Perm (Fin n)) :
    IsCompleteFlag fun k : Fin (n + 1) => coordinateFlag (K := K) π k :=
  isCompleteFlag_standardFlag.map (permutationUnit K π)

/-- **Borel subgroups through the diagonal torus.** The stabilisers of the coordinate flag `E^π`
and of a complete flag `V` are opposite Borel subgroups if and only if `V_k ∩ E^π_{n-k} = 0` for
every `k`. -/
theorem areOppositeBorels_coordinateFlag_iff {V : Fin (n + 1) → Submodule K (Fin n → K)}
    (hV : IsCompleteFlag V) (π : Equiv.Perm (Fin n)) :
    AreOppositeBorels (flagStabilizer fun k : Fin (n + 1) => coordinateFlag π k)
        (flagStabilizer V) ↔
      ∀ k : Fin (n + 1), V k ⊓ coordinateFlag π (n - k) = ⊥ :=
  areOppositeBorels_iff_inf_eq_bot hV (permutationUnit K π)

end Matrix.GeneralLinearGroup
