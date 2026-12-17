/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.DerangementBound
public import LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurWeyl
public import LeanPool.LiebPermanentalDominance.Lieb.Basic.ImmanantAPI
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Rank-`k` spike bound

For a bounded-box diagram `p ⊢ n` (`p₁ ≤ C_box √n`, `p'₁ ≤ √n`) and a PSD matrix `Q = Wᴴ W` with
`W` of size `k × n` and `k p₁ ≤ n / 2`, this file proves `Re I_p(1 + Q) ≤ exp(C_spike tr Q)` with
`C_spike = 8e(1 + 2 C_box²)`, for every `n ≥ 16 C_box²`.

## Main results

* `Lieb.normImmanant_one_add_spike_le`: the bound for `Q = Wᴴ W`, `W : Matrix (Fin k) (Fin n) ℂ`.
* `Lieb.normImmanant_one_add_spike_le_of_rank`: the bound for every PSD `Q` with
  `rank(Q) p₁ ≤ n / 2`.
* `Lieb.normImmanant_one_add_le_of_diagonal`: the core bound when `W Wᴴ = diag(ρ)`, with explicit
  constants.

## Method

The proof avoids the Pieri rule and Littlewood–Richardson combinatorics; it only uses that the
Littlewood–Richardson coefficients `c^ν_{α,β}` (`Lieb.lrCoeff`) are nonnegative and vanish unless
`α₁, β₁ ≤ ν₁` and `ℓ(α) ≤ ℓ(ν)`.

1. *Dropping injectivity* (`Lieb.normImmanant_one_add_le_prefixSum`): expanding
   `I_p(1 + Q) = ∑_S I_p(Q[S] ⊕ 1)`, writing each term as `∑_α c_α I_α(Q[S, S])` with `c_α ≥ 0`,
   and summing `I_α(Q[g, g]) ≥ 0` over all maps `g : Fin m → Fin n` instead of injections bounds
   `I_p(1 + Wᴴ W)` by a sum over colourings `L : Fin m → Fin k` of `I_α((W Wᴴ)[L, L])`, using the
   trace identity `∑_g ∏_j (Wᴴ W)_{g j, g σ j} = ∑_L ∏_j (W Wᴴ)_{L j, L σ j}`.
2. *Spike sums* (`Lieb.spikeSum`, `Lieb.spikeSum_eq_prefixSum`): the same quantity is the weighted
   sum `∑_c (#uncoloured)!/n! ⋅ I_p(D[c] ⊕ 1)` over partial colourings `c : Fin n → Option κ`.
3. *Peeling off a colour* (`Lieb.spikeSum_diagonal_succ`): for diagonal `D = diag(ρ)`, the
   positions of the last colour form a block, and the block decomposition of the immanant against
   the all-`t` block keeps only the trivial character of `S_r`, giving
   `F(ν, ρ) = ∑_r ρ_last^r ∑_α c^ν_{α,(r)} (f^α / f^ν) F(α, ρ ∘ castSucc)`.
4. *One step* (`Lieb.norm_sum_stripCoeff_le`): `∑_α c^ν_{α,(r)} f^α / f^ν` is the average of
   `χ^ν / f^ν` over `S_r`, which the Féray–Śniady bound `Lieb.spechtChar_div_dim_le` and the
   Stirling identity `Lieb.sum_pow_permLength` bound by `(8e(1 + B))^r / r!`.
5. *Induction over the colours* (`Lieb.spikeSum_re_le`) then gives `exp(C_spike ∑ ρ)`.
-/

public section

namespace Lieb

open Equiv Finset

/-! ### A fiber bijection through the increasing enumeration of a subset -/

section Fiber

variable {N : ℕ}

theorem setEmb_orderIsoOfFin_symm (S : Finset (Fin N)) (x : Fin N) (hx : x ∈ S) :
    setEmb S ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩) = x := by
  have h := congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
  rw [Finset.coe_orderIsoOfFin_apply] at h
  exact h

theorem orderIsoOfFin_symm_setEmb (S : Finset (Fin N)) (j : Fin S.card) :
    (S.orderIsoOfFin rfl).symm ⟨setEmb S j, setEmb_mem S j⟩ = j := by
  rw [OrderIso.symm_apply_eq]
  exact Subtype.ext (Finset.coe_orderIsoOfFin_apply _ _ _).symm

/-- Functions on `Fin N` that take the value `b₀` exactly off `S` correspond, through the
increasing enumeration of `S`, to functions on `Fin |S|` that avoid `b₀`. -/
theorem sum_fiber_setEmb {B M : Type*} [Fintype B] [DecidableEq B] [AddCommMonoid M]
    (S : Finset (Fin N)) (b₀ : B) (Φ : (Fin S.card → B) → M) :
    ∑ c ∈ univ.filter (fun c : Fin N → B => ∀ i, c i = b₀ ↔ i ∉ S), Φ (c ∘ setEmb S) =
      ∑ L ∈ univ.filter (fun L : Fin S.card → B => ∀ j, L j ≠ b₀), Φ L := by
  refine Finset.sum_nbij' (fun c => c ∘ setEmb S)
    (fun L x => if h : x ∈ S then L ((S.orderIsoOfFin rfl).symm ⟨x, h⟩) else b₀)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    intro j hj
    exact ((hc (setEmb S j)).1 hj) (setEmb_mem S j)
  · intro L hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
    intro x
    by_cases hx : x ∈ S
    · simp only [hx, dite_true, not_true_eq_false, iff_false]
      exact hL _
    · simp [hx]
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    funext x
    by_cases hx : x ∈ S
    · simp only [hx, dite_true, Function.comp_apply, setEmb_orderIsoOfFin_symm]
    · simp only [hx, dite_false]
      exact ((hc x).2 hx).symm
  · intro L _
    funext j
    simp only [Function.comp_apply, setEmb_mem, dite_true, orderIsoOfFin_symm_setEmb]

end Fiber

/-! ### The coloured spike sum -/

section SpikeSum

variable {κ : Type*}

/-- Extension by zero of a colour matrix to `Option κ`. -/
@[expose] noncomputable def optExt (D : Matrix κ κ ℂ) : Matrix (Option κ) (Option κ) ℂ :=
  fun a b => Option.elim a 0 fun a => Option.elim b 0 fun b => D a b

@[simp] theorem optExt_some_some (D : Matrix κ κ ℂ) (a b : κ) :
    optExt D (some a) (some b) = D a b := rfl

@[simp] theorem optExt_none_left (D : Matrix κ κ ℂ) (b : Option κ) : optExt D none b = 0 := rfl

@[simp] theorem optExt_none_right (D : Matrix κ κ ℂ) (a : Option κ) : optExt D a none = 0 := by
  cases a <;> rfl

theorem optExt_submatrix_some {m : ℕ} (D : Matrix κ κ ℂ) (L : Fin m → κ) :
    (optExt D).submatrix (fun j => some (L j)) (fun j => some (L j)) = D.submatrix L L := rfl

variable {N : ℕ}

/-- The positions that carry a colour. -/
@[expose] def usedSet [DecidableEq κ] (c : Fin N → Option κ) : Finset (Fin N) :=
  univ.filter fun i => c i ≠ none

/-- The number of uncoloured positions. -/
@[expose] def noneCount [DecidableEq κ] (c : Fin N → Option κ) : ℕ :=
  (univ.filter fun i => c i = none).card

/-- The matrix of a colouring: `D(c i, c j)` on the coloured positions and the identity on the
others. -/
@[expose] noncomputable def spikeMat [DecidableEq κ] (D : Matrix κ κ ℂ)
    (c : Fin N → Option κ) : Matrix (Fin N) (Fin N) ℂ :=
  blockDiag (usedSet c) ((optExt D).submatrix c c) 1

/-- The spike sum `∑_c (#uncoloured)! / N! ⋅ I_ν(D[c] ⊕ 1)` over partial colourings `c`. -/
@[expose] noncomputable def spikeSum [Fintype κ] [DecidableEq κ]
    (ν : Nat.Partition N) (D : Matrix κ κ ℂ) : ℂ :=
  ∑ c : Fin N → Option κ,
    ((noneCount c).factorial / N.factorial : ℂ) * normImmanant ν (spikeMat D c)

/-- The coefficient of `I_α(X[S, S])` in `I_ν(X ⊕ 1)` for `α ⊢ |S|`. -/
@[expose] noncomputable def blockCoeff (ν : Nat.Partition N) {m : ℕ} (α : Nat.Partition m) : ℂ :=
  if h : m ≤ N then ∑ β : Nat.Partition (N - m),
    lrCoeff h ν α β * (spechtChar α 1 * spechtChar β 1 / spechtChar ν 1) else 0

/-- The prefix form of the spike sum. -/
@[expose] noncomputable def prefixSum [Fintype κ] (ν : Nat.Partition N) (D : Matrix κ κ ℂ) : ℂ :=
  ∑ m ∈ range (N + 1), ((m.factorial : ℂ))⁻¹ *
    ∑ L : Fin m → κ, ∑ α : Nat.Partition m, blockCoeff ν α * normImmanant α (D.submatrix L L)

theorem normImmanant_blockDiag_one (ν : Nat.Partition N) (S : Finset (Fin N))
    (X : Matrix (Fin N) (Fin N) ℂ) :
    normImmanant ν (blockDiag S X 1) = ∑ α : Nat.Partition S.card,
      blockCoeff ν α * normImmanant α (X.submatrix (setEmb S) (setEmb S)) := by
  rw [normImmanant_blockDiag, submatrix_one_complEmb]
  simp only [normImmanant_one, mul_one, blockCoeff, card_le_of_finset_fin S, ↓reduceDIte,
    Finset.sum_mul]

theorem usedSet_eq_iff [DecidableEq κ] (c : Fin N → Option κ) (U : Finset (Fin N)) :
    usedSet c = U ↔ ∀ i, c i = none ↔ i ∉ U := by
  constructor
  · rintro rfl i
    simp [usedSet]
  · intro h
    ext i
    simp only [usedSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← not_iff_not, not_not, h i]

theorem noneCount_eq_of_usedSet [DecidableEq κ] (c : Fin N → Option κ) {U : Finset (Fin N)}
    (h : usedSet c = U) : noneCount c = N - U.card := by
  have e : (univ.filter fun i => c i = none) = (univ.filter fun i => c i ≠ none)ᶜ := by
    ext i
    simp
  rw [← h, noneCount, usedSet, e, Finset.card_compl, Fintype.card_fin]

theorem sum_ne_none_eq [Fintype κ] {m : ℕ} {M : Type*} [AddCommMonoid M]
    (Φ : (Fin m → Option κ) → M) :
    ∑ L ∈ univ.filter (fun L : Fin m → Option κ => ∀ j, L j ≠ none), Φ L =
      ∑ L : Fin m → κ, Φ (fun j => some (L j)) := by
  have hinj : Function.Injective (fun (L : Fin m → κ) (j : Fin m) => some (L j)) :=
    fun L L' h => funext fun j => Option.some_injective _ (congrFun h j)
  rw [show (∑ L : Fin m → κ, Φ (fun j => some (L j))) = ∑ L ∈ univ.map ⟨_, hinj⟩, Φ L from
    (Finset.sum_map univ ⟨_, hinj⟩ Φ).symm]
  congr 1
  ext L
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · intro hL
    exact ⟨fun j => (L j).get (Option.ne_none_iff_isSome.1 (hL j)),
      funext fun j => Option.some_get _⟩
  · rintro ⟨L', rfl⟩ j
    exact Option.some_ne_none _

/-- **Prefix form of the spike sum.** -/
theorem spikeSum_eq_prefixSum [Fintype κ] [DecidableEq κ] (ν : Nat.Partition N) (D : Matrix κ κ ℂ) :
    spikeSum ν D = prefixSum ν D := by
  set f : ℕ → ℂ := fun m => (((N - m).factorial / N.factorial : ℂ)) *
    ∑ L : Fin m → κ, ∑ α : Nat.Partition m, blockCoeff ν α * normImmanant α (D.submatrix L L)
    with hf
  have hU : ∀ U : Finset (Fin N),
      ∑ c ∈ univ.filter (fun c : Fin N → Option κ => usedSet c = U),
        ((noneCount c).factorial / N.factorial : ℂ) * normImmanant ν (spikeMat D c) =
        f U.card := by
    intro U
    have h1 : ∀ c ∈ univ.filter (fun c : Fin N → Option κ => usedSet c = U),
        ((noneCount c).factorial / N.factorial : ℂ) * normImmanant ν (spikeMat D c) =
          ((N - U.card).factorial / N.factorial : ℂ) * ∑ α : Nat.Partition U.card,
            blockCoeff ν α *
              normImmanant α ((optExt D).submatrix (c ∘ setEmb U) (c ∘ setEmb U)) := by
      intro c hc
      have hc' := (Finset.mem_filter.1 hc).2
      rw [noneCount_eq_of_usedSet c hc', spikeMat, hc', normImmanant_blockDiag_one,
        Matrix.submatrix_submatrix]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have h2 : univ.filter (fun c : Fin N → Option κ => usedSet c = U) =
        univ.filter (fun c : Fin N → Option κ => ∀ i, c i = none ↔ i ∉ U) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, usedSet_eq_iff]
    rw [h2, sum_fiber_setEmb U none (fun L => ∑ α : Nat.Partition U.card,
      blockCoeff ν α * normImmanant α ((optExt D).submatrix L L)), sum_ne_none_eq]
    rfl
  rw [spikeSum, ← Finset.sum_fiberwise univ usedSet, Finset.sum_congr rfl fun U _ => hU U,
    ← Finset.powerset_univ, Finset.sum_powerset_apply_card f, Finset.card_univ,
    Fintype.card_fin, prefixSum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [hf, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have h := Nat.choose_mul_factorial_mul_factorial hmN
  have hN : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
  have hm' : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hc : ((N.choose m : ℕ) : ℂ) * m.factorial * (N - m).factorial = N.factorial := by
    exact_mod_cast h
  field_simp
  linear_combination hc

end SpikeSum

/-! ### From `I_p(1 + Wᴴ W)` to the prefix sum -/

section Top

open scoped ComplexOrder Matrix

theorem normImmanant_submatrix_perm {m : ℕ} (α : Nat.Partition m) (A : Matrix (Fin m) (Fin m) ℂ)
    (τ : Perm (Fin m)) : normImmanant α (A.submatrix τ τ) = normImmanant α A := by
  unfold normImmanant
  congr 1
  refine Fintype.sum_equiv (MulAut.conj τ).toEquiv _ _ fun σ => ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply,
    Matrix.submatrix_apply, spechtChar_conj]
  congr 1
  rw [← Equiv.prod_comp τ (fun i => A i ((τ * σ * τ⁻¹) i))]
  simp [Perm.mul_apply]

/-- The trace of `σ` on `(Wᴴ W)^{⊗ m}` equals its trace on `(W Wᴴ)^{⊗ m}`. -/
theorem sum_prod_conjTranspose_mul_self {k n m : ℕ} (W : Matrix (Fin k) (Fin n) ℂ)
    (σ : Perm (Fin m)) :
    ∑ g : Fin m → Fin n, ∏ j, (Wᴴ * W) (g j) (g (σ j)) =
      ∑ L : Fin m → Fin k, ∏ j, (W * Wᴴ) (L j) (L (σ j)) := by
  calc ∑ g : Fin m → Fin n, ∏ j, (Wᴴ * W) (g j) (g (σ j))
      = ∑ g : Fin m → Fin n, ∑ L : Fin m → Fin k,
          ∏ j, star (W (L j) (g j)) * W (L j) (g (σ j)) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        exact Fintype.prod_sum (fun j l => star (W l (g j)) * W l (g (σ j)))
    _ = ∑ L : Fin m → Fin k, ∑ g : Fin m → Fin n,
          ∏ j, star (W (L j) (g j)) * W (L (σ⁻¹ j)) (g j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        congr 1
        rw [← Equiv.prod_comp σ⁻¹ (fun j => W (L j) (g (σ j)))]
        simp
    _ = ∑ L : Fin m → Fin k, ∏ j, (W * Wᴴ) (L (σ⁻¹ j)) (L j) := by
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [← Fintype.prod_sum (fun j a => star (W (L j) a) * W (L (σ⁻¹ j)) a)]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    _ = ∑ L : Fin m → Fin k, ∏ j, (W * Wᴴ) (L j) (L (σ j)) := by
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [← Equiv.prod_comp σ (fun j => (W * Wᴴ) (L (σ⁻¹ j)) (L j))]
        simp

theorem sum_normImmanant_conjTranspose_mul_self {k n m : ℕ} (α : Nat.Partition m)
    (W : Matrix (Fin k) (Fin n) ℂ) :
    ∑ g : Fin m → Fin n, normImmanant α ((Wᴴ * W).submatrix g g) =
      ∑ L : Fin m → Fin k, normImmanant α ((W * Wᴴ).submatrix L L) := by
  simp only [normImmanant, ← Finset.mul_sum, Matrix.submatrix_apply]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (γ := Fin m → Fin k)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_prod_conjTranspose_mul_self]

variable {n : ℕ}

theorem blockCoeff_nonneg (ν : Nat.Partition n) {m : ℕ} (α : Nat.Partition m) :
    0 ≤ blockCoeff ν α := by
  unfold blockCoeff
  split_ifs with h
  · exact Finset.sum_nonneg fun β _ =>
      mul_nonneg (lrCoeff_nonneg h ν α β) (nonneg_div_spechtChar_one α β ν)
  · exact le_rfl

/-- `J_m(g) = ∑_{α ⊢ m} c_α I_α(Q[g, g])`. -/
@[expose] noncomputable def blockSum (ν : Nat.Partition n) (Q : Matrix (Fin n) (Fin n) ℂ) (m : ℕ)
    (g : Fin m → Fin n) : ℂ :=
  ∑ α : Nat.Partition m, blockCoeff ν α * normImmanant α (Q.submatrix g g)

theorem blockSum_nonneg (ν : Nat.Partition n) {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef)
    (m : ℕ) (g : Fin m → Fin n) : 0 ≤ blockSum ν Q m g :=
  Finset.sum_nonneg fun α _ =>
    mul_nonneg (blockCoeff_nonneg ν α) (normImmanant_nonneg α (hQ.submatrix g))

theorem blockSum_comp_perm (ν : Nat.Partition n) (Q : Matrix (Fin n) (Fin n) ℂ) {m : ℕ}
    (g : Fin m → Fin n) (τ : Perm (Fin m)) : blockSum ν Q m (g ∘ τ) = blockSum ν Q m g := by
  unfold blockSum
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Matrix.submatrix_submatrix, normImmanant_submatrix_perm]

theorem blockSum_of_map_eq (ν : Nat.Partition n) (Q : Matrix (Fin n) (Fin n) ℂ)
    (U : Finset (Fin n)) (g : Fin U.card ↪ Fin n) (hg : univ.map g = U) :
    blockSum ν Q U.card g = blockSum ν Q U.card (setEmb U) := by
  have hmem : ∀ i, g i ∈ U := fun i => by
    have h := Finset.mem_map_of_mem g (Finset.mem_univ i)
    rwa [hg] at h
  let τf : Fin U.card → Fin U.card := fun i => (U.orderIsoOfFin rfl).symm ⟨g i, hmem i⟩
  have hτ : Function.Injective τf := fun i j h => by
    have h' := congrArg (setEmb U) h
    simp only [τf, setEmb_orderIsoOfFin_symm] at h'
    exact g.injective h'
  let τ : Perm (Fin U.card) := Equiv.ofBijective τf (Finite.injective_iff_bijective.1 hτ)
  have hgτ : (g : Fin U.card → Fin n) = setEmb U ∘ τ := by
    funext i
    simp only [Function.comp_apply, τ, Equiv.ofBijective_apply, τf, setEmb_orderIsoOfFin_symm]
  rw [hgτ, blockSum_comp_perm]

theorem normImmanant_one_add_eq_sum_blockSum (ν : Nat.Partition n)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    normImmanant ν (1 + Q) = ∑ m ∈ range (n + 1), ((m.factorial : ℂ))⁻¹ *
      ∑ g : Fin m ↪ Fin n, blockSum ν Q m g := by
  have hfib : ∀ m : ℕ, ∑ g : Fin m ↪ Fin n, blockSum ν Q m g =
      ∑ U : Finset (Fin n), ∑ g ∈ univ.filter (fun g : Fin m ↪ Fin n => univ.map g = U),
        blockSum ν Q m g := fun m => (Finset.sum_fiberwise univ _ _).symm
  simp_rw [hfib, Finset.mul_sum]
  rw [Finset.sum_comm, normImmanant_one_add]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [normImmanant_blockDiag_one]
  have hU : U.card < n + 1 := Nat.lt_succ_of_le (card_le_of_finset_fin U)
  rw [Finset.sum_eq_single_of_mem U.card (Finset.mem_range.2 hU)]
  · rw [← Finset.mul_sum,
      Finset.sum_congr rfl fun g hg => blockSum_of_map_eq ν Q U g (Finset.mem_filter.1 hg).2,
      Finset.sum_const, card_embedding_map_eq rfl, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]
    rfl
  · intro m _ hm
    refine Finset.sum_eq_zero fun g hg => ?_
    exfalso
    have h := congrArg Finset.card (Finset.mem_filter.1 hg).2
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h
    exact hm h

theorem natCast_inv_nonneg (m : ℕ) : (0 : ℂ) ≤ ((m : ℂ))⁻¹ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  exact Complex.zero_le_real.2 (inv_nonneg.2 (Nat.cast_nonneg m))

theorem sum_embedding_le_sum {m : ℕ} (f : (Fin m → Fin n) → ℂ) (hf : ∀ g, 0 ≤ f g) :
    ∑ g : Fin m ↪ Fin n, f g ≤ ∑ g : Fin m → Fin n, f g := by
  let e : (Fin m ↪ Fin n) ↪ (Fin m → Fin n) := ⟨fun g => g, DFunLike.coe_injective⟩
  calc ∑ g : Fin m ↪ Fin n, f g = ∑ g ∈ (univ : Finset (Fin m ↪ Fin n)).map e, f g :=
        (Finset.sum_map univ e f).symm
    _ ≤ ∑ g : Fin m → Fin n, f g :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ => hf g

theorem sum_blockSum_conjTranspose_mul_self {k : ℕ} (p : Nat.Partition n)
    (W : Matrix (Fin k) (Fin n) ℂ) (m : ℕ) :
    ∑ g : Fin m → Fin n, blockSum p (Wᴴ * W) m g = ∑ L : Fin m → Fin k, ∑ α : Nat.Partition m,
      blockCoeff p α * normImmanant α ((W * Wᴴ).submatrix L L) := by
  unfold blockSum
  rw [Finset.sum_comm, Finset.sum_comm (γ := Fin m → Fin k)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_normImmanant_conjTranspose_mul_self]

/-- **Dropping injectivity**: `I_p(1 + Wᴴ W)` is bounded by the prefix sum of `W Wᴴ`. -/
theorem normImmanant_one_add_le_prefixSum {k : ℕ} (p : Nat.Partition n)
    (W : Matrix (Fin k) (Fin n) ℂ) :
    normImmanant p (1 + Wᴴ * W) ≤ prefixSum p (W * Wᴴ) := by
  have hQ : (Wᴴ * W).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self W
  rw [normImmanant_one_add_eq_sum_blockSum]
  unfold prefixSum
  refine Finset.sum_le_sum fun m _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (natCast_inv_nonneg _)
  rw [← sum_blockSum_conjTranspose_mul_self]
  exact sum_embedding_le_sum _ fun g => blockSum_nonneg p hQ m g

end Top

/-! ### Entries of `spikeMat` -/

section Entries

variable {κ : Type*} [DecidableEq κ] {N : ℕ}

theorem spikeMat_some_some (D : Matrix κ κ ℂ) (c : Fin N → Option κ) {i j : Fin N} {a b : κ}
    (hi : c i = some a) (hj : c j = some b) : spikeMat D c i j = D a b := by
  have hi' : i ∈ usedSet c := by simp [usedSet, hi]
  have hj' : j ∈ usedSet c := by simp [usedSet, hj]
  simp only [spikeMat, blockDiag, Matrix.of_apply, hi', hj', ite_true, Matrix.submatrix_apply,
    hi, hj, optExt_some_some]

theorem spikeMat_none_left (D : Matrix κ κ ℂ) (c : Fin N → Option κ) {i : Fin N} (j : Fin N)
    (hi : c i = none) : spikeMat D c i j = (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
  have hi' : i ∉ usedSet c := by simp [usedSet, hi]
  simp only [spikeMat, blockDiag, Matrix.of_apply, hi', ite_false]
  split_ifs with hj
  · have hij : i ≠ j := by
      rintro rfl
      exact hi' hj
    exact (Matrix.one_apply_ne hij).symm
  · rfl

theorem spikeMat_none_right (D : Matrix κ κ ℂ) (c : Fin N → Option κ) (i : Fin N) {j : Fin N}
    (hj : c j = none) : spikeMat D c i j = (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
  have hj' : j ∉ usedSet c := by simp [usedSet, hj]
  simp only [spikeMat, blockDiag, Matrix.of_apply, hj', ite_false]
  split_ifs with hi
  · have hij : i ≠ j := by
      rintro rfl
      exact hj' hi
    exact (Matrix.one_apply_ne hij).symm
  · rfl

end Entries

/-! ### Peeling off the last colour -/

section Recursion

variable {N k : ℕ}

/-- The coefficient `c^ν_{α,(N-m)} f^α / f^ν` of the horizontal strip removal `ν → α`. -/
@[expose] noncomputable def stripCoeff (ν : Nat.Partition N) {m : ℕ} (α : Nat.Partition m) : ℂ :=
  if h : m ≤ N then lrCoeff h ν α (Nat.Partition.indiscrete (N - m)) *
    (spechtChar α 1 / spechtChar ν 1) else 0

/-- Forgetting the last colour. -/
@[expose] def dropLast : Option (Fin (k + 1)) → Option (Fin k)
  | none => none
  | some a => if h : a = Fin.last k then none else some (a.castPred h)

theorem dropLast_map_castSucc (o : Option (Fin k)) : dropLast (o.map Fin.castSucc) = o := by
  cases o with
  | none => rfl
  | some a => simp [dropLast, Fin.castSucc_ne_last]

theorem map_castSucc_dropLast {o : Option (Fin (k + 1))} (h : o ≠ some (Fin.last k)) :
    (dropLast o).map Fin.castSucc = o := by
  cases o with
  | none => rfl
  | some a =>
    have ha : a ≠ Fin.last k := fun e => h (by rw [e])
    simp [dropLast, ha]

theorem dropLast_eq_none_iff {o : Option (Fin (k + 1))} (h : o ≠ some (Fin.last k)) :
    dropLast o = none ↔ o = none := by
  cases o with
  | none => simp [dropLast]
  | some a =>
    have ha : a ≠ Fin.last k := fun e => h (by rw [e])
    simp [dropLast, ha]

theorem sum_ne_some_last_eq {m : ℕ} {M : Type*} [AddCommMonoid M]
    (Φ : (Fin m → Option (Fin (k + 1))) → M) :
    ∑ L ∈ univ.filter (fun L : Fin m → Option (Fin (k + 1)) => ∀ j, L j ≠ some (Fin.last k)),
      Φ L = ∑ L : Fin m → Option (Fin k), Φ (fun j => (L j).map Fin.castSucc) := by
  have hinj : Function.Injective
      (fun (L : Fin m → Option (Fin k)) (j : Fin m) => (L j).map Fin.castSucc) :=
    fun L L' h => funext fun j => Option.map_injective (Fin.castSucc_injective k) (congrFun h j)
  rw [show (∑ L : Fin m → Option (Fin k), Φ (fun j => (L j).map Fin.castSucc)) =
    ∑ L ∈ univ.map ⟨_, hinj⟩, Φ L from (Finset.sum_map univ ⟨_, hinj⟩ Φ).symm]
  congr 1
  ext L
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · intro hL
    exact ⟨fun j => dropLast (L j), funext fun j => map_castSucc_dropLast (hL j)⟩
  · rintro ⟨L', rfl⟩ j h
    cases hL : L' j with
    | none => simp [hL] at h
    | some a =>
      simp only [hL, Option.map_some, Option.some.injEq] at h
      exact Fin.castSucc_ne_last a h

/-- The positions not carrying the last colour. -/
@[expose] def restSet (c : Fin N → Option (Fin (k + 1))) : Finset (Fin N) :=
  univ.filter fun i => c i ≠ some (Fin.last k)

theorem restSet_eq_iff (c : Fin N → Option (Fin (k + 1))) (S : Finset (Fin N)) :
    restSet c = S ↔ ∀ i, c i = some (Fin.last k) ↔ i ∉ S := by
  constructor
  · rintro rfl i
    simp [restSet]
  · intro h
    ext i
    simp only [restSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← not_iff_not, not_not, h i]

variable (ρ : Fin (k + 1) → ℂ)

theorem spikeMat_blockDiag (c : Fin N → Option (Fin (k + 1))) :
    blockDiag (restSet c) (spikeMat (Matrix.diagonal ρ) c) (spikeMat (Matrix.diagonal ρ) c) =
      spikeMat (Matrix.diagonal ρ) c := by
  have key : ∀ i j, c i ≠ some (Fin.last k) → c j = some (Fin.last k) →
      spikeMat (Matrix.diagonal ρ) c i j = 0 ∧ spikeMat (Matrix.diagonal ρ) c j i = 0 := by
    intro i j hi hj
    have hij : i ≠ j := by
      rintro rfl
      exact hi hj
    cases hci : c i with
    | none =>
      rw [spikeMat_none_left _ _ _ hci, spikeMat_none_right _ _ _ hci]
      exact ⟨Matrix.one_apply_ne hij, Matrix.one_apply_ne hij.symm⟩
    | some a =>
      have ha : a ≠ Fin.last k := fun e => hi (by rw [hci, e])
      rw [spikeMat_some_some _ _ hci hj, spikeMat_some_some _ _ hj hci]
      exact ⟨Matrix.diagonal_apply_ne _ ha, Matrix.diagonal_apply_ne _ (Ne.symm ha)⟩
  ext i j
  simp only [blockDiag, Matrix.of_apply, restSet, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hi hj hj
  · rfl
  · exact (key i j hi (not_not.1 hj)).1.symm
  · exact (key j i hj (not_not.1 hi)).2.symm
  · rfl

theorem spikeMat_complEmb (c : Fin N → Option (Fin (k + 1))) :
    (spikeMat (Matrix.diagonal ρ) c).submatrix (complEmb (restSet c)) (complEmb (restSet c)) =
      Matrix.of fun _ _ => ρ (Fin.last k) := by
  have hc : ∀ j, c (complEmb (restSet c) j) = some (Fin.last k) := fun j => by
    have h := complEmb_notMem (restSet c) j
    simpa [restSet] using h
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  rw [spikeMat_some_some _ _ (hc i) (hc j), Matrix.diagonal_apply_eq]

theorem spikeMat_setEmb (c : Fin N → Option (Fin (k + 1))) :
    (spikeMat (Matrix.diagonal ρ) c).submatrix (setEmb (restSet c)) (setEmb (restSet c)) =
      spikeMat (Matrix.diagonal (ρ ∘ Fin.castSucc)) (dropLast ∘ c ∘ setEmb (restSet c)) := by
  set S := restSet c
  have hc : ∀ j, c (setEmb S j) ≠ some (Fin.last k) := fun j => by
    have h := setEmb_mem S j
    simpa [S, restSet] using h
  ext i j
  simp only [Matrix.submatrix_apply]
  cases hci : c (setEmb S i) with
  | none =>
    have h' : (dropLast ∘ c ∘ setEmb S) i = none := by simp [hci, dropLast]
    rw [spikeMat_none_left _ _ _ hci, spikeMat_none_left _ _ _ h']
    simp only [Matrix.one_apply, (setEmb S).injective.eq_iff]
  | some a =>
    have ha : a ≠ Fin.last k := fun e => hc i (by rw [hci, e])
    have h' : (dropLast ∘ c ∘ setEmb S) i = some (a.castPred ha) := by
      simp [hci, dropLast, ha]
    cases hcj : c (setEmb S j) with
    | none =>
      have h'' : (dropLast ∘ c ∘ setEmb S) j = none := by simp [hcj, dropLast]
      rw [spikeMat_none_right _ _ _ hcj, spikeMat_none_right _ _ _ h'']
      simp only [Matrix.one_apply, (setEmb S).injective.eq_iff]
    | some b =>
      have hb : b ≠ Fin.last k := fun e => hc j (by rw [hcj, e])
      have h'' : (dropLast ∘ c ∘ setEmb S) j = some (b.castPred hb) := by
        simp [hcj, dropLast, hb]
      rw [spikeMat_some_some _ _ hci hcj, spikeMat_some_some _ _ h' h'']
      simp only [Matrix.diagonal_apply, Fin.castPred_inj, Function.comp_apply,
        Fin.castSucc_castPred]

theorem noneCount_dropLast (c : Fin N → Option (Fin (k + 1))) :
    noneCount (dropLast ∘ c ∘ setEmb (restSet c)) = noneCount c := by
  set S := restSet c
  have hc : ∀ j, c (setEmb S j) ≠ some (Fin.last k) := fun j => by
    have h := setEmb_mem S j
    simpa [S, restSet] using h
  unfold noneCount
  have e : (univ.filter fun i => c i = none) =
      (univ.filter fun j => (dropLast ∘ c ∘ setEmb S) j = none).map (setEmb S).toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, Function.comp_apply]
    constructor
    · intro hi
      have hiS : i ∈ S := by simp [S, restSet, hi]
      refine ⟨(S.orderIsoOfFin rfl).symm ⟨i, hiS⟩, ?_, setEmb_orderIsoOfFin_symm S i hiS⟩
      rw [dropLast_eq_none_iff (hc _), setEmb_orderIsoOfFin_symm S i hiS, hi]
    · rintro ⟨j, hj, rfl⟩
      exact (dropLast_eq_none_iff (hc j)).1 hj
  rw [e, Finset.card_map]


theorem sum_spechtChar_eq_ite (r : ℕ) (β : Nat.Partition r) :
    ∑ τ : Perm (Fin r), spechtChar β τ =
      if β = Nat.Partition.indiscrete r then (r.factorial : ℂ) else 0 := by
  have h := sum_spechtChar_mul_spechtChar_inv β (Nat.Partition.indiscrete r)
  simp only [spechtChar_indiscrete, mul_one] at h
  exact h

theorem normImmanant_const (r : ℕ) (β : Nat.Partition r) (t : ℂ) :
    normImmanant β (Matrix.of fun _ _ => t) =
      (spechtChar β 1)⁻¹ * (t ^ r * ∑ τ : Perm (Fin r), spechtChar β τ) := by
  unfold normImmanant
  simp only [Matrix.of_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_mul, mul_comm (∑ τ : Perm (Fin r), spechtChar β τ)]

omit ρ in
theorem sum_lrCoeff_mul_const (ν : Nat.Partition N) {m : ℕ} (hm : m ≤ N) (α : Nat.Partition m)
    (X t : ℂ) :
    ∑ β : Nat.Partition (N - m), lrCoeff hm ν α β *
        (spechtChar α 1 * spechtChar β 1 / spechtChar ν 1) *
        (X * normImmanant β (Matrix.of fun _ _ => t)) =
      stripCoeff ν α * X * (t ^ (N - m) * ((N - m).factorial : ℂ)) := by
  simp only [normImmanant_const, sum_spechtChar_eq_ite]
  rw [Finset.sum_eq_single (Nat.Partition.indiscrete (N - m))]
  · simp only [ite_true, stripCoeff, hm, ↓reduceDIte]
    have hβ := spechtChar_one_ne_zero' (Nat.Partition.indiscrete (N - m))
    have hν := spechtChar_one_ne_zero' ν
    field_simp
  · intro β _ hβ
    simp [hβ]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Peeling off the last colour**: the spike sum at `diag(ρ)` with `k + 1` colours is a
combination, with nonnegative coefficients, of the spike sums at `diag(ρ ∘ castSucc)` with `k`
colours of the diagrams obtained by removing a horizontal strip. -/
theorem spikeSum_diagonal_succ (ν : Nat.Partition N) :
    spikeSum ν (Matrix.diagonal ρ) = ∑ m ∈ range (N + 1), ρ (Fin.last k) ^ (N - m) *
      ∑ α : Nat.Partition m, stripCoeff ν α * spikeSum α (Matrix.diagonal (ρ ∘ Fin.castSucc)) := by
  set t := ρ (Fin.last k) with ht
  set D := Matrix.diagonal (ρ ∘ Fin.castSucc) with hD
  set Φ : (S : Finset (Fin N)) → (Fin S.card → Option (Fin (k + 1))) → ℂ := fun S L =>
    ((noneCount (dropLast ∘ L)).factorial / N.factorial : ℂ) *
      ((t ^ (N - S.card) * ((N - S.card).factorial : ℂ)) *
        ∑ α : Nat.Partition S.card, stripCoeff ν α * normImmanant α (spikeMat D (dropLast ∘ L)))
    with hΦ
  have hc : ∀ c : Fin N → Option (Fin (k + 1)),
      ((noneCount c).factorial / N.factorial : ℂ) *
        normImmanant ν (spikeMat (Matrix.diagonal ρ) c) =
        Φ (restSet c) (c ∘ setEmb (restSet c)) := by
    intro c
    simp only [hΦ]
    rw [noneCount_dropLast]
    congr 1
    rw [← spikeMat_blockDiag ρ c, normImmanant_blockDiag, spikeMat_complEmb, spikeMat_setEmb,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [sum_lrCoeff_mul_const]
    ring
  have hS : ∀ S : Finset (Fin N),
      ∑ c ∈ univ.filter (fun c : Fin N → Option (Fin (k + 1)) => restSet c = S),
        ((noneCount c).factorial / N.factorial : ℂ) *
          normImmanant ν (spikeMat (Matrix.diagonal ρ) c) =
        ∑ L : Fin S.card → Option (Fin k), ((noneCount L).factorial / N.factorial : ℂ) *
          ((t ^ (N - S.card) * ((N - S.card).factorial : ℂ)) *
            ∑ α : Nat.Partition S.card, stripCoeff ν α * normImmanant α (spikeMat D L)) := by
    intro S
    have h1 : ∀ c ∈ univ.filter (fun c : Fin N → Option (Fin (k + 1)) => restSet c = S),
        ((noneCount c).factorial / N.factorial : ℂ) *
          normImmanant ν (spikeMat (Matrix.diagonal ρ) c) = Φ S (c ∘ setEmb S) := by
      intro c hc'
      have h := (Finset.mem_filter.1 hc').2
      subst h
      exact hc c
    rw [Finset.sum_congr rfl h1]
    have h2 : univ.filter (fun c : Fin N → Option (Fin (k + 1)) => restSet c = S) =
        univ.filter (fun c : Fin N → Option (Fin (k + 1)) =>
          ∀ i, c i = some (Fin.last k) ↔ i ∉ S) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, restSet_eq_iff]
    rw [h2, sum_fiber_setEmb S (some (Fin.last k)) (Φ S), sum_ne_some_last_eq]
    refine Finset.sum_congr rfl fun L _ => ?_
    have hL : (dropLast ∘ fun j => (L j).map Fin.castSucc) = L :=
      funext fun j => dropLast_map_castSucc (L j)
    simp only [hΦ, hL]
  rw [spikeSum, ← Finset.sum_fiberwise univ restSet, Finset.sum_congr rfl fun S _ => hS S,
    ← Finset.powerset_univ, Finset.sum_powerset_apply_card
      (fun m => ∑ L : Fin m → Option (Fin k), ((noneCount L).factorial / N.factorial : ℂ) *
        ((t ^ (N - m) * ((N - m).factorial : ℂ)) *
          ∑ α : Nat.Partition m, stripCoeff ν α * normImmanant α (spikeMat D L))),
    Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hN : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
  have hm' : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hch : ((N.choose m : ℕ) : ℂ) * m.factorial * (N - m).factorial = N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmN
  simp only [spikeSum, nsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun L _ => ?_
  field_simp
  linear_combination (t ^ (N - m) * stripCoeff ν α * (noneCount L).factorial *
    normImmanant α (spikeMat D L)) * hch

end Recursion

/-! ### The strip coefficients -/

section Strip

open scoped ComplexOrder

variable {N : ℕ}

theorem spechtChar_one_div_nonneg {m : ℕ} (α : Nat.Partition m) (ν : Nat.Partition N) :
    0 ≤ spechtChar α 1 / spechtChar ν 1 := by
  have h := nonneg_div_spechtChar_one α (Nat.Partition.indiscrete 0) ν
  rwa [spechtChar_indiscrete, mul_one] at h

theorem stripCoeff_nonneg (ν : Nat.Partition N) {m : ℕ} (α : Nat.Partition m) :
    0 ≤ stripCoeff ν α := by
  unfold stripCoeff
  split_ifs with h
  · exact mul_nonneg (lrCoeff_nonneg h ν α _) (spechtChar_one_div_nonneg α ν)
  · exact le_rfl

theorem stripCoeff_im (ν : Nat.Partition N) {m : ℕ} (α : Nat.Partition m) :
    (stripCoeff ν α).im = 0 :=
  ((Complex.nonneg_iff.1 (stripCoeff_nonneg ν α)).2).symm

theorem stripCoeff_re_nonneg (ν : Nat.Partition N) {m : ℕ} (α : Nat.Partition m) :
    0 ≤ (stripCoeff ν α).re :=
  (Complex.nonneg_iff.1 (stripCoeff_nonneg ν α)).1

theorem colLen_indiscrete_le (r : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)).colLen 0 ≤ 1 := by
  rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Multiset.length_sort]
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (Multiset.card_singleton r)

theorem le_rowLen_indiscrete (r : ℕ) :
    r ≤ (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)).rowLen 0 := by
  have h := le_colLen_mul_rowLen (Nat.Partition.indiscrete r)
  calc r ≤ _ := h
    _ ≤ 1 * (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)).rowLen 0 :=
        Nat.mul_le_mul_right _ (colLen_indiscrete_le r)
    _ = _ := one_mul _

/-- A nonzero strip coefficient forces `α ⊆` the bounding box of `ν` and a strip of length at most
`ν₁`. -/
theorem stripCoeff_ne_zero (ν : Nat.Partition N) {m : ℕ} (α : Nat.Partition m)
    (h : stripCoeff ν α ≠ 0) :
    m ≤ N ∧ (YoungDiagram.ofPartition α).rowLen 0 ≤ (YoungDiagram.ofPartition ν).rowLen 0 ∧
      (YoungDiagram.ofPartition α).colLen 0 ≤ (YoungDiagram.ofPartition ν).colLen 0 ∧
      N - m ≤ (YoungDiagram.ofPartition ν).rowLen 0 := by
  unfold stripCoeff at h
  split_ifs at h with hm
  · have hc : lrCoeff hm ν α (Nat.Partition.indiscrete (N - m)) ≠ 0 := fun h0 => h (by
      rw [h0, zero_mul])
    exact ⟨hm, rowLen_le_of_lrCoeff_ne_zero hm ν α _ hc, colLen_le_of_lrCoeff_ne_zero hm ν α _ hc,
      (le_rowLen_indiscrete _).trans (rowLen_le_of_lrCoeff_ne_zero' hm ν α _ hc)⟩
  · exact absurd rfl h

/-- The embedding of `Fin (N - m)` as the last block. -/
@[expose] def inrEmb {m : ℕ} (hm : m ≤ N) : Fin (N - m) ↪ Fin N :=
  ⟨fun j => blockEquiv hm (Sum.inr j), (blockEquiv hm).injective.comp Sum.inr_injective⟩

theorem inrEmb_apply {m : ℕ} (hm : m ≤ N) (j : Fin (N - m)) :
    inrEmb hm j = blockEquiv hm (Sum.inr j) := rfl

theorem blockPerm_one_left_eq_via {m : ℕ} (hm : m ≤ N) (τ : Perm (Fin (N - m))) :
    blockPerm hm 1 τ = τ.viaFintypeEmbedding (inrEmb hm) := by
  ext i
  obtain ⟨x, rfl⟩ := (blockEquiv hm).surjective i
  rcases x with x | j
  · rw [Perm.viaFintypeEmbedding_apply_notMem_range]
    · simp [blockPerm, Equiv.permCongr_apply]
    · rintro ⟨j, hj⟩
      rw [inrEmb_apply] at hj
      have := (blockEquiv hm).injective hj
      simp at this
  · have h := Perm.viaFintypeEmbedding_apply_image τ (inrEmb hm) j
    rw [inrEmb_apply, inrEmb_apply] at h
    rw [h]
    simp [blockPerm, Equiv.permCongr_apply]

theorem spechtChar_blockPerm_one_left {m : ℕ} (hm : m ≤ N) (ν : Nat.Partition N)
    (τ : Perm (Fin (N - m))) :
    spechtChar ν (blockPerm hm 1 τ) = spechtChar ν (embedPerm (Nat.sub_le N m) τ) := by
  rw [blockPerm_one_left_eq_via, spechtChar_viaFintypeEmbedding]

/-- The total strip coefficient is the average of `χ^ν / f^ν` over `S_{N-m}`. -/
theorem sum_stripCoeff {m : ℕ} (hm : m ≤ N) (ν : Nat.Partition N) :
    ∑ α : Nat.Partition m, stripCoeff ν α = (((N - m).factorial : ℂ))⁻¹ *
      ∑ τ : Perm (Fin (N - m)), spechtChar ν (embedPerm (Nat.sub_le N m) τ) / spechtChar ν 1 := by
  have hν := spechtChar_one_ne_zero' ν
  have hf : (((N - m).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have key : ∑ τ : Perm (Fin (N - m)), spechtChar ν (embedPerm (Nat.sub_le N m) τ) =
      ∑ α : Nat.Partition m, lrCoeff hm ν α (Nat.Partition.indiscrete (N - m)) *
        spechtChar α 1 * ((N - m).factorial : ℂ) := by
    simp_rw [← spechtChar_blockPerm_one_left hm, spechtChar_blockPerm_eq_sum hm ν 1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_spechtChar_eq_ite]
    rw [Finset.sum_eq_single (Nat.Partition.indiscrete (N - m))]
    · simp
    · intro β _ hβ
      simp [hβ]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [← Finset.sum_div, key, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [stripCoeff, hm, ↓reduceDIte]
  field_simp

end Strip

/-! ### The one-step bound from the Féray–Śniady estimate -/

section StepBound

variable {N : ℕ}

theorem permLength_le_card {r : ℕ} (τ : Perm (Fin r)) : permLength τ ≤ r := by
  unfold permLength
  rw [Fintype.card_fin]
  exact Nat.sub_le _ _

/-- Each character ratio on `S_r ≤ S_N` is at most `(8e)^r (A / N)^{|τ|}`. -/
theorem norm_spechtChar_embedPerm_div_le (ν : Nat.Partition N) {r : ℕ} (hrN : r ≤ N)
    (τ : Perm (Fin r)) {A : ℝ} (hA : 0 < A)
    (hmax : (max ((YoungDiagram.ofPartition ν).rowLen 0)
      ((YoungDiagram.ofPartition ν).colLen 0) : ℝ) ≤ A)
    (hAN : 2 * A ≤ N) (hr : (r : ℝ) ≤ A) :
    ‖spechtChar ν (embedPerm hrN τ) / spechtChar ν 1‖ ≤
      (8 * Real.exp 1) ^ r * (A / N) ^ permLength τ := by
  have hN : (0 : ℝ) < N := by linarith
  rcases Nat.eq_zero_or_pos r with hr0 | hr1
  · subst hr0
    have hτ : τ = 1 := Subsingleton.elim _ _
    subst hτ
    rw [embedPerm_one, div_self (spechtChar_one_ne_zero' ν), permLength_one]
    simp
  · have hFS := spechtChar_div_dim_le ν hr1 hrN τ hmax hr (by linarith)
    refine hFS.trans ?_
    have hD : (0 : ℝ) < N.descFactorial r := Nat.cast_pos.2 (Nat.descFactorial_pos.2 hrN)
    have h2r : 2 * r ≤ N := by
      have : (2 * r : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have hdesc : (N : ℝ) ^ r ≤ 2 ^ r * (N.descFactorial r : ℝ) := by
      have h := half_pow_le_descFactorial h2r
      rw [div_pow] at h
      have h2 : (0 : ℝ) < 2 ^ r := by positivity
      rw [div_le_iff₀ h2] at h
      linarith
    have hexp : Real.exp (((r : ℝ) * ((r : ℝ) - 1)) / (2 * A)) ≤ Real.exp 1 ^ r := by
      rw [← Real.exp_nat_mul, mul_one]
      apply Real.exp_le_exp.2
      rw [div_le_iff₀ (by linarith)]
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have h4 : (4 : ℝ) ^ (r - 1) ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1)
    have hl := permLength_le_card τ
    have hsplit : A ^ permLength τ * (N : ℝ) ^ (r - permLength τ) =
        (N : ℝ) ^ r * (A / N) ^ permLength τ := by
      have hNr : (N : ℝ) ^ r = (N : ℝ) ^ (r - permLength τ) * (N : ℝ) ^ permLength τ := by
        rw [← pow_add, Nat.sub_add_cancel hl]
      rw [hNr, div_pow]
      field_simp
    have hAN' : (0 : ℝ) ≤ (A / N) ^ permLength τ := by positivity
    calc (4 : ℝ) ^ (r - 1) * Real.exp (((r : ℝ) * ((r : ℝ) - 1)) / (2 * A)) *
          A ^ permLength τ * (N : ℝ) ^ (r - permLength τ) / (N.descFactorial r : ℝ)
        = (4 : ℝ) ^ (r - 1) * Real.exp (((r : ℝ) * ((r : ℝ) - 1)) / (2 * A)) *
          (A / N) ^ permLength τ * ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) := by
          rw [mul_assoc _ (A ^ permLength τ), hsplit]
          ring
      _ ≤ (4 : ℝ) ^ r * Real.exp 1 ^ r * (A / N) ^ permLength τ * 2 ^ r := by
          gcongr
          rw [div_le_iff₀ hD]
          exact hdesc
      _ = (8 * Real.exp 1) ^ r * (A / N) ^ permLength τ := by
          rw [mul_pow, show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
          ring

/-- **One-step bound**: the total strip coefficient of a strip of length `r ≤ A` is at most
`(8e(1 + B))^r / r!`. -/
theorem norm_sum_stripCoeff_le (ν : Nat.Partition N) {m : ℕ} (hm : m ≤ N) {A B : ℝ}
    (hA : 0 < A)
    (hmax : (max ((YoungDiagram.ofPartition ν).rowLen 0)
      ((YoungDiagram.ofPartition ν).colLen 0) : ℝ) ≤ A)
    (hAN : 2 * A ≤ N) (hAB : A ^ 2 ≤ B * N) (hr : ((N - m : ℕ) : ℝ) ≤ A) :
    ‖∑ α : Nat.Partition m, stripCoeff ν α‖ ≤
      (8 * Real.exp 1 * (1 + B)) ^ (N - m) / ((N - m).factorial : ℝ) := by
  have hN : (0 : ℝ) < N := by linarith
  have hf : (0 : ℝ) < ((N - m).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  rw [sum_stripCoeff hm, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hf,
    mul_div_cancel₀ _ hf.ne']
  calc ‖∑ τ : Perm (Fin (N - m)), spechtChar ν (embedPerm (Nat.sub_le N m) τ) / spechtChar ν 1‖
      ≤ ∑ τ : Perm (Fin (N - m)), ‖spechtChar ν (embedPerm (Nat.sub_le N m) τ) / spechtChar ν 1‖ :=
        norm_sum_le _ _
    _ ≤ ∑ τ : Perm (Fin (N - m)), (8 * Real.exp 1) ^ (N - m) * (A / N) ^ permLength τ :=
        Finset.sum_le_sum fun τ _ =>
          norm_spechtChar_embedPerm_div_le ν (Nat.sub_le N m) τ hA hmax hAN hr
    _ = (8 * Real.exp 1) ^ (N - m) * ∏ j ∈ Finset.range (N - m), (1 + (j : ℝ) * (A / N)) := by
        rw [← Finset.mul_sum, sum_pow_permLength]
    _ ≤ (8 * Real.exp 1) ^ (N - m) * ∏ j ∈ Finset.range (N - m), (1 + B) := by
        gcongr with j hj
        have hj' : (j : ℝ) ≤ A := by
          have : (j : ℝ) < ((N - m : ℕ) : ℝ) := by exact_mod_cast Finset.mem_range.1 hj
          linarith
        have : (j : ℝ) * (A / N) ≤ A * (A / N) :=
          mul_le_mul_of_nonneg_right hj' (by positivity)
        have h2 : A * (A / N) ≤ B := by
          rw [← mul_div_assoc, div_le_iff₀ hN, ← sq]
          exact hAB
        linarith
    _ = (8 * Real.exp 1 * (1 + B)) ^ (N - m) := by
        rw [Finset.prod_const, Finset.card_range, ← mul_pow]

end StepBound

/-! ### Backward induction over the colours -/

section Induction

theorem spikeSum_fin_zero {N : ℕ} (ν : Nat.Partition N) (D : Matrix (Fin 0) (Fin 0) ℂ) :
    spikeSum ν D = 1 := by
  have hc : ∀ c : Fin N → Option (Fin 0), c = fun _ => none := fun c => funext fun i => by
    cases h : c i with
    | none => rfl
    | some a => exact a.elim0
  rw [spikeSum, Finset.sum_eq_single (fun _ => none) (fun c _ hc' => absurd (hc c) hc')
    (fun h => absurd (Finset.mem_univ _) h)]
  have h1 : noneCount (fun _ : Fin N => (none : Option (Fin 0))) = N := by
    simp [noneCount]
  have h2 : spikeMat D (fun _ : Fin N => (none : Option (Fin 0))) = 1 := by
    ext i j
    exact spikeMat_none_left D _ j rfl
  rw [h1, h2, normImmanant_one, div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)), one_mul]

theorem re_stripCoeff_mul {N' : ℕ} (ν : Nat.Partition N') {m : ℕ} (α : Nat.Partition m) (z : ℂ) :
    (stripCoeff ν α * z).re = (stripCoeff ν α).re * z.re := by
  rw [Complex.mul_re, stripCoeff_im, zero_mul, sub_zero]

/-- **Backward induction over the colours**: if every diagram met along the way has its first row
and column at most `A`, at least `L ≥ 2A` cells, and `A² ≤ B L`, then the spike sum with
nonnegative weights `ρ` is at most `exp(8e(1 + B) ∑ ρ)`. -/
theorem spikeSum_re_le {A B : ℝ} {R R' L : ℕ} (hA : 0 < A) (hB : 0 ≤ B) (hRA : (R : ℝ) ≤ A)
    (hR'A : (R' : ℝ) ≤ A) (hAL : 2 * A ≤ L) (hABL : A ^ 2 ≤ B * L) :
    ∀ (k N : ℕ) (ν : Nat.Partition N) (ρ : Fin k → ℝ), (∀ i, 0 ≤ ρ i) →
      (YoungDiagram.ofPartition ν).rowLen 0 ≤ R → (YoungDiagram.ofPartition ν).colLen 0 ≤ R' →
      L + k * R ≤ N →
      (spikeSum ν (Matrix.diagonal fun i => (ρ i : ℂ))).re ≤
        Real.exp (8 * Real.exp 1 * (1 + B) * ∑ i, ρ i) := by
  intro k
  induction k with
  | zero =>
    intro N ν ρ _ _ _ _
    rw [spikeSum_fin_zero]
    simp
  | succ k ih =>
    intro N ν ρ hρ hR hR' hN
    set C := 8 * Real.exp 1 * (1 + B) with hC
    set t := ρ (Fin.last k) with ht
    set E := Real.exp (C * ∑ i : Fin k, ρ (Fin.castSucc i)) with hE
    have hC0 : 0 ≤ C := by positivity
    have ht0 : 0 ≤ t := hρ _
    have hLN : (L : ℝ) ≤ N := by exact_mod_cast (Nat.le_add_right L _).trans hN
    have hmax : (max ((YoungDiagram.ofPartition ν).rowLen 0)
        ((YoungDiagram.ofPartition ν).colLen 0) : ℝ) ≤ A := by
      have h1 : ((YoungDiagram.ofPartition ν).rowLen 0 : ℝ) ≤ A :=
        (Nat.cast_le.2 hR).trans hRA
      have h2 : ((YoungDiagram.ofPartition ν).colLen 0 : ℝ) ≤ A :=
        (Nat.cast_le.2 hR').trans hR'A
      exact max_le h1 h2
    have hAN : 2 * A ≤ N := hAL.trans hLN
    have hAB : A ^ 2 ≤ B * N := hABL.trans (mul_le_mul_of_nonneg_left hLN hB)
    -- the bound for each strip length
    have hterm : ∀ m ∈ Finset.range (N + 1),
        ((ρ (Fin.last k) : ℂ) ^ (N - m) * ∑ α : Nat.Partition m, stripCoeff ν α *
          spikeSum α (Matrix.diagonal ((fun i => (ρ i : ℂ)) ∘ Fin.castSucc))).re ≤
          (C * t) ^ (N - m) / ((N - m).factorial : ℝ) * E := by
      intro m hm
      have hmN : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_sum]
      simp_rw [re_stripCoeff_mul]
      have hgood : ∀ α : Nat.Partition m,
          (stripCoeff ν α).re *
            (spikeSum α (Matrix.diagonal ((fun i => (ρ i : ℂ)) ∘ Fin.castSucc))).re ≤
            (stripCoeff ν α).re * E := by
        intro α
        by_cases h0 : stripCoeff ν α = 0
        · rw [h0, Complex.zero_re, zero_mul, zero_mul]
        · obtain ⟨-, h1, h2, h3⟩ := stripCoeff_ne_zero ν α h0
          refine mul_le_mul_of_nonneg_left ?_ (stripCoeff_re_nonneg ν α)
          exact ih m α (fun i => ρ (Fin.castSucc i)) (fun i => hρ _) (h1.trans hR)
            (h2.trans hR') (by rw [Nat.succ_mul] at hN; omega)
      calc t ^ (N - m) * ∑ α : Nat.Partition m, (stripCoeff ν α).re *
            (spikeSum α (Matrix.diagonal ((fun i => (ρ i : ℂ)) ∘ Fin.castSucc))).re
          ≤ t ^ (N - m) * ((∑ α : Nat.Partition m, stripCoeff ν α).re * E) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht0 _)
            rw [Complex.re_sum, Finset.sum_mul]
            exact Finset.sum_le_sum fun α _ => hgood α
        _ ≤ t ^ (N - m) * (C ^ (N - m) / ((N - m).factorial : ℝ) * E) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
              (pow_nonneg ht0 _)
            by_cases hr : N - m ≤ (YoungDiagram.ofPartition ν).rowLen 0
            · have hrA : ((N - m : ℕ) : ℝ) ≤ A :=
                (Nat.cast_le.2 (hr.trans hR)).trans hRA
              exact (Complex.re_le_norm _).trans
                (norm_sum_stripCoeff_le ν hmN hA hmax hAN hAB hrA)
            · have h0 : ∑ α : Nat.Partition m, stripCoeff ν α = 0 :=
                Finset.sum_eq_zero fun α _ => by
                  by_contra h0
                  exact hr (stripCoeff_ne_zero ν α h0).2.2.2
              rw [h0, Complex.zero_re]
              positivity
        _ = (C * t) ^ (N - m) / ((N - m).factorial : ℝ) * E := by
            rw [hC]
            simp only [mul_pow]
            ring
    rw [spikeSum_diagonal_succ (fun i => (ρ i : ℂ)) ν, Complex.re_sum]
    calc ∑ m ∈ Finset.range (N + 1), ((ρ (Fin.last k) : ℂ) ^ (N - m) *
          ∑ α : Nat.Partition m, stripCoeff ν α *
            spikeSum α (Matrix.diagonal ((fun i => (ρ i : ℂ)) ∘ Fin.castSucc))).re
        ≤ ∑ m ∈ Finset.range (N + 1), (C * t) ^ (N - m) / ((N - m).factorial : ℝ) * E :=
          Finset.sum_le_sum hterm
      _ = (∑ r ∈ Finset.range (N + 1), (C * t) ^ r / (r.factorial : ℝ)) * E := by
          rw [← Finset.sum_mul]
          congr 1
          rw [← Finset.sum_range_reflect (fun r => (C * t) ^ r / (r.factorial : ℝ)) (N + 1)]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [show N + 1 - 1 - m = N - m by omega]
      _ ≤ Real.exp (C * t) * E :=
          mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by positivity) _)
            (Real.exp_pos _).le
      _ = Real.exp (C * ∑ i, ρ i) := by
          rw [hE, ← Real.exp_add, Fin.sum_univ_castSucc, ← ht]
          congr 1
          ring

end Induction

/-! ### The spike bound -/

section Main

open scoped ComplexOrder Matrix

/-- **Core spike bound**: if `W W^* = diag(ρ)` with `ρ ≥ 0`, then
`Re I_p(1 + W^* W) ≤ exp(8e(1 + 2 C_box²) tr(W^* W))` for bounded-box `p ⊢ n` with
`n ≥ 16 C_box²` and `k p₁ ≤ n / 2`. -/
theorem normImmanant_one_add_le_of_diagonal (C_box : ℝ) (hC : 1 ≤ C_box) {n k : ℕ}
    (hn : 16 * C_box ^ 2 ≤ n) (p : Nat.Partition n)
    (hp1 : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ C_box * Real.sqrt n)
    (hp2 : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ Real.sqrt n)
    (W : Matrix (Fin k) (Fin n) ℂ) (ρ : Fin k → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (hW : W * Wᴴ = Matrix.diagonal fun i => (ρ i : ℂ))
    (hk : k * (YoungDiagram.ofPartition p).rowLen 0 ≤ n / 2) :
    (normImmanant p (1 + Wᴴ * W)).re ≤
      Real.exp (8 * Real.exp 1 * (1 + 2 * C_box ^ 2) * (Wᴴ * W).trace.re) := by
  have h1 := (Complex.le_def.1 (normImmanant_one_add_le_prefixSum p W)).1
  rw [← spikeSum_eq_prefixSum, hW] at h1
  have htr : (Wᴴ * W).trace.re = ∑ i, ρ i := by
    rw [Matrix.trace_mul_comm, hW, Matrix.trace_diagonal, Complex.re_sum]
    simp
  rw [htr]
  refine h1.trans ?_
  set R := (YoungDiagram.ofPartition p).rowLen 0 with hR
  set R' := (YoungDiagram.ofPartition p).colLen 0 with hR'
  set A := C_box * Real.sqrt n with hA
  have hC0 : 0 < C_box := by linarith
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hsq : 4 * C_box ≤ Real.sqrt n := by
    rw [show 4 * C_box = Real.sqrt ((4 * C_box) ^ 2) by
      rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hA0 : 0 < A := mul_pos hC0 (Real.sqrt_pos.2 hn0)
  have hRA : (R : ℝ) ≤ A := hp1
  have hR'A : (R' : ℝ) ≤ A := hp2.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hC)
  have hkn : k * R ≤ n := hk.trans (Nat.div_le_self n 2)
  have hL : ((n - k * R : ℕ) : ℝ) ≥ n / 2 := by
    rw [Nat.cast_sub hkn]
    have h2 : ((k * R : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_le.2 hk
    have h3 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
    linarith
  have hsqn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hAL : 2 * A ≤ ((n - k * R : ℕ) : ℝ) := by
    have : 2 * A ≤ (n : ℝ) / 2 := by
      rw [hA]
      have := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (n : ℝ))
      nlinarith
    linarith
  have hABL : A ^ 2 ≤ 2 * C_box ^ 2 * ((n - k * R : ℕ) : ℝ) := by
    have hA2 : A ^ 2 = C_box ^ 2 * n := by
      rw [hA, mul_pow, sq (Real.sqrt _), hsqn]
    rw [hA2]
    have : (0 : ℝ) ≤ C_box ^ 2 := sq_nonneg _
    nlinarith
  exact spikeSum_re_le hA0 (by positivity) hRA hR'A hAL hABL k n p ρ hρ le_rfl le_rfl
    (by omega)

/-- Rotating the rows of `W` by a unitary diagonalizes `W Wᴴ` without changing `Wᴴ W`. -/
theorem exists_diagonal_factor {k n : ℕ} (W : Matrix (Fin k) (Fin n) ℂ) :
    ∃ (V : Matrix (Fin k) (Fin n) ℂ) (ρ : Fin k → ℝ), (∀ i, 0 ≤ ρ i) ∧ Vᴴ * V = Wᴴ * W ∧
      V * Vᴴ = Matrix.diagonal fun i => (ρ i : ℂ) := by
  have hpsd : (W * Wᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose W
  set hM := hpsd.1
  set U := hM.eigenvectorUnitary
  refine ⟨star (U : Matrix (Fin k) (Fin k) ℂ) * W, hM.eigenvalues, hpsd.eigenvalues_nonneg, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose (star _), star_star,
      Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix (Fin k) (Fin k) ℂ),
      Unitary.mul_star_self_of_mem U.2, Matrix.one_mul]
  · have h := hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose (star _), star_star]
    have e : star (U : Matrix (Fin k) (Fin k) ℂ) * W * (Wᴴ * (U : Matrix (Fin k) (Fin k) ℂ)) =
        ((star U : unitary (Matrix (Fin k) (Fin k) ℂ)) : Matrix (Fin k) (Fin k) ℂ) * (W * Wᴴ) *
          (star (star U : unitary (Matrix (Fin k) (Fin k) ℂ)) : Matrix (Fin k) (Fin k) ℂ) := by
      simp only [Unitary.coe_star, star_star, Matrix.mul_assoc]
    rw [e, h]
    rfl

/-- **Rank-`k` spike bound**: for every box constant `C_box ≥ 1` there are
`C_spike > 0` and `N₀` such that for `n ≥ N₀`, every `p ⊢ n` with `p₁ ≤ C_box √n` and
`p'₁ ≤ √n`, and every PSD `Q = Wᴴ W` with `W` of size `k × n` and `k p₁ ≤ n / 2`,
`Re I_p(1 + Q) ≤ exp(C_spike tr Q)`. One may take `C_spike = 8e(1 + 2 C_box²)`. -/
theorem normImmanant_one_add_spike_le (C_box : ℝ) (hC : 1 ≤ C_box) :
    ∃ C_spike > 0, ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ (p : Nat.Partition n),
        ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ C_box * Real.sqrt n →
        ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ Real.sqrt n →
      ∀ (k : ℕ) (Q : Matrix (Fin n) (Fin n) ℂ), Q.PosSemidef →
      ∀ (W : Matrix (Fin k) (Fin n) ℂ), Q = Wᴴ * W →
        k * (YoungDiagram.ofPartition p).rowLen 0 ≤ n / 2 →
        (normImmanant p (1 + Q)).re ≤ Real.exp (C_spike * Q.trace.re) := by
  refine ⟨8 * Real.exp 1 * (1 + 2 * C_box ^ 2), by positivity, ⌈16 * C_box ^ 2⌉₊,
    fun n hn p hp1 hp2 k Q _ W hQW hk => ?_⟩
  have hn' : 16 * C_box ^ 2 ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
  obtain ⟨V, ρ, hρ, hVW, hV⟩ := exists_diagonal_factor W
  rw [hQW, ← hVW]
  exact normImmanant_one_add_le_of_diagonal C_box hC hn' p hp1 hp2 V ρ hρ hV hk

/-- A PSD matrix of rank `r` factors as `Wᴴ W` with `W` of size `r × n`. -/
theorem exists_rank_factor {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef) :
    ∃ W : Matrix (Fin Q.rank) (Fin n) ℂ, Q = Wᴴ * W := by
  set hH := hQ.1
  set ev := hH.eigenvalues
  set U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hspec : Q = U * Matrix.diagonal (fun i => (ev i : ℂ)) * star U := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hr : Fintype.card {i // ev i ≠ 0} = Q.rank := hH.rank_eq_card_non_zero_eigs.symm
  set e : Fin Q.rank ≃ {i // ev i ≠ 0} := (Fintype.equivFinOfCardEq hr).symm
  refine ⟨fun i x => (Real.sqrt (ev (e i)) : ℂ) * star (U x (e i)), ?_⟩
  ext x y
  have hlhs : (U * Matrix.diagonal (fun i => (ev i : ℂ)) * star U) x y =
      ∑ j, (ev j : ℂ) * (U x j * star (U y j)) := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.star_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hrhs : ((Matrix.of fun i x => (Real.sqrt (ev (e i)) : ℂ) * star (U x (e i)))ᴴ *
      Matrix.of fun i x => (Real.sqrt (ev (e i)) : ℂ) * star (U x (e i))) x y =
      ∑ i, (ev (e i) : ℂ) * (U x (e i) * star (U y (e i))) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : ((Real.sqrt (ev (e i)) : ℂ)) * (Real.sqrt (ev (e i)) : ℂ) = (ev (e i) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hQ.eigenvalues_nonneg _)]
    rw [← hsq]
    ring
  conv_lhs => rw [hspec]
  rw [hlhs]
  refine Eq.trans ?_ hrhs.symm
  have h0 : ∑ j : {j // ¬ ev j ≠ 0}, (ev j : ℂ) * (U x j * star (U y j)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [not_not.1 j.2, Complex.ofReal_zero, zero_mul]
  rw [Equiv.sum_comp e (fun j : {j // ev j ≠ 0} => (ev j : ℂ) * (U x j * star (U y j))),
    ← Fintype.sum_subtype_add_sum_subtype (fun j => ev j ≠ 0)
      (fun j => (ev j : ℂ) * (U x j * star (U y j))), h0, add_zero]

/-- **Rank-`k` spike bound, rank form**: the spike bound for every PSD `Q` with
`rank(Q) p₁ ≤ n / 2`. -/
theorem normImmanant_one_add_spike_le_of_rank (C_box : ℝ) (hC : 1 ≤ C_box) :
    ∃ C_spike > 0, ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ (p : Nat.Partition n),
        ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ C_box * Real.sqrt n →
        ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ Real.sqrt n →
      ∀ (Q : Matrix (Fin n) (Fin n) ℂ), Q.PosSemidef →
        Q.rank * (YoungDiagram.ofPartition p).rowLen 0 ≤ n / 2 →
        (normImmanant p (1 + Q)).re ≤ Real.exp (C_spike * Q.trace.re) := by
  obtain ⟨C_spike, hC_spike, N₀, h⟩ := normImmanant_one_add_spike_le C_box hC
  refine ⟨C_spike, hC_spike, N₀, fun n hn p hp1 hp2 Q hQ hk => ?_⟩
  obtain ⟨W, hW⟩ := exists_rank_factor hQ
  exact h n hn p hp1 hp2 Q.rank Q hQ W hW hk

end Main

end Lieb
