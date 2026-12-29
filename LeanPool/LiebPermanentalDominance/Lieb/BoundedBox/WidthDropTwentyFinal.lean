/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.WidthDropTwenty
public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.DerangementAndSpike

/-!
# The width-drop theorem at `C_* = 20` and `I_λ ≤ per` for wide diagrams

This file completes the bounded-box programme in `paper/paper.tex` for wide diagrams:

* **the Pieri evaluation**: the shifted Jucys–Murphy
  product `∏_{j=t}^{t+p-1} (z + J_j)` acts on `e_β e_ν` by `∏_{x ∈ ν/β} (z + c(x))`, proved along
  Gelfand–Tsetlin chains with Young's branching rule; with the compressed Jucys–Murphy identity
  and the horizontal Pieri rule this gives
  `∑_k C(t,k) p^{\underline k} / z^{\overline k} · c_k(ν) = f^ν E_{p,β}(z)_ν`;
* **the matching-average identity**: `∑_S Q_S(u) E_S(-u) = (u+1)^{\overline r} 1_λ`,
  proved without factorials: every summand is `(-1)^{|S|}` times an `S`-independent weight times an
  interlacing indicator, the signed indicators factor row by row, and the rows force `ν = λ`;
* **the functional in `paper/paper.tex`** at `a ≥ 20 r`: `L` is evaluation at `a - 1/2` on
  polynomials and on the simple fractions `1/u^{\underline s}`, `s ≤ 5r`, and `0` on the
  higher ones;
  it respects rational identities, passes the rectangle tests, and by the rectangle transfer passes
  the tests for every tail;
* **the width-drop theorem**: for `λ` with `h ≥ 3` rows and first row `a ≥ 20 (h - 1)`,
  `I_λ(A)` is at
  most a convex combination of `I_ν(A)` over `ν` with fewer rows and first row at least `a`;
* **dominance for wide diagrams**: `I_λ(A) ≤ per(A)` whenever `λ` has at most two rows or
  `a ≥ 20 (h - 1)`, by induction on the number of rows from two-row dominance.

## Main results

* `Lieb.jmProd_mul_centralIdempotent`: the Jucys–Murphy eigenvalue on `e_β e_ν`.
* `Lieb.sum_pieriCoeff_eq_pieriEval`: the Pieri evaluation of the matching columns.
* `Lieb.identity_0070`: the rational identity in `paper/paper.tex`.
* `Lieb.sum_lEval_eq_of_eventually`, `Lieb.tail_tests`: invariance and positivity of the functional.
* `Lieb.width_drop_immanant_le_twenty`: the width-drop theorem at `C_* = 20`.
* `Lieb.normImmanant_le_permanent_of_wide_twenty`: `I_λ ≤ per` for wide diagrams.
-/

public section

namespace Lieb

section PartOne

open Equiv MonoidAlgebra Finset

section Branching

theorem blockLeftAlg_blockLeftAlg {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (x : MonoidAlgebra ℂ (Perm (Fin k))) :
    blockLeftAlg hmn (blockLeftAlg hkm x) = blockLeftAlg (hkm.trans hmn) x := by
  have h : (blockLeftAlg hmn).comp (blockLeftAlg hkm) = blockLeftAlg (hkm.trans hmn) := by
    refine MonoidAlgebra.algHom_ext (fun σ => ?_) ?_
    · simp only [AlgHom.comp_apply, blockLeftAlg_single, blockPerm_one_right, embedPerm_embedPerm]
    · ext
  exact congrArg (fun φ : MonoidAlgebra ℂ (Perm (Fin k)) →ₐ[ℂ] _ => φ x) h

theorem blockLeftAlg_refl {n : ℕ} (x : MonoidAlgebra ℂ (Perm (Fin n))) :
    blockLeftAlg (le_refl n) x = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single σ r => rw [blockLeftAlg_single, blockPerm_one_right, embedPerm_refl]

/-- An element embedded from `ℂ[S_k]` commutes with a central idempotent embedded from `ℂ[S_m]`,
`k ≤ m`. -/
theorem blockLeftAlg_mul_comm_centralIdempotent {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (x : MonoidAlgebra ℂ (Perm (Fin k))) (γ : Nat.Partition m) :
    blockLeftAlg (hkm.trans hmn) x * blockLeftAlg hmn (centralIdempotent γ) =
      blockLeftAlg hmn (centralIdempotent γ) * blockLeftAlg (hkm.trans hmn) x := by
  rw [← blockLeftAlg_blockLeftAlg hkm hmn, ← map_mul, ← map_mul, centralIdempotent_mul_comm]

/-- The embedded `e_μ` with `μ ⊢ m` acts on `V^γ`, `γ ⊢ m + 1`, with trace `f^μ resMult(γ, μ)`. -/
theorem trace_spechtAct_blockLeftAlg_centralIdempotent {m : ℕ} (μ : Nat.Partition m)
    (γ : Nat.Partition (m + 1)) :
    LinearMap.trace ℂ (spechtSpace γ) (spechtAct γ (blockLeftAlg (Nat.le_succ m)
      (centralIdempotent μ))) = spechtChar μ 1 * (resMult γ μ : ℂ) := by
  have hn : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  rw [trace_spechtAct, blockLeftAlg_centralIdempotent, sum_coeff_smul_single_mul, resMult_eq,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [blockPerm_one_right, spechtChar_inv]
  field_simp

theorem matrix_eq_zero_of_rank_eq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (h : A.rank = 0) :
    A = 0 := by
  rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  exact Matrix.toLin'.injective (by rw [Matrix.toLin'_apply', h, map_zero])

/-- An idempotent endomorphism of trace zero vanishes. -/
theorem linearMap_eq_zero_of_mul_self_of_trace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Free ℂ V] [Module.Finite ℂ V] (f : V →ₗ[ℂ] V) (hf : f * f = f)
    (htr : LinearMap.trace ℂ V f = 0) : f = 0 := by
  classical
  let b := Module.finBasis ℂ V
  have hA : LinearMap.toMatrix b b f * LinearMap.toMatrix b b f = LinearMap.toMatrix b b f := by
    rw [← LinearMap.toMatrix_mul, hf]
  have h1 := trace_eq_rank_of_mul_self _ hA
  rw [← LinearMap.trace_eq_matrix_trace, htr] at h1
  have h2 : (LinearMap.toMatrix b b f).rank = 0 := by exact_mod_cast h1.symm
  exact (LinearMap.toMatrix b b).injective (by rw [matrix_eq_zero_of_rank_eq_zero _ h2, map_zero])

theorem spechtAct_eq_zero_of_trace_eq_zero {n : ℕ} (γ : Nat.Partition n)
    (y : MonoidAlgebra ℂ (Perm (Fin n))) (hy : y * y = y)
    (htr : LinearMap.trace ℂ (spechtSpace γ) (spechtAct γ y) = 0) : spechtAct γ y = 0 := by
  refine linearMap_eq_zero_of_mul_self_of_trace _ ?_ htr
  rw [Module.End.mul_eq_comp, ← spechtAct_mul, hy]

/-- **Branching vanishing**: `e_μ e_γ = 0` in `ℂ[S_{m+1}]` unless `μ ⋖ γ` in Young's lattice. -/
theorem blockLeftAlg_centralIdempotent_mul_eq_zero {m : ℕ} (μ : Nat.Partition m)
    (γ : Nat.Partition (m + 1))
    (h : YoungDiagram.ofPartition μ ∉ removableSubdiagrams (YoungDiagram.ofPartition γ)) :
    blockLeftAlg (Nat.le_succ m) (centralIdempotent μ) * centralIdempotent γ = 0 := by
  classical
  refine eq_zero_of_mul_spechtSpace_eq_zero _ fun q v hv => ?_
  rw [mul_assoc]
  have h1 := centralIdempotent_mul_apply γ q ⟨v, hv⟩
  simp only at h1
  rw [h1]
  by_cases hγq : γ = q
  · subst hγq
    simp only [↓reduceIte, one_smul]
    have hz : spechtAct γ (blockLeftAlg (Nat.le_succ m) (centralIdempotent μ)) = 0 := by
      refine spechtAct_eq_zero_of_trace_eq_zero γ _ (by rw [← map_mul,
        centralIdempotent_mul_self]) ?_
      rw [trace_spechtAct_blockLeftAlg_centralIdempotent, res_one_mult_eq,
        ite_eq_right_iff.2 (fun h' => absurd h' h)]
      simp
    have := congrArg Subtype.val (LinearMap.congr_fun hz ⟨v, hv⟩)
    simpa using this
  · simp [hγq]

theorem exists_cells_eq_insert_of_mem_removable {μ γ : YoungDiagram}
    (h : μ ∈ removableSubdiagrams γ) :
    ∃ x, x ∉ μ.cells ∧ γ.cells = insert x μ.cells := by
  classical
  obtain ⟨hle, hcard⟩ := mem_removableSubdiagrams.1 h
  have hsub : μ.cells ⊆ γ.cells := YoungDiagram.cells_subset_iff.2 hle
  have hc : (γ.cells \ μ.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    simp only [YoungDiagram.card] at hcard
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc
  have hxm : x ∈ γ.cells \ μ.cells := by rw [hx]; exact Finset.mem_singleton_self x
  refine ⟨x, (Finset.mem_sdiff.1 hxm).2, ?_⟩
  rw [← Finset.sdiff_union_of_subset hsub, hx]
  rfl

end Branching

section JucysMurphyEigenvalue

/-- The partial shifted Jucys–Murphy product `∏_{j=t}^{t+q-1} (z + J_j)` in `ℂ[S_{t+p}]`. -/
@[expose] noncomputable def jmPartial (t p q : ℕ) (hq : q ≤ p) (z : ℂ) :
    MonoidAlgebra ℂ (Perm (Fin (t + p))) :=
  (List.ofFn fun j : Fin q => z • (1 : MonoidAlgebra ℂ (Perm (Fin (t + p)))) +
    jucysMurphy (t + p) ⟨t + j, by omega⟩).prod

theorem jmPartial_succ (t p q : ℕ) (hq : q + 1 ≤ p) (z : ℂ) :
    jmPartial t p (q + 1) hq z = jmPartial t p q (by omega) z *
      (z • (1 : MonoidAlgebra ℂ (Perm (Fin (t + p)))) + jucysMurphy (t + p) ⟨t + q, by omega⟩) := by
  rw [jmPartial, List.ofFn_succ', List.prod_concat]
  rfl

theorem jmPartial_self (t p : ℕ) (z : ℂ) : jmPartial t p p le_rfl z = jmProd t p z := rfl

/-- The content product `∏_{x ∈ γ/β} (z + c(x))`. -/
@[expose] noncomputable def skewContentProd (B G : YoungDiagram) (z : ℂ) : ℂ :=
  ∏ x ∈ G.cells \ B.cells, (z + ((x.2 : ℂ) - x.1))

theorem sum_blockLeftAlg_centralIdempotent {m n : ℕ} (hmn : m ≤ n) :
    ∑ γ : Nat.Partition m, blockLeftAlg hmn (centralIdempotent γ) = 1 := by
  rw [← map_sum, sum_centralIdempotent, map_one]

/-- **The shifted Jucys–Murphy product on `e_β e_γ`** (Gelfand–Tsetlin chains). For `β ⊢ t` and
`γ ⊢ t + q`, `∏_{j=t}^{t+q-1} (z + J_j) e_β e_γ = ∏_{x ∈ γ/β} (z + c(x)) e_β e_γ`, and
`e_β e_γ ≠ 0` forces `β ⊆ γ`. -/
theorem jmPartial_mul_centralIdempotent {t p : ℕ} (β : Nat.Partition t) (z : ℂ) :
    ∀ (q : ℕ) (hq : q ≤ p) (γ : Nat.Partition (t + q)),
      jmPartial t p q hq z * (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) *
          blockLeftAlg (Nat.add_le_add_left hq t) (centralIdempotent γ)) =
        skewContentProd (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition γ) z •
          (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) *
            blockLeftAlg (Nat.add_le_add_left hq t) (centralIdempotent γ)) ∧
      (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) *
          blockLeftAlg (Nat.add_le_add_left hq t) (centralIdempotent γ) ≠ 0 →
        YoungDiagram.ofPartition β ≤ YoungDiagram.ofPartition γ)
  | 0, hq, γ => by
    have hj : jmPartial t p 0 hq z = 1 := by simp [jmPartial]
    have e : blockLeftAlg (Nat.add_le_add_left hq t) (centralIdempotent γ) =
        blockLeftAlg (Nat.le_add_right t p) (centralIdempotent (γ : Nat.Partition t)) := rfl
    rw [hj, one_mul, e]
    by_cases hβγ : β = γ
    · subst hβγ
      simp [skewContentProd]
    · rw [← map_mul, centralIdempotent_mul_of_ne hβγ, map_zero]
      simp
  | q + 1, hq, γ' => by
    have hq' : q ≤ p := by omega
    have hlt : t + q < t + p := by omega
    set E := blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) with hE
    set G := blockLeftAlg (Nat.add_le_add_left hq t) (centralIdempotent γ') with hG
    set F : Nat.Partition (t + q) → MonoidAlgebra ℂ (Perm (Fin (t + p))) :=
      fun γ => blockLeftAlg (Nat.add_le_add_left hq' t) (centralIdempotent γ) with hF
    have hEG : E * G = ∑ γ, E * F γ * G := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hF, sum_blockLeftAlg_centralIdempotent, mul_one]
    -- commutations
    have hFE : ∀ γ, F γ * E = E * F γ := fun γ =>
      (blockLeftAlg_mul_comm_centralIdempotent (Nat.le_add_right t q) (Nat.add_le_add_left hq' t)
        (centralIdempotent β) γ).symm
    have hGE : G * E = E * G :=
      (blockLeftAlg_mul_comm_centralIdempotent (Nat.le_add_right t (q + 1))
        (Nat.add_le_add_left hq t) (centralIdempotent β) γ').symm
    have hGF : ∀ γ, G * F γ = F γ * G := fun γ => by
      have := blockLeftAlg_mul_comm_centralIdempotent (Nat.le_succ (t + q))
        (Nat.add_le_add_left hq t) (centralIdempotent γ) γ'
      exact this.symm
    have hFF : ∀ γ, F γ * F γ = F γ := fun γ => by
      rw [hF]; simp only; rw [← map_mul, centralIdempotent_mul_self]
    have hGG : G * G = G := by rw [hG, ← map_mul, centralIdempotent_mul_self]
    have hterm : ∀ γ, jmPartial t p (q + 1) hq z * (E * F γ * G) =
        skewContentProd (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition γ') z •
          (E * F γ * G) := by
      intro γ
      set v := E * F γ * G with hv
      have h1 : blockLeftAlg hlt.le (centralIdempotent γ) * v = v := by
        change F γ * v = v
        rw [hv, ← mul_assoc, ← mul_assoc, hFE, mul_assoc E, hFF]
      have h2 : blockLeftAlg (Nat.succ_le_of_lt hlt) (centralIdempotent γ') * v = v := by
        change G * v = v
        rw [hv, ← mul_assoc, ← mul_assoc, hGE, mul_assoc E, hGF, ← mul_assoc, mul_assoc _ G,
          hGG]
      have hJ := jucysMurphy_mul_eq_smul hlt γ γ' h1 h2
      have hstep : (z • (1 : MonoidAlgebra ℂ (Perm (Fin (t + p)))) +
          jucysMurphy (t + p) ⟨t + q, hlt⟩) * v =
          (z + ((contentSum γ' : ℂ) - contentSum γ)) • v := by
        rw [add_mul, smul_mul_assoc, one_mul, hJ, ← add_smul]
      rw [jmPartial_succ, mul_assoc, hstep, mul_smul_comm, hv, ← mul_assoc,
        (jmPartial_mul_centralIdempotent β z q hq' γ).1, smul_mul_assoc, smul_smul]
      by_cases hv0 : E * F γ * G = 0
      · rw [hv0, smul_zero, smul_zero]
      congr 1
      have hEF : E * F γ ≠ 0 := fun h => hv0 (by rw [h, zero_mul])
      have hβγ := (jmPartial_mul_centralIdempotent β z q hq' γ).2 hEF
      have hrem : YoungDiagram.ofPartition γ ∈
          removableSubdiagrams (YoungDiagram.ofPartition γ') := by
        by_contra hnot
        apply hv0
        have h0 := blockLeftAlg_centralIdempotent_mul_eq_zero γ γ' hnot
        have : F γ * G = 0 := by
          rw [hF, hG]
          simp only
          rw [← blockLeftAlg_blockLeftAlg (Nat.le_succ (t + q)) (Nat.add_le_add_left hq t),
            ← map_mul, h0, map_zero]
        rw [mul_assoc, this, mul_zero]
      obtain ⟨x, hx, hcell⟩ := exists_cells_eq_insert_of_mem_removable hrem
      have hc := contentSum_sub_contentSum_of_cells_eq_insert γ γ' hx hcell
      have hsub : (YoungDiagram.ofPartition β).cells ⊆ (YoungDiagram.ofPartition γ).cells :=
        YoungDiagram.cells_subset_iff.2 hβγ
      have hxs : x ∉ (YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition β).cells :=
        fun h => hx (Finset.mem_sdiff.1 h).1
      rw [skewContentProd, skewContentProd, hcell,
        Finset.insert_sdiff_of_notMem _ (fun h => hx (hsub h)), Finset.prod_insert hxs,
        ← Int.cast_sub, hc]
      push_cast
      ring
    refine ⟨?_, fun hne => ?_⟩
    · rw [hEG, Finset.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun γ _ => hterm γ
    · rw [hEG] at hne
      obtain ⟨γ, -, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hEF : E * F γ ≠ 0 := fun h => hγ (by rw [h, zero_mul])
      have hβγ := (jmPartial_mul_centralIdempotent β z q hq' γ).2 hEF
      have hrem : YoungDiagram.ofPartition γ ∈
          removableSubdiagrams (YoungDiagram.ofPartition γ') := by
        by_contra hnot
        apply hγ
        have h0 := blockLeftAlg_centralIdempotent_mul_eq_zero γ γ' hnot
        have : F γ * G = 0 := by
          rw [hF, hG]
          simp only
          rw [← blockLeftAlg_blockLeftAlg (Nat.le_succ (t + q)) (Nat.add_le_add_left hq t),
            ← map_mul, h0, map_zero]
        rw [mul_assoc, this, mul_zero]
      exact hβγ.trans (mem_removableSubdiagrams.1 hrem).1

/-- `∏_{j=t}^{t+p-1} (z + J_j) e_β e_ν = ∏_{x ∈ ν/β} (z + c(x)) e_β e_ν` in `ℂ[S_{t+p}]`. -/
theorem jmProd_mul_centralIdempotent {t p : ℕ} (β : Nat.Partition t) (ν : Nat.Partition (t + p))
    (z : ℂ) :
    jmProd t p z * (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) *
        centralIdempotent ν) =
      skewContentProd (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) z •
        (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * centralIdempotent ν) := by
  have h := (jmPartial_mul_centralIdempotent (p := p) β z p le_rfl ν).1
  rwa [blockLeftAlg_refl, jmPartial_self] at h

end JucysMurphyEigenvalue

section PieriEvaluation

/-- `y ∈ ℂ[S_n]` has real coefficients. -/
@[expose] def IsRealAlg {n : ℕ} (y : MonoidAlgebra ℂ (Perm (Fin n))) : Prop :=
  ∀ g, starRingEnd ℂ (y.coeff g) = y.coeff g

theorem isRealAlg_iff {n : ℕ} (y : MonoidAlgebra ℂ (Perm (Fin n))) :
    IsRealAlg y ↔ MonoidAlgebra.mapRingHom (Perm (Fin n)) (starRingEnd ℂ) y = y := by
  constructor
  · intro h
    ext g
    rw [MonoidAlgebra.coeff_mapRingHom, h g]
  · intro h g
    have := congrArg (fun x => MonoidAlgebra.coeff x g) h
    simpa using this

theorem IsRealAlg.mul {n : ℕ} {x y : MonoidAlgebra ℂ (Perm (Fin n))} (hx : IsRealAlg x)
    (hy : IsRealAlg y) : IsRealAlg (x * y) := by
  rw [isRealAlg_iff] at hx hy ⊢
  rw [map_mul, hx, hy]

theorem IsRealAlg.sum {n : ℕ} {ι : Type*} (s : Finset ι) (y : ι → MonoidAlgebra ℂ (Perm (Fin n)))
    (hy : ∀ i ∈ s, IsRealAlg (y i)) : IsRealAlg (∑ i ∈ s, y i) := by
  rw [isRealAlg_iff, map_sum]
  exact Finset.sum_congr rfl fun i hi => (isRealAlg_iff _).1 (hy i hi)

theorem IsRealAlg.smul {n : ℕ} {y : MonoidAlgebra ℂ (Perm (Fin n))} (hy : IsRealAlg y) {c : ℂ}
    (hc : starRingEnd ℂ c = c) : IsRealAlg (c • y) := by
  intro g
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, map_mul, hc, hy g]

theorem isRealAlg_single {n : ℕ} (g : Perm (Fin n)) : IsRealAlg (single g (1 : ℂ)) := by
  intro h
  rw [coeff_single, Finsupp.single_apply]
  split_ifs <;> simp

theorem conj_spechtChar {n : ℕ} (β : Nat.Partition n) (σ : Perm (Fin n)) :
    starRingEnd ℂ (spechtChar β σ) = spechtChar β σ :=
  Complex.conj_eq_iff_im.2 (spechtChar_im_eq_zero β σ)

theorem isRealAlg_blockLeftAlg_centralIdempotent {m n : ℕ} (hmn : m ≤ n) (β : Nat.Partition m) :
    IsRealAlg (blockLeftAlg hmn (centralIdempotent β)) := by
  rw [blockLeftAlg_centralIdempotent]
  refine IsRealAlg.sum _ _ fun σ _ => (isRealAlg_single _).smul ?_
  rw [map_mul, map_div₀, conj_spechtChar, conj_spechtChar, Complex.conj_natCast]

theorem isRealAlg_symIdemRight (t p : ℕ) : IsRealAlg (symIdemRight t p) := by
  rw [symIdemRight_eq]
  refine (IsRealAlg.sum _ _ fun σ _ => isRealAlg_single _).smul ?_
  rw [map_inv₀, Complex.conj_natCast]

theorem isRealAlg_matchingAvg (t p k : ℕ) : IsRealAlg (matchingAvg t p k) := by
  rw [matchingAvg, matchingSum]
  refine (IsRealAlg.sum _ _ fun K _ => IsRealAlg.sum _ _ fun h _ => isRealAlg_single _).smul ?_
  rw [map_inv₀, Complex.conj_natCast]

theorem conj_trace_spechtAct {n : ℕ} (ν : Nat.Partition n) {y : MonoidAlgebra ℂ (Perm (Fin n))}
    (hy : IsRealAlg y) :
    starRingEnd ℂ (LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y)) =
      LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) := by
  rw [trace_spechtAct, map_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [map_mul, hy g, conj_spechtChar]

theorem trace_spechtAct_mul_comm {n : ℕ} (ν : Nat.Partition n)
    (a b : MonoidAlgebra ℂ (Perm (Fin n))) :
    LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (a * b)) =
      LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (b * a)) := by
  rw [spechtAct_mul, LinearMap.trace_comp_comm', ← spechtAct_mul]

theorem trace_spechtAct_centralIdempotent_mul {n : ℕ} (ν : Nat.Partition n)
    (y : MonoidAlgebra ℂ (Perm (Fin n))) :
    LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (centralIdempotent ν * y)) =
      LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) := by
  rw [spechtAct_mul, spechtAct_centralIdempotent]
  simp

theorem trace_spechtAct_sum_smul {n : ℕ} (ν : Nat.Partition n) {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (y : ι → MonoidAlgebra ℂ (Perm (Fin n))) :
    LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (∑ i ∈ s, c i • y i)) =
      ∑ i ∈ s, c i * LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (y i)) := by
  simp_rw [trace_spechtAct, coeff_sum, _root_.sum_apply,
    MonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
  ring

open Classical in
/-- The normalized Pieri evaluation `E_{p,β}(z)_ν = [ν/β horizontal] ∏_{x ∈ ν/β} (z + c(x)) /
z^{\overline p}`. -/
@[expose] noncomputable def pieriEval {t : ℕ} (β : Nat.Partition t) (p : ℕ) (z : ℂ)
    (ν : Nat.Partition (t + p)) : ℂ :=
  if IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) then
    (∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition β).cells,
      (z + (x.2 : ℂ) - (x.1 : ℂ))) / (∏ i ∈ Finset.range p, (z + (i : ℂ)))
  else 0

/-- The trace of `y` on the Specht module `V^ν`. -/
@[expose] noncomputable def trSpecht {n : ℕ} (ν : Nat.Partition n)
    (y : MonoidAlgebra ℂ (Perm (Fin n))) : ℂ :=
  LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y)

theorem trSpecht_mul_comm {n : ℕ} (ν : Nat.Partition n) (a b : MonoidAlgebra ℂ (Perm (Fin n))) :
    trSpecht ν (a * b) = trSpecht ν (b * a) :=
  trace_spechtAct_mul_comm ν a b

theorem trSpecht_centralIdempotent_mul {n : ℕ} (ν : Nat.Partition n)
    (y : MonoidAlgebra ℂ (Perm (Fin n))) : trSpecht ν (centralIdempotent ν * y) = trSpecht ν y :=
  trace_spechtAct_centralIdempotent_mul ν y

theorem trSpecht_smul {n : ℕ} (ν : Nat.Partition n) (c : ℂ) (y : MonoidAlgebra ℂ (Perm (Fin n))) :
    trSpecht ν (c • y) = c * trSpecht ν y := by
  have h := trace_spechtAct_sum_smul ν (Finset.univ : Finset Unit) (fun _ => c) (fun _ => y)
  simpa [trSpecht] using h

theorem trSpecht_sum_smul {n : ℕ} (ν : Nat.Partition n) {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (y : ι → MonoidAlgebra ℂ (Perm (Fin n))) :
    trSpecht ν (∑ i ∈ s, c i • y i) = ∑ i ∈ s, c i * trSpecht ν (y i) :=
  trace_spechtAct_sum_smul ν s c y

open Classical in
/-- The trace identity behind the Pieri evaluation:
`z^{\overline p} ∑_k C(t,k) p^{\underline k} / z^{\overline k} Tr_{V^ν}(e_β e_p E_k)
  = [ν/β horizontal] f^β ∏_{x ∈ ν/β} (z + c(x))`. -/
theorem prod_mul_sum_trace_pieri {t p : ℕ} (β : Nat.Partition t) (ν : Nat.Partition (t + p))
    (z : ℂ) (hz : ∀ i < p, z + i ≠ 0) :
    (∏ i ∈ Finset.range p, (z + i)) * ∑ k ∈ Finset.range (min t p + 1),
        ((t.choose k * p.descFactorial k : ℂ) / ∏ i ∈ Finset.range k, (z + i)) *
          trSpecht ν (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) *
            symIdemRight t p * matchingAvg t p k) =
      skewContentProd (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) z *
        (if IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) then
          spechtChar β 1 else 0) := by
  set eb := blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) with heb
  set ep := symIdemRight t p with hep
  set eν := centralIdempotent ν with heν
  set J := jmProd t p z with hJ
  set cc := skewContentProd (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) z with hcc
  have hcomm : ep * eb = eb * ep := symIdemRight_mul_comm_blockLeftAlg β
  have hpp : ep * ep = ep := symIdemRight_mul_self
  -- the eigenvalue side
  have h1 : trSpecht ν (eb * (ep * J * ep)) = trSpecht ν (J * (eb * ep)) := by
    calc trSpecht ν (eb * (ep * J * ep)) = trSpecht ν ((ep * J * ep) * eb) :=
          trSpecht_mul_comm ν _ _
      _ = trSpecht ν (ep * (J * (eb * ep))) := by
          rw [mul_assoc, mul_assoc, hcomm]
      _ = trSpecht ν ((J * (eb * ep)) * ep) := trSpecht_mul_comm ν _ _
      _ = trSpecht ν (J * (eb * ep)) := by rw [mul_assoc, mul_assoc, hpp]
  have h2 : trSpecht ν (J * (eb * ep)) = trSpecht ν (J * (eb * eν) * ep) := by
    rw [← trSpecht_centralIdempotent_mul ν (J * (eb * ep)), ← heν]
    congr 1
    rw [← mul_assoc, ← centralIdempotent_mul_comm ν J, ← heν, mul_assoc, ← mul_assoc eν eb,
      heν, ← centralIdempotent_mul_comm ν eb, ← heν, ← mul_assoc]
  have h4 : trSpecht ν (eb * eν * ep) = trSpecht ν (eb * ep) := by
    rw [mul_assoc, heν, ← centralIdempotent_mul_comm ν ep, ← mul_assoc, trSpecht_mul_comm,
      trSpecht_centralIdempotent_mul]
  have hL : trSpecht ν (eb * (ep * J * ep)) = cc * trSpecht ν (eb * ep) := by
    rw [h1, h2, hJ, heν, jmProd_mul_centralIdempotent, ← hcc, ← heν, smul_mul_assoc,
      trSpecht_smul, h4]
  -- the matching side
  have hk : ∀ k, trSpecht ν (eb * (ep * matchingAvg t p k * ep)) =
      trSpecht ν (eb * ep * matchingAvg t p k) := fun k => by
    calc trSpecht ν (eb * (ep * matchingAvg t p k * ep)) =
          trSpecht ν (ep * (eb * (ep * matchingAvg t p k))) := by
          rw [← mul_assoc eb (ep * matchingAvg t p k) ep, trSpecht_mul_comm]
      _ = trSpecht ν (eb * ep * matchingAvg t p k) := by
          rw [← mul_assoc, ← mul_assoc, hcomm, mul_assoc eb ep ep, hpp]
  set P : ℂ := ∏ i ∈ Finset.range p, (z + i) with hP
  set ck : ℕ → ℂ := fun k => (t.choose k * p.descFactorial k : ℂ) / ∏ i ∈ Finset.range k, (z + i)
    with hck
  have hR : trSpecht ν (eb * (P • (ep * (∑ k ∈ Finset.range (min t p + 1), ck k •
        matchingAvg t p k) * ep))) =
      P * ∑ k ∈ Finset.range (min t p + 1), ck k * trSpecht ν (eb * ep * matchingAvg t p k) := by
    have hexp : eb * (P • (ep * (∑ k ∈ Finset.range (min t p + 1), ck k •
        matchingAvg t p k) * ep)) =
        ∑ k ∈ Finset.range (min t p + 1), (P * ck k) • (eb * (ep * matchingAvg t p k * ep)) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm (ck k) ep (matchingAvg t p k),
        smul_mul_assoc (ck k) (ep * matchingAvg t p k) ep, mul_smul_comm P eb,
        mul_smul_comm (ck k) eb, smul_smul]
    rw [hexp, trSpecht_sum_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hk k]
    ring
  have hA : trSpecht ν (eb * (ep * J * ep)) = trSpecht ν (eb * (P • (ep *
      (∑ k ∈ Finset.range (min t p + 1), ck k • matchingAvg t p k) * ep))) := by
    rw [hep, hJ, compressed_jucysMurphy (t := t) z hz]
  rw [hL, hR] at hA
  rw [← hA, trSpecht, heb, hep, trace_centralIdempotent_mul_symIdemRight]

open Classical in
/-- **Pieri evaluation**: for `z` off the poles `0, -1, …, -(p-1)`,
`∑_k C(t,k) p^{\underline k} / z^{\overline k} · c_k(ν) = f^ν E_{p,β}(z)_ν`. -/
theorem sum_pieriCoeff_eq_pieriEval {t : ℕ} (β : Nat.Partition t) (p : ℕ) (z : ℂ)
    (hz : ∀ i < p, z + i ≠ 0) (ν : Nat.Partition (t + p)) :
    ∑ k ∈ Finset.range (min t p + 1),
        ((t.choose k : ℂ) * (p.descFactorial k : ℂ) / ∏ i ∈ Finset.range k, (z + (i : ℂ))) *
          (pieriCoeff β p k ν : ℂ) =
      spechtChar ν 1 * pieriEval β p z ν := by
  have hP : ∏ i ∈ Finset.range p, (z + i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi => hz i (Finset.mem_range.1 hi)
  have hfb := spechtChar_one_ne_zero' β
  have hreal : ∀ k, (pieriCoeff β p k ν : ℂ) = spechtChar ν 1 *
      trSpecht ν (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p *
          matchingAvg t p k) / spechtChar β 1 := by
    intro k
    have hy := ((isRealAlg_blockLeftAlg_centralIdempotent (Nat.le_add_right t p) β).mul
      (isRealAlg_symIdemRight t p)).mul (isRealAlg_matchingAvg t p k)
    have hw : starRingEnd ℂ (spechtChar ν 1 * trSpecht ν
        (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p *
          matchingAvg t p k) / spechtChar β 1) = spechtChar ν 1 * trSpecht ν
        (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p *
          matchingAvg t p k) / spechtChar β 1 := by
      rw [map_div₀, map_mul, conj_spechtChar, conj_spechtChar, trSpecht,
        conj_trace_spechtAct ν hy]
    exact Complex.conj_eq_iff_re.1 hw
  simp_rw [hreal]
  have h := prod_mul_sum_trace_pieri β ν z hz
  have hsum : ∑ k ∈ Finset.range (min t p + 1),
      ((t.choose k : ℂ) * (p.descFactorial k : ℂ) / ∏ i ∈ Finset.range k, (z + (i : ℂ))) *
        (spechtChar ν 1 * trSpecht ν
          (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) * symIdemRight t p *
            matchingAvg t p k) / spechtChar β 1) =
      spechtChar ν 1 / spechtChar β 1 * ∑ k ∈ Finset.range (min t p + 1),
        ((t.choose k * p.descFactorial k : ℂ) / ∏ i ∈ Finset.range k, (z + i)) *
          trSpecht ν (blockLeftAlg (Nat.le_add_right t p) (centralIdempotent β) *
            symIdemRight t p * matchingAvg t p k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum, pieriEval]
  have h' := congrArg (fun w => w / ∏ i ∈ Finset.range p, (z + i)) h
  rw [mul_div_cancel_left₀ _ hP] at h'
  rw [h', skewContentProd]
  split_ifs
  · have : ∀ x : ℕ × ℕ, z + ((x.2 : ℂ) - x.1) = z + (x.2 : ℂ) - (x.1 : ℂ) := fun x => by ring
    simp_rw [this]
    field_simp
  · simp

end PieriEvaluation

end PartOne

section PartThree

open Polynomial Finset

section Functional

/-- The falling factorial `x^{\underline k}`. -/
@[expose] noncomputable def fallingProdR (x : ℝ) (k : ℕ) : ℝ := ∏ i ∈ range k, (x - i)

/-- The rising factorial `x^{\overline k}`. -/
@[expose] noncomputable def risingProdR (x : ℝ) (k : ℕ) : ℝ := ∏ i ∈ range k, (x + i)

/-- The values `L[u^j / u^{\underline k}]` of the functional in `paper/paper.tex`: evaluation
at `z` on the
polynomial part and on the simple fractions `1 / u^{\underline s}` with `s ≤ K`, and `0` on the
higher fractions. -/
@[expose] noncomputable def lMonom (z : ℝ) (K : ℕ) : ℕ → ℕ → ℝ
  | 0, k => if k ≤ K then (fallingProdR z k)⁻¹ else 0
  | j + 1, 0 => z * lMonom z K j 0
  | j + 1, k + 1 => lMonom z K j k + k * lMonom z K j (k + 1)

/-- The functional `Q ↦ L[Q(u) / u^{\underline k}]` on polynomials. -/
@[expose] noncomputable def lEval (z : ℝ) (K k : ℕ) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun j => lMonom z K j k • LinearMap.id

variable {z : ℝ} {K : ℕ}

theorem lEval_monomial (k j : ℕ) (c : ℝ) : lEval z K k (monomial j c) = lMonom z K j k * c := by
  rw [lEval, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
  · rfl
  · simp

theorem lEval_X_mul_succ (k : ℕ) (Q : Polynomial ℝ) :
    lEval z K (k + 1) (X * Q) = lEval z K k Q + k * lEval z K (k + 1) Q := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, map_add, hP, hQ, map_add, map_add]; ring
  | monomial j c =>
    rw [X_mul_monomial, lEval_monomial, lEval_monomial, lEval_monomial, lMonom]
    ring

theorem lEval_X_mul_zero (Q : Polynomial ℝ) : lEval z K 0 (X * Q) = z * lEval z K 0 Q := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, map_add, hP, hQ, map_add]; ring
  | monomial j c =>
    rw [X_mul_monomial, lEval_monomial, lEval_monomial, lMonom]
    ring

theorem lEval_X_sub_C_mul_succ (k : ℕ) (ρ : ℝ) (Q : Polynomial ℝ) :
    lEval z K (k + 1) ((X - C ρ) * Q) = lEval z K k Q + (k - ρ) * lEval z K (k + 1) Q := by
  rw [sub_mul, map_sub, lEval_X_mul_succ, C_mul', map_smul, smul_eq_mul]
  ring

theorem lMonom_zero_right (j : ℕ) : lMonom z K j 0 = z ^ j := by
  induction j with
  | zero => simp [lMonom, fallingProdR]
  | succ j ih => rw [lMonom, ih, pow_succ]; ring

theorem lEval_zero (Q : Polynomial ℝ) : lEval z K 0 Q = Q.eval z := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, hP, hQ, eval_add]
  | monomial j c => rw [lEval_monomial, lMonom_zero_right, eval_monomial]; ring

theorem lEval_X_sub_C_mul_zero (ρ : ℝ) (Q : Polynomial ℝ) :
    lEval z K 0 ((X - C ρ) * Q) = (z - ρ) * lEval z K 0 Q := by
  rw [lEval_zero, lEval_zero, eval_mul, eval_sub, eval_X, eval_C]

theorem lEval_one (k : ℕ) : lEval z K k 1 = if k ≤ K then (fallingProdR z k)⁻¹ else 0 := by
  rw [← monomial_zero_one, lEval_monomial, mul_one, lMonom]

theorem fallingProdR_succ (x : ℝ) (k : ℕ) : fallingProdR x (k + 1) = fallingProdR x k *
    (x - k) := by
  rw [fallingProdR, prod_range_succ]; rfl

/-- For `k ≤ K` the functional is evaluation at `z`. -/
theorem lMonom_of_le (hz : ∀ i < K, z - i ≠ 0) :
    ∀ j k, k ≤ K → lMonom z K j k = z ^ j / fallingProdR z k
  | 0, k, hk => by rw [lMonom, ite_eq_left_iff.2 (fun h => absurd hk h), pow_zero, one_div]
  | j + 1, 0, _ => by
    rw [lMonom, lMonom_of_le hz j 0 (Nat.zero_le _)]
    simp [fallingProdR, pow_succ]
    ring
  | j + 1, k + 1, hk => by
    rw [lMonom, lMonom_of_le hz j k (by omega), lMonom_of_le hz j (k + 1) hk, fallingProdR_succ]
    have hF : fallingProdR z k ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi =>
      hz i (by have := Finset.mem_range.1 hi; omega)
    have hk' : z - k ≠ 0 := hz k (by omega)
    field_simp
    ring

theorem lEval_of_le (hz : ∀ i < K, z - i ≠ 0) {k : ℕ} (hk : k ≤ K) (Q : Polynomial ℝ) :
    lEval z K k Q = Q.eval z / fallingProdR z k := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, hP, hQ, eval_add, add_div]
  | monomial j c => rw [lEval_monomial, lMonom_of_le hz j k hk, eval_monomial]; ring

theorem lMonom_eq_zero : ∀ j k, K + j < k → lMonom z K j k = 0
  | 0, k, hk => by rw [lMonom, ite_eq_right_iff.2 (fun h => absurd h (by omega))]
  | j + 1, 0, hk => by omega
  | j + 1, k + 1, hk => by
    rw [lMonom, lMonom_eq_zero j k (by omega), lMonom_eq_zero j (k + 1) (by omega)]; ring

theorem lEval_eq_zero {k : ℕ} (Q : Polynomial ℝ) (hk : K + Q.natDegree < k) :
    lEval z K k Q = 0 := by
  rw [lEval, Polynomial.lsum_apply, Polynomial.sum_def]
  refine Finset.sum_eq_zero fun j hj => ?_
  have := Polynomial.le_natDegree_of_mem_supp j hj
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  rw [lMonom_eq_zero j k (by omega), zero_smul]

/-- Multiplying by the missing factors `(u - k) ⋯ (u - (M - 1))` raises the pole index. -/
theorem lEval_mul_prod_Ico (Q : Polynomial ℝ) {k M : ℕ} (hkM : k ≤ M) :
    lEval z K M (Q * ∏ j ∈ Ico k M, (X - C (j : ℝ))) = lEval z K k Q := by
  induction M, hkM using Nat.le_induction with
  | base => simp
  | succ M hkM ih =>
    rw [prod_Ico_succ_top hkM, ← mul_assoc, mul_comm, lEval_X_sub_C_mul_succ, sub_self, zero_mul,
      add_zero, ih]

theorem fallingProdR_mul_prod_Ico (x : ℝ) {k M : ℕ} (hkM : k ≤ M) :
    fallingProdR x k * ∏ j ∈ Ico k M, (x - j) = fallingProdR x M := by
  rw [fallingProdR, fallingProdR, prod_range_mul_prod_Ico _ hkM]

/-- **Invariance under rational identities.** If `∑ c_i Q_i(u) / u^{\underline{k_i}} = R(u)` for all
large integers `u`, then `∑ c_i L[Q_i / u^{\underline{k_i}}] = R(z)`. -/
theorem sum_lEval_eq_of_eventually {ι : Type*} (s : Finset ι) (c : ι → ℝ) (Q : ι → Polynomial ℝ)
    (k : ι → ℕ) (R : Polynomial ℝ) (M N : ℕ) (hkM : ∀ i ∈ s, k i ≤ M)
    (h : ∀ u : ℕ, N ≤ u → ∑ i ∈ s, c i * (Q i).eval (u : ℝ) / fallingProdR u (k i) =
      R.eval (u : ℝ)) :
    ∑ i ∈ s, c i * lEval z K (k i) (Q i) = R.eval z := by
  set T : Polynomial ℝ := ∑ i ∈ s, c i • (Q i * ∏ j ∈ Ico (k i) M, (X - C (j : ℝ))) with hT
  have hTL : lEval z K M T = ∑ i ∈ s, c i * lEval z K (k i) (Q i) := by
    rw [hT, map_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [map_smul, lEval_mul_prod_Ico _ (hkM i hi),
      smul_eq_mul]
  have hTR : T = R * ∏ j ∈ Ico 0 M, (X - C (j : ℝ)) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => ?_
    obtain ⟨u0, hu0⟩ := exists_nat_gt b
    set u := max u0 (max N M) with hu
    have hNu : N ≤ u := le_trans (le_max_left N M) (le_max_right _ _)
    have hMu : M ≤ u := le_trans (le_max_right N M) (le_max_right _ _)
    have hbu : b < u := lt_of_lt_of_le hu0 (by exact_mod_cast le_max_left u0 (max N M))
    have hu1 : b < (u : ℝ) := hbu
    refine absurd (hb (show (u : ℝ) ∈ _ from ?_)) (not_le.2 hu1)
    simp only [Set.mem_ofPred_eq]
    have hfall : ∀ k' ≤ M, fallingProdR (u : ℝ) k' ≠ 0 := fun k' hk' =>
      Finset.prod_ne_zero_iff.2 fun i hi => by
        have := Finset.mem_range.1 hi
        have : (i : ℝ) < u := by exact_mod_cast (show i < u by omega)
        linarith
    rw [eval_mul, eval_prod, hT, eval_finsetSum, ← h u hNu, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eval_smul, eval_mul, eval_prod, smul_eq_mul]
    simp only [eval_sub, eval_X, eval_C]
    have h1 := fallingProdR_mul_prod_Ico (u : ℝ) (hkM i hi)
    have h2 := fallingProdR_mul_prod_Ico (u : ℝ) (Nat.zero_le M)
    rw [fallingProdR, Finset.prod_range_zero, one_mul] at h2
    rw [h2, ← h1]
    have := hfall (k i) (hkM i hi)
    field_simp
  rw [← hTL, hTR, lEval_mul_prod_Ico _ (Nat.zero_le M), lEval_zero]

end Functional

section RectangleTests

/-- The rectangle-test polynomial `F_{d,l}(u - a)` as a polynomial in `u`. -/
@[expose] noncomputable def rectPoly (a : ℝ) (d l : ℕ) : Polynomial ℝ :=
  C ((-1) ^ d) * (∏ i ∈ range d, (X - C (a + i))) * ∏ i ∈ range l, (X - C (a - 1 - i))

theorem eval_rectPoly (a : ℝ) (d l : ℕ) (u : ℝ) : (rectPoly a d l).eval u = rectF d l (u - a) := by
  simp only [rectPoly, rectF, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun i _ => by ring
  · exact Finset.prod_congr rfl fun i _ => by ring

/-- Every function in the rectangle cone is a polynomial whose image under a linear functional
that is
nonnegative on the rectangle polynomials is nonnegative. -/
theorem exists_poly_of_inRectCone (Φ : Polynomial ℝ →ₗ[ℝ] ℝ) (a : ℝ) {d D : ℕ} {f : ℝ → ℝ}
    (hf : InRectCone d D f) (hΦ : ∀ d', d ≤ d' → d' ≤ D → 0 ≤ Φ (rectPoly a d' (D - d'))) :
    ∃ P : Polynomial ℝ, (∀ u, P.eval u = f (u - a)) ∧ 0 ≤ Φ P := by
  induction hf with
  | zero => exact ⟨0, fun u => by simp, by simp⟩
  | @gen d' h₁ h₂ => exact ⟨rectPoly a d' (D - d'), fun u => eval_rectPoly a d' _ u, hΦ d' h₁ h₂⟩
  | add _ _ ihf ihg =>
    obtain ⟨P, hP, hP0⟩ := ihf
    obtain ⟨Q, hQ, hQ0⟩ := ihg
    exact ⟨P + Q, fun u => by simp [hP, hQ], by rw [map_add]; exact add_nonneg hP0 hQ0⟩
  | @smul g c hc _ ih =>
    obtain ⟨P, hP, hP0⟩ := ih
    exact ⟨c • P, fun u => by simp [hP], by rw [map_smul, smul_eq_mul]; exact mul_nonneg hc hP0⟩

/-- **Rectangle transfer for polynomials.** If a linear functional is nonnegative on the rectangle
polynomials `F_{d', d+m-d'}`, `d' ≥ d`, then its value on the tail polynomial
`(-1)^d (u-a)^{\underline d} ∏_j (u - a + c_j)`, `c_j ≥ j + 1`, is at least its value on
`F_{d,m}`. -/
theorem rectPoly_le_of_tail (Φ : Polynomial ℝ →ₗ[ℝ] ℝ) (a : ℝ) (d m : ℕ) (c : ℕ → ℝ)
    (hc : ∀ j < m, (j : ℝ) + 1 ≤ c j)
    (hΦ : ∀ d', d ≤ d' → d' ≤ d + m → 0 ≤ Φ (rectPoly a d' (d + m - d'))) (Q : Polynomial ℝ)
    (hQ : ∀ u, Q.eval u = (-1) ^ d * (∏ i ∈ range d, (u - a - i)) *
      ∏ j ∈ range m, (u - a + c j)) :
    Φ (rectPoly a d m) ≤ Φ Q := by
  obtain ⟨P, hP, hP0⟩ := exists_poly_of_inRectCone Φ a (rectTransfer d m c hc) hΦ
  have hQP : Q = rectPoly a d m + P := by
    refine Polynomial.funext fun u => ?_
    rw [eval_add, hP, eval_rectPoly, hQ]
    have : ∀ i : ℕ, u - a - i = (u - a) - i := fun i => rfl
    ring
  rw [hQP, map_add]
  linarith

end RectangleTests

section WidthTwenty

variable {a r : ℕ}

/-- The point `z = a - 1/2` in `paper/paper.tex`. -/
@[expose] noncomputable def zPt (a : ℕ) : ℝ := (a : ℝ) - 1 / 2

theorem fallingProdR_pos (ha : 20 * r ≤ a) {s : ℕ} (hs : s ≤ 6 * r) :
    0 < fallingProdR (zPt a) s := by
  refine Finset.prod_pos fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have : (i : ℝ) + 1 ≤ a := by exact_mod_cast (show i + 1 ≤ a by omega)
  rw [zPt]
  linarith

theorem zPt_sub_ne (ha : 20 * r ≤ a) : ∀ i < 5 * r, zPt a - i ≠ 0 := by
  intro i hi
  have : (i : ℝ) + 1 ≤ a := by exact_mod_cast (show i + 1 ≤ a by omega)
  rw [zPt]
  linarith

/-- The bound `|L[P / u^{\underline s}]| ≤ M / z^{\underline s}` for `s ≤ 6r`. -/
@[expose] def GoodBound (a r : ℕ) (P : Polynomial ℝ) (M : ℝ) : Prop :=
  ∀ s ≤ 6 * r, |lEval (zPt a) (5 * r) s P| ≤ M / fallingProdR (zPt a) s

theorem goodBound_one (ha : 20 * r ≤ a) : GoodBound a r 1 1 := by
  intro s hs
  have hF := fallingProdR_pos ha hs
  rw [lEval_one]
  split_ifs
  · rw [abs_of_pos (inv_pos.2 hF), one_div]
  · simp only [abs_zero]
    positivity

theorem goodBound_X_sub_C_mul (hr : 1 ≤ r) (ha : 20 * r ≤ a) {P : Polynomial ℝ} {M : ℝ}
    (hP : GoodBound a r P M) {ρ : ℝ} (hρ1 : (a : ℝ) - r ≤ ρ) (hρ2 : ρ ≤ a + r) :
    GoodBound a r ((X - C ρ) * P) ((2 * a + r) * M) := by
  have hM : 0 ≤ M := by
    have h0 := hP 0 (Nat.zero_le _)
    simp only [fallingProdR, Finset.range_zero, Finset.prod_empty, div_one] at h0
    exact (abs_nonneg _).trans h0
  have har : (20 : ℝ) * r ≤ a := by exact_mod_cast ha
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  intro s hs
  rcases s with _ | s
  · rw [lEval_X_sub_C_mul_zero, abs_mul]
    have h0 := hP 0 (Nat.zero_le _)
    simp only [fallingProdR, Finset.range_zero, Finset.prod_empty, div_one] at h0 ⊢
    have hzr : |zPt a - ρ| ≤ 2 * a + r := by
      rw [abs_le, zPt]
      constructor <;> linarith
    exact mul_le_mul hzr h0 (abs_nonneg _) (by linarith)
  · have hF := fallingProdR_pos ha (show s ≤ 6 * r by omega)
    have hF1 := fallingProdR_pos ha hs
    have hs' : (s : ℝ) + 1 ≤ 6 * r := by exact_mod_cast hs
    have hzs : 0 < zPt a - s := by rw [zPt]; linarith
    rw [lEval_X_sub_C_mul_succ]
    have h1 := hP s (by omega)
    have h2 := hP (s + 1) hs
    have hρs : |(s : ℝ) - ρ| = ρ - s := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have hsplit : M / fallingProdR (zPt a) s = M * (zPt a - s) / fallingProdR (zPt a) (s + 1) := by
      rw [fallingProdR_succ]
      field_simp
    calc |lEval (zPt a) (5 * r) s P + (s - ρ) * lEval (zPt a) (5 * r) (s + 1) P|
        ≤ |lEval (zPt a) (5 * r) s P| + |(s : ℝ) - ρ| * |lEval (zPt a) (5 * r) (s + 1) P| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ M * (zPt a - s) / fallingProdR (zPt a) (s + 1) +
          (ρ - s) * (M / fallingProdR (zPt a) (s + 1)) := by
          rw [← hsplit, hρs]
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by linarith))
      _ = M * ((zPt a - s) + (ρ - s)) / fallingProdR (zPt a) (s + 1) := by ring
      _ ≤ M * (2 * a + r) / fallingProdR (zPt a) (s + 1) := by
          refine div_le_div_of_nonneg_right ?_ hF1.le
          refine mul_le_mul_of_nonneg_left ?_ hM
          rw [zPt]
          have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
          linarith
      _ = (2 * a + r) * M / fallingProdR (zPt a) (s + 1) := by ring

theorem goodBound_C_mul {P : Polynomial ℝ} {M : ℝ} (hP : GoodBound a r P M) (c : ℝ) :
    GoodBound a r (C c * P) (|c| * M) := by
  intro s hs
  rw [C_mul', map_smul, smul_eq_mul, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hP s hs) (abs_nonneg c)

theorem goodBound_rectPoly (hr : 1 ≤ r) (ha : 20 * r ≤ a) {d l : ℕ} (hd : d ≤ r) (hl : l ≤ r) :
    GoodBound a r (rectPoly a d l) ((2 * a + r) ^ (d + l)) := by
  have hA : ∀ e ≤ d, GoodBound a r (∏ i ∈ range e, (X - C ((a : ℝ) + i))) ((2 * a + r) ^ e) := by
    intro e he
    induction e with
    | zero => simpa using goodBound_one ha
    | succ e ih =>
      rw [prod_range_succ, mul_comm, pow_succ, mul_comm _ ((2 : ℝ) * a + r)]
      refine goodBound_X_sub_C_mul hr ha (ih (by omega)) ?_ ?_
      · have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      · have : (e : ℝ) + 1 ≤ r := by exact_mod_cast (show e + 1 ≤ r by omega)
        linarith
  have hB : ∀ e ≤ l, GoodBound a r ((∏ i ∈ range d, (X - C ((a : ℝ) + i))) *
      ∏ i ∈ range e, (X - C ((a : ℝ) - 1 - i))) ((2 * a + r) ^ (d + e)) := by
    intro e he
    induction e with
    | zero => simpa using hA d le_rfl
    | succ e ih =>
      rw [prod_range_succ, ← mul_assoc, mul_comm _ (X - C _), ← add_assoc, pow_succ,
        mul_comm _ ((2 : ℝ) * a + r)]
      refine goodBound_X_sub_C_mul hr ha (ih (by omega)) ?_ ?_
      · have : (e : ℝ) + 1 ≤ r := by exact_mod_cast (show e + 1 ≤ r by omega)
        linarith
      · have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
  have h := goodBound_C_mul (hB l le_rfl) ((-1) ^ d)
  rw [abs_pow, abs_neg, abs_one, one_pow, one_mul, ← mul_assoc] at h
  exact h

theorem natDegree_rectPoly_le (a : ℝ) (d l : ℕ) : (rectPoly a d l).natDegree ≤ d + l := by
  unfold rectPoly
  refine (natDegree_mul_le).trans ?_
  have h1 := natDegree_C_mul_le ((-1 : ℝ) ^ d) (∏ i ∈ range d, (X - C (a + i)))
  have h2 : (∏ i ∈ range d, (X - C (a + (i : ℝ)))).natDegree ≤ d := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      le_refl]
  have h3 : (∏ i ∈ range l, (X - C (a - 1 - (i : ℝ)))).natDegree ≤ l := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      le_refl]
  omega

/-- `r^{\overline k} ≤ (4r)^k` for `k ≤ 6r` (arithmetic–geometric mean, paired). -/
theorem risingProdR_le (r k : ℕ) (hk : k ≤ 6 * r) : risingProdR r k ≤ (4 * r) ^ k := by
  have h0 : 0 ≤ risingProdR r k := Finset.prod_nonneg fun i _ => by positivity
  have hsq : risingProdR r k ^ 2 ≤ ((4 * r : ℝ) ^ k) ^ 2 := by
    have hrefl : risingProdR r k = ∏ i ∈ range k, ((r : ℝ) + ((k - 1 - i : ℕ) : ℝ)) :=
      (Finset.prod_range_reflect (fun i : ℕ => (r : ℝ) + i) k).symm
    calc risingProdR r k ^ 2 = risingProdR r k * risingProdR r k := sq _
      _ = ∏ i ∈ range k, (((r : ℝ) + i) * ((r : ℝ) + ((k - 1 - i : ℕ) : ℝ))) := by
          conv_lhs => arg 2; rw [hrefl]
          rw [risingProdR, ← Finset.prod_mul_distrib]
      _ ≤ ∏ i ∈ range k, ((4 * r : ℝ) ^ 2) := by
          refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          have hcast : ((k - 1 - i : ℕ) : ℝ) = (k : ℝ) - 1 - i := by
            rw [Nat.cast_sub (by omega : i ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          rw [hcast]
          have hk' : (k : ℝ) ≤ 6 * r := by exact_mod_cast hk
          have hi'' : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi'
          have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          set x : ℝ := r + i
          set y : ℝ := r + (k - 1 - i)
          have hxy : x + y ≤ 8 * r := by simp only [x, y]; linarith
          have hxy0 : 0 ≤ x + y := by simp only [x, y]; linarith
          nlinarith [sq_nonneg (x - y), mul_le_mul hxy hxy hxy0 (by linarith : (0 : ℝ) ≤ 8 * r)]
      _ = ((4 * r : ℝ) ^ k) ^ 2 := by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← pow_mul, mul_comm 2 k]
  exact (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num)).1 hsq

theorem fallingProdR_ge (hr : 1 ≤ r) (ha : 20 * r ≤ a) {k : ℕ} (hk : k ≤ 6 * r) :
    ((a : ℝ) - 6 * r) ^ k ≤ fallingProdR (zPt a) k := by
  have har : (20 : ℝ) * r ≤ a := by exact_mod_cast ha
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  calc ((a : ℝ) - 6 * r) ^ k = ∏ i ∈ range k, ((a : ℝ) - 6 * r) := by
        rw [Finset.prod_const, Finset.card_range]
    _ ≤ fallingProdR (zPt a) k := by
        refine Finset.prod_le_prod₀ (fun i _ => by linarith) fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        have : (i : ℝ) + 1 ≤ 6 * r := by exact_mod_cast (show i + 1 ≤ 6 * r by omega)
        rw [zPt]
        linarith

/-- **The estimate in `paper/paper.tex` for crossings `5r < k ≤ 6r`**:
`r^{\overline k} (2a + r)^r ≤ (r / 4e)^r (a - 1/2)^{\underline k}` when `a ≥ 20 r`. -/
theorem risingProdR_mul_pow_le (hr : 1 ≤ r) (ha : 20 * r ≤ a) {k : ℕ} (hk1 : 5 * r ≤ k)
    (hk2 : k ≤ 6 * r) :
    risingProdR r k * (2 * a + r) ^ r ≤ (r / (4 * Real.exp 1)) ^ r * fallingProdR (zPt a) k := by
  have har : (20 : ℝ) * r ≤ a := by exact_mod_cast ha
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  set C : ℝ := a / r with hCdef
  have hC : 20 ≤ C := by rw [hCdef, le_div_iff₀ hr0]; linarith
  have hb := widthDrop_bracket_lt_one hC
  have ha6 : 0 < (a : ℝ) - 6 * r := by linarith
  set q : ℝ := 4 * r / (a - 6 * r) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one ha6]; linarith
  have hqC : 4 / (C - 6) = q := by
    rw [hq, hCdef]
    field_simp
  have h2C : 2 * C + 1 = (2 * a + r) / r := by rw [hCdef]; field_simp
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have key : (2 * a + r) * q ^ 5 ≤ r / (4 * Real.exp 1) := by
    rw [hqC, h2C] at hb
    rw [le_div_iff₀ (by positivity)]
    have : 4 * Real.exp 1 * ((2 * a + r) / r) * q ^ 5 * r =
        (2 * a + r) * q ^ 5 * (4 * Real.exp 1) := by field_simp
    nlinarith
  have h4r : (4 * r : ℝ) ^ k = q ^ k * ((a : ℝ) - 6 * r) ^ k := by
    rw [← mul_pow, hq, div_mul_cancel₀ _ ha6.ne']
  have hqk : q ^ k ≤ q ^ (5 * r) := pow_le_pow_of_le_one hq0 hq1 hk1
  calc risingProdR r k * (2 * a + r) ^ r ≤ (4 * r : ℝ) ^ k * (2 * a + r) ^ r :=
        mul_le_mul_of_nonneg_right (risingProdR_le r k hk2) (by positivity)
    _ = q ^ k * ((a : ℝ) - 6 * r) ^ k * (2 * a + r) ^ r := by rw [h4r]
    _ ≤ q ^ (5 * r) * ((a : ℝ) - 6 * r) ^ k * (2 * a + r) ^ r := by
        gcongr
    _ = ((2 * a + r) * q ^ 5) ^ r * ((a : ℝ) - 6 * r) ^ k := by
        rw [mul_pow, ← pow_mul, mul_comm 5 r]; ring
    _ ≤ (r / (4 * Real.exp 1)) ^ r * ((a : ℝ) - 6 * r) ^ k := by
        gcongr
    _ ≤ (r / (4 * Real.exp 1)) ^ r * fallingProdR (zPt a) k := by
        gcongr
        exact fallingProdR_ge hr ha hk2

theorem factorial_div_two_pow_le (m : ℕ) :
    (m.factorial : ℝ) / 2 ^ m ≤ ∏ i ∈ range m, ((1 : ℝ) / 2 + i) := by
  calc (m.factorial : ℝ) / 2 ^ m = ∏ i ∈ range m, (((i : ℝ) + 1) / 2) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
          ← Finset.prod_range_add_one_eq_factorial]
        push_cast
        rfl
    _ ≤ ∏ i ∈ range m, ((1 : ℝ) / 2 + i) := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        linarith

/-- `F_{d,l}(-1/2) ≥ (r / 4e)^r` for `d + l = r`. -/
theorem pow_le_eval_rectPoly {d l : ℕ} (hdl : d + l = r) :
    (r / (4 * Real.exp 1)) ^ r ≤ (rectPoly a d l).eval (zPt a) := by
  have hval : (rectPoly a d l).eval (zPt a) =
      (∏ i ∈ range d, ((1 : ℝ) / 2 + i)) * ∏ i ∈ range l, ((1 : ℝ) / 2 + i) := by
    rw [eval_rectPoly, rectF, zPt]
    have h1 : ∏ i ∈ range d, ((a : ℝ) - 1 / 2 - a - i) = (-1) ^ d * ∏ i ∈ range d, ((1 : ℝ) / 2 +
      i) := by
      rw [show ∏ i ∈ range d, ((a : ℝ) - 1 / 2 - a - i) = ∏ i ∈ range d, (-((1 : ℝ) / 2 + i)) from
        Finset.prod_congr rfl fun i _ => by ring, Finset.prod_neg, Finset.card_range]
    have h2 : ∏ i ∈ range l, ((a : ℝ) - 1 / 2 - a + 1 + i) = ∏ i ∈ range l, ((1 : ℝ) / 2 + i) :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [h1, h2, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [hval]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hfac := Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
  rw [← Real.exp_one_pow] at hfac
  have hch : (r.factorial : ℝ) ≤ 2 ^ r * (d.factorial * l.factorial) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ r by omega)
    rw [show r - d = l by omega] at h
    have h2 := Nat.choose_le_two_pow r d
    have : (r.factorial : ℝ) = (r.choose d : ℝ) * d.factorial * l.factorial := by
      rw [← h]; push_cast; ring
    rw [this, mul_assoc]
    gcongr
    exact_mod_cast h2
  have hd := factorial_div_two_pow_le d
  have hl := factorial_div_two_pow_le l
  have hrf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  calc (r / (4 * Real.exp 1) : ℝ) ^ r = (r : ℝ) ^ r / r.factorial * (r.factorial / 4 ^ r) /
        Real.exp 1 ^ r := by
        rw [div_pow, mul_pow]; field_simp
    _ ≤ Real.exp 1 ^ r * (r.factorial / 4 ^ r) / Real.exp 1 ^ r := by gcongr
    _ = r.factorial / 4 ^ r := by field_simp
    _ ≤ 2 ^ r * (d.factorial * l.factorial) / 4 ^ r := by gcongr
    _ = (d.factorial / 2 ^ d) * (l.factorial / 2 ^ l) := by
        rw [← hdl, pow_add, pow_add, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow]
        field_simp
    _ ≤ _ := by gcongr

theorem risingProdR_le_fallingProdR (hr : 1 ≤ r) (ha : 20 * r ≤ a) {k : ℕ} (hk : k ≤ 5 * r) :
    risingProdR r k ≤ fallingProdR (zPt a) k := by
  have har : (20 : ℝ) * r ≤ a := by exact_mod_cast ha
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have : (i : ℝ) + 1 ≤ 5 * r := by exact_mod_cast (show i + 1 ≤ 5 * r by omega)
  rw [zPt]
  linarith

/-- The crossing test for a polynomial with the bounds of a rectangle polynomial. -/
theorem crossing_test (hr : 1 ≤ r) (ha : 20 * r ≤ a) (F : Polynomial ℝ)
    (hgood : GoodBound a r F ((2 * a + r) ^ r)) (hdeg : F.natDegree ≤ r)
    (hlow : (r / (4 * Real.exp 1)) ^ r ≤ F.eval (zPt a)) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ F.eval (zPt a) - (-1) ^ k * risingProdR r k * lEval (zPt a) (5 * r) k F := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hFz : 0 < F.eval (zPt a) := lt_of_lt_of_le (by positivity) hlow
  have hR0 : 0 ≤ risingProdR r k := Finset.prod_nonneg fun i _ => by positivity
  have habs : ∀ x : ℝ, (-1) ^ k * risingProdR r k * x ≤ risingProdR r k * |x| := fun x => by
    calc (-1) ^ k * risingProdR r k * x ≤ |(-1) ^ k * risingProdR r k * x| := le_abs_self _
      _ = risingProdR r k * |x| := by rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_of_nonneg hR0]
  by_cases hk5 : k ≤ 5 * r
  · have hF := fallingProdR_pos ha (show k ≤ 6 * r by omega)
    rw [lEval_of_le (zPt_sub_ne ha) hk5]
    have h1 := habs (F.eval (zPt a) / fallingProdR (zPt a) k)
    rw [abs_of_pos (div_pos hFz hF)] at h1
    have h2 : risingProdR r k * (F.eval (zPt a) / fallingProdR (zPt a) k) ≤ F.eval (zPt a) := by
      rw [mul_div_assoc', div_le_iff₀ hF]
      exact mul_le_mul_of_nonneg_right (risingProdR_le_fallingProdR hr ha hk5) hFz.le |>.trans_eq
        (mul_comm _ _)
    linarith
  by_cases hk6 : k ≤ 6 * r
  · have hF := fallingProdR_pos ha hk6
    have h1 := habs (lEval (zPt a) (5 * r) k F)
    have h2 := hgood k hk6
    have h3 := risingProdR_mul_pow_le hr ha (show 5 * r ≤ k by omega) hk6
    have h4 : risingProdR r k * |lEval (zPt a) (5 * r) k F| ≤ (r / (4 * Real.exp 1)) ^ r := by
      calc risingProdR r k * |lEval (zPt a) (5 * r) k F| ≤
            risingProdR r k * ((2 * a + r) ^ r / fallingProdR (zPt a) k) :=
            mul_le_mul_of_nonneg_left h2 hR0
        _ ≤ (r / (4 * Real.exp 1)) ^ r := by
            rw [mul_div_assoc', div_le_iff₀ hF]; exact h3
    linarith
  · rw [lEval_eq_zero F (by omega), mul_zero, sub_zero]
    exact hFz.le

theorem rect_crossing_test (hr : 1 ≤ r) (ha : 20 * r ≤ a) {d : ℕ} (hd : d ≤ r) {k : ℕ}
    (hk : 1 ≤ k) :
    0 ≤ (rectPoly a d (r - d)).eval (zPt a) -
      (-1) ^ k * risingProdR r k * lEval (zPt a) (5 * r) k (rectPoly a d (r - d)) := by
  have hg := goodBound_rectPoly hr ha hd (Nat.sub_le r d)
  rw [show d + (r - d) = r by omega] at hg
  exact crossing_test hr ha _ hg ((natDegree_rectPoly_le _ _ _).trans (by omega))
    (pow_le_eval_rectPoly (by omega)) hk

/-- **The tail tests for a general tail at `a ≥ 20 r`.** For
`Q(u) = (-1)^d (u - a)^{\underline d} ∏_{j<m} (u - a + c_j)` with `d + m = r` and `c_j ≥ j + 1`:
`Q(a - 1/2) > 0`, and `Q(z) - (-1)^k r^{\overline k} L[Q / u^{\underline k}] ≥ 0` for all `k ≥
1`. -/
theorem tail_tests (hr : 1 ≤ r) (ha : 20 * r ≤ a) (d m : ℕ) (hdm : d + m = r) (c : ℕ → ℝ)
    (hc : ∀ j < m, (j : ℝ) + 1 ≤ c j) (Q : Polynomial ℝ)
    (hQ : ∀ u, Q.eval u = (-1) ^ d * (∏ i ∈ range d, (u - a - i)) *
      ∏ j ∈ range m, (u - a + c j)) :
    0 < Q.eval (zPt a) ∧ ∀ k, 1 ≤ k →
      0 ≤ Q.eval (zPt a) - (-1) ^ k * risingProdR r k * lEval (zPt a) (5 * r) k Q := by
  have hpos : ∀ d', d ≤ d' → d' ≤ d + m →
      0 ≤ Polynomial.leval (zPt a) (rectPoly a d' (d + m - d')) := fun d' _ h2 => by
    rw [Polynomial.leval_apply]
    exact le_trans (by have : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1; positivity)
      (pow_le_eval_rectPoly (r := r) (by omega))
  refine ⟨?_, fun k hk => ?_⟩
  · have h := rectPoly_le_of_tail (Polynomial.leval (zPt a)) a d m c hc hpos Q hQ
    rw [Polynomial.leval_apply, Polynomial.leval_apply] at h
    have h0 : 0 < (rectPoly a d m).eval (zPt a) := by
      refine lt_of_lt_of_le ?_ (pow_le_eval_rectPoly (r := r) hdm)
      have : (0 : ℝ) < r := by exact_mod_cast hr
      have : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      positivity
    linarith
  · set Φ : Polynomial ℝ →ₗ[ℝ] ℝ := Polynomial.leval (zPt a) -
      ((-1) ^ k * risingProdR r k) • lEval (zPt a) (5 * r) k with hΦ
    have hΦapp : ∀ P, Φ P = P.eval (zPt a) -
        (-1) ^ k * risingProdR r k * lEval (zPt a) (5 * r) k P := fun P => by
      rw [hΦ, LinearMap.sub_apply, LinearMap.smul_apply, Polynomial.leval_apply, smul_eq_mul]
    have hrect : ∀ d', d ≤ d' → d' ≤ d + m → 0 ≤ Φ (rectPoly a d' (d + m - d')) := fun d' _ h2 => by
      rw [hΦapp, hdm]
      exact rect_crossing_test hr ha (by omega) hk
    have h := rectPoly_le_of_tail Φ a d m c hc hrect Q hQ
    have h0 := hrect d le_rfl (by omega)
    rw [show d + m - d = m by omega] at h0
    rw [← hΦapp]
    linarith
end WidthTwenty

end PartThree

section PartTwo

open Finset Polynomial

section DiagramRows

theorem le_iff_rowLen_le (B N : YoungDiagram) : B ≤ N ↔ ∀ i, B.rowLen i ≤ N.rowLen i := by
  constructor
  · intro h i
    by_contra hlt
    push Not at hlt
    have h1 : (i, N.rowLen i) ∈ B := YoungDiagram.mem_iff_lt_rowLen.2 hlt
    have h2 := YoungDiagram.mem_iff_lt_rowLen.1 (h h1)
    omega
  · intro h x hx
    obtain ⟨i, j⟩ := x
    exact YoungDiagram.mem_iff_lt_rowLen.2
      (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.1 hx) (h i))

theorem isHorizStripOver_iff_rowLen (B N : YoungDiagram) :
    IsHorizStripOver B N ↔
      (∀ i, B.rowLen i ≤ N.rowLen i) ∧ ∀ i, N.rowLen (i + 1) ≤ B.rowLen i := by
  rw [← interlaces_iff_isHorizStripOver, Interlaces, le_iff_rowLen_le]

theorem rowLen_eq_zero_iff_colLen_le (N : YoungDiagram) (R : ℕ) :
    N.rowLen R = 0 ↔ N.colLen 0 ≤ R := by
  have h1 : (R, 0) ∈ N ↔ 0 < N.rowLen R := YoungDiagram.mem_iff_lt_rowLen
  have h2 : (R, 0) ∈ N ↔ R < N.colLen 0 := YoungDiagram.mem_iff_lt_colLen
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have := h1.1 (h2.2 h')
    omega
  · intro h
    by_contra h'
    have := h2.1 (h1.2 (Nat.pos_of_ne_zero h'))
    omega

theorem fst_lt_of_mem {N : YoungDiagram} {R : ℕ} (hN : N.colLen 0 ≤ R) {x : ℕ × ℕ}
    (hx : x ∈ N) : x.1 < R := by
  obtain ⟨i, j⟩ := x
  have h1 := YoungDiagram.mem_iff_lt_colLen.1 hx
  have h2 := N.colLen_anti 0 j (Nat.zero_le _)
  simp only
  omega

/-- A product over a skew diagram `N / B`, row by row. -/
theorem prod_cells_sdiff {M : Type*} [CommMonoid M] (B N : YoungDiagram) (R : ℕ)
    (hN : N.colLen 0 ≤ R) (f : ℕ × ℕ → M) :
    ∏ x ∈ N.cells \ B.cells, f x = ∏ i ∈ range R, ∏ j ∈ Ico (B.rowLen i) (N.rowLen i), f (i,
      j) := by
  refine Finset.prod_finset_product _ _ _ fun x => ?_
  obtain ⟨i, j⟩ := x
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, Finset.mem_range, Finset.mem_Ico]
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fst_lt_of_mem hN (YoungDiagram.mem_iff_lt_rowLen.2 h1), h2, h1⟩
  · rintro ⟨-, h2, h1⟩
    exact ⟨h1, h2⟩

theorem card_eq_sum_rowLen (N : YoungDiagram) (R : ℕ) (hN : N.colLen 0 ≤ R) :
    N.card = ∑ i ∈ range R, N.rowLen i := by
  rw [YoungDiagram.card, Finset.card_eq_sum_ones,
    Finset.sum_finset_product _ (range R) (fun i => range (N.rowLen i)) ?_]
  · simp
  · rintro ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_range]
    rw [YoungDiagram.mem_iff_lt_rowLen]
    constructor
    · intro h
      exact ⟨fst_lt_of_mem hN (YoungDiagram.mem_iff_lt_rowLen.2 h), h⟩
    · rintro ⟨-, h⟩
      exact h

open Classical in
/-- The diagram with rows `f 0, f 1, …` below `R` rows and `W` columns (for antitone `f`). -/
@[expose] noncomputable def diagOfRows (f : ℕ → ℕ) (R W : ℕ) : YoungDiagram where
  cells := ((range R) ×ˢ (range W)).filter fun x => ∀ i ∈ range (x.1 + 1), x.2 < f i
  isLowerSet := by
    intro x y hyx hx
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have hy1 : y.1 ≤ x.1 := hyx.1
    have hy2 : y.2 ≤ x.2 := hyx.2
    refine ⟨⟨by omega, by omega⟩, fun i hi => ?_⟩
    have := h3 i (by omega)
    omega

theorem mem_diagOfRows {f : ℕ → ℕ} {R W : ℕ} {x : ℕ × ℕ} :
    x ∈ diagOfRows f R W ↔ x.1 < R ∧ x.2 < W ∧ ∀ i ≤ x.1, x.2 < f i := by
  rw [← YoungDiagram.mem_cells]
  simp only [diagOfRows, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun i hi => h3 i (by omega)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun i hi => h3 i (by omega)⟩

theorem rowLen_diagOfRows (f : ℕ → ℕ) (R W : ℕ) (hanti : ∀ i, f (i + 1) ≤ f i)
    (hR : ∀ i, R ≤ i → f i = 0) (hW : ∀ i, f i ≤ W) (i : ℕ) :
    (diagOfRows f R W).rowLen i = f i := by
  have ha : Antitone f := antitone_nat_of_succ_le hanti
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_diagOfRows]
  constructor
  · rintro ⟨-, -, h⟩
    exact h i le_rfl
  · intro hj
    refine ⟨?_, lt_of_lt_of_le hj (hW i), fun i' hi' => lt_of_lt_of_le hj (ha hi')⟩
    by_contra h
    push Not at h
    rw [hR i h] at hj
    omega

theorem colLen_diagOfRows_le (f : ℕ → ℕ) (R W : ℕ) : (diagOfRows f R W).colLen 0 ≤ R := by
  by_contra h
  push Not at h
  have := mem_diagOfRows.1 (YoungDiagram.mem_iff_lt_colLen.2 h)
  exact lt_irrefl R this.1

end DiagramRows

section Identity0070

/-- `pp α L = α (α + 1) ⋯ (α + L - 1)`. -/
@[expose] noncomputable def pp (α : ℝ) (L : ℕ) : ℝ := ∏ l ∈ range L, (α + l)

theorem pp_add (α : ℝ) (L₁ L₂ : ℕ) : pp α (L₁ + L₂) = pp α L₁ * pp (α + L₁) L₂ := by
  rw [pp, pp, pp, Finset.prod_range_add]
  congr 1
  exact Finset.prod_congr rfl fun l _ => by push_cast; ring

theorem pp_succ_left (α : ℝ) (L : ℕ) : pp α (L + 1) = α * pp (α + 1) L := by
  rw [pp, pp, Finset.prod_range_succ', mul_comm]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun l _ => by push_cast; ring

theorem prod_Ico_eq_pp (b n i : ℕ) (z : ℝ) :
    ∏ j ∈ Ico b n, (z + (j : ℝ) - i) = pp (z + b - i) (n - b) := by
  rw [Finset.prod_Ico_eq_prod_range, pp]
  exact Finset.prod_congr rfl fun l _ => by push_cast; ring

theorem pp_ne_zero_of_neg {α : ℝ} {L : ℕ} (h : α + L ≤ 1 / 2) : pp α L ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l hl => by
    have := Finset.mem_range.1 hl
    have : (l : ℝ) + 1 ≤ L := by exact_mod_cast this
    linarith

theorem pp_neg (α : ℝ) (L : ℕ) : ∏ l ∈ range L, (-α - l) = (-1) ^ L * pp α L := by
  have h : ∏ l ∈ range L, (-α - l) = ∏ l ∈ range L, (-(α + l)) :=
    Finset.prod_congr rfl fun l _ => by ring
  rw [h, Finset.prod_neg, Finset.card_range, pp]

variable (Λ : YoungDiagram) (r : ℕ)

/-- The rows of the base `β_S` in `paper/paper.tex`: `λ_{i+1} - 1 + [i ∈ S]` for `i < r`. -/
@[expose] def baseRow (S : Finset ℕ) (i : ℕ) : ℕ :=
  if i < r then Λ.rowLen (i + 1) - 1 + (if i ∈ S then 1 else 0) else 0

/-- `β_S` is a partition: its rows do not increase. -/
@[expose] def BaseValid (S : Finset ℕ) : Prop := ∀ i < r, baseRow Λ r S (i + 1) ≤ baseRow Λ r S i

instance (S : Finset ℕ) : Decidable (BaseValid Λ r S) := by
  unfold BaseValid
  infer_instance

/-- The subsets `S ⊆ {0, …, r-1}` with a valid base. -/
@[expose] def validSets : Finset (Finset ℕ) := (range r).powerset.filter (BaseValid Λ r)

/-- The base diagram `β_S`. -/
@[expose] noncomputable def baseDiag (S : Finset ℕ) : YoungDiagram :=
  diagOfRows (baseRow Λ r S) r (Λ.rowLen 0 + 1)

/-- The strip size `p_S = a + r - |S|`. -/
@[expose] def pStrip (S : Finset ℕ) : ℕ := Λ.rowLen 0 + r - S.card

/-- `ρ_i = x_{i+1} = λ_{i+1} - (i + 1)` (0-indexed rows). -/
@[expose] noncomputable def rhoR (i : ℕ) : ℝ := (Λ.rowLen (i + 1) : ℝ) - (i + 1)

/-- `Q_S(u) = (-1)^{r+|S|} (u - a)^{\underline{r-|S|}} ∏_{i ∈ S} (u - x_{i+1})`. -/
@[expose] noncomputable def qPoly (S : Finset ℕ) : Polynomial ℝ :=
  C ((-1) ^ (r + S.card)) * (∏ j ∈ range (r - S.card), (X - C ((Λ.rowLen 0 : ℝ) + j))) *
    ∏ i ∈ S, (X - C (rhoR Λ i))

open Classical in
/-- The real normalized Pieri evaluation on diagrams. -/
@[expose] noncomputable def pieriEvalR (B N : YoungDiagram) (p : ℕ) (z : ℝ) : ℝ :=
  if IsHorizStripOver B N then
    (∏ x ∈ N.cells \ B.cells, (z + (x.2 : ℝ) - (x.1 : ℝ))) / ∏ i ∈ range p, (z + i)
  else 0

/-- The interlacing condition on the row `i` of a base. -/
@[expose] def CondRow (N : YoungDiagram) (i b : ℕ) : Prop :=
  N.rowLen (i + 1) ≤ b ∧ b ≤ N.rowLen i

instance (N : YoungDiagram) (i b : ℕ) : Decidable (CondRow N i b) := by
  unfold CondRow
  infer_instance

/-- The `S`-independent weight `W(N)` in `paper/paper.tex`. -/
@[expose] noncomputable def wN (u : ℝ) (N : YoungDiagram) : ℝ :=
  pp (-(r : ℝ) - u) (N.rowLen r) *
    (∏ i ∈ range r, pp (rhoR Λ i - u) (N.rowLen i + 1 - Λ.rowLen (i + 1))) /
      pp (-u) (Λ.rowLen 0)

variable {Λ r}

theorem one_le_rowLen (hΛ : Λ.colLen 0 = r + 1) {i : ℕ} (hi : i ≤ r) : 1 ≤ Λ.rowLen i := by
  by_contra h
  have h0 : Λ.rowLen i = 0 := by omega
  have := (rowLen_eq_zero_iff_colLen_le Λ i).1 h0
  omega

theorem rowLen_le_rowLen_zero (i : ℕ) : Λ.rowLen i ≤ Λ.rowLen 0 :=
  Λ.rowLen_anti 0 i (Nat.zero_le _)

theorem baseRow_of_lt (hΛ : Λ.colLen 0 = r + 1) (S : Finset ℕ) {i : ℕ} (hi : i < r) :
    baseRow Λ r S i = if i ∈ S then Λ.rowLen (i + 1) else Λ.rowLen (i + 1) - 1 := by
  have := one_le_rowLen hΛ (show i + 1 ≤ r by omega)
  rw [baseRow, ite_eq_left hi]
  split_ifs <;> omega

theorem rowLen_baseDiag {S : Finset ℕ} (hS : BaseValid Λ r S) (i : ℕ) :
    (baseDiag Λ r S).rowLen i = baseRow Λ r S i := by
  refine rowLen_diagOfRows _ _ _ (fun i => ?_) (fun i hi => ?_) (fun i => ?_) i
  · by_cases hi : i < r
    · exact hS i hi
    · rw [baseRow, ite_eq_right (by omega)]
      exact Nat.zero_le _
  · rw [baseRow, ite_eq_right (by omega)]
  · rw [baseRow]
    split_ifs
    · have := rowLen_le_rowLen_zero (Λ := Λ) (i + 1)
      omega
    · have := rowLen_le_rowLen_zero (Λ := Λ) (i + 1)
      omega
    · omega

/-- The strip condition for a valid base, row by row. -/
theorem isHorizStripOver_baseDiag_iff {S : Finset ℕ}
    (hS : BaseValid Λ r S) (N : YoungDiagram) :
    IsHorizStripOver (baseDiag Λ r S) N ↔
      N.rowLen (r + 1) = 0 ∧ ∀ i < r, CondRow N i (baseRow Λ r S i) := by
  rw [isHorizStripOver_iff_rowLen]
  simp only [rowLen_baseDiag hS, CondRow]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun i _ => ⟨h2 i, h1 i⟩⟩
    have := h2 r
    rw [baseRow, ite_eq_right (lt_irrefl r)] at this
    omega
  · rintro ⟨h0, h⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i < r
      · exact (h i hi).2
      · rw [baseRow, ite_eq_right hi]
        exact Nat.zero_le _
    · by_cases hi : i < r
      · exact (h i hi).1
      · rw [baseRow, ite_eq_right hi]
        have := N.rowLen_anti (r + 1) (i + 1) (by omega)
        omega

theorem baseValid_of_cond {S : Finset ℕ} {N : YoungDiagram}
    (h : ∀ i < r, CondRow N i (baseRow Λ r S i)) : BaseValid Λ r S := by
  intro i hi
  by_cases hi1 : i + 1 < r
  · exact le_trans (h (i + 1) hi1).2 (h i hi).1
  · rw [baseRow, ite_eq_right hi1]
    exact Nat.zero_le _

theorem qPoly_eval_eq {S : Finset ℕ} (hS : S.card ≤ r) (x : ℝ) :
    (qPoly Λ r S).eval x = (-1) ^ S.card * pp (Λ.rowLen 0 - x) (r - S.card) *
      ∏ i ∈ S, (rhoR Λ i - x) := by
  simp only [qPoly, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  have h1 : ∏ j ∈ range (r - S.card), (x - ((Λ.rowLen 0 : ℝ) + j)) =
      (-1) ^ (r - S.card) * pp (Λ.rowLen 0 - x) (r - S.card) := by
    rw [← pp_neg]
    exact Finset.prod_congr rfl fun j _ => by ring
  have h2 : ∏ i ∈ S, (x - rhoR Λ i) = (-1) ^ S.card * ∏ i ∈ S, (rhoR Λ i - x) := by
    rw [← Finset.prod_neg]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [h1, h2]
  have hsign : ((-1 : ℝ) ^ (r + S.card)) * (-1) ^ (r - S.card) = 1 := by
    rw [← pow_add, show r + S.card + (r - S.card) = 2 * r by omega, pow_mul]
    norm_num
  calc (-1 : ℝ) ^ (r + S.card) * ((-1) ^ (r - S.card) * pp (Λ.rowLen 0 - x) (r - S.card)) *
        ((-1) ^ S.card * ∏ i ∈ S, (rhoR Λ i - x)) =
      ((-1 : ℝ) ^ (r + S.card) * (-1) ^ (r - S.card)) * (-1) ^ S.card *
        pp (Λ.rowLen 0 - x) (r - S.card) * ∏ i ∈ S, (rhoR Λ i - x) := by ring
    _ = _ := by rw [hsign, one_mul]

/-- **The per-base formula in `paper/paper.tex`.** For a valid base and `u ≥ a + r`,
`Q_S(u) E_S(-u)_N = (-1)^{|S|} [N/β_S horizontal] W(N)`. -/
theorem qPoly_mul_pieriEvalR (hΛ : Λ.colLen 0 = r + 1) {S : Finset ℕ} (hSr : S ⊆ range r)
    (hS : BaseValid Λ r S) {x : ℝ} (hx : (Λ.rowLen 0 : ℝ) + r ≤ x) (N : YoungDiagram) :
    (qPoly Λ r S).eval x * pieriEvalR (baseDiag Λ r S) N (pStrip Λ r S) (-x) =
      if N.rowLen (r + 1) = 0 ∧ ∀ i < r, CondRow N i (baseRow Λ r S i) then
        (-1) ^ S.card * wN Λ r x N
      else 0 := by
  classical
  have hcard : S.card ≤ r := by simpa using Finset.card_le_card hSr
  set a := Λ.rowLen 0 with ha
  set d := r - S.card with hd
  rw [pieriEvalR]
  by_cases hstrip : IsHorizStripOver (baseDiag Λ r S) N
  swap
  · have hc := fun h => hstrip ((isHorizStripOver_baseDiag_iff hS N).2 h)
    rw [ite_eq_right hstrip, ite_eq_right hc, mul_zero]
  have hc := (isHorizStripOver_baseDiag_iff hS N).1 hstrip
  rw [ite_eq_left hstrip, ite_eq_left hc]
  obtain ⟨hN0, hcond⟩ := hc
  have hNc : N.colLen 0 ≤ r + 1 := (rowLen_eq_zero_iff_colLen_le N (r + 1)).1 hN0
  rw [prod_cells_sdiff _ _ (r + 1) hNc, Finset.prod_range_succ]
  simp only [rowLen_baseDiag hS]
  simp_rw [prod_Ico_eq_pp]
  rw [baseRow, ite_eq_right (lt_irrefl r)]
  have hp : pStrip Λ r S = a + d := by rw [pStrip, ← ha, hd]; omega
  have hden : ∏ i ∈ range (pStrip Λ r S), (-x + i) = pp (-x) a * pp (a - x) d := by
    rw [hp, ← pp, pp_add]
    congr 1
    ring_nf
  rw [hden, qPoly_eval_eq hcard, ← ha, ← hd]
  -- the per-row merge
  have hrow : ∀ i ∈ range r, (if i ∈ S then rhoR Λ i - x else 1) *
      pp (-x + (baseRow Λ r S i : ℝ) - i) (N.rowLen i - baseRow Λ r S i) =
      pp (rhoR Λ i - x) (N.rowLen i + 1 - Λ.rowLen (i + 1)) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have h1 := one_le_rowLen hΛ (show i + 1 ≤ r by omega)
    have hc := hcond i hi'
    rw [baseRow_of_lt hΛ S hi'] at hc ⊢
    unfold CondRow at hc
    by_cases hiS : i ∈ S
    · simp only [ite_eq_left hiS] at hc ⊢
      rw [show N.rowLen i + 1 - Λ.rowLen (i + 1) = (N.rowLen i - Λ.rowLen (i + 1)) + 1 by omega,
        pp_succ_left]
      congr 2
      rw [rhoR]
      ring
    · simp only [ite_eq_right hiS] at hc ⊢
      rw [one_mul, show N.rowLen i - (Λ.rowLen (i + 1) - 1) = N.rowLen i + 1 - Λ.rowLen (i + 1) by
        omega]
      congr 1
      rw [rhoR, Nat.cast_sub h1]
      push_cast
      ring
  have hSprod : ∏ i ∈ S, (rhoR Λ i - x) = ∏ i ∈ range r, (if i ∈ S then rhoR Λ i - x else 1) := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hSr]
  rw [hSprod]
  have hmerge : (∏ i ∈ range r, (if i ∈ S then rhoR Λ i - x else 1)) *
      ∏ i ∈ range r, pp (-x + (baseRow Λ r S i : ℝ) - i) (N.rowLen i - baseRow Λ r S i) =
      ∏ i ∈ range r, pp (rhoR Λ i - x) (N.rowLen i + 1 - Λ.rowLen (i + 1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hrow
  have hd0 : pp (a - x) d ≠ 0 := pp_ne_zero_of_neg (by
    have : (d : ℝ) ≤ r := by exact_mod_cast (show d ≤ r by omega)
    linarith)
  have ha0 : pp (-x) a ≠ 0 := pp_ne_zero_of_neg (by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith)
  rw [wN, ← hmerge, ← ha]
  simp only [Nat.cast_zero, add_zero, Nat.sub_zero]
  rw [show -x - (r : ℝ) = -(r : ℝ) - x by ring]
  generalize (∏ i ∈ range r, if i ∈ S then rhoR Λ i - x else 1) = P1
  generalize (∏ i ∈ range r, pp (-x + (baseRow Λ r S i : ℝ) - i)
    (N.rowLen i - baseRow Λ r S i)) = P2
  field_simp

/-- The signed sum over all subsets factors row by row. -/
theorem sum_sign_indicator (hΛ : Λ.colLen 0 = r + 1) (N : YoungDiagram) :
    ∑ S ∈ (range r).powerset,
        (if N.rowLen (r + 1) = 0 ∧ ∀ i < r, CondRow N i (baseRow Λ r S i) then
          (-1 : ℝ) ^ S.card else 0) =
      (if N.rowLen (r + 1) = 0 then 1 else 0) *
        ∏ i ∈ range r, ((if CondRow N i (Λ.rowLen (i + 1) - 1) then (1 : ℝ) else 0) -
          (if CondRow N i (Λ.rowLen (i + 1)) then 1 else 0)) := by
  set c0 : ℕ → ℝ := fun i => if CondRow N i (Λ.rowLen (i + 1) - 1) then 1 else 0 with hc0
  set c1 : ℕ → ℝ := fun i => if CondRow N i (Λ.rowLen (i + 1)) then 1 else 0 with hc1
  have hterm : ∀ S ∈ (range r).powerset,
      (if N.rowLen (r + 1) = 0 ∧ ∀ i < r, CondRow N i (baseRow Λ r S i) then
        (-1 : ℝ) ^ S.card else 0) =
      (if N.rowLen (r + 1) = 0 then 1 else 0) *
        ((∏ i ∈ S, -c1 i) * ∏ i ∈ range r \ S, c0 i) := by
    intro S hS
    have hSr := Finset.mem_powerset.1 hS
    have hall : (if ∀ i < r, CondRow N i (baseRow Λ r S i) then (1 : ℝ) else 0) =
        (∏ i ∈ S, c1 i) * ∏ i ∈ range r \ S, c0 i := by
      have hb : (if ∀ i < r, CondRow N i (baseRow Λ r S i) then (1 : ℝ) else 0) =
          ∏ i ∈ range r, (if CondRow N i (baseRow Λ r S i) then (1 : ℝ) else 0) := by
        rw [Finset.prod_boole]
        simp only [Finset.mem_range]
      rw [hb, ← Finset.prod_filter_mul_prod_filter_not (range r) (· ∈ S),
        Finset.filter_mem_eq_of_subset hSr]
      have hns : (range r).filter (fun i => ¬ i ∈ S) = range r \ S := by
        ext i
        simp
      rw [hns]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [baseRow_of_lt hΛ S (Finset.mem_range.1 (hSr hi)), ite_eq_left hi]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hi' := Finset.mem_sdiff.1 hi
        rw [baseRow_of_lt hΛ S (Finset.mem_range.1 hi'.1), ite_eq_right hi'.2]
    have hneg : (-1 : ℝ) ^ S.card * ∏ i ∈ S, c1 i = ∏ i ∈ S, -c1 i := by
      rw [Finset.prod_neg]
    by_cases h0 : N.rowLen (r + 1) = 0
    · simp only [h0, true_and, ite_true, one_mul]
      rw [← hneg, mul_assoc, ← hall]
      split_ifs <;> simp
    · simp [h0]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rw [← Finset.prod_add]
  exact Finset.prod_congr rfl fun i _ => by ring

theorem pp_mul_prod_Ico (x : ℝ) :
    ∀ m ≤ r, pp (-(r : ℝ) - x) (Λ.rowLen r) *
        ∏ i ∈ Ico (r - m) r, pp (rhoR Λ i - x) (Λ.rowLen i + 1 - Λ.rowLen (i + 1)) =
      pp (-(r : ℝ) - x) (Λ.rowLen (r - m) + m) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    obtain ⟨k, hk⟩ : ∃ k, r = k + (m + 1) := ⟨r - (m + 1), by omega⟩
    have hk1 : r - (m + 1) = k := by omega
    have hk2 : r - m = k + 1 := by omega
    rw [hk1, Finset.prod_eq_prod_Ico_succ_bot (show k < r by omega), mul_left_comm, ← hk2,
      ih (by omega), hk2, mul_comm]
    have hanti := Λ.rowLen_anti k (k + 1) (Nat.le_succ k)
    rw [show Λ.rowLen k + (m + 1) = (Λ.rowLen (k + 1) + m) +
      (Λ.rowLen k + 1 - Λ.rowLen (k + 1)) by omega,
      pp_add (-(r : ℝ) - x) (Λ.rowLen (k + 1) + m) (Λ.rowLen k + 1 - Λ.rowLen (k + 1))]
    congr 2
    rw [rhoR, hk]
    push_cast
    ring

theorem wN_self {x : ℝ} (hx : (Λ.rowLen 0 : ℝ) + r ≤ x) :
    wN Λ r x Λ = pp (-(r : ℝ) - x) r := by
  have h := pp_mul_prod_Ico (Λ := Λ) x r le_rfl
  rw [Nat.sub_self, ← Finset.range_eq_Ico] at h
  have ha0 : pp (-x) (Λ.rowLen 0) ≠ 0 := pp_ne_zero_of_neg (by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith)
  rw [wN, h, add_comm, pp_add, show -(r : ℝ) - x + r = -x by ring]
  field_simp

theorem neg_one_pow_mul_pp (x : ℝ) :
    (-1) ^ r * pp (-(r : ℝ) - x) r = ∏ j ∈ range r, (x + 1 + j) := by
  rw [← Finset.prod_range_reflect, ← pp_neg]
  exact (Finset.prod_congr rfl fun l hl => by
    have := Finset.mem_range.1 hl
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring).symm

/-- The rows determine `λ`: if every `x_{i+1}` is among `ν_i - i, ν_{i+1} - (i+1)` and the sizes
agree, then `ν = λ`. -/
theorem eq_of_condRow_iff (hΛ : Λ.colLen 0 = r + 1) {N : YoungDiagram}
    (hN0 : N.rowLen (r + 1) = 0) (hcard : N.card = Λ.card)
    (hne : ∀ i < r, (CondRow N i (Λ.rowLen (i + 1) - 1) ↔ ¬ CondRow N i (Λ.rowLen (i + 1)))) :
    N = Λ := by
  have key : ∀ i < r, N.rowLen (i + 1) ≤ Λ.rowLen (i + 1) ∧
      (N.rowLen (i + 1) < Λ.rowLen (i + 1) → N.rowLen i + 1 = Λ.rowLen (i + 1)) := by
    intro i hi
    have h := hne i hi
    have hl := one_le_rowLen hΛ (show i + 1 ≤ r by omega)
    have hNa := N.rowLen_anti i (i + 1) (Nat.le_succ i)
    unfold CondRow at h
    omega
  have hdown : ∀ j ≤ r, N.rowLen j < Λ.rowLen j → N.rowLen 0 < Λ.rowLen 0 := by
    intro j
    induction j with
    | zero => exact fun _ h => h
    | succ j ih =>
      intro hj hlt
      have h1 := (key j (by omega)).2 hlt
      have h2 := Λ.rowLen_anti j (j + 1) (Nat.le_succ j)
      exact ih (by omega) (by omega)
  have hNc : N.colLen 0 ≤ r + 1 := (rowLen_eq_zero_iff_colLen_le N (r + 1)).1 hN0
  have hΛc : Λ.colLen 0 ≤ r + 1 := hΛ.le
  have hsum := hcard
  rw [card_eq_sum_rowLen N (r + 1) hNc, card_eq_sum_rowLen Λ (r + 1) hΛc,
    Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
  have hrows : ∀ i < r, N.rowLen (i + 1) = Λ.rowLen (i + 1) := by
    intro i hi
    by_contra hneq
    have hlt : N.rowLen (i + 1) < Λ.rowLen (i + 1) := lt_of_le_of_ne (key i hi).1 hneq
    have h0 := hdown (i + 1) (by omega) hlt
    have hle : ∑ j ∈ range r, N.rowLen (j + 1) ≤ ∑ j ∈ range r, Λ.rowLen (j + 1) :=
      Finset.sum_le_sum fun j hj => (key j (Finset.mem_range.1 hj)).1
    omega
  have hs : ∑ j ∈ range r, N.rowLen (j + 1) = ∑ j ∈ range r, Λ.rowLen (j + 1) :=
    Finset.sum_congr rfl fun j hj => hrows j (Finset.mem_range.1 hj)
  refine youngDiagram_eq_of_rowLen hNc hΛc fun i hi => ?_
  rcases i with _ | i
  · omega
  · exact hrows i (by omega)

open Classical in
/-- **The identity in `paper/paper.tex`.** Let `λ` have `r + 1` rows and first row `a`. For
every integer
`u ≥ a + r` and every diagram `ν` with `|ν| = |λ|`,
`∑_S Q_S(u) E_S(-u)_ν = (u + 1)^{\overline r} [ν = λ]`. -/
theorem identity_0070 (hΛ : Λ.colLen 0 = r + 1) (u : ℕ) (hu : Λ.rowLen 0 + r ≤ u)
    (N : YoungDiagram) (hN : N.card = Λ.card) :
    ∑ S ∈ validSets Λ r, (qPoly Λ r S).eval (u : ℝ) *
        pieriEvalR (baseDiag Λ r S) N (pStrip Λ r S) (-(u : ℝ)) =
      (∏ j ∈ range r, ((u : ℝ) + 1 + j)) * (if N = Λ then 1 else 0) := by
  have hx : (Λ.rowLen 0 : ℝ) + r ≤ u := by exact_mod_cast hu
  have h1 : ∑ S ∈ validSets Λ r, (qPoly Λ r S).eval (u : ℝ) *
      pieriEvalR (baseDiag Λ r S) N (pStrip Λ r S) (-(u : ℝ)) =
      wN Λ r u N * ((if N.rowLen (r + 1) = 0 then 1 else 0) *
        ∏ i ∈ range r, ((if CondRow N i (Λ.rowLen (i + 1) - 1) then (1 : ℝ) else 0) -
          (if CondRow N i (Λ.rowLen (i + 1)) then 1 else 0))) := by
    rw [← sum_sign_indicator hΛ N, Finset.mul_sum]
    calc ∑ S ∈ validSets Λ r, (qPoly Λ r S).eval (u : ℝ) *
          pieriEvalR (baseDiag Λ r S) N (pStrip Λ r S) (-(u : ℝ)) =
        ∑ S ∈ validSets Λ r, wN Λ r u N *
          (if N.rowLen (r + 1) = 0 ∧ ∀ i < r, CondRow N i (baseRow Λ r S i) then
            (-1 : ℝ) ^ S.card else 0) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          obtain ⟨hSp, hSv⟩ := Finset.mem_filter.1 hS
          rw [qPoly_mul_pieriEvalR hΛ (Finset.mem_powerset.1 hSp) hSv hx N, mul_ite, mul_zero,
            mul_comm]
      _ = _ := by
          rw [validSets]
          refine Finset.sum_filter_of_ne fun S _ hT => ?_
          by_contra hv
          refine hT ?_
          rw [ite_eq_right (fun h => hv (baseValid_of_cond h.2)), mul_zero]
  rw [h1]
  by_cases hNΛ : N = Λ
  · subst hNΛ
    have hΛ0 : N.rowLen (r + 1) = 0 := (rowLen_eq_zero_iff_colLen_le N (r + 1)).2 hΛ.le
    have hfac : ∀ i ∈ range r, ((if CondRow N i (N.rowLen (i + 1) - 1) then (1 : ℝ) else 0) -
        (if CondRow N i (N.rowLen (i + 1)) then 1 else 0)) = -1 := by
      intro i hi
      have hl := one_le_rowLen hΛ (show i + 1 ≤ r by have := Finset.mem_range.1 hi; omega)
      have hNa := N.rowLen_anti i (i + 1) (Nat.le_succ i)
      rw [ite_eq_right (by unfold CondRow; omega), ite_eq_left (by unfold CondRow; omega)]
      ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range, ite_eq_left hΛ0,
      ite_eq_left rfl, wN_self hx, ← neg_one_pow_mul_pp]
    ring
  · rw [ite_eq_right hNΛ, mul_zero]
    by_cases hN0 : N.rowLen (r + 1) = 0
    · rw [ite_eq_left hN0, one_mul]
      by_contra hprod
      have hne := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hprod)
      refine hNΛ (eq_of_condRow_iff hΛ hN0 hN fun i hi => ?_)
      have h := hne i (Finset.mem_range.2 hi)
      by_cases h0 : CondRow N i (Λ.rowLen (i + 1) - 1) <;>
        by_cases h1 : CondRow N i (Λ.rowLen (i + 1)) <;> simp_all
    · rw [ite_eq_right hN0, zero_mul, mul_zero]

end Identity0070

end PartTwo

section Assembly

open Finset Polynomial
open scoped ComplexOrder

/-! ### The high part at `z = r` -/

theorem pieriEvalR_eq_zero_of_colLen {B N : YoungDiagram} {p r : ℕ} (hB : B.colLen 0 ≤ r)
    (hN : r + 1 ≤ N.colLen 0) : pieriEvalR B N p r = 0 := by
  unfold pieriEvalR
  split_ifs
  · rw [Finset.prod_eq_zero (i := (r, 0)) ?_ (by simp), zero_div]
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]
    omega
  · rfl

theorem pieriEvalR_nonneg (B N : YoungDiagram) (p r : ℕ) (hN : N.colLen 0 ≤ r) :
    0 ≤ pieriEvalR B N p r := by
  unfold pieriEvalR
  split_ifs
  · refine div_nonneg (Finset.prod_nonneg fun x hx => ?_)
      (Finset.prod_nonneg fun i _ => by positivity)
    have hx1 : x.1 < r := fst_lt_of_mem hN ((YoungDiagram.mem_cells x).1 (Finset.mem_sdiff.1 hx).1)
    have : (x.1 : ℝ) + 1 ≤ r := by exact_mod_cast hx1
    have : (0 : ℝ) ≤ x.2 := Nat.cast_nonneg _
    linarith
  · rfl

theorem isHorizStripOver_of_pieriEvalR_ne_zero {B N : YoungDiagram} {p : ℕ} {z : ℝ}
    (h : pieriEvalR B N p z ≠ 0) : IsHorizStripOver B N := by
  unfold pieriEvalR at h
  by_contra h'
  exact h (ite_eq_right h')

/-- A horizontal strip of size `p` needs at least `p` columns. -/
theorem le_rowLen_zero_of_isHorizStripOver {B N : YoungDiagram} {p : ℕ}
    (h : IsHorizStripOver B N) (hc : B.card + p = N.card) : p ≤ N.rowLen 0 := by
  have hsub : B.cells ⊆ N.cells := YoungDiagram.cells_subset_iff.2 h.1
  have hcard : (N.cells \ B.cells).card = p := by
    rw [Finset.card_sdiff_of_subset hsub]
    simp only [YoungDiagram.card] at hc
    omega
  rw [← hcard, ← Finset.card_range (N.rowLen 0)]
  refine Finset.card_le_card_of_injOn (fun x => x.2) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · have hxN := (YoungDiagram.mem_cells x).1 (Finset.mem_sdiff.1 hx).1
    obtain ⟨i, j⟩ := x
    have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hxN
    have h2 := N.rowLen_anti 0 i (Nat.zero_le _)
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · exact h.2 x hx y hy hxy

/-! ### Facts about the bases -/

variable {Λ : YoungDiagram} {r : ℕ}

theorem card_baseDiag (hΛ : Λ.colLen 0 = r + 1) {S : Finset ℕ} (hS : S ∈ validSets Λ r) :
    (baseDiag Λ r S).card + pStrip Λ r S = Λ.card := by
  obtain ⟨hSp, hSv⟩ := Finset.mem_filter.1 hS
  have hSr := Finset.mem_powerset.1 hSp
  have hcardS : S.card ≤ r := by simpa using Finset.card_le_card hSr
  rw [card_eq_sum_rowLen (baseDiag Λ r S) r (colLen_diagOfRows_le _ _ _),
    card_eq_sum_rowLen Λ (r + 1) hΛ.le,
    Finset.sum_range_succ', pStrip]
  simp only [rowLen_baseDiag hSv]
  have h1 : ∑ i ∈ range r, baseRow Λ r S i =
      ∑ i ∈ range r, (Λ.rowLen (i + 1) - 1) + S.card := by
    have : ∀ i ∈ range r, baseRow Λ r S i = (Λ.rowLen (i + 1) - 1) + (if i ∈ S then 1 else 0) :=
      fun i hi => by rw [baseRow, ite_eq_left (Finset.mem_range.1 hi)]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_boole,
      Finset.filter_mem_eq_of_subset hSr, Nat.cast_id]
  have h2 : ∑ i ∈ range r, (Λ.rowLen (i + 1) - 1) + r = ∑ i ∈ range r, Λ.rowLen (i + 1) := by
    have : ∀ i ∈ range r, Λ.rowLen (i + 1) = (Λ.rowLen (i + 1) - 1) + 1 := fun i hi => by
      have := one_le_rowLen hΛ (show i + 1 ≤ r by have := Finset.mem_range.1 hi; omega)
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
  omega

theorem pStrip_le_card (hΛ : Λ.colLen 0 = r + 1) (S : Finset ℕ) : pStrip Λ r S ≤ Λ.card := by
  rw [card_eq_sum_rowLen Λ (r + 1) hΛ.le, Finset.sum_range_succ', pStrip]
  have : r ≤ ∑ i ∈ range r, Λ.rowLen (i + 1) := by
    calc r = ∑ _i ∈ range r, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        one_le_rowLen hΛ (show i + 1 ≤ r by have := Finset.mem_range.1 hi; omega)
  omega

theorem le_pStrip {S : Finset ℕ} (hS : S ∈ validSets Λ r) : Λ.rowLen 0 ≤ pStrip Λ r S := by
  have hSr := Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1
  have : S.card ≤ r := by simpa using Finset.card_le_card hSr
  rw [pStrip]
  omega

theorem val_le_of_strictMono {m : ℕ} (f : Fin m → ℕ) (hf : StrictMono f) :
    ∀ (k : ℕ) (hk : k < m), k ≤ f ⟨k, hk⟩
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have h1 := val_le_of_strictMono f hf k (by omega)
    have h2 : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hf (show (⟨k, _⟩ : Fin m) < ⟨k + 1, hk⟩ from
      Nat.lt_succ_self k)
    omega

/-- `Q_S` is a tail polynomial: `(-1)^d (u - a)^{\underline d} ∏_{j < |S|} (u - a + c_j)` with
`c_j ≥ j + 1`. -/
theorem qPoly_tail (S : Finset ℕ) (hS : S.card ≤ r) :
    ∃ c : ℕ → ℝ, (∀ j < S.card, (j : ℝ) + 1 ≤ c j) ∧ ∀ u : ℝ, (qPoly Λ r S).eval u =
      (-1) ^ (r - S.card) * (∏ i ∈ range (r - S.card), (u - Λ.rowLen 0 - i)) *
        ∏ j ∈ range S.card, (u - Λ.rowLen 0 + c j) := by
  set m := S.card with hm
  set emb := S.orderEmbOfFin hm.symm with hemb
  refine ⟨fun j => if h : j < m then (Λ.rowLen 0 : ℝ) - rhoR Λ (emb ⟨j, h⟩) else 0,
    fun j hj => ?_, fun u => ?_⟩
  · beta_reduce
    rw [dite_eq_left hj, rhoR]
    have h1 := val_le_of_strictMono (fun i => emb i) emb.strictMono j hj
    have h2 := rowLen_le_rowLen_zero (Λ := Λ) (emb ⟨j, hj⟩ + 1)
    have h1' : (j : ℝ) ≤ emb ⟨j, hj⟩ := by exact_mod_cast h1
    have h2' : (Λ.rowLen (emb ⟨j, hj⟩ + 1) : ℝ) ≤ Λ.rowLen 0 := by exact_mod_cast h2
    linarith
  · simp only [qPoly, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    have hsign : ((-1 : ℝ) ^ (r + m)) = (-1) ^ (r - m) := by
      rw [show r + m = (r - m) + 2 * m by omega, pow_add, pow_mul]
      norm_num
    have hfall : ∏ j ∈ range (r - m), (u - ((Λ.rowLen 0 : ℝ) + j)) =
        ∏ i ∈ range (r - m), (u - Λ.rowLen 0 - i) :=
      Finset.prod_congr rfl fun j _ => by ring
    have hS' : ∏ i ∈ S, (u - rhoR Λ i) = ∏ j ∈ range m, (u - Λ.rowLen 0 +
        (if h : j < m then (Λ.rowLen 0 : ℝ) - rhoR Λ (emb ⟨j, h⟩) else 0)) := by
      rw [Finset.prod_range, ← Finset.map_orderEmbOfFin_univ S hm.symm, Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [dite_eq_left j.isLt]
      simp only [Fin.eta, RelEmbedding.coe_toEmbedding, hemb]
      ring
    rw [hsign, hfall, hS']

/-! ### Transport of the Pieri columns along `t + p = n` -/

/-- The Pieri column `c_k` of `β ⊢ t` with strip size `p`, as a function on `Nat.Partition n`,
`n = t + p`. -/
@[expose] noncomputable def pieriCol {t p n : ℕ} (h : t + p = n) (β : Nat.Partition t) (k : ℕ)
    (ν : Nat.Partition n) : ℝ :=
  pieriCoeff β p k (cast (congrArg Nat.Partition h.symm) ν)

theorem pieriCol_immanant_nonneg {t p n : ℕ} (h : t + p = n) (β : Nat.Partition t) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition n, pieriCol h β k ν * (normImmanant ν A).re := by
  subst h
  exact pieriCone_immanant_nonneg β p k A hA

theorem sum_pieriCol_eq_zero {t p n : ℕ} (h : t + p = n) (β : Nat.Partition t) {k : ℕ}
    (hk : 1 ≤ k) : ∑ ν : Nat.Partition n, pieriCol h β k ν = 0 := by
  subst h
  exact sum_pieriCoeff_eq_zero β p hk

open Classical in
theorem pieriEval_ofReal {t p : ℕ} (β : Nat.Partition t) (z : ℝ) (ν : Nat.Partition (t + p)) :
    pieriEval β p (z : ℂ) ν = ((pieriEvalR (YoungDiagram.ofPartition β)
      (YoungDiagram.ofPartition ν) p z : ℝ) : ℂ) := by
  unfold pieriEval pieriEvalR
  split_ifs
  · push_cast
    rfl
  · simp

theorem sum_pieriCol_eq {t p n : ℕ} (h : t + p = n) (β : Nat.Partition t) (ν : Nat.Partition n)
    (z : ℝ) (hz : ∀ i < p, (z : ℂ) + i ≠ 0) :
    ∑ k ∈ range (min t p + 1), (t.choose k * p.descFactorial k : ℝ) /
        (∏ i ∈ range k, (z + i)) * pieriCol h β k ν =
      (spechtChar ν 1).re *
        pieriEvalR (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition ν) p z := by
  subst h
  have hc := congrArg Complex.re (sum_pieriCoeff_eq_pieriEval β p (z : ℂ) hz ν)
  rw [pieriEval_ofReal, Complex.re_mul_ofReal] at hc
  rw [← hc, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ((t.choose k : ℂ) * (p.descFactorial k : ℂ) / ∏ i ∈ range k, ((z : ℂ) + (i : ℂ))) =
      (((t.choose k * p.descFactorial k : ℝ) / ∏ i ∈ range k, (z + i) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

theorem prod_neg_add_eq (u : ℝ) (k : ℕ) :
    ∏ i ∈ range k, (-u + i) = (-1) ^ k * fallingProdR u k := by
  have h : ∏ i ∈ range k, (-u + i) = ∏ i ∈ range k, (-(u - i)) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [h, Finset.prod_neg, Finset.card_range, fallingProdR]

/-! ### The combined certificate -/

variable {n : ℕ}

theorem pStrip_add_sub (hΛ : Λ.colLen 0 = r + 1) (hn : Λ.card = n) (S : Finset ℕ) :
    n - pStrip Λ r S + pStrip Λ r S = n :=
  Nat.sub_add_cancel (hn ▸ pStrip_le_card hΛ S)

/-- The base `β_S` as a partition of `n - p_S`. -/
@[expose] noncomputable def wdBase (Λ : YoungDiagram) (r n : ℕ) (S : Finset ℕ) :
    Nat.Partition (n - pStrip Λ r S) :=
  if h : (baseDiag Λ r S).card = n - pStrip Λ r S then (baseDiag Λ r S).toPartition h
  else Nat.Partition.indiscrete _

theorem ofPartition_wdBase (hΛ : Λ.colLen 0 = r + 1) (hn : Λ.card = n) {S : Finset ℕ}
    (hS : S ∈ validSets Λ r) : YoungDiagram.ofPartition (wdBase Λ r n S) = baseDiag Λ r S := by
  have hc : (baseDiag Λ r S).card = n - pStrip Λ r S := by
    have := card_baseDiag hΛ hS
    omega
  rw [wdBase, dite_eq_left hc, YoungDiagram.ofPartition_toPartition]

/-- The Pieri column `c_k` of the base `β_S` on `Nat.Partition n`. -/
@[expose] noncomputable def wdCol (hΛ : Λ.colLen 0 = r + 1) (hn : Λ.card = n) (S : Finset ℕ)
    (k : ℕ) (ν : Nat.Partition n) : ℝ :=
  pieriCol (pStrip_add_sub hΛ hn S) (wdBase Λ r n S) k ν

/-- The crossing range `0 ≤ k ≤ min(t_S, p_S)`. -/
@[expose] def wdRange (Λ : YoungDiagram) (r n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  range (min (n - pStrip Λ r S) (pStrip Λ r S) + 1)

/-- The scaled crossing weight `C(t,k) p^{\underline k} (Q_S(z) / r^{\overline k} - (-1)^k
L[Q_S m_k])`. -/
@[expose] noncomputable def wdAlpha (Λ : YoungDiagram) (r n : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
  ((n - pStrip Λ r S).choose k * (pStrip Λ r S).descFactorial k : ℝ) *
    ((qPoly Λ r S).eval (zPt (Λ.rowLen 0)) / risingProdR r k -
      (-1) ^ k * lEval (zPt (Λ.rowLen 0)) (5 * r) k (qPoly Λ r S))

/-- The combined certificate `V = ∑_S L[Q_S (E_S(r) - E_S(-u))]`, in the matching columns. -/
@[expose] noncomputable def wdW (hΛ : Λ.colLen 0 = r + 1) (hn : Λ.card = n)
    (ν : Nat.Partition n) : ℝ :=
  ∑ S ∈ validSets Λ r, ∑ k ∈ wdRange Λ r n S, wdAlpha Λ r n S k * wdCol hΛ hn S k ν

/-- The high part `∑_S Q_S(z) E_S(r)_ν`. -/
@[expose] noncomputable def wdH (Λ : YoungDiagram) (r : ℕ) (ν : Nat.Partition n) : ℝ :=
  ∑ S ∈ validSets Λ r, (qPoly Λ r S).eval (zPt (Λ.rowLen 0)) *
    pieriEvalR (baseDiag Λ r S) (YoungDiagram.ofPartition ν) (pStrip Λ r S) r

theorem qPoly_tests (hr1 : 1 ≤ r) (har : 20 * r ≤ Λ.rowLen 0)
    {S : Finset ℕ} (hS : S ∈ validSets Λ r) :
    0 < (qPoly Λ r S).eval (zPt (Λ.rowLen 0)) ∧ ∀ k, 1 ≤ k →
      0 ≤ (qPoly Λ r S).eval (zPt (Λ.rowLen 0)) - (-1) ^ k * risingProdR r k *
        lEval (zPt (Λ.rowLen 0)) (5 * r) k (qPoly Λ r S) := by
  have hSr := Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1
  have hcardS : S.card ≤ r := by simpa using Finset.card_le_card hSr
  obtain ⟨c, hc, hQ⟩ := qPoly_tail (Λ := Λ) (r := r) S hcardS
  exact tail_tests hr1 har (r - S.card) S.card (by omega) c hc (qPoly Λ r S) hQ

theorem wdAlpha_nonneg (hr1 : 1 ≤ r) (har : 20 * r ≤ Λ.rowLen 0)
    {S : Finset ℕ} (hS : S ∈ validSets Λ r) (k : ℕ) : 0 ≤ wdAlpha Λ r n S k := by
  refine mul_nonneg (by positivity) ?_
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [risingProdR, lEval_zero]
  · have hR : 0 < risingProdR r k := Finset.prod_pos fun i _ => by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      positivity
    have h := (qPoly_tests hr1 har hS).2 k hk
    have : (qPoly Λ r S).eval (zPt (Λ.rowLen 0)) / risingProdR r k -
        (-1) ^ k * lEval (zPt (Λ.rowLen 0)) (5 * r) k (qPoly Λ r S) =
        ((qPoly Λ r S).eval (zPt (Λ.rowLen 0)) - (-1) ^ k * risingProdR r k *
          lEval (zPt (Λ.rowLen 0)) (5 * r) k (qPoly Λ r S)) / risingProdR r k := by
      field_simp
    rw [this]
    exact div_nonneg h hR.le

theorem wdAlpha_zero (S : Finset ℕ) : wdAlpha Λ r n S 0 = 0 := by
  simp [wdAlpha, risingProdR, lEval_zero]

theorem wdW_immanant_nonneg (hΛ : Λ.colLen 0 = r + 1) (hn : Λ.card = n) (hr1 : 1 ≤ r)
    (har : 20 * r ≤ Λ.rowLen 0) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν, wdW hΛ hn ν * (normImmanant ν A).re := by
  have : ∑ ν, wdW hΛ hn ν * (normImmanant ν A).re = ∑ S ∈ validSets Λ r,
      ∑ k ∈ wdRange Λ r n S, wdAlpha Λ r n S k *
        ∑ ν, wdCol hΛ hn S k ν * (normImmanant ν A).re := by
    simp only [wdW, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [this]
  exact Finset.sum_nonneg fun S hS => Finset.sum_nonneg fun k _ =>
    mul_nonneg (wdAlpha_nonneg hr1 har hS k) (pieriCol_immanant_nonneg _ _ _ A hA)

theorem sum_wdW (hΛ : Λ.colLen 0 = r + 1) (hn : Λ.card = n) : ∑ ν, wdW hΛ hn ν = 0 := by
  have : ∑ ν, wdW hΛ hn ν = ∑ S ∈ validSets Λ r, ∑ k ∈ wdRange Λ r n S,
      wdAlpha Λ r n S k * ∑ ν, wdCol hΛ hn S k ν := by
    simp only [wdW, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_comm
  rw [this]
  refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, wdAlpha_zero, zero_mul]
  · rw [show (∑ ν, wdCol hΛ hn S k ν) = ∑ ν, pieriCol (pStrip_add_sub hΛ hn S) (wdBase Λ r n S) k ν
      from rfl, sum_pieriCol_eq_zero _ _ hk, mul_zero]

theorem sum_wdCol_rising (hΛ : Λ.colLen 0 = r + 1) (hn : Λ.card = n) (hr1 : 1 ≤ r)
    {S : Finset ℕ} (hS : S ∈ validSets Λ r) (ν : Nat.Partition n) :
    ∑ k ∈ wdRange Λ r n S, ((n - pStrip Λ r S).choose k * (pStrip Λ r S).descFactorial k : ℝ) /
        risingProdR r k * wdCol hΛ hn S k ν =
      (spechtChar ν 1).re * pieriEvalR (baseDiag Λ r S) (YoungDiagram.ofPartition ν)
        (pStrip Λ r S) r := by
  rw [← ofPartition_wdBase hΛ hn hS]
  refine sum_pieriCol_eq (pStrip_add_sub hΛ hn S) (wdBase Λ r n S) ν (r : ℝ) fun i _ => ?_
  rw [show ((r : ℝ) : ℂ) + (i : ℂ) = ((r + i : ℝ) : ℂ) by push_cast; ring]
  exact Complex.ofReal_ne_zero.2 (by positivity)

theorem sum_wdCol_falling (hΛ : Λ.colLen 0 = r + 1) (hn : Λ.card = n) {S : Finset ℕ}
    (hS : S ∈ validSets Λ r) (ν : Nat.Partition n) {u : ℝ} (hu : (Λ.rowLen 0 : ℝ) + r + 1 ≤ u) :
    ∑ k ∈ wdRange Λ r n S, (((n - pStrip Λ r S).choose k * (pStrip Λ r S).descFactorial k : ℝ) *
        (-1) ^ k * wdCol hΛ hn S k ν) / fallingProdR u k =
      (spechtChar ν 1).re * pieriEvalR (baseDiag Λ r S) (YoungDiagram.ofPartition ν)
        (pStrip Λ r S) (-u) := by
  have hp : (pStrip Λ r S : ℝ) < Λ.rowLen 0 + r + 1 := by
    have : pStrip Λ r S ≤ Λ.rowLen 0 + r := by rw [pStrip]; omega
    exact_mod_cast (show pStrip Λ r S < Λ.rowLen 0 + r + 1 by omega)
  rw [← ofPartition_wdBase hΛ hn hS,
    ← sum_pieriCol_eq (pStrip_add_sub hΛ hn S) (wdBase Λ r n S) ν (-u) fun i hi => ?_]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkp : k ≤ pStrip Λ r S := by
      have := Finset.mem_range.1 hk
      omega
    have hF : fallingProdR u k ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => by
      have := Finset.mem_range.1 hi
      have : (i : ℝ) + 1 ≤ pStrip Λ r S := by exact_mod_cast (show i + 1 ≤ pStrip Λ r S by omega)
      linarith
    rw [prod_neg_add_eq]
    have h1 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    field_simp
    rw [wdCol, sq, h1, mul_one]
  · have hi' : (i : ℝ) + 1 ≤ pStrip Λ r S := by exact_mod_cast hi
    rw [show ((-u : ℝ) : ℂ) + (i : ℂ) = ((-u + i : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.2 (by linarith)

open Classical in
/-- **The value of the certificate**: `V_ν = f^ν (H_ν - [ν = λ] (z + 1)^{\overline r})`. -/
theorem wdW_eq (hΛ : Λ.colLen 0 = r + 1) (hn : Λ.card = n) (hr1 : 1 ≤ r) (ν : Nat.Partition n) :
    wdW hΛ hn ν = (spechtChar ν 1).re * wdH Λ r ν -
      (if YoungDiagram.ofPartition ν = Λ then (spechtChar ν 1).re else 0) *
        ∏ j ∈ range r, (zPt (Λ.rowLen 0) + 1 + j) := by
  set z := zPt (Λ.rowLen 0) with hz
  set f := (spechtChar ν 1).re with hf
  have hsplit : wdW hΛ hn ν = ∑ S ∈ validSets Λ r, (qPoly Λ r S).eval z *
        ∑ k ∈ wdRange Λ r n S, ((n - pStrip Λ r S).choose k * (pStrip Λ r S).descFactorial k : ℝ) /
          risingProdR r k * wdCol hΛ hn S k ν -
      ∑ x ∈ (validSets Λ r).sigma (wdRange Λ r n),
        (((n - pStrip Λ r x.1).choose x.2 * (pStrip Λ r x.1).descFactorial x.2 : ℝ) *
          (-1) ^ x.2 * wdCol hΛ hn x.1 x.2 ν) * lEval z (5 * r) x.2 (qPoly Λ r x.1) := by
    rw [Finset.sum_sigma, ← Finset.sum_sub_distrib, wdW]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wdAlpha, ← hz]
    ring
  have hfirst : ∑ S ∈ validSets Λ r, (qPoly Λ r S).eval z *
      ∑ k ∈ wdRange Λ r n S, ((n - pStrip Λ r S).choose k * (pStrip Λ r S).descFactorial k : ℝ) /
        risingProdR r k * wdCol hΛ hn S k ν = f * wdH Λ r ν := by
    rw [wdH, Finset.mul_sum, ← hz]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [sum_wdCol_rising hΛ hn hr1 hS ν]
    ring
  have hsecond : ∑ x ∈ (validSets Λ r).sigma (wdRange Λ r n),
      (((n - pStrip Λ r x.1).choose x.2 * (pStrip Λ r x.1).descFactorial x.2 : ℝ) *
        (-1) ^ x.2 * wdCol hΛ hn x.1 x.2 ν) * lEval z (5 * r) x.2 (qPoly Λ r x.1) =
      (C (if YoungDiagram.ofPartition ν = Λ then f else 0) *
        ∏ j ∈ range r, (X + C (1 + (j : ℝ)))).eval z := by
    refine sum_lEval_eq_of_eventually ((validSets Λ r).sigma (wdRange Λ r n))
      (fun x => ((n - pStrip Λ r x.1).choose x.2 * (pStrip Λ r x.1).descFactorial x.2 : ℝ) *
        (-1) ^ x.2 * wdCol hΛ hn x.1 x.2 ν) (fun x => qPoly Λ r x.1) (fun x => x.2)
      (C (if YoungDiagram.ofPartition ν = Λ then f else 0) *
        ∏ j ∈ range r, (X + C (1 + (j : ℝ)))) n (Λ.rowLen 0 + r + 1) (fun x hx => ?_)
      fun u hu => ?_
    · have := Finset.mem_range.1 (Finset.mem_sigma.1 hx).2
      omega
    · have hu' : (Λ.rowLen 0 : ℝ) + r + 1 ≤ u := by exact_mod_cast hu
      rw [Finset.sum_sigma]
      have hterm : ∀ S ∈ validSets Λ r, ∑ k ∈ wdRange Λ r n S,
          ((n - pStrip Λ r S).choose k * (pStrip Λ r S).descFactorial k : ℝ) * (-1) ^ k *
            wdCol hΛ hn S k ν * (qPoly Λ r S).eval (u : ℝ) / fallingProdR u k =
          (qPoly Λ r S).eval (u : ℝ) * (f *
            pieriEvalR (baseDiag Λ r S) (YoungDiagram.ofPartition ν) (pStrip Λ r S)
              (-(u : ℝ))) := by
        intro S hS
        rw [← sum_wdCol_falling hΛ hn hS ν hu', Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl hterm]
      have hid := identity_0070 hΛ u (by omega) (YoungDiagram.ofPartition ν)
        (by rw [YoungDiagram.card_ofPartition, hn])
      have : ∑ S ∈ validSets Λ r, (qPoly Λ r S).eval (u : ℝ) * (f *
          pieriEvalR (baseDiag Λ r S) (YoungDiagram.ofPartition ν) (pStrip Λ r S) (-(u : ℝ))) =
          f * ∑ S ∈ validSets Λ r, (qPoly Λ r S).eval (u : ℝ) *
            pieriEvalR (baseDiag Λ r S) (YoungDiagram.ofPartition ν) (pStrip Λ r S) (-(u : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
      rw [this, hid, eval_mul, eval_C, eval_prod]
      simp only [eval_add, eval_X, eval_C]
      have hP : ∏ j ∈ range r, ((u : ℝ) + 1 + j) = ∏ j ∈ range r, ((u : ℝ) + (1 + j)) :=
        Finset.prod_congr rfl fun j _ => by ring
      rw [hP]
      split_ifs <;> ring
  rw [hsplit, hfirst, hsecond, eval_mul, eval_C, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  have hP : ∏ j ∈ range r, (z + (1 + (j : ℝ))) = ∏ j ∈ range r, (z + 1 + j) :=
    Finset.prod_congr rfl fun j _ => by ring
  rw [hP]

theorem wdH_eq_zero (ν : Nat.Partition n) (hν : r + 1 ≤ (YoungDiagram.ofPartition ν).colLen 0) :
    wdH Λ r ν = 0 :=
  Finset.sum_eq_zero fun S _ => by
    rw [pieriEvalR_eq_zero_of_colLen (B := baseDiag Λ r S)
      (colLen_diagOfRows_le (baseRow Λ r S) r (Λ.rowLen 0 + 1)) hν, mul_zero]

theorem wdH_nonneg (hr1 : 1 ≤ r) (har : 20 * r ≤ Λ.rowLen 0) (ν : Nat.Partition n) :
    0 ≤ wdH Λ r ν := by
  by_cases hν : (YoungDiagram.ofPartition ν).colLen 0 ≤ r
  · exact Finset.sum_nonneg fun S hS =>
      mul_nonneg (qPoly_tests hr1 har hS).1.le (pieriEvalR_nonneg _ _ _ _ hν)
  · exact (wdH_eq_zero ν (by omega)).ge

theorem wdH_support (hΛ : Λ.colLen 0 = r + 1) (hn : Λ.card = n) (ν : Nat.Partition n)
    (hν : wdH Λ r ν ≠ 0) :
    (YoungDiagram.ofPartition ν).colLen 0 < r + 1 ∧
      Λ.rowLen 0 ≤ (YoungDiagram.ofPartition ν).rowLen 0 := by
  refine ⟨by by_contra h; exact hν (wdH_eq_zero ν (by omega)), ?_⟩
  obtain ⟨S, hS, hS0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
  have hE := isHorizStripOver_of_pieriEvalR_ne_zero (right_ne_zero_of_mul hS0)
  have hc : (baseDiag Λ r S).card + pStrip Λ r S = (YoungDiagram.ofPartition ν).card := by
    rw [YoungDiagram.card_ofPartition, ← hn]
    exact card_baseDiag hΛ hS
  exact (le_pStrip hS).trans (le_rowLen_zero_of_isHorizStripOver hE hc)

/-! ### The width-drop theorem -/

/-- **The width-drop theorem at `C_* = 20`**. Let `λ ⊢ n` have
`h ≥ 3` rows and first row `a ≥ 20 (h - 1)`. There are convex weights `w_ν`, supported on
partitions with fewer than `h` rows and first row at least `a`, such that
`I_λ(A) ≤ ∑_ν w_ν I_ν(A)` for every positive semidefinite `A`. -/
theorem width_drop_immanant_le_twenty (n : ℕ) (p : Nat.Partition n)
    (hh : 3 ≤ (YoungDiagram.ofPartition p).colLen 0)
    (ha : 20 * ((YoungDiagram.ofPartition p).colLen 0 - 1) ≤
      (YoungDiagram.ofPartition p).rowLen 0) :
    ∃ w : Nat.Partition n → ℝ, (∀ ν, 0 ≤ w ν) ∧ ∑ ν, w ν = 1 ∧
      (∀ ν, w ν ≠ 0 → (YoungDiagram.ofPartition ν).colLen 0 <
          (YoungDiagram.ofPartition p).colLen 0 ∧
        (YoungDiagram.ofPartition p).rowLen 0 ≤ (YoungDiagram.ofPartition ν).rowLen 0) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  classical
  set Λ := YoungDiagram.ofPartition p with hΛdef
  set r := Λ.colLen 0 - 1 with hrdef
  have hΛ : Λ.colLen 0 = r + 1 := by omega
  have hr1 : 1 ≤ r := by omega
  have har : 20 * r ≤ Λ.rowLen 0 := ha
  have hn : Λ.card = n := YoungDiagram.card_ofPartition p
  have hiff : ∀ ν : Nat.Partition n, YoungDiagram.ofPartition ν = Λ ↔ ν = p := fun ν =>
    ofPartition_injective.eq_iff
  set D0 := ∏ j ∈ range r, (zPt (Λ.rowLen 0) + 1 + j) with hD0
  have hz0 : 0 < zPt (Λ.rowLen 0) := by
    rw [zPt]
    have : (20 : ℝ) ≤ Λ.rowLen 0 := by exact_mod_cast (show 20 ≤ Λ.rowLen 0 by omega)
    linarith
  have hD0pos : 0 < D0 := Finset.prod_pos fun j _ => by positivity
  have hf0 : ∀ ν : Nat.Partition n, 0 < (spechtChar ν 1).re := fun ν => spechtChar_one_re_pos ν
  set D := (spechtChar p 1).re * D0 with hDdef
  have hD : 0 < D := mul_pos (hf0 p) hD0pos
  have hval : ∀ ν, wdW hΛ hn ν = (spechtChar ν 1).re * wdH Λ r ν -
      if ν = p then D else 0 := by
    intro ν
    rw [wdW_eq hΛ hn hr1 ν]
    by_cases hν : ν = p
    · subst hν
      rw [ite_eq_left ((hiff _).2 rfl), ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hν ((hiff ν).1 h)), ite_eq_right hν, zero_mul]
  have hsumH : ∑ ν : Nat.Partition n, (spechtChar ν 1).re * wdH Λ r ν = D := by
    have h := sum_wdW hΛ hn
    simp only [hval, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    linarith
  refine ⟨fun ν => (spechtChar ν 1).re * wdH Λ r ν / D,
    fun ν => div_nonneg (mul_nonneg (hf0 ν).le (wdH_nonneg hr1 har ν)) hD.le, ?_,
    fun ν hν => ?_, fun A hA => ?_⟩
  · rw [← Finset.sum_div, hsumH, div_self hD.ne']
  · have hH : wdH Λ r ν ≠ 0 := fun h => hν (by simp [h])
    obtain ⟨h1, h2⟩ := wdH_support hΛ hn ν hH
    exact ⟨by omega, h2⟩
  · have h := wdW_immanant_nonneg hΛ hn hr1 har A hA
    simp only [hval, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    have : ∑ ν : Nat.Partition n, (spechtChar ν 1).re * wdH Λ r ν / D * (normImmanant ν A).re =
        (∑ ν : Nat.Partition n, (spechtChar ν 1).re * wdH Λ r ν * (normImmanant ν A).re) / D := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [this, le_div_iff₀ hD]
    linarith

/-- **`I_λ ≤ per` for wide diagrams.** For every positive semidefinite `A` and every partition `λ`
with at most two rows, or with `h ≥ 3` rows and first row at least `20 (h - 1)`,
`I_λ(A) ≤ per(A)`. -/
theorem normImmanant_le_permanent_of_wide_twenty (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (p : Nat.Partition n)
    (hp : (YoungDiagram.ofPartition p).colLen 0 ≤ 2 ∨
      20 * ((YoungDiagram.ofPartition p).colLen 0 - 1) ≤ (YoungDiagram.ofPartition p).rowLen 0) :
    (normImmanant p A).re ≤ A.permanent.re := by
  induction hh : (YoungDiagram.ofPartition p).colLen 0 using Nat.strong_induction_on
    generalizing p with
  | _ h ih =>
    by_cases h2 : h ≤ 2
    · exact normImmanant_le_permanent_of_colLen_le_two n p (hh ▸ h2) A hA
    have hwide : 20 * (h - 1) ≤ (YoungDiagram.ofPartition p).rowLen 0 := by
      rcases hp with hp | hp
      · omega
      · rwa [hh] at hp
    obtain ⟨w, hw0, hw1, hwsupp, hwI⟩ :=
      width_drop_immanant_le_twenty n p (by omega) (by rw [hh]; exact hwide)
    refine (hwI A hA).trans ?_
    calc ∑ ν, w ν * (normImmanant ν A).re ≤ ∑ ν, w ν * A.permanent.re := by
          refine Finset.sum_le_sum fun ν _ => ?_
          by_cases hν : w ν = 0
          · rw [hν, zero_mul, zero_mul]
          obtain ⟨hc, hr⟩ := hwsupp ν hν
          rw [hh] at hc
          refine mul_le_mul_of_nonneg_left (ih _ hc ν ?_ rfl) (hw0 ν)
          by_cases hν2 : (YoungDiagram.ofPartition ν).colLen 0 ≤ 2
          · exact Or.inl hν2
          · right
            have : 20 * ((YoungDiagram.ofPartition ν).colLen 0 - 1) ≤ 20 * (h - 1) := by omega
            omega
      _ = A.permanent.re := by rw [← Finset.sum_mul, hw1, one_mul]

end Assembly

end Lieb
