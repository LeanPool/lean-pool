/-
Copyright (c) 2026 Pedro Tradacete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro Tradacete
-/
module

public import LeanPool.PositiveInvariantSubspace.Levels
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Extend

/-! Compatible extensions and the norm limit on the Lebesgue space in §3. -/

@[expose] public section

noncomputable section
open Polynomial Filter
open scoped Topology ComplexOrder

namespace PositiveInvariantSubspace

/-- §3. Iterated extension of a finite operator, including the empty extension. -/
def iterAlpha (n : ℕ) (A : LevelOp n) : (k : ℕ) → LevelOp (n + k)
  | 0 => A
  | k + 1 => (standardCopies (dim (n + k))).alpha (iterAlpha n A k)

private theorem pull_push {d D : ℕ} (c : Copies d D) (s t : Bool) (x : K d) :
    (c.J s).adjoint (c.J t x) = if s=t then x else 0 := by
  have h := DFunLike.congr_fun (copies_cross c s t) x
  cases s <;> cases t <;> simpa using h

private theorem alpha_add {d D : ℕ} (c : Copies d D) (A B : MatrixOp d) :
    c.alpha (A+B) = c.alpha A + c.alpha B := by
  ext x : 1
  simp only [Copies.alpha, Copies.dualBlock, corner, add_apply,
    ContinuousLinearMap.comp_apply, map_add]
  abel

private theorem alpha_smul {d D : ℕ} (c : Copies d D) (z : ℂ) (A : MatrixOp d) :
    c.alpha (z • A) = z • c.alpha A := by
  ext x : 1
  simp [Copies.alpha, Copies.dualBlock, corner, smul_add]

/-- §3. Multiplication, the support projection of the identity, and preservation of norm. -/
theorem alpha_algebra {d D : ℕ} (c : Copies d D) (A B : MatrixOp d) :
    c.alpha (A * B) = c.alpha A * c.alpha B ∧
    c.alpha 1 = (c.J false).comp (c.J false).adjoint + (c.J true).comp (c.J true).adjoint ∧
    ‖c.alpha A‖ = ‖A‖ := by
  refine ⟨?_, ?_, by simpa [Copies.alpha] using dualBlock_norm c A A⟩
  · ext x : 1
    simp [Copies.alpha, Copies.dualBlock, corner, mul_apply_eq_comp, pull_push]
  · ext x : 1
    simp [Copies.alpha, Copies.dualBlock, corner]

/-- §3. Compatible extensions agree on nested subspaces and all have the original norm. -/
theorem iterAlpha_spec (n k : ℕ) (A : LevelOp n) (v : Level (n + k)) :
    ‖iterAlpha n A k‖ = ‖A‖ ∧
    iterAlpha n A (k + 1) (inclusion (n + k) v) =
      inclusion (n + k) (iterAlpha n A k v) := by
  refine ⟨?_, (inclusion_spec (n + k) (iterAlpha n A k) v).2.2⟩
  clear v
  induction k with
  | zero => rfl
  | succ k ih => exact ((alpha_algebra _ _ (iterAlpha n A k)).2.2).trans ih

/-- §3. The extension to H is uniquely specified by its actions on the dense nested spaces. -/
def Extends (n : ℕ) (A : LevelOp n) (B : Op ℂ H) : Prop :=
  ∀ k (v : Level (n + k)), B (realize (n + k) v) = realize (n + k) (iterAlpha n A k v)

private theorem level_mem_succ (n : ℕ) (x : Level n) :
    realize (n+1) (inclusion n x) = realize n x :=
  DFunLike.congr_fun (realize_spec n).2.2.2 x

private theorem range_mono : Monotone (fun k => Set.range (realize k)) :=
  monotone_nat_of_le_succ (fun k _ ⟨v, hv⟩ => ⟨inclusion k v, (level_mem_succ k v).trans hv⟩)

private theorem tail_dense (n : ℕ) : Dense (⋃ k, Set.range (realize (n + k))) := by
  apply levels_dense.mono
  intro x hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨k, range_mono (Nat.le_add_left k n) hk⟩

private theorem ext_on_tail (n : ℕ) {B C : Op ℂ H}
    (h : ∀ k (v : Level (n + k)), B (realize (n + k) v) = C (realize (n + k) v)) : B = C := by
  ext x : 1
  apply (tail_dense n).induction (P := fun x => B x = C x) _ (isClosed_eq B.continuous C.continuous)
  rintro y hy
  obtain ⟨k, v, rfl⟩ := Set.mem_iUnion.mp hy
  exact h k v

private def stageGraph (n : ℕ) (A : LevelOp n) (k : ℕ) : Submodule ℂ (H × H) :=
  LinearMap.range ((realize (n + k)).toLinearMap.prod
    ((realize (n + k)).comp (iterAlpha n A k)).toLinearMap)

private theorem stageGraph_mono (n : ℕ) (A : LevelOp n) : Monotone (stageGraph n A) := by
  apply monotone_nat_of_le_succ
  rintro k _ ⟨v, rfl⟩
  refine ⟨inclusion (n + k) v, Prod.ext (level_mem_succ _ _) ?_⟩
  change realize (n+k+1) (iterAlpha n A (k+1) (inclusion (n + k) v)) = _
  rw [(iterAlpha_spec n k A v).2, level_mem_succ]
  rfl

/-- §3. Existence and uniqueness of the bounded extension from the dense union. -/
theorem exists_unique_extension (n : ℕ) (A : LevelOp n) :
    ∃! B : Op ℂ H, Extends n A B := by
  let G := ⨆ k, stageGraph n A k
  let e := (LinearMap.fst ℂ H H).comp G.subtype
  let f := (LinearMap.snd ℂ H H).comp G.subtype
  have point (k : ℕ) (v : Level (n + k)) :
      (realize (n + k) v, realize (n + k) (iterAlpha n A k v)) ∈ G :=
    le_iSup (stageGraph n A) k (show _ ∈ stageGraph n A k from ⟨v, rfl⟩)
  have he : DenseRange e := by
    apply (tail_dense n).mono
    intro x hx
    obtain ⟨k, v, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨_, point k v⟩, rfl⟩
  have hb (z : G) : ‖f z‖ ≤ ‖A‖ * ‖e z‖ := by
    obtain ⟨k, v, hv⟩ := (Submodule.mem_iSup_of_directed _ (stageGraph_mono n A).directed_le).mp
      z.property
    change ‖z.val.2‖ ≤ ‖A‖ * ‖z.val.1‖
    rw [← hv]
    change ‖realize _ (iterAlpha n A k v)‖ ≤ ‖A‖ * ‖realize _ v‖
    have iso := (AddMonoidHomClass.isometry_iff_norm (realize (n + k))).mp (realize_spec (n + k)).1
    rw [iso, iso, ← (iterAlpha_spec n k A v).1]
    exact (iterAlpha n A k).le_opNorm _
  have extn : Extends n A (f.extendOfNorm e) := fun k v =>
    LinearMap.extendOfNorm_eq he ⟨‖A‖, hb⟩ (⟨_, point k v⟩ : G)
  exact ⟨_, extn, fun B hB => ext_on_tail n (fun k v => (hB k v).trans (extn k v).symm)⟩

/-- §3. The unique bounded extension Â. -/
def hat (n : ℕ) (A : LevelOp n) := (exists_unique_extension n A).choose

private theorem realNorm (n : ℕ) (v : Level n) : ‖realize n v‖ = ‖v‖ :=
  (realize_spec n).1.norm_map_of_map_zero (map_zero _) v

private theorem nonnegative_push {d D : ℕ} (e : Fin d ↪ Fin D) {x : K d}
    (hx : ∀ i, 0 ≤ x i) (j : Fin D) : 0 ≤ coordMap e x j := by
  rw [coordMap_push]
  exact Finset.sum_nonneg fun i _ => by split <;> simp [hx]

private theorem iter_positive (n : ℕ) {A : LevelOp n} (hp : ∀ i j, 0 ≤ entry A i j) (k : ℕ) :
    ∀ x : Level (n + k), (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ iterAlpha n A k x i := by
  induction k with
  | zero =>
    intro x hx i
    change 0 ≤ A x i
    rw [apply_eq_sum_entry]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (hp i j)
  | succ k ih =>
    intro x hx i
    let c := standardCopies (dim (n + k))
    have copy (e : Fin (dim (n + k)) ↪ Fin (dim (n+k+1))) :
        0 ≤ coordMap e (iterAlpha n A k ((coordMap e).adjoint x)) i :=
      nonnegative_push e (ih _ (fun j => by rw [coordMap_pull]; exact hx _)) i
    exact add_nonneg (copy c.minus) (copy c.plus)

/-- §3. The extension realizes every finite action, has the original norm and preserves
  positivity. -/
theorem hat_spec (n : ℕ) (A : LevelOp n) :
    Extends n A (hat n A) ∧ ‖hat n A‖ = ‖A‖ ∧
    ((∀ i j, 0 ≤ entry A i j) → LatticePositive (hat n A)) := by
  have act : Extends n A (hat n A) := (exists_unique_extension n A).choose_spec.1
  refine ⟨act, le_antisymm ?_ ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    apply (tail_dense n).induction (P := fun x => ‖hat n A x‖ ≤ ‖A‖ * ‖x‖)
      _ (isClosed_le (by fun_prop) (by fun_prop))
    intro x hx
    obtain ⟨k, v, rfl⟩ := Set.mem_iUnion.mp hx
    rw [act k, realNorm, realNorm, ← (iterAlpha_spec n k A v).1]
    exact (iterAlpha n A k).le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have h := (hat n A).le_opNorm (realize n x)
    erw [act 0 x] at h
    simpa only [realNorm, iterAlpha] using h
  · intro hp x hx
    have hlim := (projection_spec n).2.2.2.2.2 x
    have shift : Tendsto (fun k : ℕ => n + k) atTop atTop := by
      simpa only [Nat.add_comm n] using tendsto_add_atTop_nat n
    apply positive_cones_closed.1.mem_of_tendsto (((hat n A).continuous.tendsto x).comp (hlim.comp
      shift))
    apply Filter.Eventually.of_forall
    intro k
    change Nonnegative (hat n A (realize (n + k) ((realize (n + k)).adjoint x)))
    rw [act k]
    exact ((realize_cone _).1 _).2 (iter_positive n hp k _ ((realize_cone _).2 x hx))

private theorem iter_add (n : ℕ) (A B : LevelOp n) (k : ℕ) :
    iterAlpha n (A+B) k = iterAlpha n A k + iterAlpha n B k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterAlpha, ih, alpha_add]; rfl

private theorem iter_smul (n : ℕ) (z : ℂ) (A : LevelOp n) (k : ℕ) :
    iterAlpha n (z • A) k = z • iterAlpha n A k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterAlpha, ih, alpha_smul]; rfl

private theorem iter_mul (n : ℕ) (A B : LevelOp n) (k : ℕ) :
    iterAlpha n (A*B) k = iterAlpha n A k * iterAlpha n B k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterAlpha, ih, (alpha_algebra _ _ _).1]; rfl

private theorem iter_shift (n : ℕ) (A : LevelOp n) (k : ℕ) :
    HEq (iterAlpha n A (k+1)) (iterAlpha (n+1) ((standardCopies (dim n)).alpha A) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let F (i : ℕ) (B : LevelOp i) := (standardCopies (dim i)).alpha B
    exact (by
      have step {i j : ℕ} (h : i = j) {B : LevelOp i} {C : LevelOp j} (hh : HEq B C) :
          HEq (F i B) (F j C) := by subst j; cases hh; rfl
      exact step (by omega : n+(k+1) = n+1+k) ih)

private theorem extends_shift (n : ℕ) (A : LevelOp n) :
    Extends (n+1) ((standardCopies (dim n)).alpha A) (hat n A) := by
  intro k v
  have move {i j : ℕ} (h : i=j) {B : LevelOp i} {C : LevelOp j} (he : HEq B C)
      (hx : ∀ x : Level i, hat n A (realize i x) = realize i (B x)) :
      ∀ x : Level j, hat n A (realize j x) = realize j (C x) := by
    subst j
    cases he
    exact hx
  exact move (by omega : n+(k+1) = n+1+k) (iter_shift n A k) ((hat_spec n A).1 (k+1)) v

/-- §3. Successive representatives have the same extension. The extension is linear and
  multiplicative. -/
theorem hat_algebra (n : ℕ) (A B : LevelOp n) (z : ℂ) :
    hat (n + 1) ((standardCopies (dim n)).alpha A) = hat n A ∧
    hat n (A + B) = hat n A + hat n B ∧ hat n (z • A) = z • hat n A ∧
    hat n (A * B) = hat n A * hat n B := by
  refine ⟨((exists_unique_extension _ _).unique (extends_shift n A) (hat_spec _ _).1).symm, ?_,
    ?_, ?_⟩
  · apply ext_on_tail n
    intro k v
    simp only [add_apply, (hat_spec _ _).1 k v, iter_add, map_add]
  · apply ext_on_tail n
    intro k v
    simp only [smul_apply, (hat_spec _ _).1 k v, iter_smul, map_smul]
  · apply ext_on_tail n
    intro k v
    rw [mul_apply_eq_comp, (hat_spec n (A*B)).1 k v, (hat_spec n B).1 k v,
      (hat_spec n A).1 k _, iter_mul, mul_apply_eq_comp]

/-- Equation (3.4). Polynomial functional calculus through the nonunital extension. -/
theorem hat_polynomial (n : ℕ) (A : LevelOp n) {q : ℂ[X]} (hq : q.eval 0 = 0) :
    aeval (hat n A) q = hat n (aeval A q) := by
  let L : LevelOp n →ₗ[ℂ] Op ℂ H :=
    { toFun := hat n
      map_add' := fun B C => (hat_algebra n B C 0).2.1
      map_smul' := fun z B => (hat_algebra n B 0 z).2.2.1 }
  have power (j : ℕ) : L (A^(j+1)) = L A ^ (j+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ A (j+1), (show L (A ^ (j+1) * A) = L (A^(j+1))
        * L A from (hat_algebra n (A^(j+1)) A 0).2.2.2),
        ih, pow_succ (L A) (j+1)]
  change aeval (L A) q = L (aeval A q)
  simp only [aeval_eq_sum_range, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  cases j with
  | zero => simp [show q.coeff 0 = 0 by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hq]
  | succ j => rw [power]

private theorem delta_decay {s : Stages} (hs : Admissible s) (n k : ℕ) :
    s.δ (n + k) ≤ s.δ n * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc s.δ (n + k + 1) ≤ s.δ (n + k) / 2 := hs.halving _
      _ ≤ (s.δ n * (1 / 2 : ℝ) ^ k) / 2 := by linarith
      _ = _ := by rw [pow_succ]; ring

private theorem hat_sub (n : ℕ) (A B : LevelOp n) :
    hat n (A - B) = hat n A - hat n B := by
  have neg := (hat_algebra n B B (-1)).2.2.1
  simp only [neg_one_smul] at neg
  simpa only [sub_eq_add_neg, neg] using (hat_algebra n A (-B) 0).2.1

/-- §3. The finite nilpotents form a Cauchy sequence in operator norm. -/
theorem hat_stage_cauchy {s : Stages} (hs : Admissible s) :
    (∀ n, ‖hat (n + 1) (s.t (n + 1)) - hat n (s.t n)‖ ≤ s.δ (n + 1)) ∧
    CauchySeq (fun n => hat n (s.t n)) := by
  have step (n : ℕ) : ‖hat (n+1) (s.t (n+1)) - hat n (s.t n)‖ ≤ s.δ (n+1) := by
    rw [← (hat_algebra n (s.t n) 0 0).1, ← hat_sub (n+1) (s.t (n+1))
      ((standardCopies (dim n)).alpha (s.t n)), (hat_spec _ _).2.1]
    exact (hs.step n).close
  refine ⟨step, cauchySeq_of_le_geometric (1/2) (s.δ 1) (by norm_num) (fun n => ?_)⟩
  rw [dist_comm, dist_eq_norm]
  exact (step n).trans (by simpa only [Nat.add_comm 1 n] using delta_decay hs 1 n)

/-- §3. The norm limit as a uniquely characterized bounded complex operator. -/
theorem exists_unique_limit {s : Stages} (hs : Admissible s) :
    ∃! T : Op ℂ H, Tendsto (fun n => hat n (s.t n)) atTop (𝓝 T) := by
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete (hat_stage_cauchy hs).2
  exact ⟨T, hT, fun _ h => tendsto_nhds_unique h hT⟩

/-- §3. The operator T attached to any admissible construction. -/
def limitOp {s : Stages} (hs : Admissible s) := (exists_unique_limit hs).choose

/-- Equation (3.5). Norm convergence, positivity, contraction, and the explicit tail bound. -/
theorem limit_spec {s : Stages} (hs : Admissible s) :
    Tendsto (fun n => hat n (s.t n)) atTop (𝓝 (limitOp hs)) ∧
    LatticePositive (limitOp hs) ∧ ‖limitOp hs‖ ≤ 1 ∧
    ∀ n, ‖limitOp hs - hat n (s.t n)‖ ≤ 2 * s.δ (n + 1) := by
  have hlim := (exists_unique_limit hs).choose_spec.1
  refine ⟨hlim, positive_cones_closed.2.mem_of_tendsto hlim (.of_forall fun n =>
    (hat_spec n _).2.2 (stage_bounds hs n).1.nonnegative), ?_, fun n => ?_⟩
  · apply le_of_tendsto hlim.norm
    exact .of_forall fun n => ((hat_spec n _).2.1.trans_lt (stage_bounds hs n).2.1).le
  · have hh : Tendsto (fun k : ℕ => hat (n + k) (s.t (n + k))) atTop (𝓝 (limitOp hs)) := by
      have shift : Tendsto (fun k : ℕ => n+k) atTop atTop := by
        simpa [Nat.add_comm] using tendsto_add_atTop_nat n
      exact hlim.comp shift
    have bound (k : ℕ) :
        dist (hat (n + k) (s.t (n + k))) (hat (n+k+1) (s.t (n+k+1))) ≤ s.δ (n+1) * (1/2 : ℝ)^k := by
      rw [dist_comm, dist_eq_norm]
      exact ((hat_stage_cauchy hs).1 _).trans (by convert delta_decay hs (n+1) k using 2; omega)
    have h := dist_le_of_le_geometric_of_tendsto₀ (1/2) _ (by norm_num) bound hh
    norm_num [dist_comm, dist_eq_norm, div_eq_mul_inv, mul_comm] at h ⊢
    exact h

/-- Equation (3.6). One polynomial on the limit approximates the whole finite operator extension. -/
theorem limit_polynomial_estimate {s : Stages} (hs : Admissible s) (n : ℕ)
    (A : idealBall (s.t n)) :
    ‖aeval (limitOp hs) (qRep A) - hat n A.val‖ ≤ 2 * polyBound (s.t n) * s.δ (n + 1) ∧
    2 * polyBound (s.t n) * s.δ (n + 1) ≤ budget s.μ (n + 1) := by
  have ht := stage_bounds hs n
  have hh := (hat_spec n (s.t n)).2.1
  have hq := representative_spec ht.1 A
  have hzero : (qRep A).eval 0 = 0 := by simp [hq.2.2.1]
  rw [← hq.2.1, ← hat_polynomial n (s.t n) hzero]
  have h := (polynomial_estimates ht.1 A (limitOp hs) (hat n (s.t n))
    (limit_spec hs).2.2.1 (hh.trans_lt ht.2.1).le)
  refine ⟨(le_max_right .. |>.trans h.2.2).trans ?_, hs.poly_rate n⟩
  calc polyBound (s.t n) * ‖limitOp hs - hat n (s.t n)‖
      ≤ polyBound (s.t n) * (2 * s.δ (n+1)) :=
        mul_le_mul_of_nonneg_left ((limit_spec hs).2.2.2 n) (by linarith [h.1])
    _ = _ := by ring

/-- §3. Finite-stage nilpotence and the quantitative bound on powers of T. -/
theorem limit_power_estimate {s : Stages} (hs : Admissible s) (n : ℕ) :
    (hat n (s.t n)) ^ dim n = 0 ∧
    ‖limitOp hs ^ dim n‖ ≤ 2 * dim n * s.δ (n + 1) ∧
    2 * dim n * s.δ (n + 1) ≤ dyadic ((n + 1) * dim n) := by
  have hd : dim n ≠ 0 := by have := dim_ge n; omega
  have hn := (triangular_minpoly (stage_bounds hs n).1).1
  have hzero : hat n 0 = 0 := norm_eq_zero.mp (by simpa using (hat_spec n 0).2.1)
  have he := hat_polynomial n (s.t n) (q := X ^ dim n) (by simp [hd])
  have nil : hat n (s.t n) ^ dim n = 0 := by simpa [hn, hzero] using he
  refine ⟨nil, ?_, hs.power_rate n⟩
  have h := power_estimate (limitOp hs) (hat n (s.t n)) (limit_spec hs).2.2.1
    (((hat_spec n _).2.1.trans_lt (stage_bounds hs n).2.1).le) (dim n)
  rw [nil, sub_zero] at h
  calc ‖limitOp hs ^ dim n‖ ≤ _ := h
    _ ≤ (dim n : ℝ) * (2 * s.δ (n+1)) :=
      mul_le_mul_of_nonneg_left ((limit_spec hs).2.2.2 n) (by positivity)
    _ = _ := by ring

/-- §3. The spectral radius is bounded by every indicated dyadic number and equals zero. -/
theorem limit_quasinilpotent {s : Stages} (hs : Admissible s) :
    (∀ n, spectralRadius ℂ (limitOp hs) ≤ ENNReal.ofReal (dyadic (n + 1))) ∧
    spectralRadius ℂ (limitOp hs) = 0 := by
  have bound (n : ℕ) : spectralRadius ℂ (limitOp hs) ≤ ENNReal.ofReal (dyadic (n+1)) := by
    have hd : 0 < dim n := by have := dim_ge n; omega
    apply (ENNReal.rpow_le_rpow_iff (show 0 < (dim n : ℝ) by exact_mod_cast hd)).mp
    rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by
      unfold dyadic
      positivity)]
    calc spectralRadius ℂ (limitOp hs) ^ dim n
        ≤ spectralRadius ℂ (limitOp hs ^ dim n) := spectralRadius_pow_le _ _ hd.ne'
      _ ≤ ‖limitOp hs ^ dim n‖ₑ := spectralRadius_le_eNorm ℂ _
      _ = ENNReal.ofReal ‖limitOp hs ^ dim n‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (dyadic (n+1) ^ dim n) := by
        have h := (limit_power_estimate hs n).2
        simpa [dyadic, pow_mul] using ENNReal.ofReal_le_ofReal (h.1.trans h.2)
  have hz : Tendsto (fun n => dyadic (n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have limitBound := ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto 0).comp hz) bound
  exact ⟨bound, le_antisymm (by simpa using limitBound) bot_le⟩

end PositiveInvariantSubspace
