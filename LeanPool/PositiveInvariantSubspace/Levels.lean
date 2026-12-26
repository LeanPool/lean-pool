/-
Copyright (c) 2026 Pedro Tradacete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro Tradacete
-/
module

public import LeanPool.PositiveInvariantSubspace.Step
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! The numerical induction, coordinate embeddings and interval realization of §3. -/

@[expose] public section

noncomputable section
open MeasureTheory Polynomial Filter
open scoped Topology ComplexOrder

namespace PositiveInvariantSubspace

/-- §3. The dimensions for the enlargement in the proof of Proposition 2.2. -/
def dim : ℕ → ℕ
  | 0 => 1
  | n + 1 => stepDim (dim n)

theorem dim_ge (n : ℕ) : n + 1 ≤ dim n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change n + 1 + 1 ≤ dim n + 1 + dim n * blocks (dim n)
    omega

/-- The finite Euclidean space at this stage of the construction. -/
abbrev Level (n : ℕ) := K (dim n)
/-- A bounded operator on the specified finite stage. -/
abbrev LevelOp (n : ℕ) := MatrixOp (dim n)

/-- §3. The dyadic factor 2⁻ᵏ. -/
def dyadic (k : ℕ) : ℝ := (2⁻¹ : ℝ) ^ k

/-- §3. The error γ at each positive stage. The unused stage-zero budget is zero. -/
def budget (μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => dyadic (n + 4) * (Finset.range (n + 1)).inf' (by simp) μ

/-- §3. The operator, error tolerance and mixing margin at each stage. -/
structure Stages where
  /-- The finite operator at each stage. -/
  t : (n : ℕ) → LevelOp n
  /-- The permitted perturbation at each stage. -/
  δ : ℕ → ℝ
  /-- The positive pairing margin supplied by the finite-stage construction. -/
  μ : ℕ → ℝ

/-- §3, including (3.1). All initial conditions, decrease rates and one-step properties. -/
structure Admissible (s : Stages) : Prop where
  t_zero : s.t 0 = 0
  δ_zero : s.δ 0 = 1 / 2
  μ_zero : s.μ 0 = 1
  δ_pos : ∀ n, 0 < s.δ n
  halving : ∀ n, s.δ (n + 1) ≤ s.δ n / 2
  poly_rate : ∀ n, 2 * polyBound (s.t n) * s.δ (n + 1) ≤ budget s.μ (n + 1)
  power_rate : ∀ n, 2 * dim n * s.δ (n + 1) ≤ dyadic ((n + 1) * dim n)
  step : ∀ n, StepBounds (standardCopies (dim n)) (s.t n) (s.t (n + 1))
    (s.δ (n + 1)) (budget s.μ (n + 1)) (s.μ (n + 1))

private structure Seed (n : ℕ) where
  t : LevelOp n
  δ : ℝ
  μ : ℝ
  minimum : ℝ
  ht : Triangular t
  hn : ‖t‖ < 1
  hδ : 0 < δ
  hm : 0 < minimum

private def firstSeed : Seed 0 where
  t := 0
  δ := 1/2
  μ := 1
  minimum := 1
  ht := by
    refine ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, ?_⟩
    intro i j h
    have := i.isLt
    have := j.isLt
    simp [dim] at *
    omega
  hn := by simp
  hδ := by norm_num
  hm := zero_lt_one

private def tolerance {n : ℕ} (a : Seed n) : ℝ :=
  min (a.δ / 2) (min ((dyadic (n+4) * a.minimum) / (2 * polyBound a.t))
    (dyadic ((n+1)*dim n) / (2 * dim n)))

private theorem tolerance_spec {n : ℕ} (a : Seed n) :
    0 < tolerance a ∧ tolerance a ≤ a.δ / 2 ∧
    2 * polyBound a.t * tolerance a ≤ dyadic (n+4) * a.minimum ∧
    2 * dim n * tolerance a ≤ dyadic ((n+1)*dim n) := by
  have hd : (0 : ℝ) < dim n := by exact_mod_cast (show 0 < dim n by have := dim_ge n; omega)
  have hl : 0 < polyBound a.t := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hg (k : ℕ) : 0 < dyadic k := pow_pos (by norm_num) _
  have hδ := a.hδ
  have hm := a.hm
  refine ⟨lt_min (half_pos hδ) (lt_min (div_pos (mul_pos (hg _) hm) (by positivity))
    (div_pos (hg _) (by positivity))), min_le_left .., ?_, ?_⟩
  · rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact (min_le_right ..).trans (min_le_left ..)
  · rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact (min_le_right ..).trans (min_le_right ..)

private theorem nextSeed_exists {n : ℕ} (a : Seed n) :
    ∃ b : Seed (n+1), b.δ = tolerance a ∧ b.minimum = min b.μ a.minimum ∧
      StepBounds (standardCopies (dim n)) a.t b.t b.δ (dyadic (n+4)*a.minimum) b.μ := by
  have hg : 0 < dyadic (n+4)*a.minimum := mul_pos (pow_pos (by norm_num) _) a.hm
  obtain ⟨η, _, κ, _, μ, h⟩ := standard_step a.ht a.hn (tolerance_spec a).1 hg
  exact ⟨⟨_, _, μ, min μ a.minimum, h.triangular, h.strict, (tolerance_spec a).1,
    lt_min h.margin_pos a.hm⟩, rfl, rfl, h⟩

private def seed : (n : ℕ) → Seed n
  | 0 => firstSeed
  | n+1 => (nextSeed_exists (seed n)).choose

private theorem seed_minimum (n : ℕ) : (seed n).minimum =
    (Finset.range (n+1)).inf' (by simp) (fun j => (seed j).μ) := by
  induction n with
  | zero => simp [seed, firstSeed]
  | succ n ih =>
    rw [show (seed (n+1)).minimum = min (seed (n+1)).μ (seed n).minimum from
      (nextSeed_exists (seed n)).choose_spec.2.1, ih]
    simp only [Finset.range_add_one (n := n+1), Finset.inf'_insert (show (Finset.range
      (n+1)).Nonempty by simp)]

/-- §3. Existence of the whole sequence by induction, including a positive δ at each step. -/
theorem exists_stages : ∃ s : Stages, Admissible s := by
  let s : Stages := ⟨fun n => (seed n).t, fun n => (seed n).δ, fun n => (seed n).μ⟩
  have hb (n : ℕ) : budget s.μ (n+1) = dyadic (n+4) * (seed n).minimum := by rw [seed_minimum]; rfl
  have hd (n : ℕ) : s.δ (n+1) = tolerance (seed n) := (nextSeed_exists (seed n)).choose_spec.1
  refine ⟨s, ⟨rfl, rfl, rfl, fun n => (seed n).hδ, fun n => ?_, fun n => ?_, fun n => ?_,
    fun n => ?_⟩⟩
  · rw [hd]; exact (tolerance_spec (seed n)).2.1
  · rw [hd, hb]; exact (tolerance_spec (seed n)).2.2.1
  · rw [hd]; exact (tolerance_spec (seed n)).2.2.2
  · rw [hb]; exact (nextSeed_exists (seed n)).choose_spec.2.2

/-- §3. A fixed sequence selected from the induction. -/
def stages : Stages := exists_stages.choose

/-- §3. Triangularity, contraction and positive margins at all levels, including level zero. -/
theorem stage_bounds {s : Stages} (hs : Admissible s) (n : ℕ) :
    Triangular (s.t n) ∧ ‖s.t n‖ < 1 ∧ 0 < s.μ n := by
  cases n with
  | zero =>
    rw [hs.t_zero, hs.μ_zero]
    refine ⟨⟨fun _ _ => le_rfl, fun _ _ _ => rfl, ?_⟩, by simp, zero_lt_one⟩
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    change i.val < 1 at hi
    change j.val < 1 at hj
    omega
  | succ n => exact ⟨(hs.step n).triangular, (hs.step n).strict, (hs.step n).margin_pos⟩

private theorem budget_nonneg {s : Stages} (hs : Admissible s) (k : ℕ) :
    0 ≤ budget s.μ k := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    apply mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) _)
    exact Finset.le_inf' _ _ (fun j _ => (stage_bounds hs j).2.2.le)

/-- Equation (3.2). The entire future error is summable and bounded by μₙ/8. -/
theorem budget_tail {s : Stages} (hs : Admissible s) (n : ℕ) :
    Summable (fun j => budget s.μ (n + 1 + j)) ∧
      ∑' j, budget s.μ (n + 1 + j) ≤ s.μ n / 8 := by
  have bound (j : ℕ) : budget s.μ (n + 1 + j) ≤ (s.μ n / 16) * ((1 : ℝ) / 2) ^ j := by
    rw [show n + 1 + j = (n + j) + 1 by omega, budget]
    apply le_trans (mul_le_mul_of_nonneg_left
      (Finset.inf'_le s.μ (show n ∈ Finset.range (n + j + 1) by simp))
      (show 0 ≤ dyadic (n + j + 4) by unfold dyadic; positivity))
    have hj : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hμ := (stage_bounds hs n).2.2.le
    have hpow : 0 ≤ (2⁻¹ : ℝ) ^ j := by positivity
    simp only [dyadic, pow_add, one_div]
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (mul_nonneg hpow hμ)]
  have major := hasSum_geometric_two.mul_left (s.μ n / 16)
  have summ := major.summable.of_nonneg_of_le (fun j => budget_nonneg hs _) bound
  exact ⟨summ, (summ.tsum_le_tsum bound major.summable).trans (by rw [major.tsum_eq]; linarith)⟩

/-- §§3–4. The same tail bound applies to each partial sum, uniformly in its length. -/
theorem budget_interval {s : Stages} (hs : Admissible s) (n k : ℕ) :
    ∑ j ∈ Finset.range k, budget s.μ (n + 1 + j) ≤ s.μ n / 8 := by
  exact ((budget_tail hs n).1.sum_le_tsum _ (fun j _ => budget_nonneg hs _)).trans (budget_tail hs
    n).2

/-- Equation (3.3). The average of the two inclusions, normalized as an isometry. -/
def inclusion (n : ℕ) : Level n →L[ℂ] Level (n + 1) :=
  (Real.sqrt 2)⁻¹ • ((standardCopies (dim n)).J false + (standardCopies (dim n)).J true)

/-- §3. The coordinatewise lattice modulus in complex Euclidean space. -/
def coordModulus {d : ℕ} (v : K d) : K d := WithLp.toLp 2 fun i => (‖v i‖ : ℂ)

private theorem split_apply {d D : ℕ} (c : Copies d D) (s t : Bool) (x : K d) :
    (c.J s).adjoint (c.J t x) = if s=t then x else 0 := by
  have h := DFunLike.congr_fun (copies_cross c s t) x
  cases s <;> cases t <;> simpa using h

private theorem coord_on {d D : ℕ} (e : Fin d ↪ Fin D) (v : K d) (i : Fin d) :
    coordMap e v (e i) = v i := by simp [coordMap_push]

private theorem coord_off {d D : ℕ} (e : Fin d ↪ Fin D) (v : K d) {r : Fin D}
    (h : ∀ i, e i ≠ r) : coordMap e v r = 0 := by simp [coordMap_push, h]

/-- §3. Isometry, preservation of modulus, and intertwining of α with the inclusion. -/
theorem inclusion_spec (n : ℕ) (A : LevelOp n) (v : Level n) :
    Isometry (inclusion n) ∧ inclusion n (coordModulus v) = coordModulus (inclusion n v) ∧
    (standardCopies (dim n)).alpha A (inclusion n v) = inclusion n (A v) := by
  let c := standardCopies (dim n)
  have normJ (s : Bool) (x : Level n) : ‖c.J s x‖ = ‖x‖ := by
    have hi := (c.J s).isometry_iff_adjoint_comp_self.mpr (by simpa using copies_cross c s s)
    exact hi.norm_map_of_map_zero (map_zero _) x
  have pos : 0 < Real.sqrt 2 := by positivity
  refine ⟨(AddMonoidHomClass.isometry_iff_norm _).2 (fun x => ?_), ?_, ?_⟩
  · have orth : inner ℂ (c.J false x) (c.J true x) = 0 := by
      rw [← (c.J false).adjoint_inner_right, split_apply]; simp
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
    rw [normJ, normJ] at h
    change ‖(Real.sqrt 2)⁻¹ • (c.J false x + c.J true x)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    apply (div_eq_iff pos.ne').2
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  · ext r
    change (Real.sqrt 2)⁻¹ • ((coordMap c.minus (coordModulus v))
      r + (coordMap c.plus (coordModulus v)) r) =
      (‖(Real.sqrt 2)⁻¹ • (coordMap c.minus v r + coordMap c.plus v r)‖ : ℂ)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Complex.ofReal_mul, Complex.real_smul]
    congr 1
    by_cases hm : ∃ i, c.minus i = r
    · obtain ⟨i, rfl⟩ := hm
      simp [coord_on, coord_off _ _ (fun j => (c.separate i j).symm), coordModulus]
    · by_cases hp : ∃ i, c.plus i = r
      · obtain ⟨i, rfl⟩ := hp
        simp [coord_on, coord_off _ _ (fun j => c.separate j i), coordModulus]
      · push Not at hm hp
        simp [coord_off _ _ hm, coord_off _ _ hp]
  · have pull (s : Bool) : (c.J s).adjoint (inclusion n v) = (Real.sqrt 2)⁻¹ • v := by
      change (c.J s).adjoint ((Real.sqrt 2)⁻¹ • (c.J false v + c.J true v)) = _
      simp only [ContinuousLinearMap.map_smul_of_tower, map_add, split_apply]
      cases s <;> simp
    change c.J false (A ((c.J false).adjoint (inclusion n v))) +
      c.J true (A ((c.J true).adjoint (inclusion n v))) = (Real.sqrt 2)⁻¹ • (c.J false (A v)
        + c.J true (A v))
    rw [pull, pull]
    simp only [ContinuousLinearMap.map_smul_of_tower, smul_add]

/-- §3. Interval endpoints, interpreted as a half-open interval of the unit interval. -/
structure Cell where
  /-- The left endpoint of the interval. -/
  left : ℝ
  /-- The right endpoint of the interval. -/
  right : ℝ

/-- The half-open interval of this cell, as a set in the unit interval. -/
def Cell.carrier (c : Cell) : Set unitInterval := Subtype.val ⁻¹' Set.Ico c.left c.right
/-- The difference between the right and left endpoints. -/
def Cell.length (c : Cell) := c.right - c.left
/-- Split the interval at its midpoint and select the left or right half. -/
def Cell.half (c : Cell) (rightHalf : Bool) : Cell :=
  let mid := (c.left + c.right) / 2
  if rightHalf then ⟨mid, c.right⟩ else ⟨c.left, mid⟩

/-- §3. The complementary coordinates subdivide the next shell into equal intervals. -/
def freshCell (n r : ℕ) : Cell :=
  let count := dim (n + 1) - 2 * dim n
  let a := 1 - dyadic (n + 1)
  let width := (1 - dyadic (n + 2) - a) / count
  ⟨a + r * width, a + (r + 1 : ℝ) * width⟩

/-- §3. The old minus and plus copies get the two halves. The extra scalar is fresh slot zero.
Other fresh slots follow the lexicographic block ordering of Proposition 2.2. -/
def intervalAt : ℕ → ℕ → Cell
  | 0, _ => ⟨0, 1 / 2⟩
  | n + 1, i =>
    let d := dim n
    let m := blocks d
    let offset := i - (d + 1)
    if i < d then (intervalAt n i).half false
    else if i = d then freshCell n 0
    else if offset % m = 0 then (intervalAt n (offset / m)).half true
    else freshCell n (1 + (offset / m) * (m - 1) + (offset % m - 1))

/-- §3. The cell of a valid coordinate at level n. -/
def cell (n : ℕ) (i : Fin (dim n)) := intervalAt n i.val

private def freshCount (d : ℕ) := 1 + d * (blocks d - 1)

private theorem freshCount_eq (d : ℕ) : stepDim d - 2*d = freshCount d := by
  have hm : 1 ≤ blocks d := le_trans (by decide : 1 ≤ 2) (le_max_left ..)
  have he := Nat.mul_add d (blocks d - 1) 1
  rw [Nat.sub_add_cancel hm, Nat.mul_one] at he
  unfold stepDim freshCount
  omega

private def cut (n : ℕ) := 1 - dyadic (n+1)
private def width (n : ℕ) := (cut (n+1) - cut n) / (freshCount (dim n) : ℝ)

private theorem dyadic_pos (n : ℕ) : 0 < dyadic n := pow_pos (by norm_num) _
private theorem dyadic_succ (n : ℕ) : dyadic (n+1) = dyadic n / 2 := by simp [dyadic, pow_succ,
  div_eq_mul_inv]
private theorem width_spec (n : ℕ) : 0 < width n ∧ width n ≤ dyadic (n+1) ∧
    cut n + (freshCount (dim n) : ℝ) * width n = cut (n+1) := by
  have hc : (1:ℝ) ≤ freshCount (dim n) := by exact_mod_cast (show 1 ≤ freshCount (dim n)
    by unfold freshCount; omega)
  have hd := dyadic_pos (n+1)
  have hw : cut (n+1) - cut n = dyadic (n+1) / 2 := by unfold cut; rw [dyadic_succ (n+1)]; ring
  unfold width
  refine ⟨div_pos (by linarith) (by linarith), (div_le_iff₀ (by linarith)).2 ?_, ?_⟩
  · nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hc)]
  · field_simp [show (freshCount (dim n) : ℝ) ≠ 0 by linarith]; ring

private theorem fresh_eq (n r : ℕ) : freshCell n r =
    ⟨cut n + r * width n, cut n + (r+1 : ℝ) * width n⟩ := by
  simp only [freshCell, width, cut, dim, freshCount_eq]

theorem cell_length_le_dyadic (n : ℕ) (i : Fin (dim n)) : (cell n i).length ≤ dyadic n := by
  suffices ∀ j, (intervalAt n j).length ≤ dyadic n from this i
  clear i
  induction n with
  | zero => intro j; norm_num [intervalAt, Cell.length, dyadic]
  | succ n ih =>
    have half (k : ℕ) (b : Bool) : ((intervalAt n k).half b).length ≤ dyadic (n+1) := by
      have h := ih k
      rw [dyadic_succ]
      cases b <;> simp only [Cell.half, Bool.false_eq_true, ite_false, ite_true,
        Cell.length] at * <;> linarith
    have fresh (r : ℕ) : (freshCell n r).length ≤ dyadic (n+1) := by
      rw [fresh_eq]; change _ - _ ≤ _
      linarith only [(width_spec n).2.1]
    intro j
    simp only [intervalAt]
    split <;> first | apply half | split <;> first | apply fresh | split <;> first | apply half |
      apply fresh

private abbrev FreshSlot (d : ℕ) := Fin 1 ⊕ Fin d × Fin (blocks d - 1)
private abbrev Slot (d : ℕ) := (Fin d × Bool) ⊕ FreshSlot d

private def freshRank (d : ℕ) : FreshSlot d ≃ Fin (freshCount d) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

private def rearrange (d : ℕ) : Slot d ≃ (Fin d ⊕ Fin 1) ⊕ Fin d × (Fin 1 ⊕ Fin (blocks d - 1))
  where
  toFun
    | .inl (i, false) => .inl (.inl i)
    | .inl (i, true) => .inr (i, .inl 0)
    | .inr (.inl j) => .inl (.inr j)
    | .inr (.inr (i,j)) => .inr (i, .inr j)
  invFun
    | .inl (.inl i) => .inl (i, false)
    | .inr (i, .inl _) => .inl (i, true)
    | .inl (.inr j) => .inr (.inl j)
    | .inr (i, .inr j) => .inr (.inr (i,j))
  left_inv := by rintro (⟨i, _ | _⟩ | (j | ⟨i,j⟩)) <;> rfl
  right_inv := by
    rintro ((i | j) | ⟨i, j | j⟩) <;> try rfl
    have h : j = 0 := Subsingleton.elim _ _
    subst j
    rfl

private def slotIndex (d : ℕ) : Slot d ≃ Fin (stepDim d) :=
  let copy : Fin 1 ⊕ Fin (blocks d - 1) ≃ Fin (blocks d) :=
    finSumFinEquiv.trans (finCongr (by unfold blocks; omega))
  (rearrange d).trans ((Equiv.sumCongr finSumFinEquiv
    ((Equiv.prodCongr (Equiv.refl _) copy).trans finProdFinEquiv)).trans finSumFinEquiv)

private theorem slot_minus (d : ℕ) (i : Fin d) :
    slotIndex d (.inl (i,false)) = (standardCopies d).minus i := by rfl

private theorem slot_plus (d : ℕ) (i : Fin d) :
    slotIndex d (.inl (i,true)) = (standardCopies d).plus i := by
  apply Fin.ext
  change d + 1 + (0 + blocks d * i.val) = d + 1 + i.val * blocks d + 0
  simp [Nat.mul_comm]

private theorem cell_slot (n : ℕ) (s : Slot (dim n)) :
    cell (n+1) (slotIndex (dim n) s) =
      s.elim (fun p => (cell n p.1).half p.2) (fun u => freshCell n (freshRank _ u).val) := by
  let d := dim n
  let m := blocks d
  have hm : 2 ≤ m := le_max_left ..
  rcases s with ⟨i, _ | _⟩ | u | ⟨i,j⟩
  · change intervalAt (n+1) i.val = _
    simp [intervalAt, i.isLt, cell]
  · change intervalAt (n+1) (d+1+(0+m*i.val)) = _
    have hi : ¬d+1+(0+m*i.val) < d := by omega
    have hj : d+1+(0+m*i.val) ≠ d := by omega
    have h₃ : d+1+(0+m*i.val)-(d+1) = m*i.val := by omega
    simp only [intervalAt, ← show d = dim n from rfl, ← show m = blocks d from rfl,
      ite_eq_right hi, ite_eq_right hj, h₃]
    simp [Nat.mul_div_cancel_left _ (show 0<m by omega), cell]
  · change intervalAt (n+1) (d+u.val) = freshCell n u.val
    simp [intervalAt, d]
  · let r := 1+j.val
    have hr : r < m := by have := j.isLt; change _ < m - 1 at this; dsimp [r]; omega
    have hz : r ≠ 0 := by dsimp [r]; omega
    change intervalAt (n+1) (d+1+(r+m*i.val)) = freshCell n (1+(j.val+(m-1)*i.val))
    have h₁ : ¬d+1+(r+m*i.val) < d := by omega
    have h₂ : d+1+(r+m*i.val) ≠ d := by omega
    have h₃ : d+1+(r+m*i.val)-(d+1) = r+m*i.val := by omega
    simp only [intervalAt, ← show d = dim n from rfl, ← show m = blocks d from rfl,
      ite_eq_right h₁, ite_eq_right h₂, h₃, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
        ite_eq_right hz,
      Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt hr, Nat.zero_add]
    congr 1
    dsimp [r]
    rw [Nat.mul_comm (m-1)]
    omega

private def inside (c : Cell) (x : ℝ) : Prop := c.left ≤ x ∧ x < c.right

private theorem cut_bounds (n : ℕ) : 0 ≤ cut n ∧ cut n < 1 := by
  have h : dyadic (n+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨sub_nonneg.mpr h, sub_lt_self _ (dyadic_pos _)⟩

private theorem fresh_bounds (n : ℕ) (r : Fin (freshCount (dim n))) :
    cut n ≤ (freshCell n r).left ∧ (freshCell n r).left < (freshCell n r).right ∧
    (freshCell n r).right ≤ cut (n+1) := by
  have hw := (width_spec n).1
  have hr : (r:ℝ)+1 ≤ freshCount (dim n) := by exact_mod_cast r.isLt
  rw [fresh_eq]
  refine ⟨?_, ?_, ?_⟩
  · dsimp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r.val) hw.le]
  · dsimp
    linarith
  · change cut n + _ * width n ≤ _
    rw [← (width_spec n).2.2]
    linarith [mul_le_mul_of_nonneg_right hr hw.le]

private theorem fresh_unique (n : ℕ) (x : ℝ) (hl : cut n ≤ x) (hu : x < cut (n + 1)) :
    ∃! r : Fin (freshCount (dim n)), inside (freshCell n r) x := by
  let t := (x-cut n)/width n
  have hw := (width_spec n).1
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hw.le
  have ht' : t < freshCount (dim n) := (div_lt_iff₀ hw).2 (by linarith [(width_spec n).2.2])
  have criterion (r : Fin (freshCount (dim n))) :
      inside (freshCell n r) x ↔ (r:ℝ) ≤ t ∧ t < (r:ℝ)+1 := by
    rw [fresh_eq]
    change (_ ≤ _ ∧ _ < _) ↔ (_ ≤ _/_ ∧ _/_ < _)
    rw [le_div_iff₀ hw, div_lt_iff₀ hw]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  refine ⟨⟨⌊t⌋₊, (Nat.floor_lt ht).2 ht'⟩, (criterion _).2 ⟨Nat.floor_le ht,
    Nat.lt_floor_add_one _⟩, ?_⟩
  intro r hr
  apply Fin.ext
  exact (Nat.floor_eq_iff (by positivity : 0 ≤ t)).2 (criterion r |>.mp hr) |>.symm

private theorem half_subset (c : Cell) (b : Bool) {x : ℝ} (hb : inside (c.half b) x)
    (hc : c.left < c.right) : inside c x := by
  cases b <;> simp [inside, Cell.half] at * <;> constructor <;> linarith [hb.1, hb.2]

private theorem half_unique (c : Cell) {x : ℝ} (hx : inside c x) :
    ∃! b : Bool, inside (c.half b) x := by
  obtain ⟨hl,hu⟩ := hx
  by_cases h : x < (c.left+c.right)/2
  · refine ⟨false, ⟨hl, h⟩, ?_⟩
    intro b hb
    cases b
    · rfl
    · exact (not_le.mpr h hb.1).elim
  · refine ⟨true, ⟨le_of_not_gt h, hu⟩, ?_⟩
    intro b hb
    cases b
    · exact (h hb.2).elim
    · rfl

private theorem partition (n : ℕ) :
    (∀ i, 0 ≤ (cell n i).left ∧ (cell n i).left < (cell n i).right ∧ (cell n i).right ≤ cut n) ∧
    ∀ x : ℝ, 0 ≤ x → x < cut n → ∃! i, inside (cell n i) x := by
  induction n with
  | zero =>
    constructor
    · intro i; norm_num [cell, intervalAt, cut, dyadic]
    · intro x hl hu
      change ∃! j : Fin 1, inside (cell 0 j) x
      refine ⟨0, ⟨hl, ?_⟩, fun j _ => Subsingleton.elim _ _⟩
      norm_num [cut, dyadic, cell, intervalAt] at hu ⊢
      linarith
  | succ n ih =>
    let e := slotIndex (dim n)
    have hcut : cut n < cut (n+1) := by
      unfold cut
      rw [dyadic_succ (n+1)]
      linarith [dyadic_pos (n+1)]
    constructor
    · intro j
      obtain ⟨s,rfl⟩ := e.surjective j
      change 0 ≤ (cell (n+1) (slotIndex _ s)).left ∧ _
      rw [cell_slot]
      cases s with
      | inl p =>
        obtain ⟨i,b⟩ := p
        obtain ⟨h₁,h₂,h₃⟩ := ih.1 i
        cases b <;> simp only [Sum.elim_inl, Cell.half, Bool.false_eq_true, ite_false,
          ite_true] <;> exact ⟨by linarith, by linarith, by linarith⟩
      | inr u =>
        obtain ⟨h₁,h₂,h₃⟩ := fresh_bounds n (freshRank _ u)
        exact ⟨(cut_bounds n).1.trans h₁, h₂, h₃⟩
    · intro x hl hu
      apply e.existsUnique_congr_right.mp
      by_cases hx : x < cut n
      · obtain ⟨i,hi,uniqueI⟩ := ih.2 x hl hx
        obtain ⟨b,hb,uniqueB⟩ := half_unique _ hi
        refine ⟨.inl (i,b), by simpa [e, cell_slot] using hb, ?_⟩
        rintro (⟨j,s⟩ | u) h
        · change inside (cell (n+1) (slotIndex _ _)) x at h
          rw [cell_slot] at h
          have hjs : inside ((cell n j).half s) x := h
          have hj := uniqueI j (half_subset _ _ hjs (ih.1 j).2.1)
          subst j
          rw [uniqueB s hjs]
        · have hf : inside (freshCell n (freshRank _ u)) x := by simpa [e, cell_slot] using h
          exact False.elim ((not_le.mpr hx) ((fresh_bounds n _).1.trans hf.1))
      · obtain ⟨r, hr, uniqueR⟩ := fresh_unique n x (le_of_not_gt hx) hu
        refine ⟨.inr ((freshRank _).symm r), by simpa [e, cell_slot] using hr, ?_⟩
        rintro (⟨i,b⟩ | u) h
        · have hh : inside ((cell n i).half b) x := by simpa [e, cell_slot] using h
          exact False.elim (hx ((half_subset _ _ hh (ih.1 i).2.1).2.trans_le (ih.1 i).2.2))
        · have hf : inside (freshCell n (freshRank _ u)) x := by simpa [e, cell_slot] using h
          exact congrArg Sum.inr ((freshRank _).eq_symm_apply.mpr (uniqueR _ hf))

/-- §3. The finite partition, its support, and its compatibility with the two coordinate copies. -/
theorem cells_spec (n : ℕ) :
    (∀ i, 0 ≤ (cell n i).left ∧ (cell n i).left < (cell n i).right ∧ (cell n i).right ≤ 1) ∧
    (∀ i j, i ≠ j → Disjoint (cell n i).carrier (cell n j).carrier) ∧
    (⋃ i, (cell n i).carrier) = Subtype.val ⁻¹' Set.Ico 0 (1 - dyadic (n + 1)) ∧
    ∀ i, cell (n + 1) ((standardCopies (dim n)).minus i) = (cell n i).half false ∧
         cell (n + 1) ((standardCopies (dim n)).plus i) = (cell n i).half true := by
  obtain ⟨hb, hu⟩ := partition n
  refine ⟨fun i => ⟨(hb i).1, (hb i).2.1, (hb i).2.2.trans (cut_bounds n).2.le⟩, ?_, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hc : (x:ℝ) < cut n := hxi.2.trans_le (hb i).2.2
    exact hij ((hu x x.property.1 hc).unique hxi hxj)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun ⟨i, hi⟩ => ⟨x.property.1, hi.2.trans_le (hb i).2.2⟩,
      fun h => (hu x h.1 h.2).exists⟩
  · intro i
    exact ⟨by simpa only [slot_minus, Sum.elim_inl] using cell_slot n (.inl (i,false)),
      by simpa only [slot_plus, Sum.elim_inl] using cell_slot n (.inl (i,true))⟩

/-- §3. The increasing supports exhaust the unit interval up to a null set. -/
theorem cells_full_measure : ∀ᵐ x ∂lebesgue, ∃ n i, x ∈ (cell n i).carrier := by
  filter_upwards [lebesgue.ae_ne (1 : unitInterval)] with x hx
  have hx' : (x : ℝ) < 1 := lt_of_le_of_ne x.property.2 (fun h => hx (Subtype.ext h))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hx') (by norm_num : (2⁻¹ : ℝ) < 1)
  have hpow : (2⁻¹ : ℝ) ^ (k+1) ≤ (2⁻¹ : ℝ)^k := by
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : 0 ≤ (2⁻¹ : ℝ)) k]
  have h : x ∈ ⋃ i, (cell k i).carrier := by
    rw [(cells_spec k).2.2.1]
    exact ⟨x.property.1, by dsimp [dyadic]; linarith⟩
  exact ⟨k, Set.mem_iUnion.mp h⟩

/-- §3. The normalized complex indicator, given as an actual L² equivalence class. -/
def Cell.indicator (c : Cell) : H :=
  indicatorConstLp 2 (measurableSet_Ico.preimage measurable_subtypeVal)
    (measure_ne_top lebesgue c.carrier) (((Real.sqrt c.length)⁻¹ : ℝ) : ℂ)

/-- §3. The coordinate synthesis map into the Lebesgue space and its orthogonal projection. -/
def realize (n : ℕ) : Level n →L[ℂ] H :=
  ∑ i, (EuclideanSpace.proj i).smulRight (cell n i).indicator

/-- Orthogonal projection onto the finite space realized inside complex Lebesgue space. -/
def projection (n : ℕ) : Op ℂ H := (realize n).comp (realize n).adjoint

theorem cell_volume (n : ℕ) (i : Fin (dim n)) :
    lebesgue.real (cell n i).carrier = (cell n i).length := by
  obtain ⟨hl, hm, hr⟩ := (cells_spec n).1 i
  let a : unitInterval := ⟨(cell n i).left, hl, hm.le.trans hr⟩
  let b : unitInterval := ⟨(cell n i).right, hl.trans hm.le, hr⟩
  change (volume (Set.Ico a b)).toReal = (cell n i).length
  rw [unitInterval.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hm.le)]
  rfl

theorem cell_length_pos (n : ℕ) (i : Fin (dim n)) : 0 < (cell n i).length :=
  sub_pos.mpr ((cells_spec n).1 i).2.1

theorem realize_sum (n : ℕ) (v : Level n) :
    realize n v = ∑ i, v i • (cell n i).indicator := by
  simp [realize, EuclideanSpace.proj]

theorem realize_basis (n : ℕ) (i : Fin (dim n)) :
    realize n (basisVector i) = (cell n i).indicator := by
  simp [realize_sum, basisVector, PiLp.single_apply]

theorem cell_indicator_ae (c : Cell) :
    ⇑c.indicator =ᵐ[lebesgue] c.carrier.indicator (fun _ => (((Real.sqrt c.length)⁻¹ : ℝ) : ℂ)) :=
  indicatorConstLp_coeFn

theorem realize_coe (n : ℕ) (v : Level n) :
    ∀ᵐ x ∂lebesgue, realize n v x = ∑ i, v i *
      (cell n i).carrier.indicator (fun _ => (((Real.sqrt (cell n i).length)⁻¹ : ℝ) : ℂ)) x := by
  rw [realize_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => v i • (cell n i).indicator),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (v i) (cell n i).indicator),
    ae_all_iff.mpr (fun i => cell_indicator_ae (cell n i))] with x hx hsm hc
  rw [hx]
  exact Finset.sum_congr rfl fun i _ => by rw [hsm i, Pi.smul_apply, hc i, smul_eq_mul]

private theorem cell_orthonormal (n : ℕ) : Orthonormal ℂ (fun i => (cell n i).indicator) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [Cell.indicator, Cell.indicator, L2.inner_indicatorConstLp_indicatorConstLp]
  change lebesgue.real ((cell n i).carrier ∩ (cell n j).carrier) • _ = _
  by_cases h : i = j
  · subst j
    rw [Set.inter_self, cell_volume, ite_eq_left_iff.mpr (by simp)]
    have hs := Real.mul_self_sqrt (cell_length_pos n i).le
    have hr := Real.sqrt_pos.mpr (cell_length_pos n i)
    simp only [RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_one]
    congr 1
    field_simp
    nlinarith
  · simp [Set.disjoint_iff_inter_eq_empty.mp ((cells_spec n).2.1 _ _ h), h]

private theorem realize_isometry (n : ℕ) : Isometry (realize n) := by
  let L : Level n →ₗᵢ[ℂ] H := { (realize n).toLinearMap with
    norm_map' := by
      intro v
      change ‖realize n v‖ = ‖v‖
      have h := (cell_orthonormal n).inner_sum (fun i => v i) (fun i => v i) Finset.univ
      have hv := (EuclideanSpace.orthonormal_single (ι := Fin (dim n)) (𝕜 := ℂ)).inner_sum
        (fun i => v i) (fun i => v i) Finset.univ
      have hex : ∑ i, v i • EuclideanSpace.single i (1 : ℂ) = v := by
        simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.basisFun (Fin (dim n)) ℂ).sum_repr v
      rw [hex] at hv
      have he : inner ℂ (realize n v) (realize n v) = inner ℂ v v := by
        simpa only [realize_sum] using h.trans hv.symm
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (realize n v), norm_eq_sqrt_re_inner (𝕜 := ℂ) v, he] }
  exact L.isometry

private theorem half_indicator (c : Cell) (hc : 0 < c.length) :
    c.indicator = (Real.sqrt 2)⁻¹ • ((c.half false).indicator + (c.half true).indicator) := by
  have hw (b : Bool) : (c.half b).length = c.length / 2 := by cases b <;> simp [Cell.half,
    Cell.length] <;> ring
  have hscalar : (Real.sqrt 2)⁻¹ * (Real.sqrt (c.length / 2))⁻¹ = (Real.sqrt c.length)⁻¹ := by
    rw [Real.sqrt_div hc.le]
    field_simp
  apply Lp.ext
  filter_upwards [cell_indicator_ae c, cell_indicator_ae (c.half false),
    cell_indicator_ae (c.half true),
    Lp.coeFn_smul ((Real.sqrt 2)⁻¹) ((c.half false).indicator + (c.half true).indicator),
    Lp.coeFn_add (c.half false).indicator (c.half true).indicator]
    with x h h₁ h₂ h₃ h₄
  rw [h, h₃, Pi.smul_apply, h₄, Pi.add_apply, h₁, h₂, hw, hw]
  by_cases hleft : (x : ℝ) < (c.left+c.right)/2
  · by_cases ha : c.left ≤ (x : ℝ)
    · have hright : (x : ℝ) < c.right := by dsimp [Cell.length] at hc; linarith
      simp [Cell.carrier, Cell.half, ha, hleft, hright, hleft.not_ge, Complex.real_smul]
      field_simp
    · simp [Cell.carrier, Cell.half, ha, hleft.not_ge]
  · by_cases hb : (x : ℝ) < c.right
    · have ha : c.left ≤ (x : ℝ) := by dsimp [Cell.length] at hc; linarith
      simp [Cell.carrier, Cell.half, ha, hleft, le_of_not_gt hleft, hb, Complex.real_smul]
      field_simp
    · simp [Cell.carrier, Cell.half, hb, hleft]

private theorem adjoint_coordinate (n : ℕ) (f : H) (i : Fin (dim n)) :
    ((realize n).adjoint f) i = (((Real.sqrt (cell n i).length)⁻¹ : ℝ) : ℂ) *
      (∫ x in (cell n i).carrier, f x ∂lebesgue) := by
  have h := (realize n).adjoint_inner_right (basisVector i) f
  rw [realize_basis] at h
  simp only [basisVector, EuclideanSpace.inner_single_left, map_one, one_mul] at h
  rw [h]
  simpa +instances [Cell.indicator, Cell.carrier, RCLike.inner_apply, mul_comm] using
    (L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ
      (s := (cell n i).carrier) (measurableSet_Ico.preimage measurable_subtypeVal)
      (measure_ne_top lebesgue _) (((Real.sqrt (cell n i).length)⁻¹ : ℝ) : ℂ) f)

/-- §3. Indicator normalization, bisection and consistency of the nested realizations. -/
theorem realize_spec (n : ℕ) :
    Isometry (realize n) ∧ (∀ i, realize n (basisVector i) = (cell n i).indicator) ∧
    (∀ i, (cell n i).indicator = (Real.sqrt 2)⁻¹ •
      (((cell n i).half false).indicator + ((cell n i).half true).indicator)) ∧
    (realize (n + 1)).comp (inclusion n) = realize n := by
  refine ⟨realize_isometry n, realize_basis n, fun i => half_indicator _ (cell_length_pos n i), ?_⟩
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin (dim n)) ℂ).toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change realize (n+1) (inclusion n (basisVector i)) = realize n (basisVector i)
  change realize (n+1) ((Real.sqrt 2)⁻¹ •
    (coordMap (standardCopies (dim n)).minus (basisVector i) +
     coordMap (standardCopies (dim n)).plus (basisVector i))) = realize n (basisVector i)
  have sm (v : Level (n + 1)) :
      realize (n+1) ((Real.sqrt 2)⁻¹ • v) = (Real.sqrt 2)⁻¹ • realize (n+1) v :=
    (realize (n+1)).restrictScalars ℝ |>.map_smul _ v
  refine (sm _).trans ?_
  refine (congrArg (fun z : H => (Real.sqrt 2)⁻¹ • z) ((realize (n+1)).map_add _ _)).trans ?_
  have hm (e : Fin (dim n) ↪ Fin (dim (n+1))) :
      realize (n+1) (coordMap e (basisVector i)) = (cell (n+1) (e i)).indicator :=
    (congrArg (realize (n+1)) (coordMap_basis e i)).trans (realize_basis _ _)
  exact (congrArg₂ (fun a b : H => (Real.sqrt 2)⁻¹ • (a + b))
    ((hm (standardCopies (dim n)).minus).trans (congrArg Cell.indicator ((cells_spec n).2.2.2 i).1))
    ((hm (standardCopies (dim n)).plus).trans (congrArg Cell.indicator ((cells_spec n).2.2.2
      i).2))).trans
      ((half_indicator _ (cell_length_pos n i)).symm.trans (realize_basis n i).symm)

/-- §3. The coordinate cone realizes the pointwise cone, and coefficient extraction is positive. -/
theorem realize_cone (n : ℕ) :
    (∀ v : Level n, Nonnegative (realize n v) ↔ ∀ i, 0 ≤ v i) ∧
    (∀ f : H, Nonnegative f → ∀ i, 0 ≤ ((realize n).adjoint f) i) := by
  have hp (f : H) (hf : Nonnegative f) (i : Fin (dim n)) : 0 ≤ ((realize n).adjoint f) i := by
    rw [adjoint_coordinate]
    exact mul_nonneg (Complex.zero_le_real.mpr (by positivity))
      (integral_nonneg_of_ae (ae_restrict_of_ae hf))
  refine ⟨fun v => ⟨fun hv i => ?_, fun hv => ?_⟩, hp⟩
  · have hh := DFunLike.congr_fun ((realize n).isometry_iff_adjoint_comp_self.mp (realize_isometry
    n)) v
    change (realize n).adjoint (realize n v) = v at hh
    simpa only [hh] using hp (realize n v) hv i
  · filter_upwards [realize_coe n v] with x hx
    rw [hx]
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (hv i)
    by_cases h : x ∈ (cell n i).carrier
    · simp [Set.indicator_of_mem h, Complex.nonneg_iff]
    · simp [Set.indicator_of_notMem h]

/-- §3. All subsequent bisections of each cell give indicators in the union of the levels. -/
theorem dyadic_indicator_in_union (n : ℕ) (i : Fin (dim n)) (halves : List Bool) :
    (halves.foldl Cell.half (cell n i)).indicator ∈ Set.range (realize (n + halves.length)) := by
  suffices ∃ j, halves.foldl Cell.half (cell n i) = cell (n + halves.length) j by
    obtain ⟨j, hj⟩ := this
    exact ⟨basisVector j, ((realize_spec _).2.1 j).trans (congrArg Cell.indicator hj.symm)⟩
  induction halves generalizing n with
  | nil => exact ⟨i, rfl⟩
  | cons sign tail ih =>
    let c := standardCopies (dim n)
    let j := if sign then c.plus i else c.minus i
    have hj : (cell n i).half sign = cell (n+1) j := by
      cases sign
      · exact ((cells_spec n).2.2.2 i).1.symm
      · exact ((cells_spec n).2.2.2 i).2.symm
    simp only [List.foldl_cons, List.length_cons, hj]
    have h := ih (n+1) j
    rwa [show n + 1 + tail.length = n + (tail.length + 1) by omega] at h

/-- §3. The nested spaces have dense union in the complex Lebesgue space. -/
theorem levels_dense : Dense (⋃ n, Set.range (realize n)) := by
  classical
  let U := ⋃ n, Set.range (realize n)
  have hc : DenseRange (ContinuousMap.toLp (E := ℂ) 2 lebesgue ℂ) :=
    ContinuousMap.toLp_denseRange _ _ _ (by norm_num)
  suffices sub : Set.range (ContinuousMap.toLp (E := ℂ) 2 lebesgue ℂ) ⊆ closure U from
    fun x => closure_minimal sub isClosed_closure (hc x)
  rintro _ ⟨f, rfl⟩
  let sample (n : ℕ) (i : Fin (dim n)) : unitInterval :=
    ⟨(cell n i).left, (cells_spec n).1 i |>.1, ((cells_spec n).1 i).2.1.le.trans ((cells_spec n).1
      i).2.2⟩
  let coeff (n : ℕ) : Level n := WithLp.toLp 2 fun i =>
    (Real.sqrt (cell n i).length : ℂ) * f (sample n i)
  let a (n : ℕ) : H := realize n (coeff n)
  let F : H := ContinuousMap.toLp 2 lebesgue ℂ f
  have values (n : ℕ) : ∀ᵐ x ∂lebesgue,
      (∀ i, x ∈ (cell n i).carrier → (a n) x = f (sample n i)) ∧
      (x ∉ ⋃ i, (cell n i).carrier → (a n) x = 0) := by
    filter_upwards [realize_coe n (coeff n)] with x hx
    constructor
    · intro i hi
      change realize n (coeff n) x = _
      rw [hx, Finset.sum_eq_single i]
      · rw [Set.indicator_of_mem hi]
        have hl : 0 < (cell n i).length := sub_pos.mpr ((cells_spec n).1 i).2.1
        have hne : (Real.sqrt (cell n i).length : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr
          hl).ne'
        change (Real.sqrt (cell n i).length : ℂ) * f _ * (((Real.sqrt (cell n i).length)⁻¹ : ℝ)
          : ℂ) = _
        rw [Complex.ofReal_inv]
        field_simp
      · intro j _ hj
        have hjx : x ∉ (cell n j).carrier := fun h => Set.disjoint_left.mp ((cells_spec n).2.1 j i
          hj) h hi
        simp [Set.indicator_of_notMem hjx]
      · simp
    · intro h
      change realize n (coeff n) x = _
      rw [hx]
      exact Finset.sum_eq_zero fun i _ => by
        have hi : x ∉ (cell n i).carrier := fun hmem => h (Set.mem_iUnion.mpr ⟨i, hmem⟩)
        simp [Set.indicator_of_notMem hi]
  have bound (n : ℕ) : ∀ᵐ x ∂lebesgue, ‖(a n) x‖ ≤ ‖f‖ := by
    filter_upwards [values n] with x hx
    by_cases h : x ∈ ⋃ i, (cell n i).carrier
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      rw [hx.1 i hi]; exact f.norm_coe_le_norm _
    · rw [hx.2 h, norm_zero]; exact norm_nonneg _
  have decay : Tendsto dyadic atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have shifted : Tendsto (fun n => dyadic (n + 1)) atTop (𝓝 0) :=
    decay.comp (tendsto_add_atTop_nat 1)
  have point : ∀ᵐ x ∂lebesgue, Tendsto (fun n => (a n) x) atTop (𝓝 (F x)) := by
    filter_upwards [ae_all_iff.mpr values, lebesgue.ae_ne (1 : unitInterval),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) lebesgue f] with x hx hx₁ hF
    change F x = f x at hF
    rw [hF]
    have hlt : (x : ℝ) < 1 := lt_of_le_of_ne x.property.2 (fun h => hx₁ (Subtype.ext h))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt ε hε
    filter_upwards [decay.eventually_lt_const hδ, shifted.eventually_lt_const (sub_pos.mpr hlt)]
      with n hmesh hsupport
    have hmem : x ∈ ⋃ i, (cell n i).carrier := by
      rw [(cells_spec n).2.2.1]; exact ⟨x.property.1, by linarith⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    rw [(hx n).1 i hi]
    apply hcont
    change (cell n i).left ≤ (x : ℝ) ∧ (x : ℝ) < (cell n i).right at hi
    change dist (cell n i).left (x : ℝ) < δ
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi.1)]
    have hm := cell_length_le_dyadic n i
    dsimp [Cell.length] at hm
    linarith [hi.2]
  have hUI : UnifIntegrable (fun n => ⇑(a n)) 2 lebesgue := by
    have hconst : UnifIntegrable (fun (_ : ℕ) (_ : unitInterval) => (‖f‖ : ℂ)) 2 lebesgue :=
      unifIntegrable_const (by norm_num) (by norm_num) (memLp_const _)
    apply hconst.ae_mono (fun n => (Lp.stronglyMeasurable (a n)).aestronglyMeasurable)
    intro n
    filter_upwards [bound n] with x hx
    apply eNorm_le_iff_norm_le.mpr
    simpa using hx
  have ht : Tendsto a atTop (𝓝 F) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    exact tendsto_Lp_finite_of_tendsto_ae (p := 2) (by norm_num) (by norm_num)
      (fun n => (Lp.stronglyMeasurable (a n)).aestronglyMeasurable) (Lp.memLp F) hUI point
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => Set.mem_iUnion.mpr ⟨n, coeff n,
    rfl⟩)

/-- §3. On every cell Pₙ averages f, and off their union it vanishes. -/
theorem projection_average (n : ℕ) (f : H) :
    (∀ i, ∀ᵐ x ∂lebesgue.restrict (cell n i).carrier,
      (projection n f) x = (∫ y in (cell n i).carrier, f y ∂lebesgue) / ((cell n i).length : ℂ)) ∧
    (∀ᵐ x ∂lebesgue, x ∉ (⋃ i, (cell n i).carrier) → (projection n f) x = 0) := by
  have h := realize_coe n ((realize n).adjoint f)
  constructor
  · intro i
    apply (ae_restrict_iff' (s := (cell n i).carrier)
      (measurableSet_Ico.preimage measurable_subtypeVal)).2
    filter_upwards [h] with x hx
    intro hi
    change realize n ((realize n).adjoint f) x = _
    rw [hx, Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hi, adjoint_coordinate]
      have hsq : (Real.sqrt (cell n i).length : ℂ) ^ 2 = ((cell n i).length : ℂ) := by
        exact_mod_cast Real.sq_sqrt (cell_length_pos n i).le
      rw [← hsq]
      push_cast
      ring
    · intro j _ hj
      have hm : x ∉ (cell n j).carrier := fun hxj =>
        Set.disjoint_left.mp ((cells_spec n).2.1 _ _ hj) hxj hi
      simp [Set.indicator_of_notMem hm]
    · simp
  · filter_upwards [h] with x hx
    intro hoff
    change realize n ((realize n).adjoint f) x = _
    rw [hx]
    exact Finset.sum_eq_zero fun j _ => by
      simp [Set.indicator_of_notMem (fun hj => hoff (Set.mem_iUnion.mpr ⟨j, hj⟩))]

/-- §3. Orthogonal projection, positivity and strong convergence to the identity. -/
theorem projection_spec (n : ℕ) :
    (projection n).adjoint = projection n ∧ projection n * projection n = projection n ∧
    Set.range (projection n) = Set.range (realize n) ∧ ‖projection n‖ ≤ 1
      ∧ LatticePositive (projection n) ∧
    ∀ f : H, Tendsto (fun k => projection k f) atTop (𝓝 f) := by
  have fix (k : ℕ) (u : Level k) : projection k (realize k u) = realize k u := by
    change realize k (((realize k).adjoint.comp (realize k)) u) = _
    rw [(realize k).isometry_iff_adjoint_comp_self.mp (realize_spec k).1]
    rfl
  have bound (k : ℕ) : ‖projection k‖ ≤ 1 := by
    have hu : ‖realize k‖ ≤ 1 := (realize k).opNorm_le_bound zero_le_one fun x => by
      simp [(realize_spec k).1.norm_map_of_map_zero (map_zero _) x]
    exact ((realize k).opNorm_comp_le _).trans (by
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hu)
  refine ⟨?_, ?_, ?_, bound n, ?_, ?_⟩
  · simp [projection, ContinuousLinearMap.adjoint_comp]
  · apply DFunLike.ext; intro x; exact fix n ((realize n).adjoint x)
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩; exact ⟨(realize n).adjoint x, rfl⟩
    · rintro _ ⟨u, rfl⟩; exact ⟨realize n u, fix n u⟩
  · intro f hf; exact ((realize_cone n).1 _).mpr ((realize_cone n).2 f hf)
  · have nested : Monotone fun k => Set.range (realize k) :=
      monotone_nat_of_le_succ fun k => by
        rintro _ ⟨u, rfl⟩
        exact ⟨inclusion k u, DFunLike.congr_fun (realize_spec k).2.2.2 u⟩
    intro f
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨y, hfy, hy⟩ := Metric.dense_iff.mp levels_dense f (ε / 3) (by positivity)
    change dist y f < ε / 3 at hfy
    obtain ⟨N, hy⟩ := Set.mem_iUnion.mp hy
    filter_upwards [eventually_ge_atTop N] with k hk
    obtain ⟨u, hu⟩ := nested hk hy
    have hfixed : projection k y = y := hu ▸ fix k u
    have hdist : dist (projection k f) (projection k y) ≤ dist f y := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ((projection k).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (bound k))
    have ht := dist_triangle (projection k f) y f
    rw [hfixed] at hdist
    rw [dist_comm y f] at ht hfy
    linarith

end PositiveInvariantSubspace
