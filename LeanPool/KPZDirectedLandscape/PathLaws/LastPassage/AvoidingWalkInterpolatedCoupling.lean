/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkCoupling
public import LeanPool.KPZDirectedLandscape.RandomWalk.BridgeInterpolant
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Array-to-walk conversion for Corwin–Hammond §6, Lemmas 2.6–2.7. -/

@[expose] public section

noncomputable section

namespace PathLaws.AvoidingWalk

/-- The signed increments of an admissible height row, as in Corwin–Hammond §6,
Lemmas 2.6–2.7. -/
def rowSteps {n m : ℕ} (x : Heights n m) (i : Fin n) : Fin (m + 1) → Bool :=
  fun k => decide (x i ⟨k.val + 1, by omega⟩ = x i ⟨k.val, by omega⟩ + 1)

/-- The signed steps of an admissible row recover its height differences;
this is the nearest-neighbor condition in `Admissible` (Corwin–Hammond §6). -/
theorem rowSteps_increment {n m : ℕ} {S : Set (Fin (m + 2))}
    {b : Fin (m + 2) → ℤ} {l r : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x : Heights n m} (hx : Admissible S b l r p x) (i : Fin n)
    (k : Fin (m + 1)) :
    x i ⟨k.val + 1, by omega⟩ = x i ⟨k.val, by omega⟩ +
      (if rowSteps x i k then 1 else -1) := by
  -- The nearest-neighbor condition makes the Boolean test select the actual step.
  have h := hx.2.2.1 i ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ rfl
  rcases h with h | h
  · simp [rowSteps, h]
  · have hn : x i ⟨k.val + 1, by omega⟩ ≠ x i ⟨k.val, by omega⟩ + 1 := by omega
    simp only [rowSteps, decide_eq_false hn, Bool.false_eq_true, ↓reduceIte]
    omega

/-- The prefix at the next mesh time adds one signed step (Corwin–Hammond §6). -/
theorem position_succ (m : ℕ) (e : Fin m → Bool) (k : ℕ) (hk : k < m) :
    RandomWalk.walkPosition e (k + 1) = RandomWalk.walkPosition e k +
      (if e ⟨k, hk⟩ then 1 else -1) := by
  -- Separate the last step from the preceding prefix.
  unfold RandomWalk.walkPosition
  have hs : Finset.univ.filter (fun j : Fin m => j.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin m => j.val < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hs, Finset.sum_insert (by simp), add_comm]

/-- The position of the row word equals the height relative to its initial
height, using the nearest-neighbor condition of `Admissible` (Corwin–Hammond §6). -/
theorem rowSteps_position {n m : ℕ} {S : Set (Fin (m + 2))}
    {b : Fin (m + 2) → ℤ} {l r : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x : Heights n m} (hx : Admissible S b l r p x) (i : Fin n)
    (k : ℕ) (hk : k ≤ m + 1) :
    x i ⟨k, by omega⟩ = x i 0 + RandomWalk.walkPosition (rowSteps x i) k := by
  -- Accumulate the signed increments along the row.
  induction k with
  | zero => simp [RandomWalk.walkPosition]
  | succ k ih =>
    have hk' : k < m + 1 := by omega
    have hinc := rowSteps_increment hx i ⟨k, hk'⟩
    change x i ⟨k + 1, by omega⟩ = x i ⟨k, by omega⟩ +
      (if rowSteps x i ⟨k, hk'⟩ then 1 else -1) at hinc
    rw [position_succ (m + 1) (rowSteps x i) k hk']
    have hp := ih (by omega)
    omega

/-- The row interpolants with the diffusive mesh scale and the actual initial
heights, as in Corwin–Hammond §6, Lemmas 2.6–2.7. -/
def rowInterpolants {n m : ℕ} (T : ℝ) (hT : 0 < T) (x : Heights n m) :
    Fin n → C(Set.Icc (0 : ℝ) T, ℝ) :=
  fun i => RandomWalk.walkInterpolant T hT (m + 1) (by omega)
    (Real.sqrt (T / (m + 1)) * (x i 0 : ℝ)) (rowSteps x i)

/-- At every mesh time the row interpolant is the diffusively rescaled height;
this follows from `RandomWalk.walkInterpolant_mesh` and `rowSteps_position`. -/
theorem rowInterpolants_mesh {n m : ℕ} {S : Set (Fin (m + 2))}
    {b : Fin (m + 2) → ℤ} {l r : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x : Heights n m} (hx : Admissible S b l r p x) (T : ℝ) (hT : 0 < T)
    (i : Fin n) (k : ℕ) (hk : k ≤ m + 1) :
    rowInterpolants T hT x i (RandomWalk.walkMeshTime T hT (m + 1) (by omega) k hk) =
      Real.sqrt (T / (m + 1)) * (x i ⟨k, by omega⟩ : ℝ) := by
  -- The mesh formula and the cumulative increment identity give the height.
  rw [rowInterpolants, RandomWalk.walkInterpolant_mesh, rowSteps_position hx i k hk]
  push_cast
  ring

private theorem cell_bounds (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (s : Set.Icc (0 : ℝ) T) :
    ∃ k : ℕ, k < m ∧ (k : ℝ) * (T / m) ≤ (s : ℝ) ∧
      (s : ℝ) ≤ ((k : ℝ) + 1) * (T / m) := by
  let h := T / (m : ℝ)
  have hh : 0 < h := div_pos hT (by exact_mod_cast hm)
  let k := min ⌊(s : ℝ) / h⌋₊ (m - 1)
  -- Take the floor cell, clipping the terminal endpoint to the last cell.
  refine ⟨k, (min_le_right _ _).trans_lt (by omega), (le_div_iff₀ hh).mp ?_, ?_⟩
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans
      (Nat.floor_le (div_nonneg s.property.1 hh.le))
  · apply (div_le_iff₀ hh).mp
    by_cases hk : ⌊(s : ℝ) / h⌋₊ ≤ m - 1
    · exact (Nat.lt_floor_add_one _).le.trans_eq (by rw [show k = _ from min_eq_left hk])
    · have hk' : k + 1 = m := by dsimp [k]; omega
      have hmh : (m : ℝ) * h = T := by dsimp [h]; field_simp
      rw [← Nat.cast_one, ← Nat.cast_add, hk']
      exact (div_le_iff₀ hh).mpr (hmh.symm ▸ s.property.2)

/-- Pointwise order of admissible arrays lifts to all times by linear
interpolation, using `RandomWalk.walkInterpolant_cell` and `rowInterpolants_mesh`. -/
theorem rowInterpolants_order {n m : ℕ} {S : Set (Fin (m + 2))}
    {b c : Fin (m + 2) → ℤ} {l r L R : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x y : Heights n m} (hx : Admissible S b l r p x)
    (hy : Admissible S c L R p y) (hxy : ∀ i t, x i t ≤ y i t)
    (T : ℝ) (hT : 0 < T) (i : Fin n) (t : Set.Icc (0 : ℝ) T) :
    rowInterpolants T hT x i t ≤ rowInterpolants T hT y i t := by
  let h : ℝ := T / ((m + 1 : ℕ) : ℝ)
  have hh : 0 < h := div_pos hT (by positivity)
  obtain ⟨k, hk, hleft, hright⟩ := cell_bounds T hT (m + 1) (by omega) t
  let θ : ℝ := (t : ℝ) / h - k
  have hθ₀ : 0 ≤ θ := sub_nonneg.mpr ((le_div_iff₀ hh).mpr hleft)
  have hθ₁ : θ ≤ 1 := by
    have := (div_le_iff₀ hh).mpr hright
    dsimp [θ]
    linarith
  have htime : (t : ℝ) / (T / ((m + 1 : ℕ) : ℝ)) = (k : ℝ) + θ := by
    dsimp [θ, h]
    ring
  -- The cell formula is a convex combination of its two mesh values.
  have hcell (z : Heights n m) : rowInterpolants T hT z i t =
      (1 - θ) * rowInterpolants T hT z i
          (RandomWalk.walkMeshTime T hT (m + 1) (by omega) k (by omega)) +
        θ * rowInterpolants T hT z i
          (RandomWalk.walkMeshTime T hT (m + 1) (by omega) (k + 1) (by omega)) := by
    simp only [rowInterpolants, RandomWalk.walkInterpolant_cell T hT (m + 1)
      (by omega) _ _ t k hk θ hθ₀ hθ₁ htime, RandomWalk.walkInterpolant_mesh]
    rw [position_succ (m + 1) (rowSteps z i) k hk]
    push_cast
    ring
  have hmesh (j : ℕ) (hj : j ≤ m + 1) :
      rowInterpolants T hT x i (RandomWalk.walkMeshTime T hT (m + 1) (by omega) j hj) ≤
      rowInterpolants T hT y i (RandomWalk.walkMeshTime T hT (m + 1) (by omega) j hj) := by
    rw [rowInterpolants_mesh hx, rowInterpolants_mesh hy]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hxy i ⟨j, by omega⟩)
      (Real.sqrt_nonneg _)
  rw [hcell x, hcell y]
  exact add_le_add (mul_le_mul_of_nonneg_left (hmesh k (by omega)) (sub_nonneg.mpr hθ₁))
    (mul_le_mul_of_nonneg_left (hmesh (k + 1) (by omega)) hθ₀)

/-- The finite ordered mass of `exists_uniform_ordered_coupling` defines a
probability mass function with the same weights and marginal equations. -/
theorem exists_uniform_ordered_pmf {n m : ℕ} (S : Set (Fin (m + 2)))
    (b c : Fin (m + 2) → ℤ) (l r L R : Fin n → ℤ) (p : Fin (m + 2) → ℤ)
    (hx : ∃ x, Admissible S b l r p x) (hy : ∃ y, Admissible S c L R p y)
    (hl : ∀ i, l i ≤ L i) (hr : ∀ i, r i ≤ R i)
    (hb : ∀ t ∈ S, b t ≤ c t) :
    let A := {x : Heights n m // Admissible S b l r p x}
    let B := {y : Heights n m // Admissible S c L R p y}
    letI : Finite A := finite_admissible S b l r p
    letI : Finite B := finite_admissible S c L R p
    letI : Fintype A := Fintype.ofFinite A
    letI : Fintype B := Fintype.ofFinite B
    let T : Set (A × B) := {z | ∀ i t, z.1.val i t ≤ z.2.val i t}
    letI : Fintype T := Fintype.ofFinite T
    ∃ q : PMF T,
      (∀ x : A, ∑ z with z.val.1 = x, q z =
        ENNReal.ofReal (Fintype.card A : ℝ)⁻¹) ∧
      (∀ y : B, ∑ z with z.val.2 = y, q z =
        ENNReal.ofReal (Fintype.card B : ℝ)⁻¹) := by
  classical
  let A := {x : Heights n m // Admissible S b l r p x}
  let B := {y : Heights n m // Admissible S c L R p y}
  let : Finite A := finite_admissible S b l r p
  let : Finite B := finite_admissible S c L R p
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  let T : Set (A × B) := {z | ∀ i t, z.1.val i t ≤ z.2.val i t}
  let : Fintype T := Fintype.ofFinite T
  -- Convert each nonnegative real mass to an extended nonnegative weight.
  obtain ⟨mass, hm, hsum, hfirst, hsecond⟩ :=
    exists_uniform_ordered_coupling S b c l r L R p hx hy hl hr hb
  have hnorm : ∑ z, ENNReal.ofReal (mass z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hm z), hsum, ENNReal.ofReal_one]
  refine ⟨PMF.ofFintype (fun z => ENNReal.ofReal (mass z)) hnorm, ?_, ?_⟩
  · intro x
    simp only [PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hm z), hfirst]
  · intro y
    simp only [PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hm z), hsecond]

/-- The all-times row order event is closed, as required for the interpolation
argument of Corwin–Hammond §6, Lemmas 2.6–2.7. -/
theorem isClosed_interpolated_order (n : ℕ) (T : ℝ) :
    IsClosed {z : (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) ×
        (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) |
      ∀ i t, z.1 i t ≤ z.2 i t} := by
  -- Intersect the closed inequalities at each row and time.
  have heq : {z : (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) × (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) | ∀ i t,
    z.1 i t ≤ z.2 i t} = ⋂ i, ⋂ t, {z : (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) × (Fin n → C(Set.Icc (0 :
    ℝ) T, ℝ)) | z.1 i t ≤ z.2 i t} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun t =>
    isClosed_le (((continuous_eval_const t).comp (continuous_apply i)).comp continuous_fst)
      (((continuous_eval_const t).comp (continuous_apply i)).comp continuous_snd)

/-- The endpoint-filtered row words with the parity, strict order and literal barrier
tests of Corwin–Hammond, Lemmas 2.6–2.7. -/
def avoidingWalkCarrier {n m : ℕ} (S : Set (Fin (m + 2))) (b : Fin (m + 2) → ℤ)
    (l r : Fin n → ℤ) (p : Fin (m + 2) → ℤ) :
    Set (Fin n → Fin (m + 1) → Bool) :=
  {e | (∀ i, e i ∈ RandomWalk.walkBridgeCarrier (m + 1) (r i - l i)) ∧
    (∀ i (t : Fin (m + 2)), (l i + RandomWalk.walkPosition (e i) t.val) % 2 = p t % 2) ∧
    (∀ i j (t : Fin (m + 2)), j.val = i.val + 1 → t ∈ S →
      l j + RandomWalk.walkPosition (e j) t.val < l i + RandomWalk.walkPosition (e i) t.val) ∧
    (∀ i (t : Fin (m + 2)), t ∈ S → b t < l i + RandomWalk.walkPosition (e i) t.val)}

/-- The height arrays and feasible words in Corwin–Hammond, Lemmas 2.6–2.7,
are equivalent by taking increments and reconstructing from the left endpoints. -/
def admissibleEquivAvoidingWalkCarrier {n m : ℕ} (S : Set (Fin (m + 2)))
    (b : Fin (m + 2) → ℤ) (l r : Fin n → ℤ) (p : Fin (m + 2) → ℤ) :
    {x : Heights n m // Admissible S b l r p x} ≃ avoidingWalkCarrier S b l r p := by
  -- Prefix sums of extracted increments recover all the admissibility tests.
  have hreconstruct (x : {x : Heights n m // Admissible S b l r p x})
      (i : Fin n) (t : Fin (m + 2)) :
      l i + RandomWalk.walkPosition (rowSteps x.val i) t.val = x.val i t := by
    rw [← x.property.1 i]
    exact (rowSteps_position x.property i t.val (by omega)).symm
  refine
    { toFun := fun x => ⟨rowSteps x.val, ?_⟩
      invFun := fun e => ⟨fun i t => l i + RandomWalk.walkPosition (e.val i) t.val, ?_⟩
      left_inv := fun x => Subtype.ext (funext fun i => funext (hreconstruct x i))
      right_inv := ?_ }
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      simp only [RandomWalk.walkBridgeCarrier, Finset.mem_filter, Finset.mem_univ, true_and]
      have ht := (hreconstruct x i (Fin.last (m + 1))).trans (x.property.2.1 i)
      change l i + RandomWalk.walkPosition (rowSteps x.val i) (m + 1) = r i at ht
      omega
    · intro i t
      rw [hreconstruct]
      exact x.property.2.2.2.1 i t
    · intro i j t hij ht
      rw [hreconstruct, hreconstruct]
      exact x.property.2.2.2.2.1 i j t hij ht
    · intro i t ht
      rw [hreconstruct]
      exact x.property.2.2.2.2.2 i t ht
  · -- The endpoint test and the signed prefix recurrence make the reconstruction admissible.
    refine ⟨?_, ?_, ?_, e.property.2.1, e.property.2.2.1, e.property.2.2.2⟩
    · intro i
      simp [RandomWalk.walkPosition]
    · intro i
      have h := e.property.1 i
      simp only [RandomWalk.walkBridgeCarrier, Finset.mem_filter, Finset.mem_univ, true_and] at h
      change l i + RandomWalk.walkPosition (e.val i) (m + 1) = r i
      omega
    · intro i s t hst
      have hs : s.val < m + 1 := by omega
      have hstep := position_succ (m + 1) (e.val i) s.val hs
      change l i + RandomWalk.walkPosition (e.val i) t.val =
          l i + RandomWalk.walkPosition (e.val i) s.val + 1 ∨
        l i + RandomWalk.walkPosition (e.val i) t.val =
          l i + RandomWalk.walkPosition (e.val i) s.val - 1
      rw [hst, hstep]
      cases e.val i ⟨s.val, hs⟩ <;> simp <;> omega
  · -- Reading the difference of consecutive prefixes returns the original Boolean.
    intro e
    apply Subtype.ext
    funext i k
    simp only [rowSteps, position_succ (m + 1) (e.val i) k.val k.isLt]
    cases e.val i k <;> simp <;> omega

open MeasureTheory ProbabilityTheory

/-- The law of the interpolated avoiding walks in Corwin–Hammond, Lemmas 2.6–2.7,
obtained by conditioning the product of the endpoint-filtered word laws on the
mesh tests before interpolating. -/
def avoidingWalkInterpolantLaw {n m : ℕ} (T : ℝ) (hT : 0 < T)
    (S : Set (Fin (m + 2))) (b : Fin (m + 2) → ℤ)
    (l r : Fin n → ℤ) (p : Fin (m + 2) → ℤ) :
    Measure (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) :=
  Measure.map (fun (e : Fin n → Fin (m + 1) → Bool) i =>
    RandomWalk.walkInterpolant T hT (m + 1) (by omega)
      (Real.sqrt (T / (m + 1)) * (l i : ℝ)) (e i))
    (cond (Measure.pi fun i : Fin n => uniformOn
      (RandomWalk.walkBridgeCarrier (m + 1) (r i - l i) : Set (Fin (m + 1) → Bool)))
      (avoidingWalkCarrier S b l r p))

private theorem conditioned_words_eq_uniform {n m : ℕ} (S : Set (Fin (m + 2)))
    (b : Fin (m + 2) → ℤ) (l r : Fin n → ℤ) (p : Fin (m + 2) → ℤ) :
    cond (Measure.pi fun i : Fin n => uniformOn
      (RandomWalk.walkBridgeCarrier (m + 1) (r i - l i) : Set (Fin (m + 1) → Bool)))
      (avoidingWalkCarrier S b l r p) = uniformOn (avoidingWalkCarrier S b l r p) := by
  let bridge : Fin n → Set (Fin (m + 1) → Bool) :=
    fun i => RandomWalk.walkBridgeCarrier (m + 1) (r i - l i)
  let E := avoidingWalkCarrier S b l r p
  let B := Set.univ.pi bridge
  -- The finite product is uniform on the joint endpoint carrier.
  change cond (Measure.pi fun i => uniformOn (bridge i)) E = uniformOn E
  rw [← uniformOn_pi, uniformOn, cond_cond_eq_cond_inter'
    (Set.toFinite B).measurableSet (Set.toFinite E).measurableSet
    (by exact ((Measure.count_apply_lt_top' (Set.toFinite B).measurableSet).mpr (Set.toFinite
      B)).ne)]
  -- The avoidance event already enforces all terminal endpoints.
  have hEB : E ⊆ B := fun _ he i _ => he.1 i
  rw [Set.inter_eq_right.mpr hEB]
  rfl

open Classical in
private theorem map_uniform_mass {A D W : Type*} [Fintype A] [Fintype D] [Finite W]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    (E : Set W) (e : A ≃ E) (q : PMF D) (f : D → A)
    (hf : ∀ a, ∑ d with f d = a, q d = ENNReal.ofReal (Fintype.card A : ℝ)⁻¹) :
    Measure.map (fun d => (e (f d)).val) q.toMeasure = uniformOn E := by
  classical
  let : Fintype E := Fintype.ofFinite E
  -- Compare singleton masses using the unique height array over each feasible word.
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton w),
    PMF.toMeasure_apply_fintype, uniformOn, cond_apply (Set.toFinite E).measurableSet]
  have hcard : Measure.count E = (Fintype.card A : ENNReal) := by
    rw [Measure.count_apply (Set.toFinite E).measurableSet, ← Set.coe_fintypeCard,
      ← Fintype.card_congr e]
    simp
  by_cases hw : w ∈ E
  · let a := e.symm ⟨w, hw⟩
    have hpre (d : D) : (e (f d)).val = w ↔ f d = a := by
      rw [← e.apply_eq_iff_eq, Equiv.apply_symm_apply, Subtype.ext_iff]
    have hinter : E ∩ {w} = {w} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hw)
    have ha : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
    rw [hinter, Measure.count_singleton, mul_one, hcard,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos ha, ← hf a, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hpre]
  · have hinter : E ∩ {w} = ∅ := by
      exact Set.inter_comm _ _ |>.trans (Set.singleton_inter_eq_empty.mpr hw)
    rw [hinter, measure_empty, mul_zero]
    apply Finset.sum_eq_zero
    intro d _
    apply Set.indicator_of_notMem
    intro hd
    have hew : (e (f d)).val = w := hd
    exact hw (hew ▸ (e (f d)).property)

open Classical in
/-- The two conditioned avoiding walk laws of Corwin–Hammond, Lemmas 2.6–2.7,
have a coupling supported on coordinatewise order at every interpolated time. -/
theorem exists_avoidingWalkInterpolantLaw_ordered_coupling {n m : ℕ}
    (T : ℝ) (hT : 0 < T) (S : Set (Fin (m + 2)))
    (b c : Fin (m + 2) → ℤ) (l r L R : Fin n → ℤ) (p : Fin (m + 2) → ℤ)
    (hx : ∃ x, Admissible S b l r p x) (hy : ∃ y, Admissible S c L R p y)
    (hl : ∀ i, l i ≤ L i) (hr : ∀ i, r i ≤ R i) (hb : ∀ t ∈ S, b t ≤ c t) :
    ∃ μ : Measure ((Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) ×
        (Fin n → C(Set.Icc (0 : ℝ) T, ℝ))),
      IsProbabilityMeasure μ ∧
      Measure.map Prod.fst μ = avoidingWalkInterpolantLaw T hT S b l r p ∧
      Measure.map Prod.snd μ = avoidingWalkInterpolantLaw T hT S c L R p ∧
      μ {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  classical
  let A := {x : Heights n m // Admissible S b l r p x}
  let B := {y : Heights n m // Admissible S c L R p y}
  let : Finite A := finite_admissible S b l r p
  let : Finite B := finite_admissible S c L R p
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  let D : Set (A × B) := {z | ∀ i t, z.1.val i t ≤ z.2.val i t}
  let : Fintype D := Fintype.ofFinite D
  let : MeasurableSpace D := ⊤
  let : MeasurableSingletonClass D := ⟨fun _ => trivial⟩
  -- Push the ordered array PMF forward by rowwise interpolation.
  obtain ⟨q, hq₁, hq₂⟩ := exists_uniform_ordered_pmf S b c l r L R p hx hy hl hr hb
  let J (z : D) := (rowInterpolants T hT z.val.1.val, rowInterpolants T hT z.val.2.val)
  have hJ : Measurable J := measurable_of_countable _
  refine ⟨Measure.map J q.toMeasure, (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).mpr
    inferInstance,
    ?_, ?_, ?_⟩
  · -- Transport the first marginal through the increment equivalence.
    let e := admissibleEquivAvoidingWalkCarrier S b l r p
    unfold avoidingWalkInterpolantLaw
    rw [conditioned_words_eq_uniform, ← map_uniform_mass _ e q (fun z => z.val.1) (fun a => by
        convert hq₁ a using 2; ext d; simp),
      Measure.map_map measurable_fst hJ, Measure.map_map (measurable_of_countable _)
        (measurable_of_countable _)]
    congr 1
    funext z i
    change RandomWalk.walkInterpolant T hT (m + 1) (Nat.succ_pos m) _ _ = _
    rw [z.val.1.property.1 i]
    rfl
  · -- Transport the second marginal through its own increment equivalence.
    let e := admissibleEquivAvoidingWalkCarrier S c L R p
    unfold avoidingWalkInterpolantLaw
    rw [conditioned_words_eq_uniform, ← map_uniform_mass _ e q (fun z => z.val.2) (fun a => by
        convert hq₂ a using 2; ext d; simp),
      Measure.map_map measurable_snd hJ, Measure.map_map (measurable_of_countable _)
        (measurable_of_countable _)]
    congr 1
    funext z i
    change RandomWalk.walkInterpolant T hT (m + 1) (Nat.succ_pos m) _ _ = _
    rw [z.val.2.property.1 i]
    rfl
  · -- Convex interpolation preserves the mesh order throughout every cell.
    rw [Measure.map_apply hJ (isClosed_interpolated_order n T).measurableSet]
    apply (PMF.toMeasure_apply_eq_one_iff q ((isClosed_interpolated_order n
      T).measurableSet.preimage hJ)).mpr
    intro z _
    exact fun i t => rowInterpolants_order z.val.1.property z.val.2.property z.property T hT i t

end PathLaws.AvoidingWalk
