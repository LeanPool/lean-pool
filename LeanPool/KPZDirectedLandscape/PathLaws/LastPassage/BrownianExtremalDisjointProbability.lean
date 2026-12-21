/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalPathTransport
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicMeasurable
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianReversedIncrements
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAffineRowLaw

/-! # Brownian extremal disjoint probability -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- Independent finite families of standard two-sided Brownian rows have the
same joint law, by `IsTwoSidedBrownianReal.identDistrib_provider` and finite
product factorization (DOV E:brown-path). -/
theorem finite_brownian_rows_joint_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (B C : Fin (k + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (hC : ∀ i, IsTwoSidedBrownianReal (C i) μ)
    (hBi : iIndepFun B μ) (hCi : iIndepFun C μ) :
    μ.map (fun ω i => B i ω) = μ.map (fun ω i => C i ω) := by
  -- Independence factors each finite joint law into its marginal laws.
  have hmB : ∀ i, AEMeasurable (B i) μ :=
    fun i => (hB i).aemeasurable_and_zero_provider.1
  have hmC : ∀ i, AEMeasurable (C i) μ :=
    fun i => (hC i).aemeasurable_and_zero_provider.1
  rw [hBi.map_fun_eq_pi_map hmB, hCi.map_fun_eq_pi_map hmC]
  -- Brownian uniqueness identifies each pair of marginal laws.
  exact congrArg Measure.pi (funext fun i => ((hB i).identDistrib_provider (hC i)).map_eq)

/-- Reversed, reanchored increments with reversed row order have the original
finite Brownian product law, by `IsTwoSidedBrownianReal.reversed_increments`
and `finite_brownian_rows_joint_law` (DOV E:brown-path). -/
theorem finite_brownian_reversed_rows_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (B : Fin (k + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hind : iIndepFun B μ) (z : ℝ) :
    μ.map (fun ω i => reversedIncrementPath z (B i.rev ω)) =
      μ.map (fun ω i => B i ω) := by
  -- Row reversal is injective and each increment map is continuous.
  have hi : iIndepFun (fun (i : Fin (k + 1)) ω => reversedIncrementPath z (B i.rev ω)) μ :=
    (hind.precomp Fin.rev_injective).comp (fun _ => reversedIncrementPath z)
      (fun _ => (continuous_reversedIncrementPath z).measurable)
  -- Each transformed row is standard Brownian, so the product laws agree.
  exact finite_brownian_rows_joint_law μ _ _
    (fun i => ((hB i.rev).reversed_increments z).1) hB hi hind

/-- A common reanchoring and positive Brownian scaling preserve the finite
product law, by `brownianAffinePath_isTwoSidedBrownianReal` and
`finite_brownian_rows_joint_law` (DOV E:Lnbd). -/
theorem finite_brownian_affine_rows_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (B : Fin (k + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hind : iIndepFun B μ)
    (a c : ℝ) (hc : 0 < c) :
    μ.map (fun ω i => brownianAffinePath a c hc (B i ω)) =
      μ.map (fun ω i => B i ω) := by
  -- Coordinatewise continuous affine maps preserve independence.
  have hi : iIndepFun (fun i ω => brownianAffinePath a c hc (B i ω)) μ :=
    hind.comp (fun _ => brownianAffinePath a c hc)
      (fun _ => (continuous_brownianAffinePath a c hc).measurable)
  -- The normalized affine image of each row is again standard Brownian.
  exact finite_brownian_rows_joint_law μ _ _
    (fun i => brownianAffinePath_isTwoSidedBrownianReal μ (B i) (hB i) a c hc)
    hB hi hind

/-- Adding a constant to each row leaves every path length and both extremal
optimizers unchanged, by `pathLength_affine` and `affine_extremalOptimizers`
(DOV E:brown-path). -/
theorem extremalOptimizers_add_row_constants {k : ℕ} (f g : RowProfiles k)
    (c : Fin (k + 1) → ℝ) (hg : ∀ i t, g i t = f i t + c i)
    (xy : TimeInterval) :
    (∀ t : jumpSimplex k xy, pathLength g xy t = pathLength f xy t) ∧
    leastOptimizer g xy = leastOptimizer f xy ∧
    greatestOptimizer g xy = greatestOptimizer f xy := by
  -- Use the identity clock and negate the offsets in the affine row formula.
  have hOne : (0 : ℝ) < 1 := zero_lt_one
  have hg' (i : Fin (k + 1)) (t : ℝ) :
      g i t = f i (0 + 1 * t) / 1 - (-c i) := by
    simpa only [one_mul, zero_add, div_one, sub_neg_eq_add] using hg i t
  have hxy : affineTimeInterval 0 1 hOne xy = xy := by
    apply Subtype.ext
    change (0 + 1 * xy.val.1, 0 + 1 * xy.val.2) = xy.val
    simp only [one_mul, zero_add]
  have hjump (t : jumpSimplex k xy) :
      (affineJumpSimplexEquiv 0 1 hOne xy t).val = t.val := by
    funext i
    change 0 + 1 * t.val i = t.val i
    simp only [one_mul, zero_add]
  -- The affine length identity reduces to the original interval and jump tuple.
  have hl (t : jumpSimplex k xy) : pathLength g xy t = pathLength f xy t := by
    have hlength (v : TimeInterval) (hv : v = xy) (s : jumpSimplex k v)
        (hs : s.val = t.val) : pathLength f v s = pathLength f xy t := by
      subst v
      rw [(Subtype.ext hs : s = t)]
    calc
      pathLength g xy t =
          pathLength f (affineTimeInterval 0 1 hOne xy)
            (affineJumpSimplexEquiv 0 1 hOne xy t) := by
        rw [pathLength_affine f g 0 1 1 hOne hOne (fun i => -c i) hg', one_mul]
      _ = pathLength f xy t := hlength _ hxy _ (hjump t)
  -- Compare the optimizer values in the common space of jump coordinates.
  obtain ⟨hLeast, hGreatest⟩ :=
    affine_extremalOptimizers f g 0 1 1 hOne hOne (fun i => -c i) hg' xy
  refine ⟨hl, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact (hjump _).symm.trans ((congrArg Subtype.val hLeast).trans
      (congrArg (fun v => (leastOptimizer f v).val) hxy))
  · exact (hjump _).symm.trans ((congrArg Subtype.val hGreatest).trans
      (congrArg (fun v => (greatestOptimizer f v).val) hxy))

/-- Reflection swaps the mixed extremal pair without changing its probability,
by `extremal_adjacentDisjoint_reverse` and `finite_brownian_reversed_rows_law`
(DOV E:new53 and E:brown-path). -/
theorem brownian_extremal_disjoint_reflection {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {ℓ : ℤ}
    (B : Fin (k + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hind : iIndepFun B μ)
    (z : ℝ) (xy uv : TimeInterval)
    (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2) :
    μ {ω | ∃ (p : Path k ℓ xy) (q : Path k ℓ uv),
      HasJumpTimes p (leastOptimizer (fun i => B i ω) xy) ∧
      HasJumpTimes q (greatestOptimizer (fun i => B i ω) uv) ∧ AdjacentDisjoint p q} =
    μ {ω | ∃ (q : Path k ℓ (reverseTimeInterval z uv))
        (p : Path k ℓ (reverseTimeInterval z xy)),
      HasJumpTimes q (leastOptimizer (fun i => B i ω) (reverseTimeInterval z uv)) ∧
      HasJumpTimes p (greatestOptimizer (fun i => B i ω) (reverseTimeInterval z xy)) ∧
      AdjacentDisjoint q p} := by
  let F : Ω → RowProfiles k := fun ω i => B i ω
  let G : Ω → RowProfiles k := fun ω i => reversedIncrementPath z (B i.rev ω)
  let E : Set (RowProfiles k) := {f | ∃ (q : Path k ℓ (reverseTimeInterval z uv))
      (p : Path k ℓ (reverseTimeInterval z xy)),
      HasJumpTimes q (leastOptimizer f (reverseTimeInterval z uv)) ∧
      HasJumpTimes p (greatestOptimizer f (reverseTimeInterval z xy)) ∧
      AdjacentDisjoint q p}
  have hx' : (reverseTimeInterval z uv).val.1 ≤ (reverseTimeInterval z xy).val.1 := by
    change z - uv.val.2 ≤ z - xy.val.2
    linarith
  have hy' : (reverseTimeInterval z uv).val.2 ≤ (reverseTimeInterval z xy).val.2 := by
    change z - uv.val.1 ≤ z - xy.val.1
    linarith
  -- The closed jump criterion makes the reflected event measurable.
  have hE : MeasurableSet E :=
    measurableSet_extremal_adjacentDisjoint (ℓ := ℓ) _ _ hx' hy' false true
  have hmF : AEMeasurable F μ := AEMeasurable.of_eval
    (fun i => (hB i).aemeasurable_and_zero_provider.1)
  have hmG : AEMeasurable G μ := AEMeasurable.of_eval
    (fun i => (continuous_reversedIncrementPath z).measurable.comp_aemeasurable
      (hB i.rev).aemeasurable_and_zero_provider.1)
  -- Reanchoring adds one constant per row to the signed reversal.
  have hc (ω : Ω) (i : Fin (k + 1)) (t : ℝ) :
      G ω i t = R_z z (F ω) i t + B i.rev ω z := by
    simp only [G, F, reversedIncrementPath_apply, R_z_apply]
    ring
  have hevent : {ω | ∃ (p : Path k ℓ xy) (q : Path k ℓ uv),
      HasJumpTimes p (leastOptimizer (F ω) xy) ∧
      HasJumpTimes q (greatestOptimizer (F ω) uv) ∧ AdjacentDisjoint p q} = G ⁻¹' E := by
    ext ω
    have hopt (v : TimeInterval) := extremalOptimizers_add_row_constants
      (R_z z (F ω)) (G ω) (fun i => B i.rev ω z) (hc ω) v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E]
    constructor
    -- Reflection swaps the intervals and exchanges the least and greatest extremizers.
    · rintro ⟨p, q, hp, hq, hd⟩
      obtain ⟨p', hp'⟩ := jump_tuple_has_path ℓ (greatestOptimizer (G ω) (reverseTimeInterval z xy))
      obtain ⟨q', hq'⟩ := jump_tuple_has_path ℓ (leastOptimizer (G ω) (reverseTimeInterval z uv))
      refine ⟨q', p', hq', hp', ?_⟩
      rw [(hopt _).2.2] at hp'
      rw [(hopt _).2.1] at hq'
      exact (extremal_adjacentDisjoint_reverse z (F ω) p q p' q' hp hq hp' hq' hx hy).1 hd
    · rintro ⟨q', p', hq', hp', hd⟩
      obtain ⟨p, hp⟩ := jump_tuple_has_path ℓ (leastOptimizer (F ω) xy)
      obtain ⟨q, hq⟩ := jump_tuple_has_path ℓ (greatestOptimizer (F ω) uv)
      refine ⟨p, q, hp, hq, ?_⟩
      rw [(hopt _).2.2] at hp'
      rw [(hopt _).2.1] at hq'
      exact (extremal_adjacentDisjoint_reverse z (F ω) p q p' q' hp hq hp' hq' hx hy).2 hd
  -- Equal finite product laws assign equal mass to the measurable event.
  change μ _ = μ (F ⁻¹' E)
  rw [hevent, ← Measure.map_apply_of_aemeasurable hmG hE,
    finite_brownian_reversed_rows_law μ B hB hind z,
    Measure.map_apply_of_aemeasurable hmF hE]

/-- A common positive affine clock preserves the mixed extremal disjointness
probability, by `extremal_adjacentDisjoint_affine` and
`finite_brownian_affine_rows_law` (DOV E:Lnbd). -/
theorem brownian_extremal_disjoint_affine {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ} {ℓ : ℤ}
    (B : Fin (k + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hind : iIndepFun B μ)
    (b a : ℝ) (ha : 0 < a) (xy uv : TimeInterval)
    (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2) :
    μ {ω | ∃ (p : Path k ℓ xy) (q : Path k ℓ uv),
      HasJumpTimes p (leastOptimizer (fun i => B i ω) xy) ∧
      HasJumpTimes q (greatestOptimizer (fun i => B i ω) uv) ∧ AdjacentDisjoint p q} =
    μ {ω | ∃ (p : Path k ℓ (affineTimeInterval b a ha xy))
        (q : Path k ℓ (affineTimeInterval b a ha uv)),
      HasJumpTimes p (leastOptimizer (fun i => B i ω) (affineTimeInterval b a ha xy)) ∧
      HasJumpTimes q (greatestOptimizer (fun i => B i ω) (affineTimeInterval b a ha uv)) ∧
      AdjacentDisjoint p q} := by
  let F : Ω → RowProfiles k := fun ω i => B i ω
  let G : Ω → RowProfiles k := fun ω i => brownianAffinePath b a ha (B i ω)
  let E : Set (RowProfiles k) := {f | ∃ (p : Path k ℓ xy) (q : Path k ℓ uv),
      HasJumpTimes p (leastOptimizer f xy) ∧ HasJumpTimes q (greatestOptimizer f uv) ∧
      AdjacentDisjoint p q}
  -- The original closed-jump event is measurable and both row maps are a.e. measurable.
  have hE : MeasurableSet E :=
    measurableSet_extremal_adjacentDisjoint (ℓ := ℓ) xy uv hx hy false true
  have hmF : AEMeasurable F μ := AEMeasurable.of_eval
    (fun i => (hB i).aemeasurable_and_zero_provider.1)
  have hmG : AEMeasurable G μ := AEMeasurable.of_eval
    (fun i => (continuous_brownianAffinePath b a ha).measurable.comp_aemeasurable
      (hB i).aemeasurable_and_zero_provider.1)
  have hq : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  -- Evaluation identifies the normalized row on the affine clock.
  have hg (ω : Ω) (i : Fin (k + 1)) (t : ℝ) :
      G ω i t = F ω i (b + a * t) / Real.sqrt a - F ω i b / Real.sqrt a := by
    simp only [G, F, brownianAffinePath, ContinuousMap.smul_apply,
      ContinuousMap.coe_comp, Function.comp_apply, reanchorPath, ContinuousMap.coe_mk, add_comm]
    ring
  have hevent : G ⁻¹' E = {ω | ∃ (p : Path k ℓ (affineTimeInterval b a ha xy))
        (q : Path k ℓ (affineTimeInterval b a ha uv)),
      HasJumpTimes p (leastOptimizer (F ω) (affineTimeInterval b a ha xy)) ∧
      HasJumpTimes q (greatestOptimizer (F ω) (affineTimeInterval b a ha uv)) ∧
      AdjacentDisjoint p q} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
    constructor
    -- The positive affine clock preserves the intervals and both extremizer roles.
    · rintro ⟨p, q, hp, hq', hd⟩
      obtain ⟨p', hp'⟩ := jump_tuple_has_path ℓ (leastOptimizer (F ω) (affineTimeInterval b a ha
        xy))
      obtain ⟨q', hq''⟩ := jump_tuple_has_path ℓ (greatestOptimizer (F ω) (affineTimeInterval b a ha
        uv))
      exact ⟨p', q', hp', hq'', (extremal_adjacentDisjoint_affine (F ω) (G ω) b a
        (Real.sqrt a) ha hq (fun i => F ω i b / Real.sqrt a) (hg ω)
        p q p' q' hp hq' hp' hq'' hx hy).1 hd⟩
    · rintro ⟨p', q', hp', hq', hd⟩
      obtain ⟨p, hp⟩ := jump_tuple_has_path ℓ (leastOptimizer (G ω) xy)
      obtain ⟨q, hq''⟩ := jump_tuple_has_path ℓ (greatestOptimizer (G ω) uv)
      exact ⟨p, q, hp, hq'', (extremal_adjacentDisjoint_affine (F ω) (G ω) b a
        (Real.sqrt a) ha hq (fun i => F ω i b / Real.sqrt a) (hg ω)
        p q p' q' hp hq'' hp' hq' hx hy).2 hd⟩
  -- Product-law equality transfers the measurable event before clock transport.
  change μ (F ⁻¹' E) = μ _
  rw [← hevent, ← Measure.map_apply_of_aemeasurable hmF hE,
    ← finite_brownian_affine_rows_law μ B hB hind b a ha,
    Measure.map_apply_of_aemeasurable hmG hE]

end PathLaws.DL

end
