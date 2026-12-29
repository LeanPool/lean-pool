/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeFiniteLaws
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianCoalescedBridgePath
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianCoalescedBridgeClockDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceScaling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobPathFiniteEvaluations
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeMonotone
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVUpperBridgeRowRemoval
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.NormalizedSuffix
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Algebra.Order.Field.Pi

/-! # Ordered bridge comparison: clock transport -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter PathLaws.BrownianBridgeGibbs
open scoped NNReal ENNReal Topology
namespace PathLaws.DL
/-- The physical ordered bridge law becomes the conditioned unit-clock bridge
product. This is the clock transport used in Dauvergne–Virág, equation (17),
and follows from `map_bridgeTimeChange_brownianBridgeLaw`. -/
theorem map_orderedBrownianBridgeKernel_unitClock {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) (hy : StrictMono y) :
    (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map
      (fun X i => bridgeTimeChange hT (X i)) =
    cond (Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨(T : ℝ), hT⟩, (x i, y i)))
      {X : Fin n → C(Icc (0 : ℝ) 1, ℝ) | ∀ u, StrictMono (fun i => X i u)} := by
  let R := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => bridgeTimeChange hT (X i)
  let A := {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
    ∀ u, StrictMono (fun i => X i u)}
  let B := {X : Fin n → C(Icc (0 : ℝ) 1, ℝ) |
    ∀ u, StrictMono (fun i => X i u)}
  let P := Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
    standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  have hR : Measurable R := Measurable.of_eval fun i =>
    (continuous_bridgeTimeChange hT).measurable.comp (measurable_pi_apply i)
  have hA : R ⁻¹' B = A := by
    ext X
    constructor
    · intro h u
      let v : Icc (0 : ℝ) 1 := ⟨u / T, by
        constructor
        · exact div_nonneg u.property.1 hT.le
        · exact (div_le_one hT).2 u.property.2⟩
      have hv := h v
      have ht : bridgeUnitTime hT v = u := by
        apply Subtype.ext
        simp only [bridgeUnitTime, ContinuousMap.coe_mk, zero_add, sub_zero, v]
        exact mul_div_cancel₀ (u : ℝ) hT.ne'
      simpa only [R, B, mem_preimage, mem_ofPred_eq, bridgeTimeChange,
        ContinuousMap.comp_apply, ht] using hv
    · intro h u
      exact h (bridgeUnitTime hT u)
  have hprod : P.map R = Measure.pi (fun i => unitBridgeKernel standardWienerPathLaw
      (⟨(T : ℝ), hT⟩, (x i, y i))) := by
    rw [Measure.pi_map_pi (fun _ => (continuous_bridgeTimeChange hT).measurable.aemeasurable)]
    congr 1
    funext i
    simpa only [zero_add, sub_zero] using
      map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hT (x i) (y i)
  have hB : MeasurableSet B := measurableSet_ordered_paths
  have hmass : P A = (P.map R) B := by
    rw [Measure.map_apply hR hB, hA]
  rw [← hprod]
  change (((P.restrict A) univ)⁻¹ • P.restrict A).map R = cond (P.map R) B
  rw [Measure.restrict_apply_univ, ProbabilityTheory.cond, Measure.map_smul, hmass, ← hA,
    ← Measure.restrict_map hR hB]
  exact hR.aemeasurable

/-- Strict endpoint vectors admit a uniform spacing for the lower block in
Dauvergne–Virág, equation (17). The bound also covers an empty lower block. -/
theorem exists_lower_pin_spacing {n : ℕ} (x y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (r : Fin (n + 1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ j : Fin (n + 1), j < r →
        x j < x r - ε * ((r : ℝ) - (j : ℝ)) ∧
        y j < y r - ε * ((r : ℝ) - (j : ℝ)) := by
  classical
  -- A positive finite minimum controls both endpoint gaps, including at the bottom row.
  let g : Fin (n + 1) → ℝ := fun j =>
    if j < r then min (x r - x j) (y r - y j) else 1
  have hg : ∀ j, (0 : ℝ) < g j := by
    intro j
    by_cases hj : j < r
    · simp only [g, hj, ↓reduceIte, lt_min_iff]
      exact ⟨sub_pos.mpr (hx hj), sub_pos.mpr (hy hj)⟩
    · simp [g, hj]
  obtain ⟨d, hd, hgap⟩ := Pi.exists_forall_pos_add_lt (x := fun _ : Fin (n+1) => (0 : ℝ))
    (y := g) hg
  let δ : ℝ := d / (n + 1)
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨δ, div_pos hd hn, ?_⟩
  intro ε hε hεδ j hj
  have hgap' : d < min (x r - x j) (y r - y j) := by
    simpa only [g, hj, ↓reduceIte, zero_add] using hgap j
  have hrj : (0 : ℝ) ≤ (r : ℝ) - (j : ℝ) := by
    exact sub_nonneg.mpr (by exact_mod_cast (le_of_lt hj))
  have hr : (r : ℝ) < n + 1 := by exact_mod_cast r.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have he : ε * (n + 1) < d := (lt_div_iff₀ hn).mp hεδ
  have hbound : ε * ((r : ℝ) - (j : ℝ)) < d := by
    nlinarith
  constructor <;> linarith [min_le_left (x r - x j) (y r - y j),
    min_le_right (x r - x j) (y r - y j)]

/-- The spaced lower pins and jointly shifted upper pins are strictly ordered
and dominate the original pins, as required in Dauvergne–Virág (17). -/
theorem lower_spaced_upper_shifted_pins {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (r : Fin (n + 1)) (ε N : ℝ) (hε : 0 < ε)
    (hN : 0 ≤ N)
    (hgap : ∀ j, j < r → x j < x r - ε * ((r : ℝ) - (j : ℝ))) :
    let X := fun j : Fin (n + 1) =>
      if j ≤ r then x r - ε * ((r : ℝ) - (j : ℝ)) else x j + N
    StrictMono X ∧ (∀ j, x j ≤ X j) ∧ X r = x r := by
  intro X
  have hle (j : Fin (n + 1)) : x j ≤ X j := by
    by_cases hj : j < r
    · exact le_of_lt (by simpa only [X, le_of_lt hj, ↓reduceIte] using hgap j hj)
    · by_cases he : j = r
      · subst j
        simp [X]
      · have hn : ¬ j ≤ r := by omega
        simp only [X, hn, ↓reduceIte]
        linarith
  refine ⟨?_, hle, ?_⟩
  · intro i j hij
    by_cases hi : i ≤ r
    · by_cases hj : j ≤ r
      · simp only [X, hi, hj, ↓reduceIte]
        have hij' : (i : ℝ) < j := by exact_mod_cast hij
        nlinarith
      · simp only [X, hi, hj, ↓reduceIte]
        have hir : (i : ℝ) ≤ r := by exact_mod_cast hi
        have hrj : r < j := lt_of_not_ge hj
        have hxj := hx hrj
        nlinarith
    · have hj : ¬ j ≤ r := by omega
      simp only [X, hi, hj, ↓reduceIte]
      linarith [hx hij]
  · simp [X]

/-- At a fixed positive spacing and upper shift, the selected rows of the two
ordered bridges couple monotonically. This is the finite-shift step in
Dauvergne–Virág (17), using `brownian_avoiding_bridge_ordered_coupling_no_wall`. -/
theorem lower_spaced_projected_coupling {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (r : Fin (n + 1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ N : ℕ,
      let X := fun j : Fin (n + 1) =>
        if j ≤ r then x r - ε * ((r : ℝ) - (j : ℝ)) else x j + N
      let Y := fun j : Fin (n + 1) =>
        if j ≤ r then y r - ε * ((r : ℝ) - (j : ℝ)) else y j + N
      let E := {Z : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) |
        ∀ u, StrictMono (fun i => Z i u)}
      ∃ Q : ProbabilityMeasure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)),
        (Q.map Prod.fst : Measure _) =
          (cond (Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
            (⟨(T : ℝ), hT⟩, (x i, y i))) E).map (fun Z => Z r) ∧
        (Q.map Prod.snd : Measure _) =
          (cond (Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
            (⟨(T : ℝ), hT⟩, (X i, Y i))) E).map (fun Z => Z r) ∧
        (Q : Measure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ))) {z | ∀ u, z.1 u ≤ z.2 u} = 1 := by
  -- Pick one spacing bound for both endpoint vectors.
  obtain ⟨δ, hδ, hgap⟩ := exists_lower_pin_spacing x y hx hy r
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεδ N X Y E
  have hxgap := fun j hj => (hgap ε hε hεδ j hj).1
  have hygap := fun j hj => (hgap ε hε hεδ j hj).2
  obtain ⟨hX, hxx, -⟩ := lower_spaced_upper_shifted_pins x hx r ε N hε (Nat.cast_nonneg N) hxgap
  obtain ⟨hY, hyy, -⟩ := lower_spaced_upper_shifted_pins y hy r ε N hε (Nat.cast_nonneg N) hygap
  -- Couple the full unit-clock ensembles at the moved endpoints.
  obtain ⟨P, hp1, hp2, hpord⟩ := brownian_avoiding_bridge_ordered_coupling_no_wall
    T hT n x y X Y hx hy hX hY hxx hyy
  change Measure.map Prod.fst (P : Measure ((Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) × (Fin (n + 1)
    → C(Icc (0 : ℝ) 1, ℝ)))) = _ at hp1
  change Measure.map Prod.snd (P : Measure ((Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) × (Fin (n + 1)
    → C(Icc (0 : ℝ) 1, ℝ)))) = _ at hp2
  -- Project the same selected row in both marginals; all-times order survives.
  let F := fun z : (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) ×
      (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) => (z.1 r, z.2 r)
  have hF : Measurable F := ((measurable_pi_apply r).comp measurable_fst).prodMk
    ((measurable_pi_apply r).comp measurable_snd)
  let Q := P.map F
  refine ⟨Q, ?_, ?_, ?_⟩
  · change Measure.map Prod.fst (Measure.map F (P : Measure _)) = _
    rw [Measure.map_map measurable_fst hF]
    change Measure.map ((fun Z : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) => Z r) ∘ Prod.fst) (P : Measure
      ((Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) × (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)))) = _
    rw [← Measure.map_map (measurable_pi_apply r) measurable_fst, hp1]
  · change Measure.map Prod.snd (Measure.map F (P : Measure _)) = _
    rw [Measure.map_map measurable_snd hF]
    change Measure.map ((fun Z : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) => Z r) ∘ Prod.snd) (P : Measure
      ((Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) × (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)))) = _
    rw [← Measure.map_map (measurable_pi_apply r) measurable_snd, hp2]
  · have hclosed : IsClosed {z : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ) |
        ∀ u, z.1 u ≤ z.2 u} := by
      have heq : {z : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ) |
          ∀ u, z.1 u ≤ z.2 u} = ⋂ u, {z | z.1 u ≤ z.2 u} := by
        ext z
        simp only [mem_ofPred_eq, mem_iInter]
      rw [heq]
      exact isClosed_iInter fun u => isClosed_le
        ((continuous_eval_const u).comp continuous_fst)
        ((continuous_eval_const u).comp continuous_snd)
    change Measure.map F (P : Measure _) _ = 1
    rw [Measure.map_apply hF hclosed.measurableSet]
    apply le_antisymm (by calc
      (P : Measure ((Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) × (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)))) _
        ≤ (P : Measure ((Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) × (Fin (n + 1) → C(Icc (0 : ℝ) 1,
        ℝ)))) univ := measure_mono (subset_univ _)
      _ = 1 := by simp)
    calc
      1 = (P : Measure ((Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) × (Fin (n + 1) → C(Icc (0 : ℝ) 1,
        ℝ)))) {z | ∀ i t, z.1 i t ≤ z.2 i t} := hpord.symm
      _ ≤ (P : Measure _) (F ⁻¹' {z | ∀ u, z.1 u ≤ z.2 u}) := by
        apply measure_mono
        intro z hz u
        exact hz r u

/-- The moved endpoints split at the selected rank into a spaced lower block
and the original upper block shifted together, as in Dauvergne–Virág (17). -/
theorem lower_spaced_pins_append {n : ℕ} (x : Fin (n + 1) → ℝ)
    (r : Fin (n + 1)) (ε N : ℝ) :
    let k := r.val + 1
    let m := n - r.val
    let e : k + m = n + 1 := by omega
    (fun j : Fin (k + m) =>
      if Fin.cast e j ≤ r then x r - ε * ((r : ℝ) - ((Fin.cast e j : Fin (n + 1)) : ℝ))
      else x (Fin.cast e j) + N) =
    Fin.append (fun j : Fin k => x r - ε * ((r : ℝ) - (j : ℝ)))
      (fun j : Fin m => x (Fin.cast e (Fin.natAdd k j)) + N) := by
  intro k m e
  funext j
  induction j using Fin.addCases with
  | left j =>
    have hj : Fin.cast e (Fin.castAdd m j) ≤ r := by
      simp only [Fin.le_def, Fin.val_cast, Fin.val_castAdd]
      have := j.isLt
      dsimp [k] at this
      omega
    simp only [hj, ↓reduceIte, Fin.append_left]
    congr 2
  | right j =>
    have hj : ¬ Fin.cast e (Fin.natAdd k j) ≤ r := by
      simp only [Fin.le_def, Fin.val_cast, Fin.val_natAdd]
      dsimp [k]
      omega
    simp only [hj, ↓reduceIte, Fin.append_right]

/-- Reindexing equal-sized ensembles by `Fin.cast` preserves the physical
ordered bridge kernel. This transports the block split in DV (17). -/
theorem map_orderedBrownianBridgeKernel_fin_cast {a b : ℕ} (e : a = b)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (x y : Fin b → ℝ) (hy : StrictMono y) :
    let hy' : StrictMono (fun i : Fin a => y (Fin.cast e i)) := by
      intro i j hij
      apply hy
      simpa only [Fin.lt_def, Fin.val_cast] using hij
    (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map
      (fun X (i : Fin a) => X (Fin.cast e i)) =
    orderedBrownianBridgeKernel T hT (fun i => x (Fin.cast e i)) ⟨_, hy'⟩ := by
  subst b
  intro hy'
  simp only [Fin.cast_refl, id_eq]
  rw [show (fun (X : Fin a → C(Icc (0 : ℝ) (T : ℝ), ℝ)) i => X i) = id by rfl,
    Measure.map_id]

/-- At zero upper shift the two-block endpoints are strictly ordered; this is
`lower_spaced_upper_shifted_pins` expressed in the row-removal indexing. -/
theorem lower_spaced_pins_append_strict {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (r : Fin (n + 1)) (ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ j, j < r → x j < x r - ε * ((r : ℝ) - (j : ℝ))) :
    let k := r.val + 1
    let m := n - r.val
    let e : k + m = n + 1 := by omega
    StrictMono (Fin.append (fun j : Fin k => x r - ε * ((r : ℝ) - (j : ℝ)))
      (fun j : Fin m => x (Fin.cast e (Fin.natAdd k j)))) := by
  intro k m e
  obtain ⟨hX, _, _⟩ := lower_spaced_upper_shifted_pins x hx r ε 0 hε le_rfl hgap
  have hcast : StrictMono (fun j : Fin (k + m) =>
      (if Fin.cast e j ≤ r then x r - ε * ((r : ℝ) - ((Fin.cast e j : Fin (n + 1)) : ℝ))
       else x (Fin.cast e j) + 0)) := by
    intro i j hij
    apply hX
    simpa only [Fin.lt_def, Fin.val_cast] using hij
  have hsplit := lower_spaced_pins_append x r ε 0
  change (fun j : Fin (k + m) => _ ) = _ at hsplit
  rw [hsplit] at hcast
  simpa only [add_zero] using hcast

/-- Upper-row removal persists after selecting the last lower row and changing
to unit time. This is `tendsto_orderedBrownianBridgeKernel_upper_rows` mapped
continuously to the path used in Dauvergne–Virág (17). -/
theorem tendsto_selected_unitClock_upper_rows {k m : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin (k + 1) → ℝ) (v w : Fin m → ℝ)
    (hx : StrictMono (Fin.append x v)) (hy : StrictMono (Fin.append y w)) :
    ∃ (hy₀ : StrictMono y)
      (hyₙ : ∀ n : ℕ, StrictMono (Fin.append y (fun j => w j + n)))
      (K : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ))
      (L : ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ)),
      (∀ n, (K n : Measure _) = (orderedBrownianBridgeKernel T hT
        (Fin.append x (fun j => v j + n)) ⟨_, hyₙ n⟩).map
          (fun p => bridgeTimeChange hT (p (Fin.castAdd m (Fin.last k))))) ∧
      (L : Measure _) = (orderedBrownianBridgeKernel T hT x ⟨y, hy₀⟩).map
        (fun p => bridgeTimeChange hT (p (Fin.last k))) ∧
      Tendsto K atTop (𝓝 L) := by
  obtain ⟨hy₀, hyₙ, K, L, hK, hL, ht⟩ :=
    tendsto_orderedBrownianBridgeKernel_upper_rows T hT x y v w hx hy
  let F := fun p : Fin (k + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    bridgeTimeChange hT (p (Fin.last k))
  have hF : Continuous F := (continuous_bridgeTimeChange hT).comp (continuous_apply _)
  refine ⟨hy₀, hyₙ, fun n => (K n).map F, L.map F, ?_, ?_,
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous K L ht hF⟩
  · intro n
    change Measure.map F (K n : Measure _) = _
    rw [hK n, Measure.map_map hF.measurable]
    · rfl
    · exact Measurable.of_eval fun i => measurable_pi_apply _
  · change Measure.map F (L : Measure _) = _
    rw [hL]

/-- Selecting a row after the equal-size rank reindexing gives the same unit
clock path law. This is the projection of
`map_orderedBrownianBridgeKernel_fin_cast`. -/
theorem map_selected_unitClock_fin_cast {a b : ℕ} (e : a = b)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (x y : Fin b → ℝ) (hy : StrictMono y)
    (r : Fin a) :
    let hy' : StrictMono (fun i : Fin a => y (Fin.cast e i)) := by
      intro i j hij
      apply hy
      simpa only [Fin.lt_def, Fin.val_cast] using hij
    (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map
      (fun p => bridgeTimeChange hT (p (Fin.cast e r))) =
    (orderedBrownianBridgeKernel T hT (fun i => x (Fin.cast e i)) ⟨_, hy'⟩).map
      (fun p => bridgeTimeChange hT (p r)) := by
  intro hy'
  rw [← map_orderedBrownianBridgeKernel_fin_cast e T hT x y hy,
    Measure.map_map]
  · rfl
  · exact (continuous_bridgeTimeChange hT).measurable.comp (measurable_pi_apply r)
  · exact Measurable.of_eval fun _ => measurable_pi_apply _

/-- Selecting a row of the unit-clock conditioned product equals selecting and
changing the clock of the physical ordered bridge, by
`map_orderedBrownianBridgeKernel_unitClock`. -/
theorem map_selected_orderedBrownianBridgeKernel_unitClock {n : ℕ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) (hy : StrictMono y)
    (r : Fin n) :
    (cond (Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨(T : ℝ), hT⟩, (x i, y i)))
      {Z : Fin n → C(Icc (0 : ℝ) 1, ℝ) | ∀ u, StrictMono (fun i => Z i u)}).map
        (fun Z => Z r) =
    (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map
      (fun p => bridgeTimeChange hT (p r)) := by
  rw [← map_orderedBrownianBridgeKernel_unitClock T hT x y hy,
    Measure.map_map (measurable_pi_apply r)]
  · rfl
  · exact Measurable.of_eval fun i =>
      (continuous_bridgeTimeChange hT).measurable.comp (measurable_pi_apply i)

/-- The selected finite-shift marginal is the selected physical full-block law
in row-removal coordinates, by `lower_spaced_pins_append` and the clock maps. -/
theorem map_moved_selected_unitClock {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin (n + 1) → ℝ) (hy : StrictMono y) (r : Fin (n + 1))
    (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (hgap : ∀ j, j < r → y j < y r - ε * ((r : ℝ) - (j : ℝ))) :
    let k := r.val
    let m := n - r.val
    let e : (k + 1) + m = n + 1 := by omega
    let X := fun j : Fin (n + 1) =>
      if j ≤ r then x r - ε * ((r : ℝ) - (j : ℝ)) else x j + N
    let Y := fun j : Fin (n + 1) =>
      if j ≤ r then y r - ε * ((r : ℝ) - (j : ℝ)) else y j + N
    let hyN : StrictMono Y :=
      (lower_spaced_upper_shifted_pins y hy r ε N hε (Nat.cast_nonneg N) hgap).1
    let hyB : StrictMono (fun j : Fin ((k + 1) + m) => Y (Fin.cast e j)) := by
      intro i j hij
      apply hyN
      simpa only [Fin.lt_def, Fin.val_cast] using hij
    (cond (Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨(T : ℝ), hT⟩, (X i, Y i)))
      {Z : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) | ∀ u, StrictMono (fun i => Z i u)}).map
        (fun Z => Z r) =
    (orderedBrownianBridgeKernel T hT (fun j => X (Fin.cast e j)) ⟨_, hyB⟩).map
      (fun p => bridgeTimeChange hT (p (Fin.castAdd m (Fin.last k)))) := by
  intro k m e X Y hyN hyB
  have hr : Fin.cast e (Fin.castAdd m (Fin.last k)) = r := by
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_last]
    rfl
  rw [map_selected_orderedBrownianBridgeKernel_unitClock T hT X Y hyN r, ← hr,
    map_selected_unitClock_fin_cast e T hT X Y hyN]

/-- At fixed sufficiently small spacing, the original selected row couples
below the top row of the retained lower bridge. This is the upper-row removal
step of Dauvergne–Virág (17), using
`tendsto_selected_unitClock_upper_rows` and closed coupling limits. -/
theorem lower_spaced_projected_limit_coupling {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (r : Fin (n + 1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      let a := fun j : Fin (r.val + 1) => x r - ε * ((r : ℝ) - (j : ℝ))
      let b := fun j : Fin (r.val + 1) => y r - ε * ((r : ℝ) - (j : ℝ))
      ∃ (hb : StrictMono b)
        (Q : ProbabilityMeasure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ))),
        (Q.map Prod.fst : Measure _) =
          (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map
            (fun p => bridgeTimeChange hT (p r)) ∧
        (Q.map Prod.snd : Measure _) =
          (orderedBrownianBridgeKernel T hT a ⟨b, hb⟩).map
            (fun p => bridgeTimeChange hT (p (Fin.last r.val))) ∧
        (Q : Measure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)))
          {z | ∀ u, z.1 u ≤ z.2 u} = 1 := by
  classical
  -- Choose a common spacing bound for the endpoint gaps and finite couplings.
  obtain ⟨δ₁, hδ₁, hgap⟩ := exists_lower_pin_spacing x y hx hy r
  obtain ⟨δ₂, hδ₂, hcouple⟩ := lower_spaced_projected_coupling T hT x y hx hy r
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro ε hε hεδ a b
  have hε₁ : ε < δ₁ := hεδ.trans_le (min_le_left _ _)
  have hε₂ : ε < δ₂ := hεδ.trans_le (min_le_right _ _)
  let k := r.val
  let m := n - r.val
  let e : (k + 1) + m = n + 1 := by dsimp [k, m]; omega
  let v := fun j : Fin m => x (Fin.cast e (Fin.natAdd (k + 1) j))
  let w := fun j : Fin m => y (Fin.cast e (Fin.natAdd (k + 1) j))
  have hxa : StrictMono (Fin.append a v) := by
    exact lower_spaced_pins_append_strict x hx r ε hε (fun j hj => (hgap ε hε hε₁ j hj).1)
  have hyb : StrictMono (Fin.append b w) := by
    exact lower_spaced_pins_append_strict y hy r ε hε (fun j hj => (hgap ε hε hε₁ j hj).2)
  -- Remove the upper rows after projecting the retained top row and its clock.
  obtain ⟨hb, hbN, K, L, hK, hL, ht⟩ :=
    tendsto_selected_unitClock_upper_rows T hT a b v w hxa hyb
  have hQ := hcouple ε hε hε₂
  choose Q hQ1 hQ2 hQo using hQ
  have hfirst (N : ℕ) : (Q N).map Prod.fst = (Q 0).map Prod.fst := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hQ1 N, hQ1 0]
  -- Identify each shifted coupling marginal with the row-removal sequence.
  have hsecond (N : ℕ) : (Q N).map Prod.snd = K N := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hQ2 N, hK N]
    have ht := map_moved_selected_unitClock T hT x y hy r ε hε N
      (fun j hj => (hgap ε hε hε₁ j hj).2)
    change _ = (orderedBrownianBridgeKernel T hT _ ⟨_, _⟩).map _ at ht
    have hsx := lower_spaced_pins_append x r ε (N : ℝ)
    have hsy := lower_spaced_pins_append y r ε (N : ℝ)
    dsimp [k, m, e, v, w, a, b] at *
    simp only [hsx, hsy] at ht
    exact ht
  have hclosed : IsClosed {z : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ) |
      ∀ u, z.1 u ≤ z.2 u} := by
    have heq : {z : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ) |
        ∀ u, z.1 u ≤ z.2 u} = ⋂ u, {z | z.1 u ≤ z.2 u} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isClosed_iInter fun u => isClosed_le
      ((continuous_eval_const u).comp continuous_fst)
      ((continuous_eval_const u).comp continuous_snd)
  -- Closedness preserves the full path order in the limit.
  obtain ⟨P, hp1, hp2, hpord⟩ := exists_closed_coupling_of_marginal_tendsto Q
    ((Q 0).map Prod.fst) L
    (tendsto_const_nhds.congr (fun N => (hfirst N).symm))
    (ht.congr (fun N => (hsecond N).symm)) _ hclosed hQo
  refine ⟨hb, P, ?_, ?_, hpord⟩
  · rw [hp1, hQ1 0, map_selected_orderedBrownianBridgeKernel_unitClock T hT x y hy r]
  · rw [hp2, hL]


/-- The marginal comparison step for the increasing tests in Dauvergne–Virág
(17). An almost sure comparison on a coupling transfers to the corresponding
pushforward integrals. -/
theorem dv_lintegral_le_of_path_coupling {A : Type*} [MeasurableSpace A]
    (Q : ProbabilityMeasure (A × A)) (μ ν : Measure A)
    (h₁ : (Q.map Prod.fst : Measure A) = μ) (h₂ : (Q.map Prod.snd : Measure A) = ν)
    (f g : A → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ z ∂(Q : Measure (A × A)), f z.1 ≤ g z.2) :
    (∫⁻ X, f X ∂μ) ≤ ∫⁻ X, g X ∂ν := by
  rw [← h₁, ← h₂, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    lintegral_map hf measurable_fst, lintegral_map hg measurable_snd]
  exact lintegral_mono_ae h

/-- The disintegration and independence step of Dauvergne–Virág (17)–(18),
conditional on fixed-cut and whole-bridge scalar comparisons. The cut law is
`orderedBrownianBridgeKernel_cut_physical_evaluations`, and the suffix
comparator law is constant over the cut vector. -/
theorem dv_signed_suffix_lintegral_le {n : ℕ} (T s : ℝ≥0) (hT : (0 : ℝ) < T)
    (hs : (0 : ℝ) < s) (hsT : s < T) (h : ℝ) (hh : 0 < h) (ht : (s : ℝ) + h ≤ T)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (r : Fin (n + 1)) (σ : ℝ) (D C : ProbabilityMeasure ℝ) :
    let q := T - s
    let hq : (0 : ℝ) < q := by exact_mod_cast tsub_pos_iff_lt.mpr hsT
    let u : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.coe_nonneg, hsT.le⟩
    let v : Icc (0 : ℝ) (T : ℝ) := ⟨(s : ℝ) + h, by positivity, ht⟩
    let w : Icc (0 : ℝ) (q : ℝ) := ⟨h, hh.le, by rw [NNReal.coe_sub hsT.le]; linarith⟩
    let ell := x r + (s : ℝ) / T * (y r - x r)
    let θ := h / (q : ℝ)
    (∀ (z : {z : Fin (n + 1) → ℝ // StrictMono z}) (f : ℝ → ℝ≥0∞),
      Measurable f → Monotone f →
      (∫⁻ X, f (σ * (X r w - (z.val r + θ * (y r - z.val r))))
        ∂orderedBrownianBridgeKernel q hq z.val ⟨y, hy⟩) ≤ ∫⁻ c, f c ∂(C : Measure ℝ)) →
    (∀ (f : ℝ → ℝ≥0∞), Measurable f → Monotone f →
      (∫⁻ X, f (-σ * (X r u - ell)) ∂orderedBrownianBridgeKernel T hT x ⟨y, hy⟩) ≤
        ∫⁻ d, f d ∂(D : Measure ℝ)) →
    ∀ (f : ℝ → ℝ≥0∞), Measurable f → Monotone f →
      (∫⁻ X, f (σ * (X r v - X r u - (y r - x r) * h / T))
          ∂orderedBrownianBridgeKernel T hT x ⟨y, hy⟩) ≤
        ∫⁻ p, f (θ * p.1 + p.2) ∂((D : Measure ℝ).prod (C : Measure ℝ)) := by
  intro q hq u v w ell θ hC hD f hf hmono
  let μ := orderedBrownianBridgeKernel T hT x ⟨y, hy⟩
  let G := fun a : ℝ => ∫⁻ c, f (θ * a + c) ∂(C : Measure ℝ)
  have hfprod : Measurable (fun p : ℝ × ℝ => f (θ * p.1 + p.2)) := hf.comp (by fun_prop)
  have hG : Measurable G := hfprod.lintegral_prod_right'
  have hθ : 0 ≤ θ := div_nonneg hh.le hq.le
  have hGmono : Monotone G := fun a b hab => lintegral_mono fun c =>
    hmono (add_le_add_left (mul_le_mul_of_nonneg_left hab hθ) c)
  let F := fun p : (Fin (n + 1) → ℝ) × (Fin 1 → Fin (n + 1) → ℝ) =>
    f (σ * (p.2 0 r - p.1 r - (y r - x r) * h / T))
  have hF : Measurable F := hf.comp (by fun_prop)
  let H := fun p : (Fin (n + 1) → ℝ) × (Fin 1 → Fin (n + 1) → ℝ) =>
    G (-σ * (p.1 r - ell))
  have hH : Measurable H := hG.comp (by fun_prop)
  have hst (_ : Fin 1) : (s : ℝ) ≤ (s : ℝ) + h := le_add_of_nonneg_right hh.le
  have hcut := orderedBrownianBridgeKernel_cut_physical_evaluations T s hT hs hsT x hx
    ⟨y, hy⟩ (fun _ => (s : ℝ) + h) hst (fun _ => ht) F hF
  have hcut' := orderedBrownianBridgeKernel_cut_physical_evaluations T s hT hs hsT x hx
    ⟨y, hy⟩ (fun _ => (s : ℝ) + h) hst (fun _ => ht) H hH
  simp only [H, lintegral_const] at hcut'
  have hw : ((s : ℝ) + h) - s = h := by ring
  -- At the cut the suffix chord contributes exactly minus θ times the centered row.
  have halg (a b : ℝ) :
      σ * (b - a - (y r - x r) * h / T) =
        θ * (-σ * (a - ell)) + σ * (b - (a + θ * (y r - a))) := by
    dsimp [θ, ell, q]
    rw [NNReal.coe_sub hsT.le]
    have hs' : (s : ℝ) < T := hsT
    field_simp [hT.ne', (sub_pos.mpr hs').ne']
    ring
  change (∫⁻ X, F (fun i => X i u, fun _ i => X i v) ∂μ) ≤ _
  rw [hcut]
  calc
    _ ≤ _ := by
      apply lintegral_mono
      intro z
      let hMarkov := orderedBrownianBridgeKernel_isMarkov q hq z.val z.property
      have hm := hC z (fun c => f (θ * (-σ * (z.val r - ell)) + c))
        (hf.comp (by fun_prop)) (fun a b hab => hmono (add_le_add_right hab _))
      simpa only [F, H, G, hw, halg, lintegral_const, measure_univ, mul_one] using hm
    _ = (∫⁻ X, G (-σ * (X r u - ell)) ∂μ) := hcut'.symm
    _ ≤ ∫⁻ d, G d ∂(D : Measure ℝ) := hD G hG hGmono
    _ = _ := (lintegral_prod _ hfprod.aemeasurable).symm

/-- The zero-pinned bridge of physical duration `T` used in Dauvergne–Virág
(17)–(18), with the entrance witness from `exists_brownianCoalescedBridgePathLaw`. -/
noncomputable def dvCoalescedBridge (n : ℕ) (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    ProbabilityMeasure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
  (exists_brownianCoalescedBridgePathLaw n hT).choose_spec.choose

/-- The one-time coalesced bridge law in Dauvergne–Virág (18). The inverse
clock in (2) and entrance scaling give the coefficient at physical time `u`. -/
theorem dvCoalescedBridge_eval_map (n : ℕ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (u : Icc (0 : ℝ) (T : ℝ)) (hu : 0 < (u : ℝ)) (huT : (u : ℝ) < T) :
    (dvCoalescedBridge n T hT : Measure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ))).map
      (fun X i => X i u) =
    (brownianChamberEntranceMeasure n 1).map
      (fun x i => Real.sqrt ((u : ℝ) * (T - u) / T) * x.val i) := by
  let H := exists_brownianCoalescedBridgePathLaw n hT
  let P := H.choose
  obtain ⟨_, _, hP, _, _, _, _, _, _, _, _, hB⟩ := H.choose_spec.choose_spec
  let τ : ℝ≥0 := ⟨u / (T - u), (div_pos hu (sub_pos.mpr huT)).le⟩
  have hτ : 0 < τ := div_pos hu (sub_pos.mpr huT)
  let e := fun X : Fin n → C(ℝ≥0, ℝ) => fun i => X i τ
  let F := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) => fun i => bridgeToMotion hT (X i)
  let S := fun x : Fin n → ℝ => fun i => ((T - u : ℝ) / Real.sqrt T) * x i
  have he : Measurable e := .of_eval fun i =>
    (ContinuousMap.measurable_eval τ).comp (measurable_pi_apply i)
  have hF : Measurable F := .of_eval fun i =>
    (continuous_bridgeToMotion hT).measurable.comp (measurable_pi_apply i)
  have hS : Measurable S := by fun_prop
  have hclock : (fun X i => X i u) = S ∘ e ∘ F :=
    funext fun X => funext fun i => bridgeToMotion_inverse hT (X i) u huT
  -- Read the entrance marginal at the inverse time on the same motion law.
  have heP := brownianChamberEntranceContinuousLaw_eval
    (P.map brownianChamberEntrancePositiveRestrict) (by
      intro a q ha
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_map
        (measurable_brownianChamberEntranceGlobalRestrict a q ha)
        (measurable_brownianChamberEntrancePositiveRestrict n)]
      exact hP a q ha) τ hτ
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map _
    (measurable_brownianChamberEntrancePositiveRestrict n)] at heP
  · change (P : Measure (Fin n → C(ℝ≥0, ℝ))).map e = _ at heP
    change Measure.map F (dvCoalescedBridge n T hT : Measure (Fin n → C(Icc (0 : ℝ) (T : ℝ),
      ℝ))) = (P : Measure (Fin n → C(ℝ≥0, ℝ))) at hB
    rw [hclock, ← Measure.map_map hS (he.comp hF), ← Measure.map_map he hF, hB, heP,
      Measure.map_map hS measurable_subtypeVal, ← brownianChamberEntranceMeasure_sqrt_scale n τ hτ,
      Measure.map_map (hS.comp measurable_subtypeVal) (by
        apply Measurable.subtype_mk
        exact Measurable.of_eval (fun i =>
          measurable_const.mul ((measurable_pi_apply i).comp measurable_subtypeVal)))]
    have hs : Real.sqrt ((u : ℝ) * (T - u) / T) =
        ((T - u : ℝ) / Real.sqrt T) * Real.sqrt τ := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
        Real.sq_sqrt τ.coe_nonneg]
      exact (coalesced_bridge_clock_variance hT huT).symm
    simp only [Function.comp_def, S, hs, mul_assoc]
  · exact Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
end PathLaws.DL
