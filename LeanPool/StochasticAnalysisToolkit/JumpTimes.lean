/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.Accessible
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Process.Progressive

/-!
# Stopping times exhausting the jumps of a càdlàg process (Jacod 1979, Proposition 1.10)

J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Mathematics 714,
Springer (1979), doi:10.1007/BFb0064907, Proposition 1.10, covers a thin optional set by the
graphs of a sequence of stopping times with pairwise disjoint graphs (part (a), from
C. Dellacherie, *Capacités et processus stochastiques*, Springer 1972, VI T 33), and splits
them into totally inaccessible and predictable times (part (b)). Right after 1.10 he applies it
to the jump set $`\{\Delta X \neq 0\}`$ of a càdlàg optional process `X`: a sequence as in (a)
*exhausts the jumps* of `X`. This file proves that case, for an adapted process with càdlàg
paths under the usual conditions, without the general thin-set theorem.

Jacod's convention is $`X_{0-} = 0`$ (his (0.16)), so that $`\Delta X_0 = X_0`$: the time `0`
is a jump time wherever `X_0 ≠ 0`. This is `MeasureTheory.jumpProcess`. Mathlib's
`Function.leftLim` gives instead `X_0` as left limit at `0`; it is used only at `t > 0`.

## Main definitions

* `MeasureTheory.jumpProcess X t ω`: $`\Delta X_t(\omega) = X_t(\omega) - X_{t-}(\omega)`$, with
  $`X_{0-} = 0`$.

## Main results

* `MeasureTheory.finite_setOf_le_norm_jumpProcess`: the jumps of size at least `ε > 0` of a
  càdlàg path are finitely many on `[0, t]`.
* `MeasureTheory.isProgressive_jumpProcess`: the jump process of an adapted process with
  càdlàg paths is progressive (no usual condition).
* `MeasureTheory.exists_isStoppingTime_iUnion_eq_iUnion_graph`: under the usual conditions, a
  disjoint countable union of progressive sets whose sections are finite on bounded intervals is
  the union of the graphs of a sequence of stopping times with pairwise disjoint graphs
  (iterated débuts).
* `MeasureTheory.exists_isStoppingTime_jumpProcess_ne_zero`: **Proposition 1.10(a) for the jumps
  of `X`**: under the usual conditions, for an adapted process with càdlàg paths in a separable
  normed group, $`\{\Delta X \neq 0\}`$ is the union of the graphs of a sequence of stopping
  times with pairwise disjoint graphs.
* `MeasureTheory.exists_isTotallyInaccessibleTime_isAccessibleTime_jumpProcess_ne_zero`: each of
  those times splits into its totally inaccessible and accessible parts, and the jump set is the
  disjoint union of all their graphs.
* `MeasureTheory.exists_isTotallyInaccessibleTime_isPredictableTime_jumpProcess_ne_zero`:
  **Proposition 1.10(b) for the jumps of `X`, without the disjointness of the predictable
  graphs**: the jump set is covered by the pairwise disjoint graphs of totally inaccessible times
  and by the graphs of countably many predictable times.

## Implementation notes

For `ε > 0`, each point of a càdlàg path has a punctured neighbourhood free of jumps of size
`ε` or more (the path stays within `ε / 2` of its left limit on the left and of its value on the
right). The set of such jumps is then closed and discrete, so finite on the compact `[0, t]`.
The jump set is split into the layers `⌊‖ΔX‖⁻¹⌋₊ = k`, of jumps of size in `(1/(k+1), 1/k]`;
in each layer the iterated débuts `D 0 = début`, `D (n+1)` = début after `D n`, are attained,
strictly increasing while finite, and reach every point of the layer, because the sections of
the layer are finite on bounded intervals. Tau Ceti's `MeasurableSet.isStoppingTime_debut`
makes them stopping times; this is where the usual conditions, `𝓕.IsRightContinuous` and
`𝓕.IsComplete P`, are used. The left-limit process is progressive as the pointwise limit of the
delayed processes `X (t - 1/(n+1))`. Part (b) uses the decomposition
`MeasureTheory.IsStoppingTime.exists_totallyInaccessible_accessible`, for a finite measure.

Jacod's 1.10(b) also asks the predictable times to have pairwise disjoint graphs, disjoint
from those of the totally inaccessible ones. Making them disjoint needs that `{S = S'}` is in
`𝓕_{S-}` for predictable `S, S'` and that the restriction of a predictable time to an event of
`𝓕_{S-}` is predictable; neither is proved here.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714 (1979),
  doi:10.1007/BFb0064907, (0.16) and Proposition 1.10 with the remark that follows it.
* C. Dellacherie, *Capacités et processus stochastiques*, Springer (1972), III T 41 and VI T 33.
-/

@[expose] public section

open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology

namespace MeasureTheory

variable {Ω E : Type*} {m : MeasurableSpace Ω}

section Jump

variable [NormedAddCommGroup E]

/-- The jump $`\Delta X_t = X_t - X_{t-}`$ of `X` at time `t`, with the convention
$`X_{0-} = 0`$ of J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, 1979,
(0.16): the jump at `0` is `X_0`. At `t > 0`, `X_{t-}` is Mathlib's `Function.leftLim`. -/
noncomputable def jumpProcess (X : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) : E :=
  X t ω - if t = 0 then 0 else leftLim (fun s ↦ X s ω) t

/-- With Jacod's convention `X_{0-} = 0`, the jump at `0` is `X_0`. -/
theorem jumpProcess_zero (X : ℝ≥0 → Ω → E) (ω : Ω) : jumpProcess X 0 ω = X 0 ω := by
  simp [jumpProcess]

/-- At `t > 0` the jump is `X_t - X_{t-}`, with Mathlib's left limit. -/
theorem jumpProcess_of_ne_zero (X : ℝ≥0 → Ω → E) {t : ℝ≥0} (ht : t ≠ 0) (ω : Ω) :
    jumpProcess X t ω = X t ω - leftLim (fun s ↦ X s ω) t := by
  simp [jumpProcess, ht]

/-- Near any time `x`, except at `x` itself, a càdlàg path has no jump of size `ε` or more. -/
private theorem eventually_norm_sub_leftLim_lt {f : ℝ≥0 → E} (hf : IsCadlag f) (x : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[≠] x, s ≠ 0 ∧ ‖f s - leftLim f s‖ < ε := by
  -- If `f` stays within `ε / 2` of `c` near `s > 0`, the jump at `s` is below `ε`.
  have key (s : ℝ≥0) (hs : s ≠ 0) (c : E) (hu : ∀ᶠ u in 𝓝 s, dist (f u) c < ε / 2) :
      ‖f s - leftLim f s‖ < ε := by
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs⟩
    obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT s
    rw [leftLim_eq_of_tendsto hl, ← dist_eq_norm]
    have h₁ : dist l c ≤ ε / 2 :=
      le_of_tendsto (hl.dist tendsto_const_nhds)
        ((hu.filter_mono nhdsWithin_le_nhds).mono fun u hu ↦ hu.le)
    calc dist (f s) l ≤ dist (f s) c + dist l c := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hu.self_of_nhds h₁
      _ = ε := add_halves ε
  -- A property eventually true on an open side of `x` is true near every nearby point there.
  have spread (V : Set ℝ≥0) (hV : IsOpen V) (c : E)
      (h : ∀ᶠ u in 𝓝[V] x, dist (f u) c < ε / 2) :
      ∀ᶠ s in 𝓝[V] x, ∀ᶠ u in 𝓝 s, dist (f u) c < ε / 2 := by
    rw [eventually_nhdsWithin_iff] at h ⊢
    filter_upwards [h.eventually_nhds] with s hs hsV
    filter_upwards [hs, hV.mem_nhds hsV] with u hu huV using hu huV
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  constructor
  · obtain ⟨L, hL⟩ := hf.tendsto_nhdsLT x
    have hne : ∀ᶠ s in 𝓝[<] x, s ≠ 0 := by
      rcases eq_or_ne x 0 with rfl | hx
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact absurd hs (not_lt_zero (a := s))
      · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hx)
    filter_upwards [spread _ isOpen_Iio L (hL (Metric.ball_mem_nhds L (half_pos hε))), hne]
      with s hs hs0
    exact ⟨hs0, key s hs0 L hs⟩
  · filter_upwards [spread _ isOpen_Ioi (f x)
      ((hf.isRightContinuous x).tendsto (Metric.ball_mem_nhds _ (half_pos hε))),
      self_mem_nhdsWithin] with s hs hsx
    have hs0 : s ≠ 0 := ne_of_gt (lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ x) hsx)
    exact ⟨hs0, key s hs0 _ hs⟩

/-- **The large jumps of a càdlàg path are isolated**: for `ε > 0`, the times `s ≤ t` with
`ε ≤ ‖ΔX_s(ω)‖` are finitely many (Jacod's convention `ΔX_0 = X_0`). -/
theorem finite_setOf_le_norm_jumpProcess {X : ℝ≥0 → Ω → E} {ω : Ω}
    (hc : IsCadlag fun t ↦ X t ω) {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) :
    {s | ε ≤ ‖jumpProcess X s ω‖ ∧ s ≤ t}.Finite := by
  set J := {s | ε ≤ ‖jumpProcess X s ω‖}
  have hJ (x : ℝ≥0) : Disjoint (𝓝[≠] x) (𝓟 J) := by
    rw [disjoint_principal_right]
    filter_upwards [eventually_norm_sub_leftLim_lt hc x hε] with s hs hsJ
    have hsJ' : ε ≤ ‖jumpProcess X s ω‖ := hsJ
    rw [jumpProcess_of_ne_zero X hs.1] at hsJ'
    exact hsJ'.not_gt hs.2
  obtain ⟨hcl, hdisc⟩ := isClosed_and_discrete_iff.2 hJ
  exact (isCompact_Icc.of_isClosed_subset (hcl.inter isClosed_Iic)
    fun s hs ↦ ⟨zero_le, hs.2⟩).finite (hdisc.mono inter_subset_left)

end Jump

section Progressive

variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {𝓕 : Filtration ℝ≥0 m}

/-- **The jump process of an adapted càdlàg process is progressive.** The left-limit process
(with `X_{0-} = 0`) is the pointwise limit of the delayed processes `X (t - 1/(n+1))`. No usual
condition is needed. -/
theorem isProgressive_jumpProcess {X : ℝ≥0 → Ω → E} (hX : Adapted 𝓕 X)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) : IsProgressive 𝓕 (jumpProcess X) := by
  have hXp : IsProgressive 𝓕 X :=
    hX.isProgressive_of_isRightContinuous fun ω ↦ (hc ω).isRightContinuous
  set c : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  set Y : ℕ → ℝ≥0 → Ω → E := fun n t ω ↦ if t = 0 then 0 else X (t - c n) ω
  have hY (n : ℕ) : IsProgressive 𝓕 (Y n) := by
    have hd : IsProgressive 𝓕 fun t ω ↦ X (t - c n) ω :=
      hXp.comp (t := fun t _ ↦ t - c n) (fun i ↦ (continuous_sub_right (c n)).measurable.comp
        (measurable_subtype_coe.comp measurable_fst)) fun _ _ ↦ tsub_le_self
    intro i
    exact Measurable.ite ((measurableSet_singleton 0).preimage
      (measurable_subtype_coe.comp measurable_fst)) measurable_const (hd i)
  have hlim (t : ℝ≥0) (ω : Ω) : Tendsto (fun n ↦ Y n t ω) atTop
      (𝓝 (if t = 0 then 0 else leftLim (fun s ↦ X s ω) t)) := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp only [Y, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [Y, ht, ↓reduceIte]
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
      obtain ⟨l, hl⟩ := (hc ω).tendsto_nhdsLT t
      rw [leftLim_eq_of_tendsto hl]
      refine hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦
        tsub_lt_self (pos_iff_ne_zero.2 ht) (by positivity)⟩)
      simpa only [tsub_zero] using (tendsto_const_nhds (x := t)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hXm : IsProgressive 𝓕 fun t ω ↦ if t = 0 then 0 else leftLim (fun s ↦ X s ω) t := by
    intro i
    let : MeasurableSpace Ω := 𝓕 i
    exact measurable_of_tendsto_metrizable (fun n ↦ hY n i)
      (tendsto_pi_nhds.2 fun p ↦ hlim p.1 p.2)
  exact hXp.sub hXm

end Progressive

section Debut

variable {𝓕 : Filtration ℝ≥0 m} {L : Set (ℝ≥0 × Ω)} {ω : Ω}

/-- The iterated débuts of `L`: the début of `L`, then the début of `L` strictly after it, and
so on. -/
private noncomputable def iterDebut (L : Set (ℝ≥0 × Ω)) : ℕ → Ω → WithTop ℝ≥0
  | 0 => TauCeti.debut L
  | n + 1 => TauCeti.debut (L ∩ {p | iterDebut L n p.2 < p.1})

private theorem iterDebut_succ (L : Set (ℝ≥0 × Ω)) (n : ℕ) :
    iterDebut L (n + 1) = TauCeti.debut (L ∩ {p | iterDebut L n p.2 < p.1}) := rfl

/-- If the sections of `L` are finite on bounded intervals, a finite début is attained. -/
private theorem exists_debut_eq_mem (hfin : ∀ t, {s | (s, ω) ∈ L ∧ s ≤ t}.Finite)
    (h : TauCeti.debut L ω ≠ ⊤) : ∃ t : ℝ≥0, TauCeti.debut L ω = t ∧ (t, ω) ∈ L := by
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, (t₀, ω) ∈ L := by
    by_contra hne
    exact h (TauCeti.debut_eq_top_iff.2 fun t ht ↦ hne ⟨t, ht⟩)
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _ id (hfin t₀) ⟨t₀, ht₀, le_rfl⟩
  refine ⟨a, le_antisymm (TauCeti.debut_le_of_mem ha.1)
    (TauCeti.le_debut_iff.2 fun s hs ↦ ?_), ha.1⟩
  rcases le_or_gt s t₀ with hst | hst
  · exact WithTop.coe_le_coe.2 (hmin s ⟨hs, hst⟩)
  · exact WithTop.coe_le_coe.2 (ha.2.trans hst.le)

private theorem finite_inter (hfin : ∀ t, {s | (s, ω) ∈ L ∧ s ≤ t}.Finite)
    (L' : Set (ℝ≥0 × Ω)) (t : ℝ≥0) : {s | (s, ω) ∈ L ∩ L' ∧ s ≤ t}.Finite :=
  (hfin t).subset fun _ hs ↦ ⟨hs.1.1, hs.2⟩

private theorem iterDebut_mem (hfin : ∀ t, {s | (s, ω) ∈ L ∧ s ≤ t}.Finite) (n : ℕ)
    (h : iterDebut L n ω ≠ ⊤) : ∃ t : ℝ≥0, iterDebut L n ω = t ∧ (t, ω) ∈ L := by
  cases n with
  | zero => exact exists_debut_eq_mem hfin h
  | succ n =>
    rw [iterDebut_succ] at h ⊢
    obtain ⟨t, ht, htL⟩ := exists_debut_eq_mem (finite_inter hfin _) h
    exact ⟨t, ht, htL.1⟩

private theorem iterDebut_le_succ (n : ℕ) : iterDebut L n ω ≤ iterDebut L (n + 1) ω := by
  rw [iterDebut_succ]
  exact TauCeti.le_debut_iff.2 fun _ hs ↦ hs.2.le

private theorem iterDebut_lt_succ (hfin : ∀ t, {s | (s, ω) ∈ L ∧ s ≤ t}.Finite) (n : ℕ)
    (h : iterDebut L n ω ≠ ⊤) : iterDebut L n ω < iterDebut L (n + 1) ω := by
  by_cases h' : iterDebut L (n + 1) ω = ⊤
  · rw [h']
    exact lt_top_iff_ne_top.2 h
  · rw [iterDebut_succ] at h' ⊢
    obtain ⟨t, ht, htL⟩ := exists_debut_eq_mem (finite_inter hfin _) h'
    rw [ht]
    exact htL.2

private theorem iterDebut_lt_of_lt (hfin : ∀ t, {s | (s, ω) ∈ L ∧ s ≤ t}.Finite) {i j : ℕ}
    (hij : i < j) (h : iterDebut L i ω ≠ ⊤) : iterDebut L i ω < iterDebut L j ω :=
  (iterDebut_lt_succ hfin i h).trans_le
    (monotone_nat_of_le_succ (fun n ↦ iterDebut_le_succ (L := L) (ω := ω) n)
      (Nat.succ_le_of_lt hij))

/-- Every point of `L` is reached by an iterated début. -/
private theorem exists_iterDebut_eq (hfin : ∀ t, {s | (s, ω) ∈ L ∧ s ≤ t}.Finite) {t : ℝ≥0}
    (ht : (t, ω) ∈ L) : ∃ n, iterDebut L n ω = t := by
  by_contra hne
  simp only [not_exists] at hne
  have hlt (n : ℕ) : iterDebut L n ω < t := by
    induction n with
    | zero => exact (TauCeti.debut_le_of_mem ht).lt_of_ne (hne 0)
    | succ n ih =>
      have h := hne (n + 1)
      rw [iterDebut_succ] at h ⊢
      exact (TauCeti.debut_le_of_mem (s := L ∩ {p | iterDebut L n p.2 < p.1})
        ⟨ht, ih⟩).lt_of_ne h
  have hmono : StrictMono fun n ↦ iterDebut L n ω :=
    strictMono_nat_of_lt_succ fun n ↦ iterDebut_lt_succ hfin n (hlt n).ne_top
  refine (Set.infinite_range_of_injective hmono.injective)
    (((hfin t).image fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)).subset ?_)
  rintro _ ⟨n, rfl⟩
  obtain ⟨s, hs, hsL⟩ := iterDebut_mem hfin n (hlt n).ne_top
  exact ⟨s, ⟨hsL, WithTop.coe_le_coe.1 (hs ▸ (hlt n).le)⟩, hs.symm⟩

private theorem isStoppingTime_iterDebut (P : Measure Ω) [SFinite P] [𝓕.IsRightContinuous]
    [𝓕.IsComplete P] (hL : MeasurableSet[𝓕.progressive] L) (n : ℕ) :
    IsStoppingTime 𝓕 (iterDebut L n) := by
  induction n with
  | zero => exact hL.isStoppingTime_debut P
  | succ n ih =>
    rw [iterDebut_succ]
    exact (hL.inter (𝓕.predictable_le_progressive _
      ih.measurableSet_predictable_lt)).isStoppingTime_debut P

/-- The graphs of the iterated débuts of `L` are pairwise disjoint and their union is `L`. -/
private theorem iterDebut_graph (hfin : ∀ ω t, {s | (s, ω) ∈ L ∧ s ≤ t}.Finite) :
    Pairwise (Disjoint on fun n ↦ {p : ℝ≥0 × Ω | iterDebut L n p.2 = p.1}) ∧
      L = ⋃ n, {p : ℝ≥0 × Ω | iterDebut L n p.2 = p.1} := by
  refine ⟨fun i j hij ↦ disjoint_left.2 fun p hi hj ↦ ?_, ?_⟩
  · have hi' : iterDebut L i p.2 = p.1 := hi
    have hj' : iterDebut L j p.2 = p.1 := hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (iterDebut_lt_of_lt (hfin p.2) h (hi' ▸ WithTop.coe_ne_top)).ne (hi'.trans hj'.symm)
    · exact (iterDebut_lt_of_lt (hfin p.2) h (hj' ▸ WithTop.coe_ne_top)).ne (hj'.trans hi'.symm)
  · ext ⟨t, ω⟩
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun h ↦ exists_iterDebut_eq (hfin ω) h, fun ⟨n, hn⟩ ↦ ?_⟩
    obtain ⟨s, hs, hsL⟩ := iterDebut_mem (hfin ω) n (hn ▸ WithTop.coe_ne_top)
    rwa [WithTop.coe_injective (hs.symm.trans hn)] at hsL

/-- **Countably many progressive sets with locally finite sections are exhausted by stopping
times** (the case of Jacod 1979, Proposition 1.10(a), used for the jumps of a càdlàg process):
under the usual conditions, if the sets `L k` are progressive, pairwise disjoint, and their
sections are finite on bounded intervals, then `⋃ k, L k` is the union of the graphs of a
sequence of stopping times with pairwise disjoint graphs. The times are iterated débuts. -/
theorem exists_isStoppingTime_iUnion_eq_iUnion_graph (P : Measure Ω) [SFinite P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] {L : ℕ → Set (ℝ≥0 × Ω)}
    (hL : ∀ k, MeasurableSet[𝓕.progressive] (L k)) (hdisj : Pairwise (Disjoint on L))
    (hfin : ∀ k ω t, {s | (s, ω) ∈ L k ∧ s ≤ t}.Finite) :
    ∃ T : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime 𝓕 (T n)) ∧
      Pairwise (Disjoint on fun n ↦ {p : ℝ≥0 × Ω | T n p.2 = p.1}) ∧
      ⋃ k, L k = ⋃ n, {p : ℝ≥0 × Ω | T n p.2 = p.1} := by
  have hgraph (k : ℕ) := iterDebut_graph (L := L k) (hfin k)
  have hsub (k j : ℕ) : {p : ℝ≥0 × Ω | iterDebut (L k) j p.2 = p.1} ⊆ L k := fun p hp ↦ by
    rw [(hgraph k).2]
    exact mem_iUnion.2 ⟨j, hp⟩
  refine ⟨fun n ↦ iterDebut (L n.unpair.1) n.unpair.2,
    fun n ↦ isStoppingTime_iterDebut P (hL _) _, fun n n' hnn' ↦ ?_,
    (iUnion_congr fun k ↦ (hgraph k).2).trans (iUnion_unpair _).symm⟩
  dsimp only [onFun]
  by_cases hk : n.unpair.1 = n'.unpair.1
  · have hj : n.unpair.2 ≠ n'.unpair.2 := fun hj ↦ hnn' (by
      rw [← Nat.pair_unpair n, ← Nat.pair_unpair n', hk, hj])
    rw [hk]
    exact (hgraph n'.unpair.1).1 hj
  · exact (hdisj hk).mono (hsub _ _) (hsub _ _)

end Debut

section Jumps

variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {X : ℝ≥0 → Ω → E}

/-- **Proposition 1.10(a) for the jumps of a càdlàg process** (J. Jacod, *Calcul stochastique
et problèmes de martingales*, LNM 714, 1979, doi:10.1007/BFb0064907, Proposition 1.10 and the
remark after it): under the usual conditions, for an adapted process `X` with càdlàg paths in a
separable normed group, the jump set `{ΔX ≠ 0}` (Jacod's convention `X_{0-} = 0`) is the union
of the graphs of a sequence of stopping times with pairwise disjoint graphs: such a sequence
*exhausts the jumps* of `X`. -/
theorem exists_isStoppingTime_jumpProcess_ne_zero (P : Measure Ω) [SFinite P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] (hX : Adapted 𝓕 X)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) :
    ∃ T : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime 𝓕 (T n)) ∧
      Pairwise (Disjoint on fun n ↦ {p : ℝ≥0 × Ω | T n p.2 = p.1}) ∧
      {p : ℝ≥0 × Ω | jumpProcess X p.1 p.2 ≠ 0} = ⋃ n, {p : ℝ≥0 × Ω | T n p.2 = p.1} := by
  -- The layers `⌊‖ΔX‖⁻¹⌋₊ = k` of jumps of size in `(1/(k+1), 1/k]`.
  set L : ℕ → Set (ℝ≥0 × Ω) := fun k ↦
    {p | jumpProcess X p.1 p.2 ≠ 0 ∧ ⌊‖jumpProcess X p.1 p.2‖⁻¹⌋₊ = k}
  have hm : Measurable[𝓕.progressive] fun p : ℝ≥0 × Ω ↦ jumpProcess X p.1 p.2 :=
    (𝓕.measurable_progressive_iff).2 (isProgressive_jumpProcess hX hc)
  have hL (k : ℕ) : MeasurableSet[𝓕.progressive] (L k) :=
    (hm (measurableSet_singleton 0).compl).inter
      ((measurable_norm.inv.nat_floor.comp hm) (measurableSet_singleton k))
  have hdisj : Pairwise (Disjoint on L) := fun k k' hkk' ↦
    disjoint_left.2 fun _ hp hp' ↦ hkk' (hp.2.symm.trans hp'.2)
  have hfin (k : ℕ) (ω : Ω) (t : ℝ≥0) : {s | (s, ω) ∈ L k ∧ s ≤ t}.Finite := by
    refine (finite_setOf_le_norm_jumpProcess (hc ω) (ε := ((k : ℝ) + 1)⁻¹) (by positivity)
      t).subset ?_
    rintro s ⟨⟨hs0, hsk⟩, hst⟩
    refine ⟨?_, hst⟩
    have h := Nat.lt_floor_add_one ‖jumpProcess X s ω‖⁻¹
    rw [hsk] at h
    exact inv_le_of_inv_le₀ (norm_pos_iff.2 hs0) h.le
  obtain ⟨T, hT, hTd, hTU⟩ := exists_isStoppingTime_iUnion_eq_iUnion_graph P hL hdisj hfin
  refine ⟨T, hT, hTd, ?_⟩
  rw [← hTU]
  ext p
  simp only [L, mem_ofPred_eq, mem_iUnion]
  exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩

/-- The graph of `T_A` is the part of the graph of `T` above `A`. -/
private theorem graph_piecewise_top {T : Ω → WithTop ℝ≥0} {A : Set Ω} [DecidablePred (· ∈ A)] :
    {p : ℝ≥0 × Ω | A.piecewise T (fun _ ↦ ⊤) p.2 = p.1} = {p | T p.2 = p.1} ∩ {p | p.2 ∈ A} := by
  ext p
  by_cases hp : p.2 ∈ A
  · simp [hp]
  · simp only [mem_ofPred_eq, piecewise_eq_of_notMem _ _ _ hp, mem_inter_iff, hp, and_false,
      iff_false]
    exact WithTop.top_ne_coe

/-- **The jumps of a càdlàg process are exhausted by totally inaccessible and accessible
times** (J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, 1979,
Proposition 1.10(b) and the decomposition before it, for the jump set): under the usual
conditions and for a finite measure, there are totally inaccessible times `S n` and accessible
times `U n`, all with pairwise disjoint graphs, whose graphs together are exactly the jump set
`{ΔX ≠ 0}`. `S n` and `U n` are the two parts of the `n`-th time of
`exists_isStoppingTime_jumpProcess_ne_zero`. -/
theorem exists_isTotallyInaccessibleTime_isAccessibleTime_jumpProcess_ne_zero
    [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] (hX : Adapted 𝓕 X)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) :
    ∃ S U : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsTotallyInaccessibleTime 𝓕 P (S n)) ∧
      (∀ n, IsAccessibleTime 𝓕 P (U n)) ∧
      Pairwise (Disjoint on fun n ↦ {p : ℝ≥0 × Ω | S n p.2 = p.1} ∪ {p | U n p.2 = p.1}) ∧
      (∀ n, Disjoint {p : ℝ≥0 × Ω | S n p.2 = p.1} {p | U n p.2 = p.1}) ∧
      {p : ℝ≥0 × Ω | jumpProcess X p.1 p.2 ≠ 0} =
        ⋃ n, ({p : ℝ≥0 × Ω | S n p.2 = p.1} ∪ {p | U n p.2 = p.1}) := by
  classical
  obtain ⟨T, hT, hTd, hTU⟩ := exists_isStoppingTime_jumpProcess_ne_zero P hX hc
  choose A _ _ hi ha using fun n ↦
    (hT n).exists_isTotallyInaccessibleTime_isAccessibleTime (P := P)
  have hunion (n : ℕ) : {p : ℝ≥0 × Ω | (A n).piecewise (T n) (fun _ ↦ ⊤) p.2 = p.1} ∪
      {p | (A n)ᶜ.piecewise (T n) (fun _ ↦ ⊤) p.2 = p.1} = {p | T n p.2 = p.1} := by
    rw [graph_piecewise_top, graph_piecewise_top, ← inter_union_distrib_left]
    exact inter_eq_left.2 fun p _ ↦ em (p.2 ∈ A n)
  refine ⟨fun n ↦ (A n).piecewise (T n) fun _ ↦ ⊤, fun n ↦ (A n)ᶜ.piecewise (T n) fun _ ↦ ⊤,
    hi, ha, fun i j hij ↦ ?_, fun n ↦ ?_, ?_⟩
  · simp only [Function.onFun, hunion]
    exact hTd hij
  · rw [graph_piecewise_top, graph_piecewise_top]
    exact disjoint_left.2 fun p hp hp' ↦ hp'.2 hp.2
  · simp only [hunion]
    exact hTU

/-- **Proposition 1.10(b) for the jumps of a càdlàg process, without disjointness of the
predictable graphs** (J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714,
1979, Proposition 1.10(b)): under the usual conditions and for a finite measure, there are
totally inaccessible times `S n` with pairwise disjoint graphs, contained in the jump set, and
predictable times `R n`, such that the jump set `{ΔX ≠ 0}` lies in the union of all their
graphs. Jacod also makes the graphs of the `R n` pairwise disjoint; that is not proved here. -/
theorem exists_isTotallyInaccessibleTime_isPredictableTime_jumpProcess_ne_zero
    [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] (hX : Adapted 𝓕 X)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) :
    ∃ S R : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsTotallyInaccessibleTime 𝓕 P (S n)) ∧
      (∀ n, IsPredictableTime 𝓕 (R n)) ∧
      Pairwise (Disjoint on fun n ↦ {p : ℝ≥0 × Ω | S n p.2 = p.1}) ∧
      (⋃ n, {p : ℝ≥0 × Ω | S n p.2 = p.1}) ⊆ {p : ℝ≥0 × Ω | jumpProcess X p.1 p.2 ≠ 0} ∧
      {p : ℝ≥0 × Ω | jumpProcess X p.1 p.2 ≠ 0} ⊆
        (⋃ n, {p : ℝ≥0 × Ω | S n p.2 = p.1}) ∪ ⋃ n, {p : ℝ≥0 × Ω | R n p.2 = p.1} := by
  classical
  obtain ⟨T, hT, hTd, hTU⟩ := exists_isStoppingTime_jumpProcess_ne_zero P hX hc
  choose A _ _ hi R hR hcov using fun n ↦
    (hT n).exists_totallyInaccessible_accessible (P := P)
  have hsub (n : ℕ) : {p : ℝ≥0 × Ω | (A n).piecewise (T n) (fun _ ↦ ⊤) p.2 = p.1} ⊆
      {p | T n p.2 = p.1} := by
    rw [graph_piecewise_top]
    exact inter_subset_left
  refine ⟨fun n ↦ (A n).piecewise (T n) fun _ ↦ ⊤, fun j ↦ R j.unpair.1 j.unpair.2, hi,
    fun j ↦ hR _ _, fun i j hij ↦ (hTd hij).mono (hsub i) (hsub j), ?_, ?_⟩
  · rw [hTU]
    exact iUnion_mono hsub
  · intro p hp
    rw [hTU, mem_iUnion] at hp
    obtain ⟨n, hn⟩ := hp
    have hn' : T n p.2 = p.1 := hn
    by_cases hpA : p.2 ∈ A n
    · refine Or.inl (mem_iUnion.2 ⟨n, ?_⟩)
      rw [graph_piecewise_top]
      exact ⟨hn', hpA⟩
    · obtain ⟨k, hk⟩ := hcov n p.2 hpA (hn' ▸ WithTop.coe_ne_top)
      refine Or.inr (mem_iUnion.2 ⟨Nat.pair n k, ?_⟩)
      simp only [mem_ofPred_eq, Nat.unpair_pair]
      rw [hk, hn']

end Jumps

end MeasureTheory
