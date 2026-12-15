/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Sequences

/-!
# A closed copy of the Baire space in a nowhere locally compact closed set

Let `X` be a complete metric space and `K ⊆ X` a nonempty closed set which is nowhere locally
compact: `K ∩ closedBall x r` is not compact for every `x ∈ K` and `r > 0`. Then there is a
closed embedding of the Baire space `ℕ → ℕ` (product topology) into `X`
(`TopologyByExample.Morita.HurewiczScheme.exists_isClosedEmbedding`).

The proof is a Cantor scheme. Since `K ∩ closedBall x r` is complete but not compact, it is not
totally bounded, so it contains an infinite `ε`-separated sequence (`exists_separated_seq`). A
single `choose` fixes, for every centre `x` and radius `r`, such a sequence `p x r` and its
separation constant `ε x r`. A node is a pair (centre, radius); its `i`-th child has centre
`p c (r / 2) i` and radius `min (ε c (r / 2) / 4) (r / 2)`. Along `f : ℕ → ℕ` the nodes are
nested closed balls of radii at most `2⁻ⁿ`, and the embedding sends `f` to the limit of their
centres. Distinct children have closed balls at distance at least `ε / 2`, which gives
injectivity and, together with completeness, that the map is closed. This is our own
reconstruction of the standard argument.

No source for this argument was read; the theorem is in the spirit of Hurewicz's classical
theorem that a Polish space which is not `σ`-compact contains a closed copy of the irrationals.
This file is part of the infrastructure for Morita's implication M(b) ⇒ M(c)
(`TopologyByExample.OpenProblems.Solutions.Morita.BImpliesC`), which yields M(c) (catalogue
problem TBE-OP-0066) from the proof of M(b) in
`TopologyByExample.OpenProblems.Solutions.Morita.ConjecturesBC`. Not claimed as new.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Filter Topology Metric

namespace TopologyByExample.Morita.HurewiczScheme

variable {X : Type*} [MetricSpace X] {K : Set X}

/-- A complete, nowhere locally compact closed set contains, inside each closed ball around one
of its points, an infinite separated sequence. -/
theorem exists_separated_seq [CompleteSpace X] (hK : IsClosed K)
    (hnc : ∀ x ∈ K, ∀ r > 0, ¬ IsCompact (K ∩ closedBall x r)) {x : X} (hx : x ∈ K) {r : ℝ}
    (hr : 0 < r) : ∃ ε > 0, ∃ p : ℕ → X, (∀ i, p i ∈ K ∧ dist (p i) x ≤ r) ∧
      Pairwise fun i j => ε ≤ dist (p i) (p j) := by
  have hcpl : IsComplete (K ∩ closedBall x r) := (hK.inter isClosed_closedBall).isComplete
  have htb : ¬ TotallyBounded (K ∩ closedBall x r) := fun h =>
    hnc x hx r hr (isCompact_iff_totallyBounded_isComplete.2 ⟨h, hcpl⟩)
  rw [Metric.totallyBounded_iff] at htb
  push Not at htb
  obtain ⟨ε, hε, hnot⟩ := htb
  obtain ⟨p, hp, hsep⟩ := exists_seq_of_forall_finset_exists (fun y => y ∈ K ∩ closedBall x r)
    (fun a b => ε ≤ dist a b) fun s _ => by
      obtain ⟨y, hy, hys⟩ := not_subset.1 (hnot s s.finite_toSet)
      refine ⟨y, hy, fun a ha => ?_⟩
      simp only [mem_iUnion, mem_ball, Finset.mem_coe, exists_prop, not_exists, not_and,
        not_lt] at hys
      rw [dist_comm]
      exact hys a ha
  refine ⟨ε, hε, p, fun i => ⟨(hp i).1, (hp i).2⟩, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact hsep i j h
  · rw [dist_comm]
    exact hsep j i h

variable (K) in
/-- The data of the scheme: for every centre `x ∈ K` and radius `r > 0`, a sequence of points
of `K ∩ closedBall x r` which is `ε x r`-separated. -/
def Spec (ε : X → ℝ → ℝ) (p : X → ℝ → ℕ → X) : Prop :=
  ∀ x r, x ∈ K → 0 < r → 0 < ε x r ∧ (∀ i, p x r i ∈ K ∧ dist (p x r i) x ≤ r) ∧
    Pairwise fun i j => ε x r ≤ dist (p x r i) (p x r j)

/-- Scheme data exist for a complete, nowhere locally compact closed set. -/
theorem exists_spec [CompleteSpace X] (hK : IsClosed K)
    (hnc : ∀ x ∈ K, ∀ r > 0, ¬ IsCompact (K ∩ closedBall x r)) :
    ∃ ε p, Spec K ε p := by
  have : ∀ (x : X) (r : ℝ), ∃ ε : ℝ, ∃ q : ℕ → X, x ∈ K → 0 < r → 0 < ε ∧
      (∀ i, q i ∈ K ∧ dist (q i) x ≤ r) ∧ Pairwise fun i j => ε ≤ dist (q i) (q j) := by
    intro x r
    by_cases h : x ∈ K ∧ 0 < r
    · obtain ⟨ε, hε, q, hq, hs⟩ := exists_separated_seq hK hnc h.1 h.2
      exact ⟨ε, q, fun _ _ => ⟨hε, hq, hs⟩⟩
    · exact ⟨0, fun _ => x, fun hx hr => absurd ⟨hx, hr⟩ h⟩
  choose ε p hp using this
  exact ⟨ε, p, hp⟩

variable (ε : X → ℝ → ℝ) (p : X → ℝ → ℕ → X)

/-- The `i`-th child of the node `c = (centre, radius)`. -/
noncomputable def step (c : X × ℝ) (i : ℕ) : X × ℝ :=
  (p c.1 (c.2 / 2) i, min (ε c.1 (c.2 / 2) / 4) (c.2 / 2))

/-- The nodes along the branch `f`. -/
noncomputable def orbit (x₀ : X) (f : ℕ → ℕ) : ℕ → X × ℝ
  | 0 => (x₀, 1)
  | n + 1 => step ε p (orbit x₀ f n) (f n)

/-- The map from the Baire space: the limit of the centres along the branch. -/
noncomputable def emb (x₀ : X) (f : ℕ → ℕ) : X :=
  haveI : Nonempty X := ⟨x₀⟩
  limUnder atTop fun n => (orbit ε p x₀ f n).1

variable {ε p}

section Step

variable (hp : Spec K ε p) {c : X × ℝ} (hc : c.1 ∈ K) (hr : 0 < c.2)
include hp hc hr

/-- A child of a valid node is valid, with at most half the radius. -/
theorem step_valid (i : ℕ) :
    (step ε p c i).1 ∈ K ∧ 0 < (step ε p c i).2 ∧ (step ε p c i).2 ≤ c.2 / 2 := by
  obtain ⟨hε, hq, -⟩ := hp c.1 (c.2 / 2) hc (half_pos hr)
  exact ⟨(hq i).1, lt_min (by positivity) (half_pos hr), min_le_right _ _⟩

/-- The centre of a child lies within half the radius of the parent centre. -/
theorem dist_step_le (i : ℕ) : dist (step ε p c i).1 c.1 ≤ c.2 / 2 :=
  ((hp c.1 (c.2 / 2) hc (half_pos hr)).2.1 i).2

/-- A child's closed ball lies in its parent's closed ball. -/
theorem closedBall_step_subset (i : ℕ) :
    closedBall (step ε p c i).1 (step ε p c i).2 ⊆ closedBall c.1 c.2 :=
  closedBall_subset_closedBall' (by
    linarith [(step_valid hp hc hr i).2.2, dist_step_le hp hc hr i])

/-- Points of the closed balls of two distinct children are at distance at least `ε / 2`. -/
theorem le_dist_of_mem_step {i j : ℕ} (hij : i ≠ j) {z w : X}
    (hz : z ∈ closedBall (step ε p c i).1 (step ε p c i).2)
    (hw : w ∈ closedBall (step ε p c j).1 (step ε p c j).2) :
    ε c.1 (c.2 / 2) / 2 ≤ dist z w := by
  have hs := (hp c.1 (c.2 / 2) hc (half_pos hr)).2.2 hij
  have hz' : dist z (step ε p c i).1 ≤ ε c.1 (c.2 / 2) / 4 :=
    (mem_closedBall.1 hz).trans (min_le_left _ _)
  have hw' : dist w (step ε p c j).1 ≤ ε c.1 (c.2 / 2) / 4 :=
    (mem_closedBall.1 hw).trans (min_le_left _ _)
  have := dist_triangle4 (step ε p c i).1 z w (step ε p c j).1
  simp only [step] at hs hz' hw' this
  rw [dist_comm] at hz'
  linarith

end Step

variable {x₀ : X}

/-- Along any branch the nodes are valid, with the `n`-th radius at most `2⁻ⁿ`. -/
theorem orbit_valid (hp : Spec K ε p) (hx₀ : x₀ ∈ K) (f : ℕ → ℕ) (n : ℕ) :
    (orbit ε p x₀ f n).1 ∈ K ∧ 0 < (orbit ε p x₀ f n).2 ∧ (orbit ε p x₀ f n).2 ≤ (1 / 2) ^ n := by
  induction n with
  | zero => exact ⟨hx₀, one_pos, by simp [orbit]⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := step_valid hp ih.1 ih.2.1 (f n)
    refine ⟨h1, h2, h3.trans ?_⟩
    rw [pow_succ]
    linarith [ih.2.2]

/-- Along any branch the closed balls are nested. -/
theorem orbit_subset (hp : Spec K ε p) (hx₀ : x₀ ∈ K) (f : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) :
    closedBall (orbit ε p x₀ f m).1 (orbit ε p x₀ f m).2 ⊆
      closedBall (orbit ε p x₀ f n).1 (orbit ε p x₀ f n).2 := by
  induction m, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m _ ih =>
    exact (closedBall_step_subset hp (orbit_valid hp hx₀ f m).1 (orbit_valid hp hx₀ f m).2.1
      (f m)).trans ih

omit [MetricSpace X] in
/-- The `n`-th node of a branch depends only on its first `n` entries. -/
theorem orbit_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    orbit ε p x₀ f n = orbit ε p x₀ g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [orbit]
    rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

/-- Along any branch the centres form a Cauchy sequence. -/
theorem cauchySeq_orbit (hp : Spec K ε p) (hx₀ : x₀ ∈ K) (f : ℕ → ℕ) :
    CauchySeq fun n => (orbit ε p x₀ f n).1 := by
  refine cauchySeq_of_le_geometric_two (C := 1) fun n => ?_
  have h := orbit_valid hp hx₀ f n
  have h2 := dist_step_le hp h.1 h.2.1 (f n)
  rw [dist_comm]
  change dist (step ε p (orbit ε p x₀ f n) (f n)).1 _ ≤ _
  have : (1 / 2 : ℝ) ^ n / 2 = 1 / 2 / 2 ^ n := by rw [div_pow, one_pow]; ring
  linarith [h.2.2]

/-- Along any branch the centres converge to the image of the branch. -/
theorem tendsto_emb [CompleteSpace X] (hp : Spec K ε p) (hx₀ : x₀ ∈ K) (f : ℕ → ℕ) :
    Tendsto (fun n => (orbit ε p x₀ f n).1) atTop (𝓝 (emb ε p x₀ f)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_orbit hp hx₀ f))

/-- The image of a branch lies in each closed ball along it. -/
theorem emb_mem [CompleteSpace X] (hp : Spec K ε p) (hx₀ : x₀ ∈ K) (f : ℕ → ℕ) (n : ℕ) :
    emb ε p x₀ f ∈ closedBall (orbit ε p x₀ f n).1 (orbit ε p x₀ f n).2 :=
  isClosed_closedBall.mem_of_tendsto (tendsto_emb hp hx₀ f) (eventually_atTop.2 ⟨n, fun _ hm =>
    orbit_subset hp hx₀ f hm (mem_closedBall_self (orbit_valid hp hx₀ f _).2.1.le)⟩)

/-- The images of two branches first differing at `n` are at distance at least `ε / 2` for the
scheme constant at the `n`-th node. -/
theorem le_dist_emb [CompleteSpace X] (hp : Spec K ε p) (hx₀ : x₀ ∈ K) {f g : ℕ → ℕ} {n : ℕ}
    (h : ∀ i < n, f i = g i) (hn : f n ≠ g n) :
    ε (orbit ε p x₀ f n).1 ((orbit ε p x₀ f n).2 / 2) / 2 ≤ dist (emb ε p x₀ f) (emb ε p x₀ g) := by
  have hv := orbit_valid hp hx₀ f n
  have hf := emb_mem hp hx₀ f (n + 1)
  have hg := emb_mem hp hx₀ g (n + 1)
  simp only [orbit] at hf hg
  rw [← orbit_congr h] at hg
  exact le_dist_of_mem_step hp hv.1 hv.2.1 hn hf hg

/-- The map from the Baire space is injective. -/
theorem injective_emb [CompleteSpace X] (hp : Spec K ε p) (hx₀ : x₀ ∈ K) :
    Function.Injective (emb ε p x₀) := by
  intro f g hfg
  by_contra hne
  have hex : ∃ n, f n ≠ g n := by
    by_contra h
    push Not at h
    exact hne (funext h)
  classical
  have h := le_dist_emb hp hx₀ (n := Nat.find hex) (fun i hi => by
    by_contra h'
    exact Nat.find_min hex hi h') (Nat.find_spec hex)
  have hv := orbit_valid hp hx₀ f (Nat.find hex)
  have hε := (hp _ _ hv.1 (half_pos hv.2.1)).1
  rw [hfg, dist_self] at h
  linarith

/-- The map from the Baire space is continuous. -/
theorem continuous_emb [CompleteSpace X] (hp : Spec K ε p) (hx₀ : x₀ ∈ K) :
    Continuous (emb ε p x₀) := by
  refine continuous_iff_continuousAt.2 fun f => Metric.tendsto_nhds.2 fun δ hδ => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1 / 2 : ℝ) < 1)
  have hev : ∀ᶠ g in 𝓝 f, ∀ i ∈ Finset.range n, g i = f i := by
    rw [eventually_all_finset]
    intro i _
    have h1 : ∀ᶠ k in 𝓝 (f i), k = f i := by simp [nhds_discrete]
    exact ((continuous_apply i).tendsto f).eventually h1
  filter_upwards [hev] with g hg
  have hcong : orbit ε p x₀ g n = orbit ε p x₀ f n :=
    orbit_congr fun i hi => hg i (Finset.mem_range.2 hi)
  have h1 := emb_mem hp hx₀ g n
  have h2 := emb_mem hp hx₀ f n
  rw [hcong, mem_closedBall] at h1
  rw [mem_closedBall] at h2
  have := dist_triangle_right (emb ε p x₀ g) (emb ε p x₀ f) (orbit ε p x₀ f n).1
  linarith [(orbit_valid hp hx₀ f n).2.2]

/-- If the images of a sequence converge, then the sequence converges in the Baire space. -/
theorem exists_tendsto_of_tendsto_emb [CompleteSpace X] (hp : Spec K ε p) (hx₀ : x₀ ∈ K)
    {fs : ℕ → ℕ → ℕ} {z : X} (hz : Tendsto (fun k => emb ε p x₀ (fs k)) atTop (𝓝 z)) :
    ∃ f, Tendsto fs atTop (𝓝 f) := by
  have key : ∀ n, ∃ N, ∀ k ≥ N, ∀ i < n, fs k i = fs N i := by
    intro n
    induction n with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨N, hN⟩ := ih
      have hv := orbit_valid hp hx₀ (fs N) n
      have hε := (hp _ _ hv.1 (half_pos hv.2.1)).1
      obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.1 hz _ (div_pos hε (by norm_num : (0 : ℝ) < 4))
      set M := max N N'
      have hagree : ∀ k ≥ M, ∀ i < n, fs k i = fs M i := fun k hk i hi => by
        rw [hN k ((le_max_left _ _).trans hk) i hi, hN M (le_max_left _ _) i hi]
      refine ⟨M, fun k hk i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hagree k hk i hi
      · by_contra hne
        have hsep := le_dist_emb hp hx₀ (hagree k hk) hne
        have hcong : orbit ε p x₀ (fs k) i = orbit ε p x₀ (fs N) i :=
          orbit_congr fun j hj => hN k ((le_max_left _ _).trans hk) j hj
        rw [hcong] at hsep
        have h1 := hN' k ((le_max_right _ _).trans hk)
        have h2 := hN' M (le_max_right _ _)
        have := dist_triangle_right (emb ε p x₀ (fs k)) (emb ε p x₀ (fs M)) z
        linarith
  choose N hN using key
  refine ⟨fun i => fs (N (i + 1)) i, tendsto_pi_nhds.2 fun i => ?_⟩
  rw [nhds_discrete, tendsto_pure]
  exact eventually_atTop.2 ⟨N (i + 1), fun k hk => hN (i + 1) k hk i (Nat.lt_succ_self i)⟩

/-- The map from the Baire space is closed. -/
theorem isClosedMap_emb [CompleteSpace X] (hp : Spec K ε p) (hx₀ : x₀ ∈ K) :
    IsClosedMap (emb ε p x₀) := by
  intro C hC
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨x, hxC, hxz⟩ := mem_closure_iff_seq_limit.1 hz
  choose fs hfsC hfs using hxC
  have hz' : Tendsto (fun k => emb ε p x₀ (fs k)) atTop (𝓝 z) := by
    simpa only [hfs] using hxz
  obtain ⟨f, hf⟩ := exists_tendsto_of_tendsto_emb hp hx₀ hz'
  refine ⟨f, hC.mem_of_tendsto hf (Eventually.of_forall hfsC), ?_⟩
  exact tendsto_nhds_unique (((continuous_emb hp hx₀).tendsto f).comp hf) hz'

/-- A nonempty closed nowhere locally compact subset of a complete metric space contains a
closed copy of the Baire space. -/
theorem exists_isClosedEmbedding [CompleteSpace X] (hK : IsClosed K)
    (hnc : ∀ x ∈ K, ∀ r > 0, ¬ IsCompact (K ∩ closedBall x r)) (hx₀ : x₀ ∈ K) :
    ∃ e : (ℕ → ℕ) → X, IsClosedEmbedding e := by
  obtain ⟨ε, p, hp⟩ := exists_spec hK hnc
  exact ⟨emb ε p x₀, .of_continuous_injective_isClosedMap (continuous_emb hp hx₀)
    (injective_emb hp hx₀) (isClosedMap_emb hp hx₀)⟩

end TopologyByExample.Morita.HurewiczScheme
