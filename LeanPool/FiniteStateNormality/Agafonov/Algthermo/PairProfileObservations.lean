/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.BlockFamilyDefs
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AffineNormality
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.ProfileMarginal
public import Mathlib.Order.Filter.Cofinite
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.SortedSlopeGroups
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.List.Nodup

/-!
# Finite empirical profile projections

Finite observations and stationary profile marginals used in Kamae–Weiss, Lemma O.
-/

@[expose] public section



namespace Agafonov.Algthermo
open Filter Topology
open scoped BigOperators

/-- Sliding empirical law in its Finset-filter presentation.
Its defining List.countP ranges over all starts below N, including
words extending past the cutoff. -/
theorem sliding_count_eq_filter {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N n : ℕ) (w : Fin n → C) :
    (List.range N).countP (fun i => decide
      (List.ofFn (fun j : Fin (List.ofFn w).length => x (i + j.val)) = List.ofFn w)) =
    ((Finset.range N).filter fun i => (fun j : Fin n => x (i + j.val)) = w).card := by
  simp only [List.length_ofFn, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp only [List.toFinset_filter, Finset.mem_filter, List.mem_toFinset, List.mem_range,
    Finset.mem_range, decide_eq_true_eq, List.ofFn_inj]
  tauto

/-- Push a finite law through a deterministic observation. -/
noncomputable def samplePushforward {D E : Type*} [Fintype D]
    (p : D → ℝ) (g : D → E) (a : E) : ℝ := by
  classical
  exact ∑ w : D, if g w = a then p w else 0

/-- Express a relative event frequency as the normalized sum of its indicators. -/
theorem event_frequency_eq_sum (P : ℕ → Prop) (N : ℕ) :
    frequency P N =
      (∑ t ∈ Finset.range N, @ite ℝ (P t) (Classical.propDecidable _) 1 0) / (N : ℝ) := by
  classical
  unfold frequency
  rw [← Finset.sum_filter]
  simp

/-- A deterministic observation of a sample has the exact pushforward
frequency (no asymptotic error, including at cutoff zero). -/
theorem observed_frequency_eq_pushforward {D E : Type*} [Fintype D]
    (y : ℕ → D) (g : D → E) (a : E) (N : ℕ) :
    frequency (fun t => g (y t) = a) N =
      samplePushforward (fun w => frequency (fun t => y t = w) N) g a := by
  classical
  unfold samplePushforward
  simp only [event_frequency_eq_sum, div_eq_mul_inv]
  rw [show (∑ w : D, if g w = a then
      (∑ t ∈ Finset.range N, if y t = w then (1 : ℝ) else 0) * (N : ℝ)⁻¹ else 0) =
      (∑ w : D, ∑ t ∈ Finset.range N, if g w = a then (if y t = w then (1 : ℝ) else 0) else 0) *
       (N : ℝ)⁻¹ from ?_]
  · congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_eq_single (y t)]
    · simp
    · intro w _ H
      simp [Ne.symm H]
    · simp
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    by_cases H : g w = a
    · simp only [ite_eq_left H]
    · simp only [ite_eq_right H, Finset.sum_const_zero, zero_mul]

/-- Any fixed observation of one empirical profile converges along that
same profile's cutoffs. No second profile extraction is taken. -/
theorem tendsto_observed_profile {D E : Type*} [Fintype D]
    (y : ℕ → D) (g : D → E) (a : E) (l : Filter ℕ)
    (p : D → ℝ)
    (h : ∀ w, Tendsto (frequency fun t => y t = w) l (𝓝 (p w))) :
    Tendsto (frequency fun t => g (y t) = a) l
      (𝓝 (samplePushforward p g a)) := by
  classical
  have sums (N : ℕ) := observed_frequency_eq_pushforward y g a N
  have E : frequency (fun t => g (y t) = a) =
      (fun N => samplePushforward (fun w => frequency (fun t => y t = w) N) g a) :=
    funext sums
  rw [E]
  unfold samplePushforward
  apply tendsto_finsetSum
  intro w _
  by_cases H : g w = a
  · simpa only [ite_eq_left H] using h w
  · simp only [ite_eq_right H]
    exact tendsto_const_nhds

/-- The sliding empirical mass of a block equals its whole-block
observation frequency exactly. -/
theorem sliding_empirical_eq_frequency {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N n : ℕ) (w : Fin n → C) :
    ((List.range N).countP (fun i => decide
      (List.ofFn (fun j : Fin (List.ofFn w).length => x (i + j.val)) =
        List.ofFn w)) : ℝ) / (N : ℝ) =
    frequency (fun i => (fun j : Fin n => x (i + j.val)) = w) N := by
  rw [sliding_count_eq_filter]
  unfold frequency
  congr 2
  congr 1
  ext i
  simp only [Finset.mem_filter]

/-- Apply any observation to a block of one paired sample.
The convergence premise is the coordinate field of its stationary
`IsLimitProfile`, and all projected laws use the same filter. -/
theorem tendsto_paired_block_observation {A B E : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (u : ℕ → A) (z : ℕ → B) (n : ℕ) (l : Filter ℕ)
    (μ : (Fin n → A × B) → ℝ)
    (profile : ∀ w : Fin n → A × B,
      Tendsto (fun N =>
        ((List.range N).countP (fun i => decide
          (List.ofFn (fun j : Fin (List.ofFn w).length =>
             (u (i + j.val), z (i + j.val))) = List.ofFn w)) : ℝ) / (N : ℝ))
        l (𝓝 (μ w)))
    (g : (Fin n → A × B) → E) (a : E) :
    Tendsto (frequency fun t =>
      g (fun j : Fin n => (u (t + j.val), z (t + j.val))) = a)
      l (𝓝 (samplePushforward μ g a)) := by
  apply tendsto_observed_profile
  intro w
  have E (N : ℕ) := sliding_empirical_eq_frequency (fun t => (u t, z t)) N n w
  have H : (fun N =>
        ((List.range N).countP (fun i => decide
          (List.ofFn (fun j : Fin (List.ofFn w).length =>
             (u (i + j.val), z (i + j.val))) = List.ofFn w)) : ℝ) / (N : ℝ)) =
      frequency (fun t => (fun j : Fin n =>
        (u (t + j.val), z (t + j.val))) = w) := funext E
  rw [← H]
  exact profile w

/-- A merged coordinate has a fixed representative in the unmerged
window; observing those representatives gives the exact merged sample. -/
theorem merged_window_sample_eq {A C : Type*} {n : ℕ}
    (u : ℕ → A → C) {J : Type*} (representative : J → Fin n × A)
    (merged : ℕ → J → C)
    (same : ∀ t j, merged t j =
      u (t + (representative j).1.val) (representative j).2)
    {B : Type*} (z : ℕ → B) (t : ℕ) :
    (fun j => ((fun i : Fin n => (u (t + i.val), z (t + i.val)))
      (representative j).1).1 (representative j).2) = merged t :=
  funext fun j => (same t j).symm

/-- Two deterministic views of one paired profile have their correct
marginals on the profile's cutoff filter. If the first view is known
to converge on a larger filter, that identifies its marginal exactly. -/
theorem paired_profile_view_marginals {D A B : Type*} [Fintype D]
    (y : ℕ → D) (gx : D → A) (gz : D → B)
    (x : ℕ → A) (z : ℕ → B)
    (samex : ∀ t, gx (y t) = x t) (samez : ∀ t, gz (y t) = z t)
    {l : Filter ℕ} [l.NeBot] (sub : l ≤ atTop) (μ : D → ℝ)
    (profile : ∀ w, Tendsto (frequency fun t => y t = w) l (𝓝 (μ w)))
    (known : A → ℝ)
    (uniform : ∀ a, Tendsto (frequency fun t => x t = a) atTop (𝓝 (known a))) :
    (∀ a, samplePushforward μ gx a = known a) ∧
      ∀ b, Tendsto (frequency fun t => z t = b) l
        (𝓝 (samplePushforward μ gz b)) := by
  constructor
  · intro a
    have H := tendsto_observed_profile y gx a l μ profile
    simp only [samex] at H
    exact tendsto_nhds_unique H ((uniform a).mono_left sub)
  · intro b
    have H := tendsto_observed_profile y gz b l μ profile
    simpa only [samez] using H

/-- Shifting time inside a clipped affine address is exactly the same
as shifting its integer offset beforehand, even at negative starts. -/
theorem shifted_affine_address_eq (s t j : ℕ) (c : ℤ) :
    ((s : ℤ) * (t : ℤ) + (c + (s : ℤ) * (j : ℤ))).toNat =
      ((s : ℤ) * ((t + j : ℕ) : ℤ) + c).toNat := by
  rw [Nat.cast_add, mul_add]
  congr 1
  ac_rfl

/-- A mask profile extracted by refining the cutoff set of one paired
profile certifies the same projected law, not a potentially different limit. -/
theorem profile_limit_eq_on_refinement {C : Type*}
    (v : ℕ → C → ℝ) {S T : Set ℕ} (sub : T ⊆ S) (infT : T.Infinite)
    (p q : C → ℝ)
    (hp : ∀ w, Tendsto (fun N => v N w) (atTop ⊓ Filter.principal S) (𝓝 (p w)))
    (hq : ∀ w, Tendsto (fun N => v N w) (atTop ⊓ Filter.principal T) (𝓝 (q w))) :
    p = q := by
  let : (atTop ⊓ Filter.principal T).NeBot :=
    Nat.cofinite_eq_atTop ▸ infT.cofinite_inf_principal_neBot
  funext w
  exact tendsto_nhds_unique
    ((hp w).mono_left (inf_le_inf le_rfl (Filter.principal_mono.mpr sub))) (hq w)

/-- Any projected single-site law in a stationary block equals that
projection of the one-letter law. In particular, the original queried
affine tuple together with its matched mask has one law for all sites. -/
theorem stationary_sample_projection {C E : Type*} [Fintype C]
    (law : (n : ℕ) → (Fin n → C) → ℝ)
    (right : ∀ n (w : Fin n → C), (∑ c : C, law (n + 1) (Fin.snoc w c)) = law n w)
    (left : ∀ n (w : Fin n → C), (∑ c : C, law (n + 1) (Fin.cons c w)) = law n w)
    (g : C → E) (a : E) (n : ℕ) (i : Fin (n + 1)) :
    samplePushforward (law (n + 1)) (fun w => g (w i)) a =
      samplePushforward (fun c => law 1 (fun _ => c)) g a := by
  classical
  unfold samplePushforward
  simpa only [ite_mul, one_mul, zero_mul] using
    (stationary_letter_expectation law right left (fun c => if g c = a then 1 else 0) n i)

/-- The pushed block-mask law equals the pinned second marginal's sum. -/
theorem samplePushforward_block_snd {A B : Type*} [Fintype A] [Fintype B]
    (n : ℕ) (p : (Fin n → A × B) → ℝ) (v : Fin n → B) :
    samplePushforward p (fun w i => (w i).2) v =
      ∑ u : Fin n → A, p (fun i => (u i, v i)) := by
  classical
  let e : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) :=
    ⟨fun uv i => (uv.1 i, uv.2 i), fun w => (fun i => (w i).1, fun i => (w i).2),
      fun _ => rfl, fun _ => rfl⟩
  unfold samplePushforward
  rw [← e.sum_comp]
  simp only [e, Equiv.coe_fn_mk]
  rw [Fintype.sum_prod_type]
  simp

/-- Equality on the actual sampled words suffices for equality of two
projected limit laws. No equality is required on inconsistent words
outside the observed support. -/
theorem samplePushforward_eq_of_sample_eq {D E : Type*} [Fintype D]
    (y : ℕ → D) (g g' : D → E)
    (agree : ∀ t, g (y t) = g' (y t))
    (l : Filter ℕ) [l.NeBot] (μ : D → ℝ)
    (profile : ∀ w, Tendsto (frequency fun t => y t = w) l (𝓝 (μ w))) :
    samplePushforward μ g = samplePushforward μ g' := by
  funext a
  have H := tendsto_observed_profile y g a l μ profile
  have K := tendsto_observed_profile y g' a l μ profile
  simp only [agree] at H
  exact tendsto_nhds_unique H K

end Agafonov.Algthermo
