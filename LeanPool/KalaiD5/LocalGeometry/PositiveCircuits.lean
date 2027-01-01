/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Positive circuits

A positive circuit of a finite family `γ : ι → V` is the support of a nonzero nonnegative
dependency (`IsPosCircuit`). A minimal positive circuit is mathlib's `Minimal (IsPosCircuit γ) S`;
there is no separate definition.

Every label of a positively spanning family lies in a
minimal positive circuit (`exists_minimal_isPosCircuit_mem`), minimal positive circuits of a
subfamily are minimal for the whole family (`minimal_isPosCircuit_image_val`), and positively
proportional labels are unmatched and lie in no common minimal circuit
(`not_minimal_isPosCircuit_pair_of_eq_smul`, `notMem_of_minimal_isPosCircuit_of_eq_smul`,
`eq_of_eq_smul_of_pos`). The families need not consist of nonzero vectors except where stated:
the pointwise forms `not_isPosCircuit_singleton_of_ne_zero`, `minimal_isPosCircuit_pair_of_ne_zero`
and `minimal_isPosCircuit_pair_of_eq_smul` ask only for the labels involved to be nonzero
(the polygon zero sets lemma (b)).
-/

@[expose] public section

namespace KalaiD5

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]

/-- Part (g): `S` is a positive circuit of `γ`, the support `{i | μ i ≠ 0}` of a
positive dependency `μ ≥ 0`, `μ ≠ 0`, `∑ i, μ i • γ i = 0`. Nonzeroness of `μ` is stated as
nonemptiness of its support `S`. -/
def IsPosCircuit (γ : ι → V) (S : Set ι) : Prop :=
  ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ {i | μ i ≠ 0} = S ∧ S.Nonempty ∧ ∑ i, μ i • γ i = 0

/-- A positive circuit is nonempty. -/
theorem IsPosCircuit.nonempty {γ : ι → V} {S : Set ι} (h : IsPosCircuit γ S) : S.Nonempty := by
  obtain ⟨_, _, _, hS, _⟩ := h
  exact hS

/-- A positive combination of the form `μ • γ` is unchanged when the sum is restricted to a set
containing the support of `μ`. -/
private theorem sum_eq_sum_subtype {γ : ι → V} {s : Set ι} [Fintype s] {μ : ι → ℝ}
    (hμ : ∀ j, j ∉ s → μ j = 0) : ∑ j, μ j • γ j = ∑ j : s, μ j • γ j := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ s)))]
  · exact Finset.sum_subtype _ (by simp) _
  · intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hμ j hj, zero_smul]

/-- A positive circuit of the subfamily indexed by `s` is a positive circuit of the whole family,
after extension by zero. -/
theorem IsPosCircuit.image_val {γ : ι → V} {s : Set ι} [Fintype s] {S : Set s}
    (h : IsPosCircuit (fun i : s ↦ γ i) S) : IsPosCircuit γ (Subtype.val '' S) := by
  classical
  obtain ⟨μ, hμ0, hμS, hne, hsum⟩ := h
  let ν : ι → ℝ := fun j => if hj : j ∈ s then μ ⟨j, hj⟩ else 0
  have hν : ∀ j : s, ν j = μ j := fun j => by simp [ν]
  refine ⟨ν, fun j => ?_, ?_, hne.image _, ?_⟩
  · by_cases hj : j ∈ s <;> simp [ν, hj, hμ0]
  · ext j
    change ν j ≠ 0 ↔ j ∈ Subtype.val '' S
    rw [Set.mem_image]
    by_cases hj : j ∈ s
    · constructor
      · intro hne'
        refine ⟨⟨j, hj⟩, ?_, rfl⟩
        rw [← hμS]
        simpa [ν, hj] using hne'
      · rintro ⟨x, hx, rfl⟩
        rw [hν]
        rw [← hμS] at hx
        exact hx
    · have : ν j = 0 := by simp [ν, hj]
      simp only [this, ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
      rintro x - rfl
      exact hj x.property
  · rw [sum_eq_sum_subtype (s := s) (fun j hj => by simp [ν, hj])]
    have : ∀ j : s, ν j • γ j = μ j • γ j := fun j => by rw [hν]
    simp only [this]
    exact hsum

/-- A positive circuit of the whole family contained in `s` is a positive circuit of the subfamily
indexed by `s`. -/
theorem IsPosCircuit.preimage_val {γ : ι → V} {s : Set ι} [Fintype s] {T : Set ι}
    (h : IsPosCircuit γ T) (hT : T ⊆ s) : IsPosCircuit (fun i : s ↦ γ i) (Subtype.val ⁻¹' T) := by
  classical
  obtain ⟨μ, hμ0, hμT, hne, hsum⟩ := h
  have hzero : ∀ j, j ∉ s → μ j = 0 := fun j hj => by
    by_contra h
    exact hj (hT (by rw [← hμT]; exact h))
  refine ⟨fun j => μ j, fun j => hμ0 j, ?_, ?_, ?_⟩
  · ext j
    rw [← hμT]; rfl
  · obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hT hx⟩, hx⟩
  · rw [← sum_eq_sum_subtype hzero]
    exact hsum

/-- Second part: a minimal positive circuit of the subfamily indexed by `s`
is a minimal positive circuit of the whole family. -/
theorem minimal_isPosCircuit_image_val {γ : ι → V} {s : Set ι} [Fintype s] {S : Set s}
    (h : Minimal (IsPosCircuit (fun i : s ↦ γ i)) S) :
    Minimal (IsPosCircuit γ) (Subtype.val '' S) := by
  refine ⟨h.1.image_val, fun T hT hTS => ?_⟩
  have hTs : T ⊆ s := fun x hx => by
    obtain ⟨y, -, rfl⟩ := hTS hx
    exact y.property
  have hsub : Subtype.val ⁻¹' T ⊆ S := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hTS hy
    rwa [← Subtype.ext hzy]
  have heq := h.eq_of_le (hT.preimage_val hTs) hsub
  rintro x ⟨y, hy, rfl⟩
  rw [← heq] at hy
  exact hy

/-- First part: if the `γ i` positively span `V`, every label lies in a
minimal positive circuit. Among the nonnegative dependencies with coefficient `1` at `i`, one of
smallest support has a minimal support; no nonzero hypothesis on `γ` is needed. -/
theorem exists_minimal_isPosCircuit_mem {γ : ι → V}
    (hspan : ∀ x : V, ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • γ i) (i : ι) :
    ∃ S, Minimal (IsPosCircuit γ) S ∧ i ∈ S := by
  classical
  let A : Set (ι → ℝ) := {μ | (∀ j, 0 ≤ μ j) ∧ μ i = 1 ∧ ∑ j, μ j • γ j = 0}
  let supp : (ι → ℝ) → Finset ι := fun μ => Finset.univ.filter fun j => μ j ≠ 0
  have hsupp : ∀ μ j, j ∈ supp μ ↔ μ j ≠ 0 := fun μ j => by simp [supp]
  have hA : A.Nonempty := by
    obtain ⟨c, hc, hx⟩ := hspan (-γ i)
    have h1 : 0 < 1 + c i := by linarith [hc i]
    refine ⟨(1 + c i)⁻¹ • (c + Pi.single i 1), fun j => ?_, ?_, ?_⟩
    · have : 0 ≤ (c + Pi.single i 1 : ι → ℝ) j :=
        add_nonneg (hc j) (by rw [Pi.single_apply]; split_ifs <;> norm_num)
      exact mul_nonneg (inv_nonneg.2 h1.le) this
    · simp only [Pi.smul_apply, Pi.add_apply, Pi.single_eq_same, smul_eq_mul]
      rw [add_comm (c i) 1]
      exact inv_mul_cancel₀ h1.ne'
    · have e1 : ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j • γ j = γ i := by
        simp [Pi.single_apply, ite_smul]
      have e2 : ∀ j, ((1 + c i)⁻¹ • (c + Pi.single i 1 : ι → ℝ)) j • γ j =
          (1 + c i)⁻¹ • (c j • γ j + (Pi.single i 1 : ι → ℝ) j • γ j) := fun j => by
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_smul, add_smul]
      simp only [e2, ← Finset.smul_sum, Finset.sum_add_distrib, e1]
      rw [← hx, neg_add_cancel, smul_zero]
  obtain ⟨μ, hμA, hmin⟩ :=
    (InvImage.wf (fun μ : ι → ℝ => (supp μ).card) wellFounded_lt).has_min A hA
  obtain ⟨hμ0, hμi, hμsum⟩ := hμA
  have hiS : i ∈ {j | μ j ≠ 0} := by simp [hμi]
  refine ⟨{j | μ j ≠ 0}, ⟨⟨μ, hμ0, rfl, ⟨i, hiS⟩, hμsum⟩, fun T hT hTS => ?_⟩, hiS⟩
  obtain ⟨μ', hμ'0, hμ'T, hne, hμ'sum⟩ := hT
  have hTmem : ∀ j, j ∈ T ↔ μ' j ≠ 0 := fun j => by rw [← hμ'T]; rfl
  by_cases hiT : i ∈ T
  · have hpos : 0 < μ' i := lt_of_le_of_ne (hμ'0 i) ((hTmem i).1 hiT).symm
    let ν : ι → ℝ := (μ' i)⁻¹ • μ'
    have hνmem : ν ∈ A := by
      refine ⟨fun j => mul_nonneg (inv_nonneg.2 hpos.le) (hμ'0 j), ?_, ?_⟩
      · simp [ν, hpos.ne']
      · simp only [ν, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hμ'sum, smul_zero]
    have hsub : supp ν ⊆ supp μ := fun j hj => by
      rw [hsupp] at hj ⊢
      exact hTS ((hTmem j).2 (by simpa [ν, hpos.ne'] using hj))
    have hle : (supp μ).card ≤ (supp ν).card := not_lt.1 (hmin ν hνmem)
    have heq := Finset.eq_of_subset_of_card_le hsub hle
    intro j hj
    have : j ∈ supp ν := heq ▸ (hsupp μ j).2 hj
    rw [hTmem]
    simpa [hsupp, ν, hpos.ne'] using this
  · exfalso
    have hμ'i : μ' i = 0 := by
      by_contra h
      exact hiT ((hTmem i).2 h)
    have hμS : ∀ j, μ' j ≠ 0 → μ j ≠ 0 := fun j hj => hTS ((hTmem j).2 hj)
    obtain ⟨j₁, hj₁⟩ := hne
    obtain ⟨j0, hj0, hjmin⟩ := Finset.exists_min_image (supp μ') (fun j => μ j / μ' j)
      ⟨j₁, (hsupp _ _).2 ((hTmem _).1 hj₁)⟩
    rw [hsupp] at hj0
    have hμ'pos : ∀ j, μ' j ≠ 0 → 0 < μ' j := fun j hj => lt_of_le_of_ne (hμ'0 j) hj.symm
    have hμpos : ∀ j, μ j ≠ 0 → 0 < μ j := fun j hj => lt_of_le_of_ne (hμ0 j) hj.symm
    have hθ : 0 < μ j0 / μ' j0 := div_pos (hμpos j0 (hμS j0 hj0)) (hμ'pos j0 hj0)
    have key : ∀ j, μ j0 / μ' j0 * μ' j ≤ μ j := fun j => by
      by_cases hj : μ' j = 0
      · simp [hj, hμ0 j]
      · rw [← le_div_iff₀ (hμ'pos j hj)]
        exact hjmin j ((hsupp _ _).2 hj)
    let ν : ι → ℝ := μ - (μ j0 / μ' j0) • μ'
    have hνA : ν ∈ A := by
      refine ⟨fun j => sub_nonneg.2 (key j), ?_, ?_⟩
      · simp [ν, hμi, hμ'i]
      · simp only [ν, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
          Finset.sum_sub_distrib, ← Finset.smul_sum, hμsum, hμ'sum, smul_zero, sub_zero]
    have hsub : supp ν ⊆ supp μ := fun j hj => by
      rw [hsupp] at hj ⊢
      intro hμj
      refine hj ?_
      have : μ' j = 0 := by
        by_contra h
        exact hμS j h hμj
      simp [ν, hμj, this]
    have hj0ν : j0 ∉ supp ν := by
      rw [hsupp]
      simp [ν, div_mul_cancel₀ _ hj0]
    have hlt : (supp ν).card < (supp μ).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
        ⟨j0, (hsupp _ _).2 (hμS j0 hj0), hj0ν⟩)
    exact hmin ν hνA hlt

/-- A singleton at a nonzero vector is no positive circuit: the pointwise form of
`not_isPosCircuit_singleton`. -/
theorem not_isPosCircuit_singleton_of_ne_zero {γ : ι → V} {a : ι} (ha : γ a ≠ 0) :
    ¬ IsPosCircuit γ {a} := by
  rintro ⟨μ, -, hS, -, hsum⟩
  have hμa : μ a ≠ 0 := by
    have : a ∈ {i | μ i ≠ 0} := by rw [hS]; rfl
    exact this
  have hother : ∀ j, j ≠ a → μ j = 0 := by
    intro j hj
    by_contra h
    have : j ∈ {i | μ i ≠ 0} := h
    rw [hS] at this
    exact hj this
  classical
  rw [Finset.sum_eq_single a (fun j _ hj => by rw [hother j hj, zero_smul]) (by simp)] at hsum
  exact ha ((smul_eq_zero.1 hsum).resolve_left hμa)

/-- A positive circuit of nonzero vectors is not a singleton. -/
theorem not_isPosCircuit_singleton {γ : ι → V} (hγ : ∀ i, γ i ≠ 0) (a : ι) :
    ¬ IsPosCircuit γ {a} :=
  not_isPosCircuit_singleton_of_ne_zero (hγ a)

/-- A two-element set is a positive circuit iff the two vectors satisfy a strictly positive
dependency. -/
theorem isPosCircuit_pair_iff {γ : ι → V} {i k : ι} (hik : i ≠ k) :
    IsPosCircuit γ {i, k} ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a • γ i + b • γ k = 0 := by
  classical
  constructor
  · rintro ⟨μ, hμ0, hS, -, hsum⟩
    have hmem : ∀ j, μ j ≠ 0 ↔ j = i ∨ j = k := fun j => by
      have := Set.ext_iff.1 hS j
      simpa using this
    have hi : μ i ≠ 0 := (hmem i).2 (Or.inl rfl)
    have hk : μ k ≠ 0 := (hmem k).2 (Or.inr rfl)
    rw [Fintype.sum_eq_add i k hik (fun j hj => by
      have : μ j = 0 := by
        by_contra h
        rcases (hmem j).1 h with rfl | rfl
        · exact hj.1 rfl
        · exact hj.2 rfl
      rw [this, zero_smul])] at hsum
    exact ⟨μ i, μ k, lt_of_le_of_ne (hμ0 i) hi.symm, lt_of_le_of_ne (hμ0 k) hk.symm, hsum⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    refine ⟨Pi.single i a + Pi.single k b, ?_, ?_, ⟨i, by simp⟩, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji; simp [hik, ha.le]
      · by_cases hjk : j = k
        · subst hjk; simp [hji, hb.le]
        · simp [hji, hjk]
    · ext j
      by_cases hji : j = i
      · subst hji; simp [Pi.single_apply, hik, ha.ne']
      · by_cases hjk : j = k
        · subst hjk; simp [Pi.single_apply, hji, hb.ne']
        · simp [Pi.single_apply, hji, hjk]
    · simpa [Finset.sum_add_distrib, add_smul, Pi.single_apply, ite_smul] using hab

/-- A two-element positive circuit at two nonzero vectors is minimal: the pointwise form of
`minimal_isPosCircuit_pair`. -/
theorem minimal_isPosCircuit_pair_of_ne_zero {γ : ι → V} {i k : ι} (hi : γ i ≠ 0) (hk : γ k ≠ 0)
    (h : IsPosCircuit γ {i, k}) : Minimal (IsPosCircuit γ) {i, k} := by
  refine ⟨h, fun T hT hTS => ?_⟩
  have hiT : i ∈ T := by
    by_contra hiT
    obtain ⟨t, ht⟩ := hT.nonempty
    have hTk : T = {k} := Set.eq_singleton_iff_unique_mem.2 ⟨by
      rcases hTS ht with rfl | rfl
      · exact absurd ht hiT
      · exact ht, fun x hx => by
      rcases hTS hx with rfl | rfl
      · exact absurd hx hiT
      · rfl⟩
    exact not_isPosCircuit_singleton_of_ne_zero hk (hTk ▸ hT)
  have hkT : k ∈ T := by
    by_contra hkT
    have hTi : T = {i} := Set.eq_singleton_iff_unique_mem.2 ⟨hiT, fun x hx => by
      rcases hTS hx with rfl | rfl
      · rfl
      · exact absurd hx hkT⟩
    exact not_isPosCircuit_singleton_of_ne_zero hi (hTi ▸ hT)
  rintro x (rfl | rfl)
  · exact hiT
  · exact hkT

/-- For nonzero vectors, every two-element positive circuit is minimal. -/
theorem minimal_isPosCircuit_pair {γ : ι → V} (hγ : ∀ i, γ i ≠ 0) {i k : ι}
    (hik : i ≠ k) (h : IsPosCircuit γ {i, k}) : Minimal (IsPosCircuit γ) {i, k} := by
  exact (fun _ : i ≠ k => minimal_isPosCircuit_pair_of_ne_zero (hγ i) (hγ k) h) hik

/-- Positively proportional nonzero vectors lie in the same two-element minimal positive
circuits: if `γ j = c • γ i` with `c > 0`, `γ i ≠ 0` and `{i, k}` is a minimal positive circuit,
so is `{j, k}`. -/
theorem minimal_isPosCircuit_pair_of_eq_smul {γ : ι → V} {i j k : ι} {c : ℝ} (hi : γ i ≠ 0)
    (hc : 0 < c) (h : γ j = c • γ i) (hik : Minimal (IsPosCircuit γ) {i, k}) :
    Minimal (IsPosCircuit γ) {j, k} := by
  have hj : γ j ≠ 0 := by rw [h]; exact smul_ne_zero hc.ne' hi
  have hki : k ≠ i := fun hki => not_isPosCircuit_singleton_of_ne_zero hi (by
    have := hik.1; rwa [hki, Set.pair_eq_singleton] at this)
  obtain ⟨a, b, ha, hb, hab⟩ := (isPosCircuit_pair_iff hki.symm).1 hik.1
  have hk : γ k ≠ 0 := fun hk => by
    rw [hk, smul_zero, add_zero] at hab
    exact hi ((smul_eq_zero.1 hab).resolve_left ha.ne')
  have hkj : k ≠ j := fun hkj => by
    rw [hkj, h, smul_smul, ← add_smul] at hab
    exact hi ((smul_eq_zero.1 hab).resolve_left (by positivity))
  refine minimal_isPosCircuit_pair_of_ne_zero hj hk ((isPosCircuit_pair_iff hkj.symm).2
    ⟨a / c, b, div_pos ha hc, hb, ?_⟩)
  rw [h, smul_smul, div_mul_cancel₀ a hc.ne']
  exact hab

/-- Part (a), first half: if `γ j = c • γ i` with `c > 0` and `i ≠ j`, then `i`
lies in no two-element minimal positive circuit. -/
theorem not_minimal_isPosCircuit_pair_of_eq_smul {γ : ι → V} (hγ : ∀ i, γ i ≠ 0)
    (hm : ∀ i k k', Minimal (IsPosCircuit γ) {i, k} → Minimal (IsPosCircuit γ) {i, k'} →
      k ≠ i → k' ≠ i → k = k')
    {i j : ι} {c : ℝ} (hij : i ≠ j) (hc : 0 < c) (h : γ j = c • γ i) (k : ι) :
    ¬ Minimal (IsPosCircuit γ) {i, k} := by
  intro hmin
  have hki : k ≠ i := by
    rintro rfl
    exact not_isPosCircuit_singleton hγ k (by simpa using hmin.1)
  have hkj : k ≠ j := by
    rintro rfl
    obtain ⟨a, b, ha, hb, hab⟩ := (isPosCircuit_pair_iff hki.symm).1 hmin.1
    rw [h, smul_smul, ← add_smul] at hab
    exact hγ i ((smul_eq_zero.1 hab).resolve_left (by positivity))
  obtain ⟨a, b, ha, hb, hab⟩ := (isPosCircuit_pair_iff hki.symm).1 hmin.1
  have hjk : IsPosCircuit γ {j, k} := by
    refine (isPosCircuit_pair_iff hkj.symm).2 ⟨a / c, b, by positivity, hb, ?_⟩
    rw [h, smul_smul, div_mul_cancel₀ _ hc.ne']
    exact hab
  have := hm k i j (by rw [Set.pair_comm]; exact hmin)
    (by rw [Set.pair_comm]; exact minimal_isPosCircuit_pair hγ hkj.symm hjk) hki.symm hkj.symm
  exact hij this

/-- Part (a), second half: if `γ j = c • γ i` with `c > 0` and `i ≠ j`, no
minimal positive circuit contains both `i` and `j`. -/
theorem notMem_of_minimal_isPosCircuit_of_eq_smul {γ : ι → V} {S : Set ι} {i j : ι} {c : ℝ}
    (hij : i ≠ j) (hc : 0 < c) (h : γ j = c • γ i) (hS : Minimal (IsPosCircuit γ) S)
    (hi : i ∈ S) : j ∉ S := by
  classical
  intro hj
  obtain ⟨μ, hμ0, hμS, -, hsum⟩ := hS.1
  have hmem : ∀ l, μ l ≠ 0 ↔ l ∈ S := fun l => by
    have := Set.ext_iff.1 hμS l
    simpa using this
  have hμi : 0 < μ i := lt_of_le_of_ne (hμ0 i) ((hmem i).2 hi).symm
  have hμj : 0 < μ j := lt_of_le_of_ne (hμ0 j) ((hmem j).2 hj).symm
  let ν : ι → ℝ := fun l =>
    μ l + (if l = i then c * μ j else 0) - (if l = j then μ j else 0)
  have hν : ∀ l, ν l = if l = j then 0 else if l = i then μ i + c * μ j else μ l := by
    intro l
    by_cases hlj : l = j
    · subst hlj; simp [ν, hij.symm]
    · by_cases hli : l = i
      · subst hli; simp [ν, hlj]
      · simp [ν, hlj, hli]
  have hcirc : IsPosCircuit γ (S \ {j}) := by
    refine ⟨ν, fun l => ?_, ?_, ⟨i, hi, hij⟩, ?_⟩
    · rw [hν]
      split_ifs
      · exact le_rfl
      · positivity
      · exact hμ0 l
    · ext l
      change ν l ≠ 0 ↔ l ∈ S \ {j}
      rw [hν, Set.mem_sdiff, Set.mem_singleton_iff, ← hmem]
      by_cases hlj : l = j
      · simp [hlj]
      · by_cases hli : l = i
        · subst hli
          have h1 : μ l + c * μ j ≠ 0 := by positivity
          simp [hlj, h1, hμi.ne']
        · simp [hlj, hli]
    · have : ∑ l, ν l • γ l = ∑ l, μ l • γ l + (c * μ j) • γ i - μ j • γ j := by
        simp only [ν, add_smul, sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [this, hsum, h, smul_smul, zero_add, mul_comm (μ j) c, sub_self]
  have hlt : S \ {j} < S := ⟨Set.sdiff_subset, fun hsub => (hsub hj).2 rfl⟩
  exact hS.not_prop_of_lt hlt hcirc

/-- Part (b): in a family of nonzero vectors in which every label lies in at
most one two-element minimal positive circuit, if any two unmatched labels lie together in a
minimal positive circuit, then no two distinct labels are positively proportional. -/
theorem eq_of_eq_smul_of_pos {γ : ι → V} (hγ : ∀ i, γ i ≠ 0)
    (hm : ∀ i k k', Minimal (IsPosCircuit γ) {i, k} → Minimal (IsPosCircuit γ) {i, k'} →
      k ≠ i → k' ≠ i → k = k')
    (hu : ∀ i j, i ≠ j → (∀ k, ¬ Minimal (IsPosCircuit γ) {i, k}) →
      (∀ k, ¬ Minimal (IsPosCircuit γ) {j, k}) → ∃ S, Minimal (IsPosCircuit γ) S ∧ i ∈ S ∧ j ∈ S)
    {i j : ι} {c : ℝ} (hc : 0 < c) (h : γ j = c • γ i) : i = j := by
  by_contra hij
  have hji : γ i = c⁻¹ • γ j := by rw [h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  obtain ⟨S, hS, hiS, hjS⟩ := hu i j hij
    (not_minimal_isPosCircuit_pair_of_eq_smul hγ hm hij hc h)
    (not_minimal_isPosCircuit_pair_of_eq_smul hγ hm (Ne.symm hij) (inv_pos.2 hc) hji)
  exact notMem_of_minimal_isPosCircuit_of_eq_smul hij hc h hS hiS hjS

end KalaiD5
