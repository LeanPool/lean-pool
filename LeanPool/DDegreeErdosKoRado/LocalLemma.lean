/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module
public import LeanPool.DDegreeErdosKoRado.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp

/-! # A finite-product form of the Lovász local lemma -/

@[expose] public section

namespace HuangZhang240714091

/-! ### Canonical predicate counting and rational uniform probability on finite types -/

/-- Count the points in a finite sample space that satisfy a predicate. -/
noncomputable def countPred {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℕ :=
  (@Finset.filter Ω E (fun ω ↦ Classical.propDecidable (E ω)) Finset.univ).card

lemma countPred_eq_filter_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    countPred E = (Finset.univ.filter E).card := by
  unfold countPred
  congr 1
  ext ω
  simp [Finset.mem_filter]

lemma countPred_true {Ω : Type*} [Fintype Ω] : countPred (fun _ : Ω ↦ True) = Fintype.card Ω := by
  rw [countPred_eq_filter_card]
  simp

lemma countPred_mono {Ω : Type*} [Fintype Ω] {E₁ E₂ : Ω → Prop} (h : ∀ ω, E₁ ω → E₂ ω) :
    countPred E₁ ≤ countPred E₂ := by
  let _ : DecidablePred E₁ := fun ω ↦ Classical.propDecidable (E₁ ω)
  let _ : DecidablePred E₂ := fun ω ↦ Classical.propDecidable (E₂ ω)
  unfold countPred
  apply Finset.card_le_card
  intro ω hω
  rw [Finset.mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.2⟩

lemma countPred_pos_iff {Ω : Type*} [Fintype Ω] {E : Ω → Prop} :
    0 < countPred E ↔ ∃ ω : Ω, E ω := by
  let _ : DecidablePred E := fun ω ↦ Classical.propDecidable (E ω)
  unfold countPred
  rw [Finset.card_pos]
  constructor
  · rintro ⟨ω, hω⟩
    exact ⟨ω, (Finset.mem_filter.mp hω).2⟩
  · rintro ⟨ω, hω⟩
    exact ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hω⟩⟩

/-- The probability of an event under the uniform distribution on a finite sample space. -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℚ :=
  (countPred E : ℚ) / (Fintype.card Ω : ℚ)

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob
  positivity

lemma prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] : prob (fun _ : Ω ↦ True) = 1 := by
  unfold prob
  rw [countPred_true]
  have hpos : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  exact div_self hpos.ne'

lemma prob_mono {Ω : Type*} [Fintype Ω] {E₁ E₂ : Ω → Prop} (h : ∀ ω, E₁ ω → E₂ ω) :
    prob E₁ ≤ prob E₂ := by
  unfold prob
  have hcard : (countPred E₁ : ℚ) ≤ countPred E₂ := by exact_mod_cast countPred_mono h
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)

lemma prob_congr {Ω : Type*} [Fintype Ω] {E₁ E₂ : Ω → Prop} (h : ∀ ω, E₁ ω ↔ E₂ ω) :
    prob E₁ = prob E₂ :=
  le_antisymm (prob_mono fun ω hω ↦ (h ω).mp hω) (prob_mono fun ω hω ↦ (h ω).mpr hω)

lemma prob_and_add_prob_not_and {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) :
    prob (fun ω ↦ P ω ∧ Q ω) + prob (fun ω ↦ ¬ P ω ∧ Q ω) = prob Q := by
  classical
  unfold prob
  rw [← add_div, countPred_eq_filter_card, countPred_eq_filter_card, countPred_eq_filter_card]
  congr 1
  have hdisj : Disjoint (Finset.univ.filter (fun ω ↦ P ω ∧ Q ω))
      (Finset.univ.filter (fun ω ↦ ¬ P ω ∧ Q ω)) := by
    rw [Finset.disjoint_left]
    intro ω h₁ h₂
    rw [Finset.mem_filter] at h₁ h₂
    exact h₂.2.1 h₁.2.1
  have hunion : Finset.univ.filter (fun ω ↦ P ω ∧ Q ω) ∪
      Finset.univ.filter (fun ω ↦ ¬ P ω ∧ Q ω) = Finset.univ.filter Q := by
    ext ω
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hcard : (Finset.univ.filter (fun ω ↦ P ω ∧ Q ω)).card +
      (Finset.univ.filter (fun ω ↦ ¬ P ω ∧ Q ω)).card = (Finset.univ.filter Q).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  exact_mod_cast hcard

lemma prob_exists_mem_le_sum {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (B : ι → Ω → Prop) :
    prob (fun ω ↦ ∃ i ∈ s, B i ω) ≤ ∑ i ∈ s, prob (B i) := by
  classical
  unfold prob
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  classical
  rw [countPred_eq_filter_card]
  have hsub : Finset.univ.filter (fun ω ↦ ∃ i ∈ s, B i ω) ⊆
      s.biUnion (fun i ↦ Finset.univ.filter (B i)) := by
    intro ω hω
    rw [Finset.mem_filter] at hω
    rcases hω.2 with ⟨i, hi, hBi⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hBi⟩⟩
  have hle : (Finset.univ.filter (fun ω ↦ ∃ i ∈ s, B i ω)).card ≤
      ∑ i ∈ s, countPred (B i) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [countPred_eq_filter_card]
  exact_mod_cast hle

/-! ### Coordinate dependence and mutual independence on finite product spaces -/

/-- Agreement on the specified coordinates determines whether the event occurs. -/
def DependsOnlyOn {V : Type*} {α : V → Type*} (S : Finset V)
    (E : ((v : V) → α v) → Prop) : Prop :=
  ∀ ω₁ ω₂ : (v : V) → α v, (∀ v ∈ S, ω₁ v = ω₂ v) → (E ω₁ ↔ E ω₂)

lemma DependsOnlyOn.mono {V : Type*} {α : V → Type*} {S T : Finset V}
    {E : ((v : V) → α v) → Prop} (h : DependsOnlyOn S E) (hST : S ⊆ T) :
    DependsOnlyOn T E :=
  fun ω₁ ω₂ hω ↦ h ω₁ ω₂ (fun v hv ↦ hω v (hST hv))

lemma dependsOnlyOn_forall_not {V I : Type*} {α : V → Type*} [DecidableEq V]
    {S : I → Finset V} {A : I → ((v : V) → α v) → Prop}
    (hS : ∀ i, DependsOnlyOn (S i) (A i)) (K : Finset I) :
    DependsOnlyOn (K.biUnion S) (fun ω ↦ ∀ j ∈ K, ¬ A j ω) := by
  intro ω₁ ω₂ hω
  refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ not_congr ?_
  exact hS j ω₁ ω₂ (fun v hv ↦ hω v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩))

lemma countPred_piEquiv {V : Type*} {α : V → Type*} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (α v)] (U : Finset V)
    (R : ((v : V) → α v) → Prop)
    (R₁ : ((v : {v // v ∈ U}) → α v) → Prop)
    (R₂ : ((v : {v // v ∉ U}) → α v) → Prop)
    (hiff : ∀ f g, R ((Equiv.piEquivPiSubtypeProd (· ∈ U) α).symm (f, g)) ↔ R₁ f ∧ R₂ g) :
    countPred R = countPred R₁ * countPred R₂ := by
  classical
  rw [countPred_eq_filter_card, countPred_eq_filter_card, countPred_eq_filter_card]
  let e := Equiv.piEquivPiSubtypeProd (· ∈ U) α
  rw [← Finset.card_map e.toEmbedding, ← Finset.card_product]
  congr 1
  ext ⟨f, g⟩
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply, Finset.mem_product]
  constructor
  · rintro ⟨ω, hR, heq⟩
    have hω : ω = e.symm (f, g) := by rw [← heq, e.symm_apply_apply]
    rw [hω] at hR
    exact (hiff f g).mp hR
  · intro hfg
    exact ⟨e.symm (f, g), (hiff f g).mpr hfg, e.apply_symm_apply (f, g)⟩

lemma prob_and_of_disjoint {V : Type*} {α : V → Type*} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    {U W : Finset V} {P Q : ((v : V) → α v) → Prop}
    (hP : DependsOnlyOn U P) (hQ : DependsOnlyOn W Q) (hdisj : Disjoint U W) :
    prob (fun ω ↦ P ω ∧ Q ω) = prob P * prob Q := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ U) α
  let ω₀ : (v : V) → α v := fun v ↦ Classical.arbitrary (α v)
  let P₁ : ((v : {v // v ∈ U}) → α v) → Prop := fun f ↦ P (e.symm (f, (e ω₀).2))
  let Q₂ : ((v : {v // v ∉ U}) → α v) → Prop := fun g ↦ Q (e.symm ((e ω₀).1, g))
  have hP_iff : ∀ f g, P (e.symm (f, g)) ↔ P₁ f := by
    intro f g
    apply hP
    intro v hv
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hv]
  have hQ_iff : ∀ f g, Q (e.symm (f, g)) ↔ Q₂ g := by
    intro f g
    apply hQ
    intro v hv
    have hvU : v ∉ U := Finset.disjoint_right.mp hdisj hv
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hvU]
  have hPQ_card := countPred_piEquiv U (fun ω ↦ P ω ∧ Q ω) P₁ Q₂
    (fun f g ↦ and_congr (hP_iff f g) (hQ_iff f g))
  have hP_card := countPred_piEquiv U P P₁ (fun _ ↦ True)
    (fun f g ↦ ⟨fun h ↦ ⟨(hP_iff f g).mp h, trivial⟩, fun h ↦ (hP_iff f g).mpr h.1⟩)
  have hQ_card := countPred_piEquiv U Q (fun _ ↦ True) Q₂
    (fun f g ↦ ⟨fun h ↦ ⟨trivial, (hQ_iff f g).mp h⟩, fun h ↦ (hQ_iff f g).mpr h.2⟩)
  have hΩ_card := countPred_piEquiv (α := α) U (fun _ ↦ True) (fun _ ↦ True) (fun _ ↦ True)
    (fun _ _ ↦ ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩)
  rw [countPred_true] at hP_card hQ_card
  rw [countPred_true, countPred_true, countPred_true] at hΩ_card
  unfold prob
  rw [hPQ_card, hP_card, hQ_card, hΩ_card]
  push_cast
  have hc₁ : (0 : ℚ) < Fintype.card ((v : {v // v ∈ U}) → α v) := by
    exact_mod_cast Fintype.card_pos
  have hc₂ : (0 : ℚ) < Fintype.card ((v : {v // v ∉ U}) → α v) := by
    exact_mod_cast Fintype.card_pos
  field_simp

lemma prob_eq_subtype {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [Nonempty α]
    (U : Finset V) (P : (V → α) → Prop) (hP : DependsOnlyOn U P) (ω₀ : V → α) :
    prob P =
      (countPred (fun f : {v // v ∈ U} → α ↦
        P ((Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ : V ↦ α)).symm
          (f, ((Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ : V ↦ α)) ω₀).2))) : ℚ) /
        (Fintype.card α : ℚ) ^ U.card := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ : V ↦ α)
  let P₁ : ({v // v ∈ U} → α) → Prop := fun f ↦ P (e.symm (f, (e ω₀).2))
  have hP_iff : ∀ f g, P (e.symm (f, g)) ↔ P₁ f := by
    intro f g
    apply hP
    intro v hv
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hv]
  have hP_card := countPred_piEquiv (α := fun _ : V ↦ α) U P P₁ (fun _ ↦ True)
    (fun f g ↦ ⟨fun h ↦ ⟨(hP_iff f g).mp h, trivial⟩, fun h ↦ (hP_iff f g).mpr h.1⟩)
  have hΩ_card := countPred_piEquiv (α := fun _ : V ↦ α) U (fun _ : V → α ↦ True)
    (fun _ ↦ True) (fun _ ↦ True)
    (fun _ _ ↦ ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩)
  rw [countPred_true] at hP_card
  rw [countPred_true, countPred_true, countPred_true] at hΩ_card
  have hcardU : Fintype.card ({v // v ∈ U} → α) = (Fintype.card α) ^ U.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
  unfold prob
  rw [hP_card, hΩ_card, hcardU]
  push_cast
  have hc₂ : (0 : ℚ) < Fintype.card ({v // v ∉ U} → α) := by
    exact_mod_cast Fintype.card_pos
  exact mul_div_mul_right _ _ hc₂.ne'

/-! ### Elementary binomial and rational power bounds -/

lemma two_pow_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial
  | 0, hk => by omega
  | 1, _ => by norm_num
  | k + 2, _ => by
      have ih := two_pow_le_factorial (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih ⊢
      calc
        2 ^ (k + 1) = 2 * 2 ^ k := by ring
        _ ≤ (k + 2) * (k + 1).factorial := Nat.mul_le_mul (by omega) ih
        _ = (k + 2).factorial := (Nat.factorial_succ (k + 1)).symm

lemma choose_mul_factorial_le_pow (k n : ℕ) : n.choose k * k.factorial ≤ n ^ k := by
  rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact n.descFactorial_le_pow k

lemma sum_half_pow_le_two :
    ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℚ) ^ j ≤ 2 - (1 / 2 : ℚ) ^ (n - 1)
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by
      have ih := sum_half_pow_le_two (n + 1)
      rw [Finset.sum_range_succ]
      have hsub1 : n + 1 - 1 = n := by omega
      have hsub2 : n + 2 - 1 = n + 1 := by omega
      rw [hsub1] at ih
      rw [hsub2]
      have hpow : (1 / 2 : ℚ) ^ (n + 1) = (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ n := by ring
      linarith

lemma one_add_inv_pow_le_three {D : ℕ} (hD : 1 ≤ D) :
    (1 + 1 / (D : ℚ)) ^ D ≤ 3 := by
  have hDpos : (0 : ℚ) < D := by exact_mod_cast hD
  rw [add_comm, add_pow]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
  have hterm : ∀ k ∈ Finset.range D,
      (1 / (D : ℚ)) ^ (k + 1) * (D.choose (k + 1) : ℚ) ≤ (1 / 2 : ℚ) ^ k := by
    intro k _
    simp only [one_div, inv_pow]
    have h1 : (D.choose (k + 1) : ℚ) * ((k + 1).factorial : ℚ) ≤ (D : ℚ) ^ (k + 1) := by
      exact_mod_cast choose_mul_factorial_le_pow (k + 1) D
    have h2 : ((2 : ℚ) ^ k) ≤ ((k + 1).factorial : ℚ) := by
      exact_mod_cast two_pow_le_factorial (k + 1) (by omega)
    have hfac_pos : (0 : ℚ) < (k + 1).factorial := by
      exact_mod_cast Nat.factorial_pos (k + 1)
    have hpow_pos : (0 : ℚ) < (D : ℚ) ^ (k + 1) := pow_pos hDpos (k + 1)
    rw [inv_eq_one_div, div_mul_eq_mul_div, one_mul, div_le_iff₀ hpow_pos]
    calc
      (D.choose (k + 1) : ℚ)
          = (D.choose (k + 1) : ℚ) * ((k + 1).factorial : ℚ) / ((k + 1).factorial : ℚ) := by
              rw [mul_div_cancel_right₀ _ hfac_pos.ne']
      _ ≤ (D : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ) :=
          div_le_div_of_nonneg_right h1 hfac_pos.le
      _ ≤ (D : ℚ) ^ (k + 1) / (2 : ℚ) ^ k :=
          div_le_div_of_nonneg_left hpow_pos.le (by positivity) h2
      _ = ((2 : ℚ) ^ k)⁻¹ * (D : ℚ) ^ (k + 1) := by ring
  have hsum := Finset.sum_le_sum hterm
  have hgeom := sum_half_pow_le_two D
  have hnonneg : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (D - 1) := by positivity
  linarith

lemma third_le_one_sub_inv_succ_pow (D : ℕ) :
    (1 / 3 : ℚ) ≤ (1 - 1 / ((D : ℚ) + 1)) ^ D := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · norm_num
  · have hDpos : (0 : ℚ) < D := by exact_mod_cast hD
    have hD1pos : (0 : ℚ) < (D : ℚ) + 1 := by linarith
    have hprod : (1 - 1 / ((D : ℚ) + 1)) * (1 + 1 / (D : ℚ)) = 1 := by
      field_simp
      ring
    have hpow_prod : (1 - 1 / ((D : ℚ) + 1)) ^ D * (1 + 1 / (D : ℚ)) ^ D = 1 := by
      rw [← mul_pow, hprod, one_pow]
    have hle3 : (1 + 1 / (D : ℚ)) ^ D ≤ 3 := one_add_inv_pow_le_three hD
    have hbase_pos : (0 : ℚ) < (1 - 1 / ((D : ℚ) + 1)) ^ D := by
      apply pow_pos
      rw [sub_pos, div_lt_one hD1pos]
      linarith
    have hmul : (1 - 1 / ((D : ℚ) + 1)) ^ D * (1 + 1 / (D : ℚ)) ^ D ≤
        (1 - 1 / ((D : ℚ) + 1)) ^ D * 3 :=
      mul_le_mul_of_nonneg_left hle3 hbase_pos.le
    linarith

lemma binomial_single_le_pow {N k : ℕ} {z : ℚ} (hz : 0 ≤ z) :
    (N.choose k : ℚ) * z ^ k ≤ (1 + z) ^ N := by
  by_cases hk : k ≤ N
  · rw [add_comm, add_pow]
    have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ m ∈ Finset.range (N + 1),
        (0 : ℚ) ≤ z ^ m * (1 : ℚ) ^ (N - m) * (N.choose m : ℚ) := by
      intro m _
      positivity
    have hle := Finset.single_le_sum hnonneg hmem
    simpa [mul_comm] using hle
  · have hzero : N.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero, zero_mul]
    positivity

lemma binomial_tail_mul_le_pow {M t a b : ℕ} (hab : a ≤ b) (ht : t ≤ M) :
    (∑ i ∈ Finset.range t, M.choose i) * a ^ t * b ^ (M - t) ≤ (a + b) ^ M := by
  rw [Finset.sum_mul, Finset.sum_mul, add_pow]
  have hsub : Finset.range t ⊆ Finset.range (M + 1) :=
    Finset.range_mono (by omega)
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.mem_range] at hi
  have h1 : i + (t - i) = t := by omega
  have h2 : (t - i) + (M - t) = M - i := by omega
  have hpow_a : a ^ t = a ^ i * a ^ (t - i) := by rw [← pow_add, h1]
  have hpow_b : b ^ (M - i) = b ^ (t - i) * b ^ (M - t) := by rw [← pow_add, h2]
  calc
    M.choose i * a ^ t * b ^ (M - t)
        = a ^ i * (a ^ (t - i) * b ^ (M - t)) * M.choose i := by
            rw [hpow_a]; ring
    _ ≤ a ^ i * (b ^ (t - i) * b ^ (M - t)) * M.choose i :=
        Nat.mul_le_mul_right (M.choose i)
          (Nat.mul_le_mul_left (a ^ i)
            (Nat.mul_le_mul_right (b ^ (M - t)) (Nat.pow_le_pow_left hab (t - i))))
    _ = a ^ i * b ^ (M - i) * M.choose i := by
        rw [hpow_b]

lemma one_sub_inv_pow_mul_le_one {Q B : ℕ} (hQ : 1 ≤ Q) (hB : 2 ≤ B) :
    (1 - 1 / (Q : ℚ)) ^ B *
      (1 + (B : ℚ) / Q + (B.choose 2 : ℚ) / (Q : ℚ) ^ 2) ≤ 1 := by
  have hQpos : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (B + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    omega
  have hsum_le :
      ∑ m ∈ ({0, 1, 2} : Finset ℕ),
        (1 / (Q : ℚ)) ^ m * (1 : ℚ) ^ (B - m) * (B.choose m : ℚ) ≤
        (1 + 1 / (Q : ℚ)) ^ B := by
    rw [add_comm (1 : ℚ), add_pow]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ by positivity
  have hsum_eq :
      ∑ m ∈ ({0, 1, 2} : Finset ℕ),
        (1 / (Q : ℚ)) ^ m * (1 : ℚ) ^ (B - m) * (B.choose m : ℚ) =
        1 + (B : ℚ) / Q + (B.choose 2 : ℚ) / (Q : ℚ) ^ 2 := by
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.sum_singleton, pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one,
      mul_one, pow_one, Nat.choose_one_right]
    ring
  rw [hsum_eq] at hsum_le
  have hnonneg : (0 : ℚ) ≤ (1 - 1 / (Q : ℚ)) ^ B := by
    apply pow_nonneg
    rw [sub_nonneg, div_le_one hQpos]
    exact_mod_cast hQ
  have hprod_le : (1 - 1 / (Q : ℚ)) * (1 + 1 / (Q : ℚ)) ≤ 1 := by
    have hsq : (0 : ℚ) ≤ 1 / (Q : ℚ) ^ 2 := by positivity
    nlinarith [(by ring : (1 - 1 / (Q : ℚ)) * (1 + 1 / (Q : ℚ)) = 1 - 1 / (Q : ℚ) ^ 2)]
  have hprod_nonneg : (0 : ℚ) ≤ (1 - 1 / (Q : ℚ)) * (1 + 1 / (Q : ℚ)) := by
    apply mul_nonneg
    · rw [sub_nonneg, div_le_one hQpos]; exact_mod_cast hQ
    · positivity
  calc
    (1 - 1 / (Q : ℚ)) ^ B * (1 + (B : ℚ) / Q + (B.choose 2 : ℚ) / (Q : ℚ) ^ 2)
        ≤ (1 - 1 / (Q : ℚ)) ^ B * (1 + 1 / (Q : ℚ)) ^ B :=
          mul_le_mul_of_nonneg_left hsum_le hnonneg
    _ = ((1 - 1 / (Q : ℚ)) * (1 + 1 / (Q : ℚ))) ^ B := (mul_pow _ _ B).symm
    _ ≤ 1 ^ B := pow_le_pow_left₀ hprod_nonneg hprod_le B
    _ = 1 := one_pow B

/-! ### Symmetric Lovász Local Lemma on finite product spaces -/

lemma lll_general
    {V I : Type*} {α : V → Type*}
    [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    [Fintype I]
    (S : I → Finset V) (A : I → ((v : V) → α v) → Prop)
    (hdep : ∀ i, DependsOnlyOn (S i) (A i))
    (D : ℕ)
    (hdeg : ∀ i, countPred (fun j : I ↦ j ≠ i ∧ ¬ Disjoint (S i) (S j)) ≤ D)
    (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hprob : ∀ i, prob (A i) ≤ x * (1 - x) ^ D) :
    ∃ ω : (v : V) → α v, ∀ i : I, ¬ A i ω := by
  classical
  let G : Finset I → ((v : V) → α v) → Prop := fun J ω ↦ ∀ j ∈ J, ¬ A j ω
  have hstep : ∀ (J : Finset I) (j : I),
      prob (fun ω ↦ A j ω ∧ G J ω) ≤ x * prob (G J) →
      (1 - x) * prob (G J) ≤ prob (G (insert j J)) := by
    intro J j hbound
    have hiff : ∀ ω, G (insert j J) ω ↔ ¬ A j ω ∧ G J ω := by
      intro ω
      simp [G, Finset.forall_mem_insert]
    rw [prob_congr hiff]
    have hadd := prob_and_add_prob_not_and (A j) (G J)
    linarith
  have hpeel : ∀ (K J₂ : Finset I), Disjoint K J₂ →
      (∀ (K' : Finset I) (j : I), K' ⊂ K → j ∉ K' ∪ J₂ →
        prob (fun ω ↦ A j ω ∧ G (K' ∪ J₂) ω) ≤ x * prob (G (K' ∪ J₂))) →
      (1 - x) ^ K.card * prob (G J₂) ≤ prob (G (K ∪ J₂)) := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
        intro J₂ _ _
        simp
    | @insert j K hjK ih =>
        intro J₂ hdisj hih
        rw [Finset.disjoint_insert_left] at hdisj
        rcases hdisj with ⟨hjJ₂, hdisjK⟩
        have hssub : K ⊂ insert j K := Finset.ssubset_insert hjK
        have hrec := ih J₂ hdisjK (fun K' j' hK' hj' ↦ hih K' j' (hK'.trans hssub) hj')
        have hj_not_mem : j ∉ K ∪ J₂ := by
          rw [Finset.mem_union]
          exact not_or.mpr ⟨hjK, hjJ₂⟩
        have htop := hstep (K ∪ J₂) j (hih K j hssub hj_not_mem)
        have hins : insert j K ∪ J₂ = insert j (K ∪ J₂) := Finset.insert_union j K J₂
        rw [hins, Finset.card_insert_of_notMem hjK, pow_succ']
        have hmul : (1 - x) * ((1 - x) ^ K.card * prob (G J₂)) ≤
            (1 - x) * prob (G (K ∪ J₂)) :=
          mul_le_mul_of_nonneg_left hrec (by linarith)
        linarith
  have hmain : ∀ m : ℕ, ∀ J : Finset I, J.card = m → ∀ i : I, i ∉ J →
      prob (fun ω ↦ A i ω ∧ G J ω) ≤ x * prob (G J) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro J hJcard i hiJ
        let J₁ := J.filter (fun j ↦ ¬ Disjoint (S i) (S j))
        let J₂ := J.filter (fun j ↦ Disjoint (S i) (S j))
        have hJ_union : J₁ ∪ J₂ = J := by
          ext j
          simp only [J₁, J₂, Finset.mem_union, Finset.mem_filter]
          by_cases h : Disjoint (S i) (S j) <;> simp [h]
        have hJ_disj : Disjoint J₁ J₂ :=
          (Finset.disjoint_filter_filter_not J J (fun j ↦ Disjoint (S i) (S j))).symm
        have hJ₁_le : J₁.card ≤ D := by
          have hdeg_i := hdeg i
          rw [countPred_eq_filter_card] at hdeg_i
          have hsub : J₁ ⊆ Finset.univ.filter (fun j : I ↦ j ≠ i ∧ ¬ Disjoint (S i) (S j)) := by
            intro j hj
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨Finset.mem_univ j, ⟨fun hji ↦ hiJ (hji ▸ hj.1), hj.2⟩⟩
          exact (Finset.card_le_card hsub).trans hdeg_i
        have hle_J₂ : prob (fun ω ↦ A i ω ∧ G J ω) ≤ prob (fun ω ↦ A i ω ∧ G J₂ ω) := by
          refine prob_mono fun ω hω ↦ ⟨hω.1, fun j hj ↦ hω.2 j (Finset.mem_of_mem_filter j hj)⟩
        have hdisj_biUnion : Disjoint (S i) (J₂.biUnion S) := by
          rw [Finset.disjoint_biUnion_right]
          intro j hj
          exact (Finset.mem_filter.mp hj).2
        have hindep : prob (fun ω ↦ A i ω ∧ G J₂ ω) = prob (A i) * prob (G J₂) :=
          prob_and_of_disjoint (hdep i) (dependsOnlyOn_forall_not hdep J₂) hdisj_biUnion
        have hpeel_J₁ : (1 - x) ^ J₁.card * prob (G J₂) ≤ prob (G (J₁ ∪ J₂)) := by
          refine hpeel J₁ J₂ hJ_disj fun K' j hK' hj ↦ ?_
          have hcard_lt : (K' ∪ J₂).card < m := by
            rw [← hJcard, ← hJ_union]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.union_subset_union_left hK'.subset, ?_⟩
            obtain ⟨z, hzJ₁, hzK'⟩ := Finset.exists_of_ssubset hK'
            intro heq
            have hz : z ∈ K' ∪ J₂ := heq ▸ Finset.mem_union_left J₂ hzJ₁
            rcases Finset.mem_union.mp hz with hz1 | hz2
            · exact hzK' hz1
            · exact Finset.disjoint_left.mp hJ_disj hzJ₁ hz2
          exact ih (K' ∪ J₂).card hcard_lt (K' ∪ J₂) rfl j hj
        rw [hJ_union] at hpeel_J₁
        have hpow_le : (1 - x) ^ D ≤ (1 - x) ^ J₁.card :=
          pow_le_pow_of_le_one (by linarith) (by linarith) hJ₁_le
        calc
          prob (fun ω ↦ A i ω ∧ G J ω)
              ≤ prob (A i) * prob (G J₂) := hle_J₂.trans hindep.le
          _ ≤ (x * (1 - x) ^ D) * prob (G J₂) :=
              mul_le_mul_of_nonneg_right (hprob i) (prob_nonneg _)
          _ = x * ((1 - x) ^ D * prob (G J₂)) := by ring
          _ ≤ x * ((1 - x) ^ J₁.card * prob (G J₂)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (prob_nonneg _)) hx0
          _ ≤ x * prob (G J) := mul_le_mul_of_nonneg_left hpeel_J₁ hx0
  have hall := hpeel Finset.univ ∅ (Finset.disjoint_empty_right Finset.univ)
    (fun K' j _ hj ↦ hmain (K' ∪ ∅).card (K' ∪ ∅) rfl j hj)
  rw [Finset.union_empty] at hall
  have hG_empty : prob (G ∅) = 1 := by
    rw [prob_congr (E₂ := fun _ ↦ True) (fun ω ↦ by simp [G]), prob_true]
  rw [hG_empty, mul_one] at hall
  have hpos : (0 : ℚ) < prob (G Finset.univ) :=
    lt_of_lt_of_le (pow_pos (by linarith) _) hall
  unfold prob at hpos
  have hcard_pos : 0 < countPred (G Finset.univ) := by
    by_contra h0
    have hzero : countPred (G Finset.univ) = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨ω, hω⟩ := countPred_pos_iff.mp hcard_pos
  exact ⟨ω, fun i ↦ hω i (Finset.mem_univ i)⟩

theorem lovasz_local_lemma
    {V I : Type*} {α : V → Type*}
    [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    [Fintype I]
    (S : I → Finset V) (A : I → ((v : V) → α v) → Prop)
    (hdep : ∀ i, DependsOnlyOn (S i) (A i))
    (D : ℕ)
    (hdeg : ∀ i, countPred (fun j : I ↦ j ≠ i ∧ ¬ Disjoint (S i) (S j)) ≤ D)
    (hprob : ∀ i, (3 : ℚ) * ((D : ℚ) + 1) * prob (A i) ≤ 1) :
    ∃ ω : (v : V) → α v, ∀ i : I, ¬ A i ω := by
  by_cases hD0 : D = 0
  · subst hD0
    refine lll_general S A hdep 0 hdeg (1 / 2 : ℚ) (by norm_num) (by norm_num) (fun i ↦ ?_)
    have hi := hprob i
    norm_num at hi ⊢
    linarith
  · have hDpos : 1 ≤ D := by omega
    let x : ℚ := 1 / ((D : ℚ) + 1)
    have hD1pos : (0 : ℚ) < (D : ℚ) + 1 := by exact_mod_cast Nat.succ_pos D
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x < 1 := by
      dsimp only [x]
      rw [div_lt_one hD1pos]
      exact_mod_cast Nat.lt_add_of_pos_left hDpos
    refine lll_general S A hdep D hdeg x hx0 hx1 (fun i ↦ ?_)
    have hthird := third_le_one_sub_inv_succ_pow D
    have hi := hprob i
    have hp_le : prob (A i) ≤ x * (1 / 3 : ℚ) := by
      dsimp only [x]
      rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
      linarith
    exact hp_le.trans (mul_le_mul_of_nonneg_left hthird hx0)

lemma dependency_degree_le
    {V I : Type*} [Fintype I]
    (S : I → Finset V) (N M : ℕ)
    (hcard : ∀ i, (S i).card ≤ N)
    (hvar : ∀ v : V, countPred (fun j : I ↦ v ∈ S j) ≤ M)
    (i : I) :
    countPred (fun j : I ↦ j ≠ i ∧ ¬ Disjoint (S i) (S j)) ≤ N * M := by
  classical
  rw [countPred_eq_filter_card]
  have hsub : Finset.univ.filter (fun j : I ↦ j ≠ i ∧ ¬ Disjoint (S i) (S j)) ⊆
      (S i).biUnion (fun v ↦ Finset.univ.filter (fun j : I ↦ v ∈ S j)) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hj.2.2
    exact Finset.mem_biUnion.mpr ⟨v, hv₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv₂⟩⟩
  calc
    (Finset.univ.filter (fun j : I ↦ j ≠ i ∧ ¬ Disjoint (S i) (S j))).card
        ≤ ((S i).biUnion (fun v ↦ Finset.univ.filter (fun j : I ↦ v ∈ S j))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ v ∈ S i, (Finset.univ.filter (fun j : I ↦ v ∈ S j)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S i, M := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [← countPred_eq_filter_card]
        exact hvar v
    _ = (S i).card * M := by simp
    _ ≤ N * M := Nat.mul_le_mul_right M (hcard i)

end HuangZhang240714091
