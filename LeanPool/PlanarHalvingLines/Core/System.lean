/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Sweep

/-! # Weighted fixed-rank systems and their sweep realizations -/

@[expose] public section

namespace Halving

open Finset

/-- A finite weighted planar sweep indexed by crossing steps. -/
structure TSys (ι : Type*) (n : ℕ) where
  /-- The `x` component of `TSys`, of type `ι → ℝ`. -/
  x : ι → ℝ
  /-- The `y` component of `TSys`, of type `ι → ℝ`. -/
  y : ι → ℝ
  /-- The mass assigned to each sample. -/
  μ : ι → ℝ
  /-- The `s` component of `TSys`, of type `Fin n → ℝ`. -/
  s : Fin n → ℝ
  /-- The `a` component of `TSys`, of type `Fin n → ℝ`. -/
  a : Fin n → ℝ

namespace TSys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (T : TSys ι n)

/-- Geometric and mass conditions for a weighted sweep. -/
structure Valid : Prop where
  hx : Function.Injective T.x
  hs : StrictMono T.s
  hμ : ∀ i, 0 ≤ T.μ i

/-- The uniform condition `∀ i, ∃ q : ℚ, T.μ i = q`. -/
def Rat : Prop := ∀ i, ∃ q : ℚ, T.μ i = q

/-- The mk given by `T.a t < T.s t * T.x i - T.y i`. -/
def Mk (t : Fin n) (i : ι) : Prop := T.a t < T.s t * T.x i - T.y i

/-- Total weight carried by a set of labels in the system. -/
noncomputable def mass (U : Finset ι) : ℝ := ∑ i ∈ U, T.μ i

open Classical in
/-- The filtered set `univ.filter (T.Mk t)` used by `TSys`. -/
noncomputable def markedSet (t : Fin n) : Finset ι := univ.filter (T.Mk t)

/-- The marked mass stays constant through the sweep steps. -/
def FixedRank : Prop := ∀ t t', T.mass (T.markedSet t) = T.mass (T.markedSet t')

/--
The existence condition `∃ t t', t₀ ≤ t ∧ t ≤ t₁ ∧ t₀ ≤ t' ∧ t' ≤ t₁ ∧ T.Mk t i ∧ ¬ T.Mk t'
i`.
-/
def ActiveOn (t₀ t₁ : Fin n) (i : ι) : Prop :=
  ∃ t t', t₀ ≤ t ∧ t ≤ t₁ ∧ t₀ ≤ t' ∧ t' ≤ t₁ ∧ T.Mk t i ∧ ¬ T.Mk t' i

open Classical in
/-- The filtered set `T.mass (univ.filter (T.ActiveOn t₀ t₁))` used by `TSys`. -/
noncomputable def act (t₀ t₁ : Fin n) : ℝ := T.mass (univ.filter (T.ActiveOn t₀ t₁))
/-- The distance given by `T.mass (T.markedSet t₀ \ T.markedSet t₁)`. -/
noncomputable def dist (t₀ t₁ : Fin n) : ℝ := T.mass (T.markedSet t₀ \ T.markedSet t₁)

end TSys

namespace TSys

private theorem sysAux_exists_pos_lb {α : Type*} [Finite α] (P : α → Prop) (f : α → ℝ)
    (hf : ∀ a, P a → 0 < f a) : ∃ γ > 0, ∀ a, P a → γ ≤ f a := by
  classical
  let := Fintype.ofFinite α
  by_cases hS : (univ.filter P).Nonempty
  · refine ⟨(univ.filter P).inf' hS f, ?_, fun a ha => ?_⟩
    · change 0 < _
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact hf i (mem_filter.1 hi).2
    · exact Finset.inf'_le f (mem_filter.2 ⟨mem_univ _, ha⟩)
  · refine ⟨1, one_pos, fun a ha => ?_⟩
    exact absurd ⟨a, mem_filter.2 ⟨mem_univ _, ha⟩⟩ hS

private theorem sysAux_common_den {ι : Type*} [Finite ι] (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hrat : ∀ i, ∃ q : ℚ, μ i = q) :
    ∃ (D : ℕ) (c : ι → ℕ), 0 < D ∧ ∀ i, (c i : ℝ) = μ i * D := by
  classical
  let := Fintype.ofFinite ι
  choose q hq using hrat
  refine ⟨∏ i, (q i).den, fun i => (q i).num.toNat * ∏ j ∈ univ.erase i, (q j).den, ?_, ?_⟩
  · exact Finset.prod_pos fun i _ => (q i).den_pos
  · intro i
    have hq0 : 0 ≤ q i := by
      have := hμ i
      rw [hq i] at this
      exact_mod_cast this
    have hnum : (0 : ℤ) ≤ (q i).num := Rat.num_nonneg.2 hq0
    rw [← Finset.prod_erase_mul _ _ (mem_univ i)]
    simp only [Nat.cast_mul, Nat.cast_prod]
    rw [hq i]
    have h1 : (((q i).num.toNat : ℕ) : ℝ) = ((q i).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum
    have h2 : ((q i).num : ℝ) = ((q i : ℚ) : ℝ) * ((q i).den : ℝ) := by
      exact_mod_cast (Rat.mul_den_eq_num (q i)).symm
    rw [h1, h2]
    ring

end TSys

private theorem sysAux_bdd {m : ℕ} (hm : 1 ≤ m) : BddAbove (AValues m) := by
  classical
  refine ⟨1, ?_⟩
  rintro a ⟨-, N, C, k, I, hN, hI⟩
  have h1 := hI ⟨0, hm⟩
  have h2 : (C.activity k (I.u ⟨0, hm⟩) (I.v ⟨0, hm⟩) : ℝ) ≤ N := by
    have : C.activity k (I.u ⟨0, hm⟩) (I.v ⟨0, hm⟩) ≤ N := by
      unfold Sweep.activity
      exact (card_filter_le _ _).trans_eq (by simp)
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  exact le_of_mul_le_mul_right (by linarith : a * N ≤ 1 * N) hNpos

namespace TSys

/-- Perturb the abscissae of a finite list of points so that they are distinct,
while preserving separation of marked and unmarked points near each original slope. -/
private theorem exists_perturbed_sweep {ι : Type*} [Finite ι] {n N : ℕ}
    (T : TSys ι n) (hv : T.Valid) (π : Fin N → ι) :
    ∃ (C : Sweep (Fin N)) (η : ℝ), 0 < η ∧
      (∀ t t', t < t' → η ≤ T.s t' - T.s t) ∧
      ∀ (t : Fin n) (σ : ℝ), T.s t ≤ σ → σ ≤ T.s t + η → ∀ r r' : Fin N,
        T.Mk t (π r) → ¬ T.Mk t (π r') → C.val r' σ < C.val r σ := by
  classical
  let := Fintype.ofFinite ι
  let V : Fin n → ι → ℝ := fun t i => T.s t * T.x i - T.y i
  obtain ⟨γ, hγ, hγle⟩ := sysAux_exists_pos_lb
    (fun p : Fin n × ι × ι => T.Mk p.1 p.2.1 ∧ ¬ T.Mk p.1 p.2.2)
    (fun p => V p.1 p.2.1 - V p.1 p.2.2) (by
      rintro ⟨t, i, i'⟩ ⟨h1, h2⟩
      simp only [TSys.Mk, not_lt] at h1 h2
      simp only [V]
      linarith)
  obtain ⟨g, hg, hgle⟩ := sysAux_exists_pos_lb (fun p : Fin n × Fin n => p.1 < p.2)
    (fun p => T.s p.2 - T.s p.1) (by
      rintro ⟨t, t'⟩ h
      have := hv.hs h
      simp only
      linarith)
  obtain ⟨δ, hδ, hδle⟩ := sysAux_exists_pos_lb (fun p : ι × ι => p.1 ≠ p.2)
    (fun p => |T.x p.1 - T.x p.2|) (by
      rintro ⟨i, i'⟩ h
      exact abs_pos.2 (sub_ne_zero.2 (fun h' => h (hv.hx h'))))
  obtain ⟨R, hR1, hxR, hsR⟩ : ∃ R : ℝ, 1 ≤ R ∧ (∀ i, |T.x i| ≤ R) ∧ ∀ t, |T.s t| ≤ R := by
    have hX : 0 ≤ ∑ i, |T.x i| := sum_nonneg fun i _ => abs_nonneg _
    have hS : 0 ≤ ∑ t, |T.s t| := sum_nonneg fun t _ => abs_nonneg _
    refine ⟨1 + ∑ i, |T.x i| + ∑ t, |T.s t|, by linarith, fun i => ?_, fun t => ?_⟩
    · have := single_le_sum (fun i _ => abs_nonneg (T.x i)) (mem_univ i)
      linarith
    · have := single_le_sum (fun t _ => abs_nonneg (T.s t)) (mem_univ t)
      linarith
  obtain ⟨η, hη, hηg, hη1, hηR⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ g ∧ η ≤ 1 ∧ η * R ≤ γ / 4 := by
    have hR0 : 0 < R := by linarith
    refine ⟨min (min g 1) (γ / (4 * R)), lt_min (lt_min hg one_pos) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    calc min (min g 1) (γ / (4 * R)) * R ≤ γ / (4 * R) * R :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le
      _ = γ / 4 := by field_simp
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  obtain ⟨ε, hε, hεδ, hεγ⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε * N < δ ∧ (R + 1) * (ε * N) < γ / 4 := by
    have hR0 : 0 < R + 1 := by linarith
    set E := min δ (γ / (4 * (R + 1))) with hE
    have hEpos : 0 < E := lt_min hδ (div_pos hγ (by linarith))
    have h1 : E / (2 * (N + 1)) * N < E := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    refine ⟨E / (2 * (N + 1)), by positivity, h1.trans_le (min_le_left _ _), ?_⟩
    calc (R + 1) * (E / (2 * (N + 1)) * N) < (R + 1) * E := mul_lt_mul_of_pos_left h1 hR0
      _ ≤ (R + 1) * (γ / (4 * (R + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hR0.le
      _ = γ / 4 := by field_simp
  have hrN : ∀ r : Fin N, (0 : ℝ) ≤ (r : ℕ) ∧ ((r : ℕ) : ℝ) ≤ N :=
    fun r => ⟨Nat.cast_nonneg _, by exact_mod_cast r.isLt.le⟩
  have hxinj : Function.Injective fun r : Fin N => T.x (π r) + ε * ((r : ℕ) : ℝ) := by
    intro r r' h
    simp only at h
    by_cases hπ : π r = π r'
    · rw [hπ] at h
      have h1 : ε * ((r : ℕ) : ℝ) = ε * ((r' : ℕ) : ℝ) := add_left_cancel h
      have h2 : ((r : ℕ) : ℝ) = ((r' : ℕ) : ℝ) := mul_left_cancel₀ hε.ne' h1
      exact Fin.ext (by exact_mod_cast h2)
    · exfalso
      have h1 := hδle (π r, π r') hπ
      simp only at h1
      have h2 : T.x (π r) - T.x (π r') = ε * ((r' : ℕ) : ℝ) - ε * ((r : ℕ) : ℝ) := by linarith
      rw [h2] at h1
      have h3 : |ε * ((r' : ℕ) : ℝ) - ε * ((r : ℕ) : ℝ)| ≤ ε * N := by
        obtain ⟨a1, a2⟩ := hrN r
        obtain ⟨b1, b2⟩ := hrN r'
        rw [abs_le]
        constructor <;> nlinarith
      linarith
  let C : Sweep (Fin N) := ⟨fun r => T.x (π r) + ε * ((r : ℕ) : ℝ), fun r => T.y (π r), hxinj⟩
  have hval : ∀ (t : Fin n) (σ : ℝ), T.s t ≤ σ → σ ≤ T.s t + η → ∀ r : Fin N,
      |C.val r σ - V t (π r)| < γ / 2 := by
    intro t σ h1 h2 r
    have hexp : C.val r σ - V t (π r) =
        (σ - T.s t) * T.x (π r) + σ * (ε * ((r : ℕ) : ℝ)) := by
      simp only [Sweep.val, C, V]
      ring
    rw [hexp]
    have hA : |(σ - T.s t) * T.x (π r)| ≤ η * R := by
      rw [abs_mul]
      apply mul_le_mul _ (hxR _) (abs_nonneg _) hη.le
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hσ : |σ| ≤ R + 1 := by
      have := hsR t
      rw [abs_le] at this ⊢
      constructor <;> linarith
    have hB : |σ * (ε * ((r : ℕ) : ℝ))| ≤ (R + 1) * (ε * N) := by
      rw [abs_mul]
      apply mul_le_mul hσ _ (abs_nonneg _) (by linarith)
      rw [abs_of_nonneg (mul_nonneg hε.le (hrN r).1)]
      exact mul_le_mul_of_nonneg_left (hrN r).2 hε.le
    calc _ ≤ |(σ - T.s t) * T.x (π r)| + |σ * (ε * ((r : ℕ) : ℝ))| := abs_add_le _ _
      _ ≤ η * R + (R + 1) * (ε * N) := add_le_add hA hB
      _ < γ / 2 := by linarith
  have hsep : ∀ (t : Fin n) (σ : ℝ), T.s t ≤ σ → σ ≤ T.s t + η → ∀ r r' : Fin N,
      T.Mk t (π r) → ¬ T.Mk t (π r') → C.val r' σ < C.val r σ := by
    intro t σ h1 h2 r r' hr hr'
    have a1 := hval t σ h1 h2 r
    have a2 := hval t σ h1 h2 r'
    have a3 := hγle (t, π r, π r') ⟨hr, hr'⟩
    simp only at a3
    rw [abs_lt] at a1 a2
    linarith [a1.1, a2.2]
  exact ⟨C, η, hη, fun t t' ht => hηg.trans (hgle (t, t') ht), hsep⟩

private theorem sysAux_sweep {ι : Type*} [Fintype ι] {n : ℕ} (T : TSys ι n)
    (hv : T.Valid) (hrank : T.FixedRank) (D : ℕ) (c : ι → ℕ) (hc : ∀ i, (c i : ℝ) = T.μ i * D)
    {l : ℕ} (hl : 1 ≤ l) (I : SIntervals n l) :
    ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (J : Intervals C l), (N : ℝ) = D * T.mass univ ∧
      ∀ j, (D : ℝ) * T.act (I.t₀ j) (I.t₁ j) ≤ C.activity k (J.u j) (J.v j) := by
  classical
  let N : ℕ := Fintype.card (Σ i, Fin (c i))
  let e : (Σ i, Fin (c i)) ≃ Fin N := Fintype.equivFin _
  let π : Fin N → ι := fun r => (e.symm r).1
  have hcard : ∀ U : Finset ι,
      (((univ.filter fun r => π r ∈ U).card : ℕ) : ℝ) = D * T.mass U := by
    intro U
    have h1 : (univ.filter fun r => π r ∈ U).card =
        (U.sigma fun i => (univ : Finset (Fin (c i)))).card := by
      apply Finset.card_equiv e.symm
      intro r
      simp [π]
    rw [h1, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    push_cast
    simp only [hc, TSys.mass, Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hN : (N : ℝ) = D * T.mass univ := by
    have := hcard univ
    simpa using this
  obtain ⟨C, η, hη, hηsep, hsep⟩ := exists_perturbed_sweep T hv π
  let Kt : Fin n → ℕ := fun t => (univ.filter fun r => π r ∈ T.markedSet t).card
  have hK : ∀ t t', Kt t = Kt t' := by
    intro t t'
    have h1 := hcard (T.markedSet t)
    have h2 := hcard (T.markedSet t')
    have h3 := hrank t t'
    have : ((Kt t : ℕ) : ℝ) = Kt t' := by
      simp only [Kt]
      rw [h1, h2, h3]
    exact_mod_cast this
  have hmemM : ∀ t i, i ∈ T.markedSet t ↔ T.Mk t i := by
    intro t i
    simp [TSys.markedSet]
  have hmark : ∀ (t : Fin n) (σ : ℝ), T.s t ≤ σ → σ ≤ T.s t + η → ∀ r : Fin N,
      r ∈ C.marked (Kt t) σ ↔ T.Mk t (π r) := by
    intro t σ h1 h2 r
    simp only [Sweep.marked, mem_filter, mem_univ, true_and, Kt]
    constructor
    · intro h
      by_contra hr
      refine absurd h (not_lt.2 (card_le_card ?_))
      intro r' hr'
      simp only [mem_filter, mem_univ, true_and] at hr' ⊢
      exact hsep t σ h1 h2 r' r ((hmemM t _).1 hr') hr
    · intro hr
      apply card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨r, by simp [hmemM, hr], by simp⟩
      · intro r' hr'
        simp only [mem_filter, mem_univ, true_and] at hr' ⊢
        rw [hmemM]
        by_contra hr''
        exact lt_asymm hr' (hsep t σ h1 h2 r r' hr hr'')
  let Fbad : Finset ℝ := (univ : Finset (Fin N × Fin N)).image
    fun p => (C.y p.1 - C.y p.2) / (C.x p.1 - C.x p.2)
  have hgen : ∀ σ, σ ∉ Fbad → C.Generic σ := by
    intro σ hσ a b hab
    by_contra hne
    apply hσ
    simp only [Fbad, mem_image, mem_univ, true_and, Prod.exists]
    refine ⟨a, b, ?_⟩
    have hx : C.x a - C.x b ≠ 0 := sub_ne_zero.2 (fun h => hne (C.hx h))
    simp only [Sweep.val] at hab
    rw [div_eq_iff hx]
    linear_combination (-1 : ℝ) * hab
  have hpick : ∀ lo hi : ℝ, lo < hi → ∃ σ, lo < σ ∧ σ < hi ∧ C.Generic σ := by
    intro lo hi h
    obtain ⟨σ, hσ, hσF⟩ := (Set.Ioo_infinite h).exists_notMem_finset Fbad
    exact ⟨σ, hσ.1, hσ.2, hgen σ hσF⟩
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨hh, hhpos, hjh⟩ : ∃ hh : ℝ, 0 < hh ∧
      ∀ j : Fin l, (2 * ((j : ℕ) : ℝ) + 2) * hh ≤ η := by
    refine ⟨η / (2 * l + 2), by positivity, fun j => ?_⟩
    have hj : ((j : ℕ) : ℝ) + 1 ≤ l := by exact_mod_cast j.isLt
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hsmono := hv.hs.monotone
  have hu : ∀ j : Fin l, ∃ σ, T.s (I.t₀ j) + 2 * ((j : ℕ) : ℝ) * hh < σ ∧
      σ < T.s (I.t₀ j) + (2 * ((j : ℕ) : ℝ) + 1) * hh ∧ C.Generic σ :=
    fun j => hpick _ _ (by nlinarith)
  have hv' : ∀ j : Fin l, ∃ σ, T.s (I.t₁ j) + (2 * ((j : ℕ) : ℝ) + 1) * hh < σ ∧
      σ < T.s (I.t₁ j) + (2 * ((j : ℕ) : ℝ) + 2) * hh ∧ C.Generic σ :=
    fun j => hpick _ _ (by nlinarith)
  choose u hu1 hu2 hu3 using hu
  choose v hv1 hv2 hv3 using hv'
  have hlt : ∀ j, u j < v j := by
    intro j
    have := hsmono (I.le j)
    linarith [hu2 j, hv1 j]
  let J : Intervals C l :=
    { u := u
      v := v
      gen_u := hu3
      gen_v := hv3
      lt := hlt
      disj := fun j j' hjj' => by
        have h1 := hsmono (I.disj j j' hjj')
        have h2 : (j : ℕ) < (j' : ℕ) := hjj'
        have h3 : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast h2
        have h4 : (2 * ((j : ℕ) : ℝ) + 2) * hh ≤ 2 * ((j' : ℕ) : ℝ) * hh := by nlinarith
        linarith [hv2 j, hu1 j'] }
  have hwit : ∀ (j : Fin l) (t : Fin n), I.t₀ j ≤ t → t ≤ I.t₁ j →
      ∃ σ, u j ≤ σ ∧ σ ≤ v j ∧ C.Generic σ ∧ T.s t ≤ σ ∧ σ ≤ T.s t + η := by
    intro j t ht0 ht1
    have hj := hjh j
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    rcases ht0.lt_or_eq with hlt' | heq
    · obtain ⟨σ, h1, h2, h3⟩ := hpick (T.s t) (T.s t + hh) (by linarith)
      have hg1 := hηsep (I.t₀ j) t hlt'
      have hs1 := hsmono ht1
      refine ⟨σ, ?_, ?_, h3, h1.le, ?_⟩
      · nlinarith [hu2 j]
      · nlinarith [hv1 j]
      · nlinarith
    · subst heq
      refine ⟨u j, le_rfl, (hlt j).le, hu3 j, ?_, ?_⟩
      · nlinarith [hu1 j]
      · nlinarith [hu2 j]
  refine ⟨N, C, Kt (I.t₀ ⟨0, hl⟩), J, hN, fun j => ?_⟩
  have hk : ∀ t, Kt (I.t₀ ⟨0, hl⟩) = Kt t := fun t => hK _ _
  rw [TSys.act, ← hcard]
  unfold Sweep.activity
  norm_cast
  apply card_le_card
  intro r hr
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  obtain ⟨t, t', h1, h2, h3, h4, hm, hnm⟩ := hr
  obtain ⟨σ, hσ1, hσ2, hσg, hσ3, hσ4⟩ := hwit j t h1 h2
  obtain ⟨σ', hσ1', hσ2', hσg', hσ3', hσ4'⟩ := hwit j t' h3 h4
  refine ⟨σ, σ', hσ1, hσ2, hσ1', hσ2', hσg, hσg', ?_, ?_⟩
  · rw [hk t, hmark t σ hσ3 hσ4]
    exact hm
  · rw [hk t', hmark t' σ' hσ3' hσ4']
    exact hnm

end TSys

theorem TSys.exists_act_le_A {ι : Type*} [Fintype ι] {n : ℕ} (T : TSys ι n)
    (hv : T.Valid) (hrat : T.Rat) (hrank : T.FixedRank) {l : ℕ} (hl : 1 ≤ l)
    (I : SIntervals n l) :
    ∃ j, T.act (I.t₀ j) (I.t₁ j) ≤ A l * T.mass univ := by
  classical
  obtain ⟨j₀, -, hj₀⟩ := univ.exists_min_image (fun j => T.act (I.t₀ j) (I.t₁ j))
    (univ_nonempty_iff.2 ⟨⟨0, hl⟩⟩)
  refine ⟨j₀, ?_⟩
  have hM0 : 0 ≤ T.mass univ := sum_nonneg fun i _ => hv.hμ i
  have hact0 : 0 ≤ T.act (I.t₀ j₀) (I.t₁ j₀) := sum_nonneg fun i _ => hv.hμ i
  have hact_le : T.act (I.t₀ j₀) (I.t₁ j₀) ≤ T.mass univ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hv.hμ i)
  rcases hM0.eq_or_lt with hM | hM
  · rw [← hM] at hact_le ⊢
    simpa using hact_le
  obtain ⟨D, c, hD, hc⟩ := TSys.sysAux_common_den T.μ hv.hμ hrat
  obtain ⟨N, C, k, J, hN, hJ⟩ := TSys.sysAux_sweep T hv hrank D c hc hl I
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  have hmem : T.act (I.t₀ j₀) (I.t₁ j₀) / T.mass univ ∈ AValues l := by
    refine ⟨div_nonneg hact0 hM.le, N, C, k, J, by exact_mod_cast hNpos, fun j => ?_⟩
    rw [hN]
    calc T.act (I.t₀ j₀) (I.t₁ j₀) / T.mass univ * (D * T.mass univ)
        = D * T.act (I.t₀ j₀) (I.t₁ j₀) := by field_simp
      _ ≤ D * T.act (I.t₀ j) (I.t₁ j) :=
          mul_le_mul_of_nonneg_left (hj₀ j (mem_univ _)) hDpos.le
      _ ≤ _ := hJ j
  have hle := le_csSup (sysAux_bdd hl) hmem
  rw [div_le_iff₀ hM] at hle
  exact hle

end Halving
