/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Codes
public import LeanPool.OrdinaryChowla.Direct.Observable
public import LeanPool.OrdinaryChowla.Direct.Waves
public import LeanPool.OrdinaryChowla.Gram.Choice
public import LeanPool.OrdinaryChowla.Ladder.Windows
public import LeanPool.OrdinaryChowla.Sieve.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous quantitative estimates for a fixed source -/

@[expose] public section

/-! ## A dictionary for interval cuts with arbitrary unit phases -/

section

open Finset Real
open Chowla.Levels Chowla.Raise

namespace Chowla.Direct

private theorem log_card_dictionary {n m h : ℕ} (hn : 0 < n) (hm : 0 < m)
    {η C : ℝ} (hh : 2 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 < C)
    (hn' : log n ≤ C * size h (η / 2)) (hm' : (m : ℝ) ≤ 9 / η) :
    log ((n : ℝ) * (m * m * ((h + 1 : ℝ) * (h + 1)))) ≤
      (3 * C + 26) * size h η := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hh0 : (0 : ℝ) < h := zero_lt_one.trans_le hh1
  have hr := one_le_size hh hη hη1
  have he := log_nonneg ((le_div_iff₀ hη).mpr (by simpa using hη1) : 1 ≤ 1 / η)
  have hl := log_nonneg hh1
  have h2 : log 2 ≤ 2 := (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  have h9 : log 9 ≤ 9 := (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)).trans (by norm_num)
  have hu : size h (η / 2) ≤ 3 * size h η := by
    unfold size
    rw [show 1 / (η / 2) = 2 * (1 / η) by ring,
      log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
    linarith
  have hv : log m ≤ 10 * size h η := by
    refine (log_le_log hm0 hm').trans ?_
    unfold size
    rw [show 9 / η = 9 * (1 / η) by ring, log_mul (by norm_num) (by positivity)]
    linarith
  have ht : log ((h : ℝ) + 1) ≤ 3 * size h η := by
    refine (log_le_log (by positivity) (by linarith : (h : ℝ) + 1 ≤ 2 * h)).trans ?_
    rw [log_mul (by norm_num) hh0.ne']
    unfold size
    linarith
  rw [log_mul hn0.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_mul hm0.ne' hm0.ne', log_mul (by positivity) (by positivity)]
  linarith only [hn', hv, ht, mul_le_mul_of_nonneg_left hu hC.le]

variable {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}

/-- Record an uncut orbit, a unit phase, and two cut endpoints. -/
private theorem piece_parameters (hA : A.tests = Set.range v) (h : ℕ)
    (a : A.system.atoms) :
    ∃ x : X, ∃ z : {z : ℂ // ‖z‖ ≤ 1}, ∃ l r : Fin (h + 1),
      ∀ t : ℕ, t < h → a.val t = if l.val ≤ t ∧ t < r.val then z.val * v x t else 0 := by
  classical
  obtain ⟨a, U, ⟨u, hu, z, hz, I, hI, he⟩, rfl⟩ := a
  rw [hA] at hu
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨l, r, hlr, hr, hmem⟩ := cut_on_window h I hI
  refine ⟨x, ⟨z, hz.le⟩, ⟨l, by omega⟩, ⟨r, by omega⟩, ?_⟩
  intro t ht
  change U (t : ℤ) = if l ≤ t ∧ t < r then z * v x t else 0
  rw [he, hmem t (mem_Ico.mpr (by omega))]
  simp

private theorem mul_error {a b x y : ℂ} {η : ℝ}
    (ha : ‖a‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hab : ‖a - b‖ ≤ η / 2) (hxy : ‖x - y‖ ≤ η / 2) :
    ‖a * x - b * y‖ ≤ η := by
  rw [show a * x - b * y = a * (x - y) + (a - b) * y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  linarith [mul_le_of_le_one_left (norm_nonneg (x - y)) ha,
    mul_le_of_le_one_right (norm_nonneg (a - b)) hy]

/-- A logarithmic bound for the orbit labels gives a logarithmic
dictionary of genuine atoms with all the cuts and phases allowed. -/
theorem LogCodes.atomNet (hc : LogCodes v) (hA : A.tests = Set.range v) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      AtomNet A.system h η (C * size h η) := by
  classical
  obtain ⟨C, hC, hcode⟩ := hc
  refine ⟨3 * C + 26, by positivity, ?_⟩
  intro h hh η hη hη1
  choose x z l r hx using piece_parameters hA h
  obtain ⟨n, hn, label, hlabel⟩ := hcode h hh (η / 2) (by positivity) (by linarith)
  obtain ⟨m, hm, hm', phase, hphase⟩ := disk_labels hη hη1
  let Y := Fin n × (Fin m × Fin m) × (Fin (h + 1) × Fin (h + 1))
  let tag (a : A.system.atoms) : Y := (label (x a), phase (z a), l a, r a)
  obtain ⟨S, hS, hrep⟩ := finite_representatives tag
  let D := S.image (fun a : A.system.atoms => a.val)
  let a₀ : A.system.atoms := ⟨0, A.system.zero⟩
  have hD : D.Nonempty := by
    obtain ⟨b, hb, _⟩ := hrep a₀
    exact ⟨b.val, mem_image_of_mem _ hb⟩
  refine ⟨D, hD, ?_, ?_, ?_⟩
  · have hcard : D.card ≤ Fintype.card Y := card_image_le.trans hS
    have hn0 := (label (x a₀)).isLt
    have hlog := log_card_dictionary (by omega : 0 < n) hm hh hη hη1 hC hn hm'
    have hD0 : (0 : ℝ) < D.card := by exact_mod_cast card_pos.mpr hD
    exact (log_le_log hD0 (Nat.cast_le.mpr hcard)).trans (by simpa [Y] using hlog)
  · rintro _ hd
    obtain ⟨a, _, rfl⟩ := mem_image.mp hd
    exact a.property
  · intro a ha
    let a' : A.system.atoms := ⟨a, ha⟩
    obtain ⟨b, hb, he⟩ := hrep a'
    refine ⟨b.val, mem_image_of_mem _ hb, fun t ht => ?_⟩
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    obtain ⟨he₃, he₄⟩ := Prod.mk.inj he₂
    obtain ⟨he₅, he₆⟩ := Prod.mk.inj he₄
    change ‖b.val t - a'.val t‖ ≤ η
    rw [hx b t ht, hx a' t ht, he₅, he₆]
    split
    · have hu : v (x a') ∈ A.tests := hA.symm ▸ Set.mem_range_self _
      exact mul_error (z b).property (A.bound hu _) (hphase _ _ he₃) (hlabel _ _ he₁ t ht)
    · simpa using hη.le

end Chowla.Direct

end

/-! ## Orbit labels give the dictionaries for the two prime bands -/

section

open Real Filter
open Chowla.Levels Chowla.Raise

namespace Chowla.Direct

variable {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}

/-- One can take the exponent two at every fixed positive mesh. -/
theorem LogCodes.polyNet (hc : LogCodes v) (hA : A.tests = Set.range v) :
    Gram.PolyNet A.system := by
  obtain ⟨C, hC, hnet⟩ := hc.atomNet hA
  refine ⟨A.relative, fun η hη => ⟨2, ?_⟩⟩
  let ε := min η 1
  have hε : 0 < ε := lt_min hη zero_lt_one
  have hlog : Tendsto (fun h : ℕ => log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (2 * C),
    hlog.eventually_ge_atTop (1 + log (1 / ε))] with h hh hL hE
  obtain ⟨D, hD, hn, hm, ha⟩ := hnet h hh ε hε (min_le_right _ _)
  refine ⟨D, hD, hn.trans ?_, hm, ?_⟩
  · have hsize : size h ε ≤ 2 * log h := by unfold size; linarith
    have hpos : 0 ≤ log (h : ℝ) := by linarith
    refine (mul_le_mul_of_nonneg_left hsize hC.le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hL hpos]
  · intro a h
    obtain ⟨b, hb, hclose⟩ := ha a h
    exact ⟨b, hb, fun i hi => (hclose i hi).trans (min_le_left _ _)⟩

/-- The mesh can also shrink as the reciprocal of any permitted entropy
budget R. The single explicit condition describes the required room. -/
theorem LogCodes.smallNet (hc : LogCodes v) (hA : A.tests = Set.range v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ) (R : ℝ), 2 ≤ h → 1 ≤ R →
      C * (1 + log h + log R) ≤ R → Gram.SmallNet A.system h R := by
  obtain ⟨C, hC, hnet⟩ := hc.atomNet hA
  refine ⟨4 + 2 * C, by positivity, ?_⟩
  intro h R hh hR hhR
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hε : 0 < 1 / R := by positivity
  have hε1 : 1 / R ≤ 1 := by rw [div_le_iff₀ hr]; simpa
  refine Gram.small_of_atom A.relative (hnet h hh _ hε hε1) hε.le ?_ le_rfl
  have hu := one_le_size hh hε hε1
  have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  simp only [size, one_div, inv_inv] at hu ⊢
  linarith only [hu, hl, hhR]

theorem Family.polyNet {ι : Type*} [Finite ι] (W : ι → Family)
    (hc : ∀ i, LogCodes (W i).word) : Gram.PolyNet (Family.source W).system :=
  let _ := Fintype.ofFinite ι
  (Family.logCodes W hc).polyNet rfl

end Chowla.Direct

end

/-! ## Freezing observables before choosing the witness class

The retained observable on each model can be tested along every orbit.
The approximation in the inverse theorem is paid just once, at the
choice of the family. The entropy estimates for this family can later
be used at arbitrarily fine meshes.
-/

section

open OAI.Erdos3 Real

namespace Chowla.Direct

/-- A model of polynomial orbits with a variable observable. -/
structure ModelFamily where
  /-- Choices of observable on the model. -/
  Observable : Type
  /-- Parameters that can vary while the observable stays fixed. -/
  Param : Type
  /-- Complex sequence produced by an observable and a parameter. -/
  word : Observable → Param → ℤ → ℂ
  bounded : ∀ a x t, ‖word a x t‖ ≤ 1
  affine : ∀ a x (u : ℤ) (p : ℕ), 0 < p →
    ∃ y, ∀ n, word a y n = word a x (u + p * n)
  freeze : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ D : Finset Observable, ∀ a, ∃ b ∈ D, ∀ x n, ‖word a x n - word b x n‖ ≤ ε

namespace ModelFamily

/-- Family of words obtained by holding the observable fixed. -/
def fixed (T : ModelFamily) (a : T.Observable) : Family where
  Param := T.Param
  word := T.word a
  bounded := T.bounded a
  affine := T.affine a

variable {ι : Type*} (T : ι → ModelFamily)

/-- Availability of one of the original tests, before freezing. -/
def Represents (u : ℤ → ℂ) : Prop :=
  ∃ i, ∃ a : (T i).Observable, ∃ x : (T i).Param, (T i).word a x = u

/-- Finite set of selected observables for each model. -/
abbrev Selection := ∀ i, Finset (T i).Observable

/-- Family with the chosen model and selected observable fixed. -/
def picked (D : Selection T) (i : Σ i, ↥(D i)) : Family :=
  (T i.1).fixed i.2.val

/-- Test source using just the selected observables. -/
def source (D : Selection T) : Wave.Source := Family.source (picked T D)

/-- Every represented sequence admits a uniform approximation from the selection. -/
def Covers (D : Selection T) (ε : ℝ) : Prop :=
  ∀ u, Represents T u → ∃ w ∈ (source T D).tests, ∀ n, ‖u n - w n‖ ≤ ε

theorem exists_selection {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D : Selection T, Covers T D ε := by
  choose D hD using fun i => (T i).freeze ε hε hε1
  refine ⟨D, ?_⟩
  rintro _ ⟨i, a, x, rfl⟩
  obtain ⟨b, hb, he⟩ := hD i a
  exact ⟨_, Family.mem_source (picked T D) ⟨i, ⟨b, hb⟩⟩ x, he x⟩

variable {T} {D : Selection T}

/-- No additional cost in the correlation other than the original
uniform approximation. -/
theorem Covers.inverseOn {ε δ κ : ℝ} (h : Covers T D ε) (s M : ℕ) (hM : 0 < M)
    (hinv : Sieve.InverseOn s M δ κ (Represents T)) :
    Sieve.InverseOn s M δ (κ - ε) (fun w => w ∈ (source T D).tests) := by
  intro f hf hG
  obtain ⟨u, hu, hc⟩ := hinv f hf hG
  obtain ⟨w, hw, hclose⟩ := h u hu
  refine ⟨w, hw, ?_⟩
  have hQ : (Finset.Ico 0 (M : ℤ)).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have herr := norm_finiteCorrelation_sub_le hQ f u w hf (fun n _ => hclose n)
  have hsub := (norm_sub_norm_le _ _).trans herr
  linarith

theorem source_codes [Finite ι] (D : Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a)) :
    LogCodes (Family.value (picked T D)) :=
  let _ := Fintype.ofFinite ι
  Family.logCodes _ (fun i => hc i.1 i.2.val)

theorem source_net [Finite ι] (D : Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a)) :
    Gram.PolyNet (source T D).system :=
  let _ := Fintype.ofFinite ι
  (source_codes D hc).polyNet rfl

theorem source_direct {d c : ℕ} {p : ℝ} (D : Selection T) (hd : 1 ≤ d) (hp : 0 ≤ p)
    (h : ∀ i, ∀ a : (T i).Observable, ∀ x, CyclicWitness d c p ((T i).word a x)) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ M : ℕ, 0 < M → Extract.Direct (source T D).integer (d + 1) M
      (exp (-p)) (exp (-((p + C) ^ C))) := by
  obtain ⟨C, hC, hdet⟩ := exists_source_direct d hd c
  refine ⟨C, hC, hdet p hp _ ?_⟩
  rintro _ ⟨_ | ⟨⟨i, a⟩, x⟩, rfl⟩
  · intro N _ f _ hcor
    exfalso
    apply (exp_pos (-(p + 8))).not_ge
    simpa [Family.value, finiteCorrelation] using hcor
  · exact h i a.val x

end ModelFamily
end Chowla.Direct

end

open OAI.Erdos3 Real Filter

namespace Chowla.Direct

/-- Both kinds of prime bands and the detector can use the same source.
Only the precision in the last estimate is allowed to grow. -/
structure SourceBounds (s : ℕ) (A : Wave.Source) : Prop where
  atomNet : ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
    Raise.AtomNet A.system h η (C * size h η)
  gram : Gram.PolyNet A.system
  ladder : Ladder.Nets A.system
  direct : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, (C : ℝ) ≤ p → ∀ M : ℕ, 0 < M →
    Extract.Direct A.integer (s + 1) M (exp (-p)) (exp (-((p + C) ^ C)))

theorem LogCodes.ladderNets {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}
    (hc : LogCodes v) (hA : A.tests = Set.range v) :
    Ladder.Nets A.system := by
  obtain ⟨C, hC, hnet⟩ := hc.atomNet hA
  refine ⟨4 + 6 * C, by positivity, ?_⟩
  have hlog : Tendsto (fun h : ℕ => log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop 1] with m hm hl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hm1
  have hη : 0 < 1 / (m : ℝ) := by positivity
  have hη1 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_iff₀ hm0, one_mul]; exact hm1
  refine Gram.loose_of_atom A.relative (hnet m hm _ hη hη1) hη.le ?_
  have hu := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  simp only [size, one_div, inv_inv]
  nlinarith

/-- All uncut tests have a single complexity budget. The direct
estimate is therefore uniform at every sufficiently high precision. -/
theorem source_bounds_of_codes {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}
    {s c : ℕ} (hs : 1 ≤ s) (hc : LogCodes v) (hA : A.tests = Set.range v)
    (q : ℝ) (hw : ∀ p : ℝ, q ≤ p → ∀ u ∈ A.tests, CyclicWitness s c p u) :
    SourceBounds s A := by
  refine ⟨hc.atomNet hA, hc.polyNet hA, hc.ladderNets hA, ?_⟩
  obtain ⟨B, hB, hd⟩ := exists_source_direct s hs c
  let C := max B ⌈q⌉₊
  have hBC : B ≤ C := le_max_left _ _
  have hqC : q ≤ (C : ℝ) := (Nat.le_ceil q).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨C, hB.trans hBC, ?_⟩
  intro p hp M hM F U hF hU hcor
  have hp0 : 0 ≤ p := (Nat.cast_nonneg C).trans hp
  refine (exp_le_exp.mpr (neg_le_neg ?_)).trans
    (hd p hp0 A (hw p (hqC.trans hp)) M hM F U hF hU hcor)
  have h1 : 1 ≤ p + (B : ℝ) :=
    (show (1 : ℝ) ≤ B by exact_mod_cast (show 1 ≤ B by omega)).trans
      (le_add_of_nonneg_left hp0)
  exact (pow_le_pow_right₀ h1 hBC).trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr hBC) _) _)

theorem ModelFamily.source_bounds {ι : Type*} [Finite ι] {T : ι → ModelFamily}
    {s c : ℕ} (hs : 1 ≤ s) (D : ModelFamily.Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a))
    (q : ℝ) (hw : ∀ p : ℝ, q ≤ p → ∀ i, ∀ a : (T i).Observable, ∀ x,
      CyclicWitness s c p ((T i).word a x)) :
    SourceBounds s (ModelFamily.source T D) := by
  let _ := Fintype.ofFinite ι
  apply source_bounds_of_codes (c := c) hs (ModelFamily.source_codes D hc) rfl q
  rintro p hp _ ⟨_ | ⟨⟨i, a⟩, x⟩, rfl⟩
  · intro N _ f _ hcor
    exfalso
    apply (exp_pos (-(p + 8))).not_ge
    simpa [Family.value, finiteCorrelation] using hcor
  · exact hw p hp i a.val x

end Chowla.Direct
