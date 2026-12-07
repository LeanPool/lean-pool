/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.NivenEquivalence
public import LeanPool.FiniteStateNormality.Agafonov.RealNormality
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import LeanPool.FiniteStateNormality.Agafonov.AdaptiveEmbedding
public import LeanPool.FiniteStateNormality.Agafonov.FiniteKLSeparation
public import LeanPool.FiniteStateNormality.Agafonov.RationalLogScore

/-!
# Affine block tests and multi-head capital

The joint affine normality and adaptive Schnorr–Stimm papers use the same pre-read
wager but different position updates. A test counts starting parameters, including
windows extending beyond the counting horizon.
-/

@[expose] public section



namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

noncomputable section

/-- Relative frequency on the first physical times or ranks. -/
def frequency (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical
  exact ((Finset.range N).filter P).card / (N : ℝ)

/-- Joint occurrence of words on at most h distinct positive slopes. -/
def JointNormal {b : ℕ} (h : ℕ) (x : ℕ → Fin b) : Prop :=
  ∀ r, 0 < r → r ≤ h → ∀ a : Fin r → ℕ, (∀ i, 0 < a i) → StrictMono a →
    ∀ (c : Fin r → ℤ) (w : Fin r → List (Fin b)), (∀ i, w i ≠ []) →
    Tendsto (frequency fun t => ∀ i, ∃ n : ℕ, (n : ℤ) = a i * (t : ℤ) + c i ∧
      prefixList (fun j => x (n + j)) (w i).length = w i)
      atTop (𝓝 (((b : ℝ) ^ (∑ i, (w i).length))⁻¹))

/-- Joint normality at every finite order. -/
def JointAll {b : ℕ} (x : ℕ → Fin b) : Prop := ∀ h, 0 < h → JointNormal h x

/-- Nonnegative normalized capital exceeds an exponential along a cofinal subsequence. -/
def ExponentialGain (d : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ N, ∃ n ≥ N, c ^ n ≤ d n

/-- Full adaptive predimension on a single tape. -/
def DimensionNormal {b : ℕ} (h : ℕ) (x : ℕ → Fin b) : Prop := adim h {x} = 1

/-- Absence of success at the fair parameter. -/
def AdaptiveRandom {b : ℕ} (h : ℕ) (x : ℕ → Fin b) : Prop :=
  ∀ q (G : AdaptiveMultiheadGambler (Fin b) (Fin q) (h - 1)),
    ¬ Success G.finiteNormalizedCapital x

/-- Monotonicity under removal of tracks. -/
def AffineOrderStatement : Prop :=
  ∀ {b h k} {x : ℕ → Fin b}, h ≤ k → JointNormal k x → JointNormal h x

/-- The ordinary normality test and the one-slope affine test agree. -/
def OneSlopeStatement : Prop :=
  ∀ {b}, 2 ≤ b → ∀ x : ℕ → Fin b, JointNormal 1 x ↔ IsNormal x

/-- A nonuniform conditional target at a positive-mass context permits a
strictly positive rational table with positive expected log gain. -/
def ConditionalPredictionStatement : Prop :=
  ∀ m k : ℕ, 2 ≤ k → ∀ p : Fin m → Fin k → ℝ,
    (∀ i a, 0 ≤ p i a) → (∑ i, ∑ a, p i a) = 1 →
    (∃ i a, (k : ℝ) * p i a ≠ ∑ v, p i v) →
    ∃ Q : Fin m → Fin k → ℚ, (∀ i a, 0 < Q i a) ∧ (∀ i, ∑ a, Q i a = 1) ∧
      0 < ∑ i, ∑ a, p i a * Real.log ((k : ℝ) * Q i a)

/-- Schnorr–Stimm equivalence and the upper exponential winner for a failed test. -/
def AffineGamblingStatement : Prop :=
  ∀ {b h}, 2 ≤ b → 0 < h → ∀ x : ℕ → Fin b,
    (JointNormal h x ↔ dimH h {x} = 1) ∧
    (JointNormal h x ↔ ∀ t q (G : MultiheadGambler (Fin b) (Fin t) (Fin q) (h - 1)),
      BddAbove (Set.range (G.normalizedCapital x))) ∧
    (¬ JointNormal h x → ∃ t q, ∃ G : MultiheadGambler (Fin b) (Fin t) (Fin q) (h - 1),
      ExponentialGain (G.normalizedCapital x))

/-- The infimum over all head counts, on the same tape. -/
def AllHeadGamblingStatement : Prop :=
  ∀ b, 2 ≤ b → ∀ x : ℕ → Fin b,
    (dimMH {x} = 1 ↔ JointAll x) ∧
    (JointAll x ↔ ∀ k t q (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k),
      BddAbove (Set.range (G.normalizedCapital x)))

/-- The strict affine hierarchy on binary tapes. -/
def AffineHierarchyStatement : Prop :=
  ∀ h, 0 < h → ∃ x : ℕ → Fin 2, JointNormal h x ∧ ¬ JointNormal (h + 1) x

/-- Normalize a nonnegative row by its positive total mass. -/
private def conditionalRow {k : ℕ} (r : Fin k → ℝ) (mass : ℝ)
    (hr : ∀ a, 0 ≤ r a) (hmass : mass = ∑ a, r a)
    (hmass_pos : 0 < mass) : LetterDistribution k where
  prob a := r a / mass
  nonneg a := div_nonneg (hr a) hmass_pos.le
  sum_eq_one := by
    calc
      (∑ a : Fin k, r a / mass) =
          (∑ a : Fin k, r a) * mass⁻¹ := by
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
      _ = mass * mass⁻¹ := by rw [hmass]
      _ = 1 := mul_inv_cancel₀ hmass_pos.ne'

/-- A nonuniform conditional row has strictly positive divergence from the
uniform law. The Hellinger lower bound for finite-alphabet KL proves strictness. -/
private theorem conditionalRow_klBits_pos {k : ℕ} (hk : 0 < k)
    (r : Fin k → ℝ) (mass : ℝ) (hr : ∀ a, 0 ≤ r a)
    (hmass : mass = ∑ a, r a) (hmass_pos : 0 < mass)
    (hne : ∃ a, (k : ℝ) * r a ≠ mass) :
    0 < ((conditionalRow r mass hr hmass hmass_pos).klBits
      (LetterDistribution.uniform k hk)).toReal := by
  classical
  rcases hne with ⟨a, hne⟩
  let μ := conditionalRow r mass hr hmass hmass_pos
  let α := LetterDistribution.uniform k hk
  have hα : α.FullSupport := by
    intro v
    change 0 < (k : ℝ)⁻¹
    exact inv_pos.mpr (by exact_mod_cast hk)
  have hkR : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hk)
  have hcoord : μ.prob a ≠ α.prob a := by
    intro heq
    apply hne
    have heq' : r a / mass = (k : ℝ)⁻¹ := by
      simpa [μ, α, conditionalRow, LetterDistribution.uniform] using heq
    field_simp [hmass_pos.ne', hkR] at heq'
    simpa [mul_comm] using heq'
  have hroot : Real.sqrt (μ.prob a) ≠ Real.sqrt (α.prob a) := by
    intro heq
    apply hcoord
    have hsquare := congrArg (fun x : ℝ => x ^ 2) heq
    have hμsq : Real.sqrt (μ.prob a) ^ 2 = μ.prob a :=
      Real.sq_sqrt (μ.nonneg a)
    have hαsq : Real.sqrt (α.prob a) ^ 2 = α.prob a :=
      Real.sq_sqrt (hα a).le
    rw [hμsq, hαsq] at hsquare
    exact hsquare
  have hterm :
      0 < (Real.sqrt (μ.prob a) - Real.sqrt (α.prob a)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hroot)
  have hsep :
      0 < ∑ v : Fin k, (Real.sqrt (μ.prob v) - Real.sqrt (α.prob v)) ^ 2 :=
    lt_of_lt_of_le hterm
      (Finset.single_le_sum
        (fun v _ => sq_nonneg (Real.sqrt (μ.prob v) - Real.sqrt (α.prob v)))
        (Finset.mem_univ a))
  have hKLsum :
      0 < ∑ v : Fin k, μ.prob v * Real.log (μ.prob v / α.prob v) :=
    lt_of_lt_of_le hsep (μ.sqrt_distance_le_KL_sum α hα)
  have hfin : μ.klBits α ≠ ⊤ :=
    μ.klBits_ne_top_of_fullSupport_right α hα
  rw [μ.klBits_finite_value α hfin]
  exact div_pos hKLsum (Real.log_pos (by norm_num))

/-- Rational conditional prediction for the multi-head Schnorr–Stimm theorem,
Section 5.2, Lemma 5.2: a nonuniform conditional row permits positive expected
log gain. The other contexts use the uniform rational law. -/
theorem conditionalPrediction : ConditionalPredictionStatement := by
  classical
  intro m k hk p hp _ hnonuniform
  have hkpos : 0 < k := by omega
  rcases hnonuniform with ⟨i, a, hneq⟩
  let mass : ℝ := ∑ v : Fin k, p i v
  have hmass_nonneg : 0 ≤ mass := by
    dsimp [mass]
    exact Finset.sum_nonneg (fun v _ => hp i v)
  have hpa_le : p i a ≤ mass := by
    dsimp [mass]
    exact Finset.single_le_sum (fun v _ => hp i v) (Finset.mem_univ a)
  have hmass_pos : 0 < mass := by
    rcases lt_or_ge 0 mass with hpos | hnonpos
    · exact hpos
    · have hzero : mass = 0 := le_antisymm hnonpos hmass_nonneg
      have hpzero : p i a = 0 :=
        le_antisymm (by simpa [hzero] using hpa_le) (hp i a)
      have hsumzero : (∑ v : Fin k, p i v) = 0 := by
        simpa [mass] using hzero
      exact (hneq (by simp [hpzero, hsumzero])).elim
  have hmass_eq : mass = ∑ v : Fin k, p i v := rfl
  let μ : LetterDistribution k :=
    conditionalRow (fun v => p i v) mass (fun v => hp i v) hmass_eq hmass_pos
  let α : LetterDistribution k := LetterDistribution.uniform k hkpos
  have hα : α.FullSupport := by
    intro v
    change 0 < (k : ℝ)⁻¹
    exact inv_pos.mpr (by exact_mod_cast hkpos)
  have hklpos : 0 < (μ.klBits α).toReal :=
    conditionalRow_klBits_pos hkpos (fun v => p i v) mass
      (fun v => hp i v) hmass_eq hmass_pos ⟨a, hneq⟩
  obtain ⟨N, _hN, hcover⟩ :=
    LetterDistribution.exists_finite_rational_score_cover hkpos α hα
      ((μ.klBits α).toReal / 2) (div_pos hklpos (by norm_num))
  obtain ⟨j, hj⟩ := hcover μ
  let β : LetterDistribution k := LetterDistribution.rationalGridLaw hkpos N j
  have hscore' :
      (μ.klBits α).toReal - (μ.klBits α).toReal / 2 <
        LetterDistribution.logScore μ β α := by
    simpa [β] using hj
  have hhalf : 0 < (μ.klBits α).toReal / 2 := div_pos hklpos (by norm_num)
  have hhalfEq :
      (μ.klBits α).toReal - (μ.klBits α).toReal / 2 =
        (μ.klBits α).toReal / 2 := by
    ring
  rw [hhalfEq] at hscore'
  have hscore : 0 < LetterDistribution.logScore μ β α :=
    lt_trans hhalf hscore'
  have hβ : β.FullSupport := by
    simpa [β] using LetterDistribution.rationalGridLaw_fullSupport hkpos N j
  have hβrat (v : Fin k) : ∃ q : ℚ, (q : ℝ) = β.prob v := by
    simpa [β] using LetterDistribution.rationalGridLaw_rational hkpos N j v
  let qr : Fin k → ℚ := fun v => Classical.choose (hβrat v)
  have hqr (v : Fin k) : (qr v : ℝ) = β.prob v :=
    Classical.choose_spec (hβrat v)
  have hqrpos (v : Fin k) : 0 < qr v := by
    have hreal : (0 : ℝ) < (qr v : ℝ) := by
      rw [hqr v]
      exact hβ v
    exact_mod_cast hreal
  have hqr_sum : (∑ v : Fin k, qr v) = 1 := by
    have hreal : (∑ v : Fin k, (qr v : ℝ)) = 1 := by
      calc
        _ = ∑ v : Fin k, β.prob v := by
          apply Finset.sum_congr rfl
          intro v _
          exact hqr v
        _ = 1 := β.sum_eq_one
    exact_mod_cast hreal
  let Q : Fin m → Fin k → ℚ :=
    fun t v => if t = i then qr v else (k : ℚ)⁻¹
  have hkQpos : (0 : ℚ) < k := by
    exact_mod_cast hkpos
  have hkQ : (k : ℚ) ≠ 0 := hkQpos.ne'
  have hkR : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hkpos)
  have hQpos : ∀ t v, 0 < Q t v := by
    intro t v
    by_cases ht : t = i
    · simpa [Q, ht] using hqrpos v
    · simpa [Q, ht] using (inv_pos.mpr hkQpos)
  have hQsum : ∀ t, ∑ v : Fin k, Q t v = 1 := by
    intro t
    by_cases ht : t = i
    · subst t
      simpa [Q] using hqr_sum
    · simp only [Q, ite_eq_right ht]
      have hconst : (∑ v : Fin k, (1 : ℚ)) = (k : ℚ) := by
        simp
      calc
        (∑ v : Fin k, (k : ℚ)⁻¹) =
            ∑ v : Fin k, (1 : ℚ) * (k : ℚ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro v _
          simp
        _ = (∑ v : Fin k, (1 : ℚ)) * (k : ℚ)⁻¹ := by
          rw [Finset.sum_mul]
        _ = (k : ℚ) * (k : ℚ)⁻¹ := by rw [hconst]
        _ = 1 := mul_inv_cancel₀ hkQ
  have hQsel (v : Fin k) : (Q i v : ℝ) = β.prob v := by
    simp [Q, hqr v]
  have hQother (t : Fin m) (ht : t ≠ i) (v : Fin k) :
      (Q t v : ℝ) = (k : ℝ)⁻¹ := by
    simp [Q, ht]
  have harg (v : Fin k) :
      (k : ℝ) * (Q i v : ℝ) = β.prob v / α.prob v := by
    rw [hQsel v]
    change (k : ℝ) * β.prob v = β.prob v / (k : ℝ)⁻¹
    field_simp [hkR]
  have hscoreSum :
      Real.log 2 * LetterDistribution.logScore μ β α =
        ∑ v : Fin k, μ.prob v * Real.log (β.prob v / α.prob v) := by
    unfold LetterDistribution.logScore
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
  have hpi (v : Fin k) : p i v = mass * μ.prob v := by
    dsimp [μ, conditionalRow]
    field_simp [hmass_pos.ne']
  have hrow :
      (∑ v : Fin k, p i v * Real.log ((k : ℝ) * (Q i v : ℝ))) =
        mass * Real.log 2 * LetterDistribution.logScore μ β α := by
    calc
      _ = ∑ v : Fin k,
          mass * (μ.prob v * Real.log (β.prob v / α.prob v)) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hpi v, harg v]
        ring
      _ = mass * ∑ v : Fin k,
          μ.prob v * Real.log (β.prob v / α.prob v) := by
        rw [Finset.mul_sum]
      _ = mass * (Real.log 2 * LetterDistribution.logScore μ β α) := by
        rw [hscoreSum]
      _ = _ := by ring
  have hzero (t : Fin m) (ht : t ≠ i) :
      (∑ v : Fin k, p t v * Real.log ((k : ℝ) * (Q t v : ℝ))) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [hQother t ht v]
    simp [hkR]
  have htotal :
      (∑ t : Fin m, ∑ v : Fin k, p t v * Real.log ((k : ℝ) * (Q t v : ℝ))) =
        mass * Real.log 2 * LetterDistribution.logScore μ β α := by
    calc
      _ = (∑ v : Fin k, p i v * Real.log ((k : ℝ) * (Q i v : ℝ))) +
          ∑ t ∈ Finset.univ.erase i,
            ∑ v : Fin k, p t v * Real.log ((k : ℝ) * (Q t v : ℝ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      _ = mass * Real.log 2 * LetterDistribution.logScore μ β α := by
        have hrest :
            (∑ t ∈ Finset.univ.erase i,
              ∑ v : Fin k, p t v * Real.log ((k : ℝ) * (Q t v : ℝ))) = 0 := by
          apply Finset.sum_eq_zero
          intro t ht
          exact hzero t (Finset.ne_of_mem_erase ht)
        rw [hrest, add_zero]
        exact hrow
  refine ⟨Q, hQpos, hQsum, ?_⟩
  rw [htotal]
  exact mul_pos (mul_pos hmass_pos (Real.log_pos (by norm_num))) hscore


open Classical in
/-- Joint affine normality is preserved when the permitted number of
distinct positive-slope tracks is decreased.  This is R1 in §2.1
of the joint affine normality characterization. -/
theorem affineOrder : AffineOrderStatement := by
  intro b h k x hle hnormal
  unfold JointNormal at hnormal ⊢
  intro r hrpos hrle a ha hstrict c w hwords
  exact hnormal r hrpos (Nat.le_trans hrle hle) a ha hstrict c w hwords


open Classical in
private theorem list_count_eq_range_filter (q : ℕ → Bool) (N : ℕ) :
    (List.range N).countP q = ((Finset.range N).filter fun n => q n = true).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, Finset.range_add_one, Finset.filter_insert]
    cases h : q N <;> simp [h, ih]

open Classical in
private theorem frequency_word_eq {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (N : ℕ) :
    frequency (fun t => prefixList (fun j => x (t+j)) w.length = w) N =
      (blockCount x w N : ℝ) / N := by
  classical
  unfold frequency blockCount
  rw [list_count_eq_range_filter]
  exact congrArg (fun S : Finset ℕ => (S.card : ℝ) / (N : ℝ)) (by
    ext t
    simp)

open Classical in
private theorem jointNormal_one_isNormal {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (hx : JointNormal 1 x) : IsNormal x := by
  apply (isNormal_iff_blockFrequency_tendsto (by omega)).mpr
  intro w
  by_cases hw : w = []
  · subst w
    have h : (fun n : ℕ => (blockCount x [] n : ℝ) / (n : ℝ)) =ᶠ[atTop]
        (fun _ => (1 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      rw [← frequency_word_eq]
      have e : (fun t => prefixList (fun j => x (t+j)) ([] : List (Fin b)).length = []) =
          (fun _ => True) := by
        funext t
        simp [prefixList]
      rw [e]
      simp only [frequency, Finset.filter_true, Finset.card_range]
      exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)))
    simpa using (tendsto_const_nhds.congr' h.symm)
  · have ha : StrictMono (fun _ : Fin 1 => (1 : ℕ)) := by
      intro i j hij
      have hi : i = j := Subsingleton.elim _ _
      exact (ne_of_lt hij hi).elim
    have H := hx 1 (by decide) le_rfl (fun _ => 1) (fun _ => by decide) ha
      (fun _ => 0) (fun _ => w) (fun _ => hw)
    have eq : (fun t : ℕ => ∀ i : Fin 1, ∃ n : ℕ, (n : ℤ) = 1 * (t : ℤ) + 0 ∧
        prefixList (fun j => x (n+j)) w.length = w) =
        (fun t => prefixList (fun j => x (t+j)) w.length = w) := by
      funext t
      apply propext
      constructor
      · intro ht
        obtain ⟨n,hn,hnw⟩ := ht 0
        have hnt : n = t := by omega
        simpa [hnt] using hnw
      · intro ht _
        exact ⟨t, by simp, ht⟩
    change Tendsto (frequency (fun t => ∀ i : Fin 1, ∃ n : ℕ, (n : ℤ) =
      1 * (t : ℤ) + 0 ∧ prefixList (fun j => x (n+j)) w.length = w)) atTop _ at H
    rw [eq] at H
    have eqf : frequency (fun t => prefixList (fun j => x (t+j)) w.length = w) =
        (fun n => (blockCount x w n : ℝ) / (n : ℝ)) := funext (frequency_word_eq x w)
    rw [eqf] at H
    simpa only [Fin.sum_univ_one] using H


/-! Progression frequencies follow by testing a fixed observable of
long aligned blocks and then summing over the parameter phases. -/

private theorem long_block_frequency {b : ℕ} (hb : 0 < b)
    {x : ℕ → Fin b} (hx : IsNormal x) (w : List (Fin b)) {K : ℕ}
    (hK : 0 < K) (hw : w.length ≤ K) (s : ℕ) :
    Tendsto (fun n : ℕ => (stepBlockCount x w K s n : ℝ)/n) atTop
      (𝓝 (((b:ℝ)^w.length)⁻¹)) := by
  classical
  let F (u : List (Fin b)) : ℝ := finiteBlockIndicator w u 0
  let α : LetterDistribution b := .uniform b hb
  have hl := tendsto_finsetSum (Finset.univ : Finset (Fin K → Fin b))
    (fun u _ => (hx.stepBlockFrequency_tendsto hb (List.ofFn u) (by simpa using hK) s)
      |>.mul_const (F (List.ofFn u)))
  simp only [List.length_ofFn] at hl
  have H : (∑ u : Fin K → Fin b, (((b:ℝ)^K)⁻¹)*F (List.ofFn u)) =
      (((b:ℝ)^w.length)⁻¹) := by
    simpa only [α, F, LetterDistribution.uniform_wordMass, List.length_ofFn] using
      α.expect_finiteBlockIndicator w 0 (by simpa using hw)
  rw [H] at hl
  apply hl.congr
  intro n
  have R := sampledWindowSum_eq_counts x K s K n F
  have E : (∑ i ∈ Finset.range n, F (prefixList (fun j => x (s+i*K+j)) K)) =
      (stepBlockCount x w K s n : ℝ) := by
    rw [stepBlockCount,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [F]
    rw [finiteBlockIndicator_prefix _ w K 0 (by simpa using hw)]
    simp [blockIndicator]
  rw [E] at R
  rw [R,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  ring

open Classical in
/-- Normal sliding words have their uniform law on every positive stride. -/
theorem normal_progression_frequency {b : ℕ} (hb : 0 < b)
    {x : ℕ → Fin b} (hx : IsNormal x) (w : List (Fin b)) (hw : 0 < w.length)
    (d s : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (stepBlockCount x w d s n : ℝ)/n) atTop
      (𝓝 (((b:ℝ)^w.length)⁻¹)) := by
  let m := w.length
  let K := m*d
  let P : ℝ := (((b:ℝ)^w.length)⁻¹)
  have hK : 0<K := Nat.mul_pos hw hd
  have hlen : w.length≤K := Nat.le_mul_of_pos_right _ hd
  have hm := tendsto_finsetSum (Finset.range m)
    (fun j _ => long_block_frequency hb hx w hK hlen (s+j*d))
  have E (n : ℕ) : stepBlockCount x w d s (n*m) =
      ∑ j ∈ Finset.range m, stepBlockCount x w K (s+j*d) n := by
    simp only [stepBlockCount]
    rw [sum_range_mul_eq_blocks,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    dsimp [K]
    simp only [Nat.add_mul, Nat.mul_assoc]
    ac_rfl
  have hl : Tendsto (fun n : ℕ => (stepBlockCount x w d s (n*m) : ℝ)/n)
      atTop (𝓝 ((m:ℝ)*P)) := by
    simpa only [E,Nat.cast_sum,Finset.sum_div,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,P] using hm
  have hg (i j : ℕ) (h : i≤j) : stepBlockCount x w d s i ≤ stepBlockCount x w d s j ∧
      stepBlockCount x w d s j ≤ stepBlockCount x w d s i+(j-i) := by
    have Q := stepBlockCount_add x w d s i (j-i)
    rw [Nat.add_sub_of_le h] at Q
    have S := stepBlockCount_le x w d (s+i*d) (j-i)
    omega
  have H := frequency_tendsto_of_multiples (stepBlockCount x w d s) hw ((m:ℝ)*P) hg hl
  have ne : (m:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hw)
  change Tendsto _ _ (𝓝 ((m:ℝ)*P/(m:ℝ))) at H
  simpa only [mul_comm (m:ℝ) P,mul_div_cancel_right₀ _ ne,P] using H
open Classical in
private theorem shifted_indicator_sliding (P Q : ℕ → Prop) (q : ℕ)
    (eq : ∀ t, P (t + q) ↔ Q t) (p : ℝ)
    (lim : Tendsto (frequency Q) atTop (𝓝 p)) :
    Tendsto (frequency P) atTop (𝓝 p) := by
  classical
  let f (R : ℕ → Prop) (n : ℕ) := ∑ t ∈ Finset.range n, (if R t then 1 else 0 : ℕ)
  have F (R : ℕ → Prop) : frequency R = fun n => (f R n : ℝ)/n := by
    funext n
    change _ = (↑(∑ t ∈ Finset.range n, (if R t then 1 else 0 : ℕ)):ℝ)/n
    rw [Finset.sum_boole]
    rfl
  rw [F] at lim ⊢
  refine frequency_tendsto_of_bounded_difference _ _ (q:ℝ) p ?_ lim
  intro n
  have hsplit : f P (q+n)=f P q+f Q n := by
    dsimp only [f]
    rw [Finset.sum_range_add]
    change f P q + _ = _
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    simp [Nat.add_comm q t, eq]
  have hsplit' : f P (q+n)=f P n+∑ t ∈ Finset.range q,(if P (n+t) then 1 else 0 : ℕ) := by
    dsimp only [f]
    rw [Nat.add_comm q n, Finset.sum_range_add]
  have bound (n : ℕ) : (∑ t ∈ Finset.range q, (if P (n+t) then 1 else 0 : ℕ))≤q := by
    calc
      _ ≤ ∑ _t ∈ Finset.range q, (1:ℕ) := Finset.sum_le_sum (fun t _ => by split <;> omega)
      _ = q := by simp
  have base : f P q≤q := by simpa [f] using bound 0
  have lo : (f P n:ℝ)-f Q n≤q := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show f P n≤q+f Q n by have := bound n; omega)
  have hi : -(q:ℝ)≤(f P n:ℝ)-f Q n := by
    apply neg_le_sub_iff_le_add.mpr
    exact_mod_cast (show f Q n≤f P n+q by have := bound n; omega)
  exact abs_le.mpr ⟨hi,lo⟩

open Classical in
private theorem normal_integer_frequency {b : ℕ} (hb : 0 < b)
    {x : ℕ → Fin b} (hx : IsNormal x) (w : List (Fin b)) (hw : 0 < w.length)
    (d : ℕ) (hd : 0 < d) (c : ℤ) :
    Tendsto (frequency fun t => ∃ n : ℕ, (n:ℤ) = (d:ℤ)*(t:ℤ)+c ∧
      prefixList (fun j => x (n+j)) w.length=w) atTop (𝓝 (((b:ℝ)^w.length)⁻¹)) := by
  classical
  let q := (-c).toNat
  let s := ((d:ℤ)*(q:ℤ)+c).toNat
  have dq : q≤d*q := Nat.le_mul_of_pos_left _ hd
  have hs : (s:ℤ)=(d:ℤ)*(q:ℤ)+c := by
    dsimp [s]
    apply Int.toNat_of_nonneg
    have H : (q:ℤ) ≤ (d:ℤ)*(q:ℤ) := by exact_mod_cast dq
    have Q : -c ≤ (q:ℤ) := by
      by_cases T : 0 ≤ -c
      · exact le_of_eq (Int.toNat_of_nonneg T).symm
      · exact le_trans (by omega) (Int.natCast_nonneg q)
    omega
  let Q (t : ℕ) := prefixList (fun j => x ((s+t*d)+j)) w.length=w
  apply shifted_indicator_sliding _ Q q
  · intro t
    have pos : ((d:ℤ)*((t+q:ℕ):ℤ)+c) = ((s+t*d:ℕ):ℤ) := by
      push_cast
      rw [hs]
      ring
    rw [pos]
    constructor
    · rintro ⟨n, en, h⟩
      have E : n=s+t*d := by exact_mod_cast en
      simpa only [Q,E] using h
    · intro h
      exact ⟨s+t*d,rfl,h⟩
  · convert normal_progression_frequency hb hx w hw d s hd using 1
    funext n
    rw [frequency, stepBlockCount, ← Finset.sum_boole]
    congr 1
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp [Q,blockIndicator]

open Classical in
/-- A one-track affine test is a positive-stride test with one integer offset. -/
theorem normal_joint_singleton {b : ℕ} (hb : 0 < b) {x : ℕ → Fin b} (hx : IsNormal x) :
    JointNormal 1 x := by
  intro r hr hr' a ha _ c w hw
  obtain rfl : r=1 := by omega
  have H := normal_integer_frequency hb hx (w 0)
    (List.length_pos_iff.mpr (hw 0)) (a 0) (ha 0) (c 0)
  simpa only [Fin.forall_fin_one, Fin.sum_univ_one] using H

open Classical in
/-- Ordinary sliding normality is equivalent to every one-slope affine test. -/
theorem oneSlope : OneSlopeStatement := by
  intro b hb x
  exact ⟨jointNormal_one_isNormal hb x, normal_joint_singleton (by omega)⟩

end

end Agafonov.Algthermo
