/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.FunProp
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.LinearCombination
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Push
meta import Mathlib.Tactic.Ring
public import LeanPool.MandelbrotLocalConnectivity.Shrink
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Chains of passages and the ray of the sibling

Section 21 of [Jas26b] (pages 124-130).

* `Julia.lemma_21_1`: Lemma 21.1, the area bound for the components of `{Re G > 1}` and `{Re G <
  -1}`.
* `Julia.lemma_21_2`: Lemma 21.2, the inverse estimate.
* `prop_21_3`: Proposition 21.3, the variation of `τ` along a chain of `m` passages (`chain_core`
  is its proof).
* `exists_num`: every comparison "for large `p`" in the proof of Proposition 21.5.
* `Ray.prop_21_5`: Proposition 21.5, `|T - q| < q^{1/4}` on the ray of the sibling from the depth
  `n(q-4)` on.

The results of the paper that these proofs use are the fields of three structures: `Root` (Section
18), `Julia` (the
filled Julia set, 18.1, 18.4) and `Ray` (Sections 2, 14, 16, 17, 20). Each field names its source.

Differences from the proofs in the paper: in Lemma 21.1 no simple closed polygon and no Jordan
curve is used, but
continuous logarithms (`Line`, `Same`, `Julia.transfer`); in Lemma 21.2 an area estimate replaces
Koebe's theorem. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace MLC.Chains

/-- `osc` of a real function on `[a,b]`, as in Section 21.3. -/
noncomputable def osc (f : ℝ → ℝ) (a b : ℝ) : ℝ := sSup (f '' Icc a b) - sInf (f '' Icc a b)

section osc
variable {f g : ℝ → ℝ} {a b : ℝ}

lemma exists_max (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ t ∈ Icc a b, sSup (f '' Icc a b) = f t ∧ ∀ s ∈ Icc a b, f s ≤ f t := by
  obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hf
  exact ⟨t, ht, IsGreatest.csSup_eq ⟨mem_image_of_mem f ht, by rintro _ ⟨s, hs, rfl⟩; exact h hs⟩,
      fun s hs => h hs⟩

lemma exists_min (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ t ∈ Icc a b, sInf (f '' Icc a b) = f t ∧ ∀ s ∈ Icc a b, f t ≤ f s := by
  obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hf
  exact ⟨t, ht, IsLeast.csInf_eq ⟨mem_image_of_mem f ht, by rintro _ ⟨s, hs, rfl⟩; exact h hs⟩,
      fun s hs => h hs⟩

lemma osc_le_iff (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {r : ℝ} :
    osc f a b ≤ r ↔ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f s - f t ≤ r := by
  obtain ⟨p, hp, hp', hpm⟩ := exists_max hab hf
  obtain ⟨n, hn, hn', hnm⟩ := exists_min hab hf
  rw [osc, hp', hn']
  exact ⟨fun h s hs t ht => by linarith [hpm s hs, hnm t ht], fun h => h p hp n hn⟩

lemma sub_le_osc (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : f s - f t ≤ osc f a b := (osc_le_iff hab hf).1 le_rfl s hs t ht

lemma osc_nonneg (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) : 0 ≤ osc f a b := by
  simpa using sub_le_osc hab hf (left_mem_Icc.2 hab) (left_mem_Icc.2 hab)

lemma osc_mono (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) : osc f c d ≤ osc f a b := by
  have hs := Icc_subset_Icc hac hdb
  exact (osc_le_iff hcd (hf.mono hs)).2 fun s h t h' => sub_le_osc hab hf (hs h) (hs h')

end osc

/-- The conclusion of Lemma 21.2 for one path `x`, `y = Φ_j(x)`, on the interval `[a,b]`, with the
error `R`:
`osc Re x ≤ R` or (21.1). -/
def Alt (x y : ℝ → ℂ) (R a b : ℝ) : Prop :=
  osc (fun t => (x t).re) a b ≤ R ∨ ∀ t ∈ Icc a b,
    -sSup ((fun t => (y t).re) '' Icc a b) - R ≤ (x t).re ∧
    (x t).re ≤ -sInf ((fun t => (y t).re) '' Icc a b) + R

/-- pointwise form of `Alt` for real functions -/
def AltR (X Y : ℝ → ℝ) (R a b : ℝ) : Prop :=
  (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, X s - X t ≤ R) ∨ ∀ t ∈ Icc a b,
    (∃ s ∈ Icc a b, -Y s - R ≤ X t) ∧ ∃ s ∈ Icc a b, X t ≤ -Y s + R

lemma Alt.real {x y : ℝ → ℂ} {R a b : ℝ} (hab : a ≤ b) (hx : ContinuousOn x (Icc a b))
    (hy : ContinuousOn y (Icc a b)) (h : Alt x y R a b) :
    AltR (fun t => (x t).re) (fun t => (y t).re) R a b := by
  have hx' : ContinuousOn (fun t => (x t).re) (Icc a b) := continuous_re.comp_continuousOn hx
  have hy' : ContinuousOn (fun t => (y t).re) (Icc a b) := continuous_re.comp_continuousOn hy
  rcases h with h | h
  · exact Or.inl ((osc_le_iff hab hx').1 h)
  · obtain ⟨p, hp, hp', -⟩ := exists_max hab hy'
    obtain ⟨n, hn, hn', -⟩ := exists_min hab hy'
    rw [hp', hn'] at h
    exact Or.inr fun t ht => ⟨⟨p, hp, (h t ht).1⟩, ⟨n, hn, (h t ht).2⟩⟩

lemma AltR.neg {X Y : ℝ → ℝ} {R a b : ℝ} (h : AltR X Y R a b) :
    AltR (fun t => -X t) (fun t => -Y t) R a b := by
  rcases h with h | h
  · exact Or.inl fun s hs t ht => by linarith [h t ht s hs]
  · refine Or.inr fun t ht => ?_
    obtain ⟨⟨s, hs, h1⟩, ⟨s', hs', h2⟩⟩ := h t ht
    exact ⟨⟨s', hs', by linarith⟩, ⟨s, hs, by linarith⟩⟩

/-- the subinterval `I''` of the proof: a maximum point, and `T` drops by exactly `c` -/
lemma exists_drop {T : ℝ → ℝ} {a b c : ℝ} (hT : ContinuousOn T (Icc a b)) (hc : 0 ≤ c)
    {p n : ℝ} (hp : p ∈ Icc a b) (hn : n ∈ Icc a b) (hpn : c ≤ T p - T n) :
    ∃ a' b' r, a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ p ∈ Icc a' b' ∧ r ∈ Icc a' b' ∧ T r = T p - c ∧
      ∀ t ∈ Icc a' b', T p - c ≤ T t := by
  rcases le_total p n with h | h
  · have hsub : Icc p n ⊆ Icc a b := Icc_subset_Icc hp.1 hn.2
    have hcl : IsClosed (Icc p n ∩ T ⁻¹' {T p - c}) :=
      (hT.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hne : (Icc p n ∩ T ⁻¹' {T p - c}).Nonempty := by
      obtain ⟨r, hr, h'⟩ := intermediate_value_Icc' h (hT.mono hsub)
        (show T p - c ∈ Icc (T n) (T p) from ⟨by linarith, by linarith⟩)
      exact ⟨r, hr, h'⟩
    have hbd : BddBelow (Icc p n ∩ T ⁻¹' {T p - c}) := ⟨p, fun t ht => ht.1.1⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcl.csInf_mem hne hbd
    set r := sInf (Icc p n ∩ T ⁻¹' {T p - c})
    refine ⟨p, r, r, hp.1, h1, h2.trans hn.2, ⟨le_rfl, h1⟩, ⟨h1, le_rfl⟩, h3, fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨r', hr', h'⟩ := intermediate_value_Icc' ht.1
      (hT.mono ((Icc_subset_Icc le_rfl (ht.2.trans h2)).trans hsub))
      (show T p - c ∈ Icc (T t) (T p) from ⟨hlt.le, by linarith⟩)
    have h4 : r ≤ r' := csInf_le hbd ⟨⟨hr'.1, hr'.2.trans (ht.2.trans h2)⟩, h'⟩
    have h5 : r' = t := le_antisymm hr'.2 (ht.2.trans h4)
    rw [h5] at h'
    exact hlt.ne h'
  · have hsub : Icc n p ⊆ Icc a b := Icc_subset_Icc hn.1 hp.2
    have hcl : IsClosed (Icc n p ∩ T ⁻¹' {T p - c}) :=
      (hT.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hne : (Icc n p ∩ T ⁻¹' {T p - c}).Nonempty := by
      obtain ⟨r, hr, h'⟩ := intermediate_value_Icc h (hT.mono hsub)
        (show T p - c ∈ Icc (T n) (T p) from ⟨by linarith, by linarith⟩)
      exact ⟨r, hr, h'⟩
    have hbd : BddAbove (Icc n p ∩ T ⁻¹' {T p - c}) := ⟨p, fun t ht => ht.1.2⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcl.csSup_mem hne hbd
    set r := sSup (Icc n p ∩ T ⁻¹' {T p - c})
    refine ⟨r, p, r, hn.1.trans h1, h2, hp.2, ⟨h2, le_rfl⟩, ⟨le_rfl, h2⟩, h3, fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨r', hr', h'⟩ := intermediate_value_Icc ht.2
      (hT.mono ((Icc_subset_Icc (h1.trans ht.1) le_rfl).trans hsub))
      (show T p - c ∈ Icc (T t) (T p) from ⟨hlt.le, by linarith⟩)
    have h4 : r' ≤ r := le_csSup hbd ⟨⟨(h1.trans ht.1).trans hr'.1, hr'.2⟩, h'⟩
    have h5 : r' = t := le_antisymm (h4.trans ht.1) hr'.1
    rw [h5] at h'
    exact hlt.ne h'

/-- first inequality of (21.5), pointwise: on `[a,b]` the maximum of `X` is at least `i max T - E`
-/
def Up (T X : ℝ → ℝ) (i E a b : ℝ) : Prop := ∃ t ∈ Icc a b, ∀ s ∈ Icc a b, i * T s - E ≤ X t

/-- one step of the induction in Proposition 21.3, for the maximum -/
lemma step {T X Y X' : ℝ → ℝ} {a b R B i : ℝ} (hT : ContinuousOn T (Icc a b)) (hi : 1 ≤ i)
    (hR : 0 < R)
    (hRB : 2 * B ≤ R) (hab : a ≤ b)
    (halt : ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b → AltR X Y R a' b')
    (hX' : ∀ t ∈ Icc a b, T t - Y t - 2 * B ≤ X' t)
    (ih : ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b →
      (∃ s ∈ Icc a' b', ∃ t ∈ Icc a' b', (6 * i - 2) * R ≤ T s - T t) →
      Up T X i ((3 * i ^ 2 - 2 * i) * R) a' b' ∧
      Up (fun t => -T t) (fun t => -X t) i ((3 * i ^ 2 - 2 * i) * R) a' b')
    (hosc : ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, (6 * (i + 1) - 2) * R ≤ T s - T t) :
    Up T X' (i + 1) ((3 * (i + 1) ^ 2 - 2 * (i + 1)) * R) a b := by
  obtain ⟨p, hp, -, hpm⟩ := exists_max hab hT
  obtain ⟨s, hs, n, hn, hsn⟩ := hosc
  have hc : 0 ≤ (6 * i - 2) * R := by nlinarith
  obtain ⟨a', b', r, h1, h2, h3, hp', hr, hTr, hTt⟩ := exists_drop hT hc hp hn
    (by nlinarith [hpm s hs] : (6 * i - 2) * R ≤ T p - T n)
  obtain ⟨⟨t₀, ht₀, h4⟩, ⟨t₁, ht₁, h5⟩⟩ := ih a' b' h1 h2 h3 ⟨p, hp', r, hr, by linarith⟩
  have h4 := h4 p hp'
  have h5 := h5 r hr
  simp only [hTr] at h5
  have hsub := Icc_subset_Icc h1 h3
  rcases halt a' b' h1 h2 h3 with h | h
  · have := h t₀ ht₀ t₁ ht₁
    nlinarith
  · obtain ⟨-, u, hu, h6⟩ := h t₀ ht₀
    refine ⟨u, hsub hu, fun v hv => ?_⟩
    have h7 := hX' u (hsub hu)
    have h8 := hTt u hu
    have h9 : (i + 1) * T v ≤ (i + 1) * T p := mul_le_mul_of_nonneg_left (hpm v hv) (by linarith)
    nlinarith

/-- **Proposition 21.3, quantitative core.** Lemma 21.2 enters through `halt`: its conclusion for
each path
`x i`, `1 ≤ i ≤ m`, on every closed subinterval, with the common error `R`. -/
theorem chain_core {m : ℕ} (hm : 1 ≤ m) {B R a b : ℝ} (hB : 1 ≤ B) (hRB : 2 * B ≤ R) (hab : a ≤ b)
    {τ : ℝ → ℂ} {β x y : ℕ → ℝ → ℂ} (hτ : ContinuousOn τ (Icc a b))
    (hβ : ∀ i ≤ m, ContinuousOn (β i) (Icc a b))
    (hx : ∀ i, 1 ≤ i → i ≤ m → ContinuousOn (x i) (Icc a b))
    (hy : ∀ i, 1 ≤ i → i ≤ m → ContinuousOn (y i) (Icc a b))
    (hβ0 : ∀ t ∈ Icc a b, β 0 t = 0)
    (h1 : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, ‖x i t - τ t + β (i - 1) t‖ ≤ B)
    (h2 : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, ‖y i t - β i t‖ ≤ B)
    (halt : ∀ i, 1 ≤ i → i ≤ m → ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b → Alt (x i) (y i) R a' b') :
    osc (fun t => (τ t).re) a b ≤ osc (fun t => (τ t - β m t).re) a b / (m + 1) + 6 * (m + 1) * R ∧
    ∀ i, 1 ≤ i → i ≤ m → osc (fun t => (β (i - 1) t).re) a b
      ≤ osc (fun t => (τ t).re) a b + osc (fun t => (β i t).re) a b + 4 * B + 2 * R := by
  have hR : 0 < R := by linarith
  have cre {f : ℝ → ℂ} {s : Set ℝ} (hf : ContinuousOn f s) : ContinuousOn (fun t => (f t).re) s :=
    continuous_re.comp_continuousOn hf
  have hT := cre hτ
  have h1r : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, |(x i t).re - (τ t).re + (β (i - 1) t).re| ≤ B :=
    fun i hi hi' t ht => by simpa using (abs_re_le_norm _).trans (h1 i hi hi' t ht)
  have h2r : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, |(y i t).re - (β i t).re| ≤ B :=
    fun i hi hi' t ht => by simpa using (abs_re_le_norm _).trans (h2 i hi hi' t ht)
  have haltR : ∀ i, 1 ≤ i → i ≤ m → ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b →
      AltR (fun t => (x i t).re) (fun t => (y i t).re) R a' b' := fun i hi hi' a' b' ha h hb =>
    (halt i hi hi' a' b' ha h hb).real h ((hx i hi hi').mono (Icc_subset_Icc ha hb))
      ((hy i hi hi').mono (Icc_subset_Icc ha hb))
  constructor
  · -- `X i` for `1 ≤ i ≤ m + 1`
    set X : ℕ → ℝ → ℝ := fun i t => if i ≤ m then (x i t).re else (τ t - β m t).re with hX
    have key : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b →
        (∃ s ∈ Icc a' b', ∃ t ∈ Icc a' b', (6 * (i : ℝ) - 2) * R ≤ (τ s).re - (τ t).re) →
        Up (fun t => (τ t).re) (X i) i ((3 * (i : ℝ) ^ 2 - 2 * i) * R) a' b' ∧
        Up (fun t => -(τ t).re) (fun t => -X i t) i ((3 * (i : ℝ) ^ 2 - 2 * i) * R) a' b' := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        intro _ a' b' ha h hb _
        have hs := Icc_subset_Icc ha hb
        have hx1 : ∀ t ∈ Icc a' b', |(x 1 t).re - (τ t).re| ≤ B := fun t ht => by
          simpa [hβ0 t (hs ht)] using h1r 1 le_rfl hm t (hs ht)
        obtain ⟨p, hp, -, hpm⟩ := exists_max h (hT.mono hs)
        obtain ⟨n, hn, -, hnm⟩ := exists_min h (hT.mono hs)
        simp only [hX, hm, ite_true]
        constructor
        · refine ⟨p, hp, fun s hs' => ?_⟩
          have := abs_le.1 (hx1 p hp); have := hpm s hs'
          push_cast; linarith
        · refine ⟨n, hn, fun s hs' => ?_⟩
          have := abs_le.1 (hx1 n hn); have := hnm s hs'
          push_cast; linarith
      | succ i hi ih =>
        intro hi' a' b' ha h hb hosc
        have him : i ≤ m := by omega
        have ih := ih (by omega)
        have hs := Icc_subset_Icc ha hb
        have hXi : X i = fun t => (x i t).re := by ext t; simp [hX, him]
        rw [hXi] at ih
        have hnext : ∀ t ∈ Icc a' b', |X (i + 1) t - (τ t).re + (y i t).re| ≤ 2 * B :=
            fun t ht => by
          have e2 := abs_le.1 (h2r i hi him t (hs ht))
          rw [abs_le]
          by_cases hlt : i + 1 ≤ m
          · have e1 := abs_le.1 (h1r (i + 1) (by omega) hlt t (hs ht))
            simp only [hX, hlt, ite_true, Nat.add_sub_cancel] at e1 ⊢
            constructor <;> linarith
          · have : i = m := by omega
            subst this
            simp only [hX, hlt, ite_false, sub_re]
            constructor <;> linarith
        have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
        push_cast at hosc ⊢
        constructor
        · exact step (hT.mono hs) hi1 hR hRB h
            (fun a'' b'' h1 h2 h3 => haltR i hi him a'' b'' (ha.trans h1) h2 (h3.trans hb))
            (fun t ht => by linarith [(abs_le.1 (hnext t ht)).1])
            (fun a'' b'' h1 h2 h3 => ih a'' b'' (ha.trans h1) h2 (h3.trans hb)) hosc
        · refine step (Y := fun t => -(y i t).re) (hT.mono hs).neg hi1 hR hRB h
            (fun a'' b'' h1 h2 h3 => (haltR i hi him a'' b'' (ha.trans h1) h2 (h3.trans hb)).neg)
            (fun t ht => by linarith [(abs_le.1 (hnext t ht)).2])
            (fun a'' b'' h1 h2 h3 ho => ?_) ?_
          · obtain ⟨s, hs, t, ht, hst⟩ := ho
            have := ih a'' b'' (ha.trans h1) h2 (h3.trans hb) ⟨t, ht, s, hs, by linarith⟩
            exact ⟨this.2, by simpa using this.1⟩
          · obtain ⟨s, hs, t, ht, hst⟩ := hosc
            exact ⟨t, ht, s, hs, by linarith⟩
    have hm0 : (0 : ℝ) < m + 1 := by positivity
    have hZ : ContinuousOn (fun t => (τ t - β m t).re) (Icc a b) := cre (hτ.sub (hβ m le_rfl))
    have hZ0 := osc_nonneg hab hZ
    obtain ⟨p, hp, hp', hpm⟩ := exists_max hab hT
    obtain ⟨n, hn, hn', hnm⟩ := exists_min hab hT
    have hoT : osc (fun t => (τ t).re) a b = (τ p).re - (τ n).re := by rw [osc, hp', hn']
    rw [hoT]
    rcases le_or_gt ((6 * ((m + 1 : ℕ) : ℝ) - 2) * R) ((τ p).re - (τ n).re) with hbig | hsmall
    · obtain ⟨⟨t, ht, h3⟩, ⟨s, hs, h4⟩⟩ := key (m + 1) (by omega) le_rfl a b le_rfl hab le_rfl
        ⟨p, hp, n, hn, hbig⟩
      have h3 := h3 p hp
      have h4 := h4 n hn
      have hXm : X (m + 1) = fun t => (τ t - β m t).re := by ext t; simp [hX]
      rw [hXm] at h3 h4
      have h5 := sub_le_osc hab hZ ht hs
      have : ((τ p).re - (τ n).re) - 6 * (m + 1) * R ≤ osc (fun t => (τ t - β m t).re)
          a b / (m + 1) := by
        rw [le_div_iff₀ hm0]
        push_cast at h3 h4
        nlinarith
      linarith
    · have := div_nonneg hZ0 hm0.le
      push_cast at hsmall
      nlinarith
  · intro i hi hi'
    have hYc := cre (hy i hi hi')
    have hbc := cre (hβ i hi')
    have hXosc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        (x i s).re - (x i t).re ≤ osc (fun t => (β i t).re) a b + 2 * B + 2 * R := by
      intro s hs t ht
      rcases haltR i hi hi' a b le_rfl hab le_rfl with h | h
      · have := h s hs t ht
        have := osc_nonneg hab hbc
        linarith
      · obtain ⟨-, u, hu, h3⟩ := h s hs
        obtain ⟨⟨v, hv, h4⟩, -⟩ := h t ht
        have h5 := sub_le_osc hab hbc hv hu
        have h6 := abs_le.1 (h2r i hi hi' u hu)
        have h7 := abs_le.1 (h2r i hi hi' v hv)
        simp only at h3 h4 h5
        linarith
    refine (osc_le_iff hab (cre (hβ (i - 1) (by omega)))).2 fun s hs t ht => ?_
    have h3 := hXosc t ht s hs
    have h4 := sub_le_osc hab hT hs ht
    have h5 := abs_le.1 (h1r i hi hi' s hs)
    have h6 := abs_le.1 (h1r i hi hi' t ht)
    linarith

/-! ### A loop that winds around `0` separates `0` from infinity -/

/-- `γ - w` has a continuous logarithm along `[0,1]` that returns to its initial value. -/
def NoWind (γ : ℝ → ℂ) (w : ℂ) : Prop :=
  ∃ ℓ : ℝ → ℂ, ContinuousOn ℓ (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, exp (ℓ t) = γ t - w) ∧ ℓ 1 = ℓ 0

lemma NoWind.move {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (h01 : γ 1 = γ 0) {w w' : ℂ}
    (h : NoWind γ w) (hw : ∀ t ∈ Icc (0 : ℝ) 1, ‖w' - w‖ < ‖γ t - w‖) : NoWind γ w' := by
  obtain ⟨ℓ, h1, h2, h3⟩ := h
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t - w ≠ 0 := fun t ht =>
    norm_pos_iff.1 ((norm_nonneg _).trans_lt (hw t ht))
  have hsl : ∀ t ∈ Icc (0 : ℝ) 1, 1 - (w' - w) / (γ t - w) ∈ slitPlane := fun t ht => by
    refine Or.inl ?_
    have h4 : ‖(w' - w) / (γ t - w)‖ < 1 := by
      rw [norm_div]; exact (div_lt_one ((norm_nonneg _).trans_lt (hw t ht))).2 (hw t ht)
    have := (abs_le.1 (abs_re_le_norm ((w' - w) / (γ t - w)))).2
    simp only [sub_re, one_re]; linarith
  refine ⟨fun t => ℓ t + log (1 - (w' - w) / (γ t - w)), ?_, fun t ht => ?_, ?_⟩
  · refine h1.add (ContinuousOn.clog ?_ hsl)
    have h5 : ContinuousOn (fun t => γ t - w) (Icc 0 1) := hγ.sub continuousOn_const
    have h6 : ContinuousOn (fun t => (w' - w) / (γ t - w)) (Icc 0 1) := ContinuousOn.div₀
        continuousOn_const h5 hne
    exact continuousOn_const.sub h6
  · rw [exp_add, h2 t ht, exp_log (slitPlane_ne_zero (hsl t ht)), mul_sub, mul_one,
      mul_div_cancel₀ _ (hne t ht)]
    ring
  · simp only [h3, h01]

/-- If the continuous path `p` runs from `p 0` to `p 0 + m`, `m ≠ 0` an integer, then the
component of `0` in
the complement of the loop `exp(-2πi p)` is bounded. -/
lemma bounded_component {p : ℝ → ℂ} (hp : ContinuousOn p (Icc 0 1)) {m : ℤ} (hm : m ≠ 0)
    (h01 : p 1 = p 0 + m) :
    Bornology.IsBounded
      (connectedComponentIn ((fun t => exp (-2 * π * I * p t)) '' Icc (0 : ℝ) 1)ᶜ 0) := by
  set γ : ℝ → ℂ := fun t => exp (-2 * π * I * p t) with hγdef
  have hγ : ContinuousOn γ (Icc 0 1) := (continuousOn_const.mul hp).cexp
  have hγ01 : γ 1 = γ 0 := by
    simp only [hγdef, h01]
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-m, by push_cast; ring⟩
  set K := γ '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hγ
  have h0K : (0 : ℂ) ∈ Kᶜ := by rintro ⟨t, -, ht⟩; exact exp_ne_zero _ ht
  -- `0` winds
  have hw0 : ¬ NoWind γ 0 := by
    rintro ⟨ℓ, h1, h2, h3⟩
    have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, (ℓ t + 2 * π * I * p t) / (2 * π * I) = n :=
        fun t ht => by
      have := h2 t ht
      rw [sub_zero] at this
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 this
      refine ⟨n, ?_⟩
      rw [hn, div_eq_iff two_pi_I_ne_zero]; ring
    have hcont : ContinuousOn (fun t => (ℓ t + 2 * π * I * p t) / (2 * π * I)) (Icc 0 1) :=
      (h1.add (continuousOn_const.mul hp)).div_const _
    have hconst : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, (ℓ t + 2 * π * I * p t) / (2 * π * I) =
        (ℓ s + 2 * π * I * p s) / (2 * π * I) := by
      have hpc : IsPreconnected (Icc (0 : ℝ) 1) := isPreconnected_Icc
      choose! n hn using hint
      have hn' : ContinuousOn n (Icc (0 : ℝ) 1) := by
        have : ContinuousOn (fun t => ((n t : ℤ) : ℂ)) (Icc 0 1) := hcont.congr fun t ht => (hn t
            ht).symm
        exact (Complex.isClosedEmbedding_intCast.isInducing.continuousOn_iff).2 this
      intro t ht s hs
      rw [hn t ht, hn s hs, (hpc.image _ hn').subsingleton (Set.mem_image_of_mem _ ht)
          (Set.mem_image_of_mem _ hs)]
    have := hconst 1 (by simp) 0 (by simp)
    rw [div_left_inj₀ two_pi_I_ne_zero, h3, h01] at this
    have h4 : (2 * π * I : ℂ) * m = 0 := by linear_combination this
    rcases mul_eq_zero.1 h4 with h | h
    · exact two_pi_I_ne_zero h
    · exact hm (by exact_mod_cast h)
  -- local constancy
  have hloc : ∀ w ∈ Kᶜ, ∃ ε > 0, ball w ε ⊆ Kᶜ ∧ ∀ w' ∈ ball w ε, (NoWind γ w ↔ NoWind γ w') := by
    intro w hw
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl w hw
    have hfar : ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ ‖γ t - w‖ := fun t ht => by
      by_contra h
      push Not at h
      exact hball (mem_ball_iff_norm.2 h) (mem_image_of_mem γ ht)
    refine ⟨δ / 3, by positivity, (ball_subset_ball (by linarith)).trans hball, fun w' hw' => ?_⟩
    rw [mem_ball_iff_norm] at hw'
    refine ⟨fun h => h.move hγ hγ01 fun t ht => by linarith [hfar t ht], fun h => h.move hγ hγ01
        fun t ht => ?_⟩
    have h1 := hfar t ht
    have h2 : ‖γ t - w‖ ≤ ‖γ t - w'‖ + ‖w' - w‖ := by
      have := norm_add_le (γ t - w') (w' - w); rwa [sub_add_sub_cancel] at this
    rw [norm_sub_rev]; linarith
  by_contra hub
  set C := connectedComponentIn Kᶜ 0
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCK : C ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hopen : ∀ P : Prop, IsOpen {w | w ∈ Kᶜ ∧ (NoWind γ w ↔ P)} := fun P => by
    rw [Metric.isOpen_iff]
    rintro w ⟨hw, hP⟩
    obtain ⟨ε, hε, h1, h2⟩ := hloc w hw
    exact ⟨ε, hε, fun w' hw' => ⟨h1 hw', (h2 w' hw').symm.trans hP⟩⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨w, hwC, hwR⟩ : ∃ w ∈ C, max R 0 < ‖w‖ := by
    by_contra h
    push Not at h
    exact hub (isBounded_iff_forall_norm_le.2 ⟨_, h⟩)
  have hwR' : R < ‖w‖ := (le_max_left _ _).trans_lt hwR
  have hw0' : w ≠ 0 := norm_pos_iff.1 ((le_max_right _ _).trans_lt hwR)
  have hNw : NoWind γ w := by
    have hsl : ∀ t ∈ Icc (0 : ℝ) 1, 1 - γ t / w ∈ slitPlane := fun t ht => by
      refine Or.inl ?_
      have h4 : ‖γ t / w‖ < 1 := by
        rw [norm_div]
        exact (div_lt_one (norm_pos_iff.2 hw0')).2 ((hR _ (mem_image_of_mem γ ht)).trans_lt hwR')
      have := (abs_le.1 (abs_re_le_norm (γ t / w))).2
      simp only [sub_re, one_re]; linarith
    refine ⟨fun t => log (-w) + log (1 - γ t / w), continuousOn_const.add
      (ContinuousOn.clog (continuousOn_const.sub (hγ.div_const _)) hsl), fun t ht => ?_,
          by simp only [hγ01]⟩
    rw [exp_add, exp_log (neg_ne_zero.2 hw0'), exp_log (slitPlane_ne_zero (hsl t ht))]
    field_simp; ring
  have h0C : (0 : ℂ) ∈ C := mem_connectedComponentIn h0K
  obtain ⟨u, huC, ⟨hu1, hu2⟩, ⟨-, hu3⟩⟩ := hC _ _ (hopen True) (hopen False)
    (fun u hu => by by_cases h : NoWind γ u
                    · exact Or.inl ⟨hCK hu, by simp [h]⟩
                    · exact Or.inr ⟨hCK hu, by simp [h]⟩)
    ⟨w, hwC, hCK hwC, by simp [hNw]⟩ ⟨0, h0C, h0K, by simp [hw0]⟩
  exact (hu3.1 (hu2.2 trivial))

/-! ### Lemma 21.1 -/

/-- the coordinate `ξ = exp(-2πiz)` of the cylinder -/
noncomputable def cylMap (z : ℂ) : ℂ := exp (-2 * π * I * z)

/-- The image of `E` in the coordinate `ξ`, with the lower end `ξ = 0` added. -/
noncomputable def cyl (E : Set ℂ) : Set ℂ := insert 0 (cylMap '' E)

/-- Every loop in `E` around the cylinder has the whole part of the cylinder below it, up to the
end `ξ = 0`, in `E`.
This is what "We show that the part of the plane below `Γ` lies in `E`" gives in the proof of
Lemma 21.1; the loop
need not be simple here, so no Jordan curve is extracted. Proved from the dynamics in
`Julia.below`. -/
def Below (E : Set ℂ) : Prop := ∀ (p : ℝ → ℂ) (m : ℤ), ContinuousOn p (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ)
    1, p t ∈ E) →
  m ≠ 0 → p 1 = p 0 + m →
  connectedComponentIn ((fun t => exp (-2 * π * I * p t)) '' Icc (0 : ℝ) 1)ᶜ 0 ⊆ cyl E

/-- The facts on the lifted horn map `G` (minus the identity) on its domain `E` that Lemma 21.1
uses. NEW, PROVED where used (`Chains.Root.horn`):
Section 18.4 and Proposition 18.7 of [Jas26b]. -/
structure Horn (E : Set ℂ) (G : ℂ → ℂ) (Y : ℝ) : Prop where
  /-- 18.4 -/
  isOpen : IsOpen E
  /-- 18.4: `E + 1 = E` -/
  add_one : ∀ z, z + 1 ∈ E ↔ z ∈ E
  /-- 18.4 -/
  periodic : ∀ z ∈ E, G (z + 1) = G z
  /-- 18.4 -/
  diff : DifferentiableOn ℂ G E
  /-- 18.7 -/
  one_le : 1 ≤ Y
  /-- 18.7(a) -/
  upper : ∀ z, Y < z.im → z ∉ E
  /-- 18.7(b) -/
  lower : ∀ z, z.im < -Y → z ∈ E ∧ ‖G z‖ ≤ 1
  /-- 18.7(b): `|G(z)| ≤ C/|Im z|` -/
  decay : ∃ C, ∀ z, z.im < -Y → ‖G z‖ ≤ C / |z.im|

namespace Horn
variable {E : Set ℂ} {G : ℂ → ℂ} {Y : ℝ}

lemma neg (H : Horn E G Y) : Horn E (fun z => -G z) Y where
  isOpen := H.isOpen
  add_one := H.add_one
  periodic z hz := by simp [H.periodic z hz]
  diff := H.diff.neg
  one_le := H.one_le
  upper := H.upper
  lower z hz := by simpa using H.lower z hz
  decay := by simpa using H.decay

lemma im_lt (H : Horn E G Y) {z : ℂ} (hz : z ∈ E) : z.im < Y := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 H.isOpen z hz
  have h1 : z + (ε / 2 : ℝ) * I ∈ E := hb (by
    rw [mem_ball_iff_norm]
    simp only [add_sub_cancel_left, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]; linarith)
  have h2 := not_lt.1 fun h => H.upper _ h h1
  simp at h2
  linarith

lemma add_int (H : Horn E G Y) (n : ℤ) (z : ℂ) : z + n ∈ E ↔ z ∈ E := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [← ih, ← H.add_one (z + ((n : ℤ):ℂ))]; push_cast; rw [add_assoc]
  | pred n ih => rw [← ih, ← H.add_one]; push_cast; rw [show z + (-(n : ℂ) - 1) + 1 =
      z + -n by ring]

/-- `G` as a function of `ξ`, with the value `0` at the end. -/
lemma exists_cusp (H : Horn E G Y) : ∃ g : ℂ → ℂ, g 0 = 0 ∧ (∀ z ∈ E, g (cylMap z) = G z) ∧
    ∀ ξ ∈ cyl E, DifferentiableAt ℂ g ξ := by
  classical
  set f : ℂ → ℂ := fun z => if -z ∈ E then G (-z) else 0 with hf
  have hper : Function.Periodic f ((1 : ℝ):ℂ) := fun z => by
    have e : -z = -(z + ((1 : ℝ):ℂ)) + 1 := by push_cast; ring
    have h1 : -(z + ((1 : ℝ):ℂ)) ∈ E ↔ -z ∈ E := by rw [e, H.add_one]
    simp only [hf, h1]
    split_ifs with h
    · conv_rhs => rw [e]
      exact (H.periodic _ (h1.2 h)).symm
    · rfl
  have hq : ∀ z, Function.Periodic.qParam 1 (-z) = cylMap z := fun z => by
    simp [Function.Periodic.qParam, cylMap]
  have hdiff : ∀ z, -z ∈ E → DifferentiableAt ℂ f z := fun z hz => by
    have hev : f =ᶠ[𝓝 z] fun z => G (-z) := by
      have : ∀ᶠ w in 𝓝 z, -w ∈ E := continuous_neg.continuousAt.eventually (H.isOpen.mem_nhds hz)
      filter_upwards [this] with w hw
      simp [hf, hw]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (H.diff.differentiableAt (H.isOpen.mem_nhds hz)).comp z differentiableAt_id.neg
  have hinf : ∀ᶠ z in comap Complex.im atTop, Y < z.im := tendsto_comap.eventually
      (eventually_gt_atTop Y)
  have hz0 : BoundedAtFilter (comap Complex.im atTop) f ∧ ZeroAtFilter (comap Complex.im atTop)
      f := by
    obtain ⟨C, hC⟩ := H.decay
    have : Tendsto f (comap Complex.im atTop) (𝓝 0) := by
      have ht : Tendsto (fun z : ℂ => C / z.im) (comap Complex.im atTop) (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_comap
      refine squeeze_zero_norm' ?_ ht
      filter_upwards [hinf] with z hz
      have h0 : 0 < z.im := by linarith [H.one_le]
      have h1 := hC (-z) (by simpa using hz)
      have h2 := (H.lower (-z) (by simpa using hz)).1
      simpa [hf, h2, abs_of_pos h0] using h1
    exact ⟨ZeroAtFilter.boundedAtFilter this, this⟩
  have hhol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ f z := by
    filter_upwards [hinf] with z hz using hdiff z (H.lower _ (by simpa using hz)).1
  refine ⟨Function.Periodic.cuspFunction 1 f, Function.Periodic.cuspFunction_zero_of_zero_at_inf
      one_pos hz0.2,
    fun z hz => ?_, ?_⟩
  · rw [← hq, Function.Periodic.eq_cuspFunction one_ne_zero hper]
    simp [hf, hz]
  · rintro ξ (rfl | ⟨z, hz, rfl⟩)
    · exact Function.Periodic.differentiableAt_cuspFunction_zero one_pos hper hhol hz0.1
    · rw [← hq]
      exact Function.Periodic.differentiableAt_cuspFunction one_ne_zero hper (hdiff _ (by simpa
          using hz))

/-- First assertion of Lemma 21.1 for a connected open set `V` with `Re G > 1`. -/
lemma no_translate (H : Horn E G Y)
    (bel : Below E)
    {V : Set ℂ} (hVo : IsOpen V) (hV : IsPreconnected V) (hVE : ∀ z ∈ V, z ∈ E ∧ 1 < (G z).re)
    {z : ℂ} (hz : z ∈ V) {m : ℤ} (hzm : z + m ∈ V) : m = 0 := by
  by_contra hm
  have hpc : IsPathConnected V := hVo.isConnected_iff_isPathConnected.1 ⟨⟨z, hz⟩, hV⟩
  obtain ⟨P, hP⟩ := hpc.joinedIn z hz (z + m) hzm
  have hbd := bounded_component (p := P.extend) P.continuous_extend.continuousOn hm (by simp)
  set K := (fun t => exp (-2 * π * I * P.extend t)) '' Icc (0 : ℝ) 1 with hKdef
  have hPV : ∀ t ∈ Icc (0 : ℝ) 1, P.extend t ∈ V := fun t ht => by
    rw [P.extend_apply ht]; exact hP _
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn
    (continuousOn_const.mul P.continuous_extend.continuousOn).cexp
  have hKE : K ⊆ cyl E := by
    rintro _ ⟨t, ht, rfl⟩; exact Or.inr ⟨_, (hVE _ (hPV t ht)).1, rfl⟩
  have h0K : (0 : ℂ) ∈ Kᶜ := by rintro ⟨t, -, ht⟩; exact exp_ne_zero _ ht
  set U := connectedComponentIn Kᶜ 0
  have hUo : IsOpen U := hK.isClosed.isOpen_compl.connectedComponentIn
  have h0U : (0 : ℂ) ∈ U := mem_connectedComponentIn h0K
  have hUE : U ⊆ cyl E := bel P.extend m P.continuous_extend.continuousOn (fun t ht => (hVE _ (hPV
      t ht)).1) hm (by simp)
  have hfr : frontier U ⊆ K := by
    intro ξ hξ
    by_contra hξK
    have hcl : ξ ∈ closure U := frontier_subset_closure hξ
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff_nhds.1 hcl _
      ((hK.isClosed.isOpen_compl.connectedComponentIn (x := ξ)).mem_nhds (mem_connectedComponentIn
          hξK))
    have : ξ ∈ U := by
      rw [show U = connectedComponentIn Kᶜ ξ from
        (connectedComponentIn_eq hu').trans (connectedComponentIn_eq hu).symm]
      exact mem_connectedComponentIn hξK
    rw [hUo.frontier_eq] at hξ
    exact hξ.2 this
  obtain ⟨g, hg0, hgE, hgd⟩ := H.exists_cusp
  have hclE : closure U ⊆ cyl E := by
    rw [closure_eq_self_union_frontier]; exact union_subset hUE (hfr.trans hKE)
  have hd : DiffContOnCl ℂ (fun ξ => exp (-g ξ)) U :=
    DifferentiableOn.diffContOnCl fun ξ hξ => ((hgd ξ (hclE hξ)).neg.cexp).differentiableWithinAt
  have := norm_le_of_forall_mem_frontier_norm_le hbd hd (C := Real.exp (-1)) (fun ξ hξ => ?_)
    (subset_closure h0U)
  · simp only [hg0, neg_zero, Complex.exp_zero, norm_one] at this
    have h2 : Real.exp (-1) < 1 := by simp
    linarith
  · obtain ⟨t, ht, rfl⟩ := hfr hξ
    have h1 := hVE _ (hPV t ht)
    have h2 := hgE _ h1.1
    rw [cylMap] at h2
    simp only [h2, norm_exp, neg_re]
    exact Real.exp_le_exp.2 (by linarith [h1.2])

/-- area of an open set without integer translations inside a strip -/
lemma volume_le {V : Set ℂ} (hVo : IsOpen V)
    (hV : ∀ z ∈ V, ∀ m : ℤ, z + m ∈ V → m = 0) (hs : ∀ z ∈ V, -Y ≤ z.im ∧ z.im < Y) :
    volume V ≤ ENNReal.ofReal (2 * Y) := by
  set A : ℤ → Set ℂ := fun k => {z | z + k ∈ V ∧ 0 ≤ z.re ∧ z.re < 1} with hA
  have hm : ∀ k, MeasurableSet (A k) := fun k =>
    (((hVo.preimage (continuous_id.add continuous_const)).measurableSet).inter
      ((measurableSet_le measurable_const measurable_re).inter
        (measurableSet_lt measurable_re measurable_const)))
  have hcov : V ⊆ ⋃ k : ℤ, (fun z : ℂ => z + -(k : ℂ)) ⁻¹' A k := fun z hz => by
    refine mem_iUnion.2 ⟨⌊z.re⌋, ?_⟩
    simp only [hA, mem_preimage, Set.mem_ofPred_eq]
    refine ⟨by simpa using hz, ?_, ?_⟩
    · simp; linarith [Int.floor_le z.re]
    · simp; linarith [Int.lt_floor_add_one z.re]
  have hdis : Pairwise (Function.onFun Disjoint A) := fun k l hkl => by
    refine disjoint_left.2 fun z hz hz' => hkl ?_
    have := hV _ hz.1 (l - k) (by push_cast; rw [show z + k + (l - k) = z + l by ring]; exact hz'.1)
    omega
  calc volume V ≤ ∑' k : ℤ, volume ((fun z : ℂ => z + -(k : ℂ)) ⁻¹' A k) :=
        (measure_mono hcov).trans (measure_iUnion_le _)
    _ = ∑' k : ℤ, volume (A k) := by simp only [measure_preimage_add_right]
    _ = volume (⋃ k : ℤ, A k) := (measure_iUnion hdis hm).symm
    _ ≤ volume (Icc (0 : ℝ) 1 ×ℂ Icc (-Y) Y) := measure_mono (by
        refine iUnion_subset fun k z hz => ?_
        have this : -Y ≤ z.im ∧ z.im < Y := by
          simpa only [add_im, intCast_im, add_zero] using hs _ hz.1
        exact ⟨⟨hz.2.1, hz.2.2.le⟩, ⟨this.1, this.2.le⟩⟩)
    _ = ENNReal.ofReal (2 * Y) := by
        have h := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv (Icc (0 : ℝ)
            1 ×ˢ Icc (-Y) Y)
        have e : Complex.measurableEquivRealProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (-Y) Y) = Icc (0 : ℝ)
            1 ×ℂ Icc (-Y) Y := by
          ext ⟨x, y⟩; simp [mem_reProdIm]; tauto
        rw [← e, h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

/-- **Lemma 21.1.** `V` is the component of `z₀` in `{z ∈ E : Re G(z) > 1}` or in `{z ∈ E : Re
G(z) < -1}`. -/
theorem lemma_21_1 (H : Horn E G Y)
    (bel : Below E) {V : Set ℂ} {z₀ : ℂ}
    (hV : V = connectedComponentIn {z ∈ E | 1 < (G z).re} z₀ ∨
      V = connectedComponentIn {z ∈ E | (G z).re < -1} z₀) :
    (∀ z ∈ V, ∀ z' ∈ V, ∀ m : ℤ, z' - z = m → z' = z) ∧ (∀ z ∈ V, -Y ≤ z.im ∧ z.im < Y) ∧
      volume V ≤ ENNReal.ofReal (2 * Y) := by
  wlog h : V = connectedComponentIn {z ∈ E | 1 < (G z).re} z₀ generalizing G
  · have h' := hV.resolve_left h
    have e : {z ∈ E | (G z).re < -1} = {z ∈ E | 1 < (-G z).re} := by
      ext z; simp only [Set.mem_ofPred_eq, neg_re, and_congr_right_iff]; intro _; constructor <;>
          intro h <;> linarith
    rw [e] at h'
    exact this H.neg (Or.inl h') h'
  have hSo : IsOpen {z ∈ E | 1 < (G z).re} := by
    have := ContinuousOn.isOpen_inter_preimage (f := fun z => (G z).re)
      (continuous_re.comp_continuousOn H.diff.continuousOn) H.isOpen (isOpen_Ioi (a := (1 : ℝ)))
    exact this
  have hVS : V ⊆ {z ∈ E | 1 < (G z).re} := h ▸ connectedComponentIn_subset _ _
  have hVo : IsOpen V := h ▸ hSo.connectedComponentIn
  have hVp : IsPreconnected V := h ▸ isPreconnected_connectedComponentIn
  have h1 : ∀ z ∈ V, ∀ m : ℤ, z + m ∈ V → m = 0 := fun z hz m hzm =>
    H.no_translate bel hVo hVp hVS hz hzm
  have h2 : ∀ z ∈ V, -Y ≤ z.im ∧ z.im < Y := fun z hz => by
    refine ⟨not_lt.1 fun hlt => ?_, H.im_lt (hVS hz).1⟩
    have h3 := (H.lower z hlt).2
    have h4 := (hVS hz).2
    linarith [(abs_le.1 (abs_re_le_norm (G z))).2]
  refine ⟨fun z hz z' hz' m hm => ?_, h2, volume_le hVo h1 h2⟩
  have := h1 z hz m (by rw [← hm]; simpa using hz')
  rw [this] at hm
  simpa [sub_eq_zero] using hm

end Horn

/-! ### Lemma 21.2: the geometry -/

/-- The strip `|Im w| < π/2`, a model of the hyperbolic plane in which the real axis is a geodesic
with
arclength `|dw|`. -/
def hstrip : Set ℂ := {w | |w.im| < π / 2}

lemma isOpen_hstrip : IsOpen hstrip := isOpen_lt (continuous_abs.comp continuous_im)
    continuous_const

lemma ball_subset_hstrip {u : ℝ} {r : ℝ} (hr : r ≤ 1) : ball (u : ℂ) r ⊆ hstrip := fun w hw => by
  rw [mem_ball_iff_norm] at hw
  have := abs_im_le_norm (w - u)
  simp at this
  have h2 := Real.pi_gt_three
  change |w.im| < π / 2
  linarith

/-- `z` and `w` have distance exactly `L` in the hyperbolic metric (curvature `-1`) of the simply
connected domain
`D`: some conformal map `k` of the strip onto `D` takes `0` to `z` and `L` to `w`. -/
structure HypSeg (D : Set ℂ) (k : ℂ → ℂ) (L : ℝ) (z w : ℂ) : Prop where
  diff : DifferentiableOn ℂ k hstrip
  inj : InjOn k hstrip
  image : k '' hstrip = D
  left : k 0 = z
  right : k L = w
  nonneg : 0 ≤ L

/-- A map of the strip into `Im < Y` moves little near a point of the real axis with `Im k ≥ -Y`. -/
lemma small_move {k : ℂ → ℂ} {Y : ℝ} (hY : 1 ≤ Y) (hd : DifferentiableOn ℂ k hstrip)
    (hk : ∀ w ∈ hstrip, (k w).im < Y) {u : ℝ} (hu : -Y ≤ (k u).im) {w : ℂ}
    (hw : ‖w - u‖ < 1 / (8 * Y)) : ‖k w - k u‖ ≤ 1 := by
  have hr : 1 / (8 * Y) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, (u : ℂ) + z ∈ hstrip := fun z hz =>
    ball_subset_hstrip (u := u) le_rfl (by simpa [mem_ball_iff_norm] using hz)
  have h := borelCaratheodory_zero (f := fun z => -I * (k (u + z) - k u)) (M := 2 * Y) (R := 1)
    (z := w - u) (by linarith)
    (((hd.comp (by fun_prop) hmaps).sub_const _).const_mul _)
    (fun z hz => by
      have := hk _ (hmaps z hz)
      simp only [Set.mem_ofPred_eq, mul_re, neg_re, neg_im, I_re, I_im, sub_im]
      linarith) one_pos (by rw [mem_ball_zero_iff]; linarith) (by simp)
  simp only [add_sub_cancel, norm_mul, norm_neg, norm_I, one_mul] at h
  refine h.trans ?_
  rw [div_le_one (by linarith)]
  have h1 : 8 * Y * ‖w - u‖ < 1 := by
    rwa [lt_div_iff₀ (by linarith), mul_comm] at hw
  linarith

/-- `π h² |k'(w)|²` is at most the area of the image of the disk of radius `h`. -/
lemma deriv_area {k : ℂ → ℂ} (hd : DifferentiableOn ℂ k hstrip) (hi : InjOn k hstrip) {w : ℂ}
    {h : ℝ}
    (hh : 0 < h) (hb : ball w h ⊆ hstrip) :
    ENNReal.ofReal (π * (h * ‖deriv k w‖) ^ 2) ≤ volume (k '' ball w h) := by
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, w + h * z ∈ ball w h := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hh.le]
    nlinarith
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have himg : (fun z : ℂ => w + h * z) '' ball 0 1 = ball w h := by
    refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hmaps z hz) fun z hz => ?_
    refine ⟨(z - w) / h, ?_, by field_simp; ring⟩
    rw [mem_ball_iff_norm] at hz
    rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hh.le, div_lt_one hh]
    exact hz
  have hU : Unif (fun z => k (w + h * z)) (k '' ball w h) (k w) :=
    { diff := hd.comp (by fun_prop) fun z hz => hb (hmaps z hz)
      inj := fun a ha b hb' hab => by
        have := hi (hb (hmaps a ha)) (hb (hmaps b hb')) hab
        exact mul_left_cancel₀ hc (add_left_cancel this)
      image := by rw [← himg, image_image]
      zero := by simp }
  have h1 := hU.area
  have h2 : deriv (fun z => k (w + h * z)) 0 = h * deriv k w := by
    have hk : HasDerivAt k (deriv k w) (w + h * 0) := by
      rw [mul_zero, add_zero]
      exact (hd.differentiableAt (isOpen_hstrip.mem_nhds (hb (mem_ball_self hh)))).hasDerivAt
    have hl : HasDerivAt (fun z : ℂ => w + h * z) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (h : ℂ)).const_add w
    have hcomp : HasDerivAt (fun z : ℂ => k (w + h * z)) (deriv k w * h) 0 :=
      HasDerivAt.comp (h₂ := k) (h := fun z : ℂ => w + h * z) (0 : ℂ) hk hl
    rw [hcomp.deriv, mul_comm]
  rwa [h2, norm_mul, norm_real, Real.norm_of_nonneg hh.le] at h1

/-- one step of length `h` along the real axis -/
lemma step_len {k : ℂ → ℂ} (hd : DifferentiableOn ℂ k hstrip) (hi : InjOn k hstrip) {u h : ℝ}
    (hh : 0 < h) (hb : ball (u : ℂ) (2 * h) ⊆ hstrip) (hfin : volume (k '' ball (u : ℂ) (2 * h))
        ≠ ⊤) :
    ‖k ((u + h : ℝ) : ℂ) - k u‖ ≤ √((volume (k '' ball (u : ℂ) (2 * h))).toReal / π) := by
  set v := (volume (k '' ball (u : ℂ) (2 * h))).toReal
  have hsub : ∀ w ∈ closedBall (u : ℂ) h, ball w h ⊆ ball (u : ℂ) (2 * h) := fun w hw =>
    ball_subset_ball' (by rw [mem_closedBall] at hw; linarith)
  have hin : ∀ w ∈ closedBall (u : ℂ) h, w ∈ hstrip := fun w hw => hb (hsub w hw (mem_ball_self hh))
  have hder : ∀ w ∈ closedBall (u : ℂ) h, ‖deriv k w‖ ≤ √(v / π) / h := fun w hw => by
    have h1 := (deriv_area hd hi hh ((hsub w hw).trans hb)).trans
      (measure_mono (image_mono (hsub w hw)))
    rw [ENNReal.ofReal_le_iff_le_toReal hfin] at h1
    rw [le_div_iff₀ hh, mul_comm]
    refine Real.le_sqrt_of_sq_le ?_
    rwa [le_div_iff₀ Real.pi_pos, mul_comm]
  have := (convex_closedBall (u : ℂ) h).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (fun w hw => hd.differentiableAt (isOpen_hstrip.mem_nhds (hin w hw))) hder
    (mem_closedBall_self hh.le) (y := ((u + h : ℝ) : ℂ)) (by
      rw [mem_closedBall_iff_norm]; push_cast; rw [add_sub_cancel_left, norm_real,
          Real.norm_of_nonneg hh.le])
  refine this.trans (le_of_eq ?_)
  push_cast
  rw [add_sub_cancel_left, norm_real, Real.norm_of_nonneg hh.le, div_mul_cancel₀ _ hh.ne']

/-- sets of which those with indices at distance at least `4` are disjoint -/
lemma sum_measure_le_four {A : ℕ → Set ℂ} (hA : ∀ i, MeasurableSet (A i)) {W : Set ℂ} (hAW : ∀ i,
    A i ⊆ W)
    (hW : MeasurableSet W)
    (hd : ∀ i j, i + 4 ≤ j → Disjoint (A i) (A j)) (n : ℕ) :
    ∑ i ∈ Finset.range n, volume (A i) ≤ 4 * volume W := by
  classical
  have h1 : ∀ x, ∑ i ∈ Finset.range n, (A i).indicator (fun _ => (1 : ENNReal)) x ≤
      W.indicator (fun _ => 4) x := by
    intro x
    set T := (Finset.range n).filter fun i => x ∈ A i with hT
    have e : ∑ i ∈ Finset.range n, (A i).indicator (fun _ => (1 : ENNReal)) x = T.card := by
      rw [hT, Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun i _ => by simp [indicator_apply]
    rw [e]
    rcases T.eq_empty_or_nonempty with h0 | h0
    · rw [h0]; simp
    · have hmem : ∀ i ∈ T, x ∈ A i := fun i hi => (Finset.mem_filter.1 hi).2
      have hsub : T ⊆ Finset.Ico (T.min' h0) (T.min' h0 + 4) := fun i hi => by
        rw [Finset.mem_Ico]
        refine ⟨T.min'_le i hi, not_le.1 fun h => ?_⟩
        exact disjoint_left.1 (hd _ _ h) (hmem _ (T.min'_mem h0)) (hmem i hi)
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
      rw [indicator_of_mem (hAW _ (hmem _ (T.min'_mem h0)))]
      exact_mod_cast hc
  calc ∑ i ∈ Finset.range n, volume (A i)
      = ∫⁻ x, ∑ i ∈ Finset.range n, (A i).indicator (fun _ => (1 : ENNReal)) x := by
        rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (hA i)]
        exact Finset.sum_congr rfl fun i _ => by rw [lintegral_indicator_const (hA i), one_mul]
    _ ≤ ∫⁻ x, W.indicator (fun _ => 4) x := lintegral_mono h1
    _ = 4 * volume W := lintegral_indicator_const hW 4

/-- Length of a piece of the geodesic from the area of its neighborhood. -/
lemma chain_len {k : ℂ → ℂ} (hd : DifferentiableOn ℂ k hstrip) (hi : InjOn k hstrip) {c d r S : ℝ}
    (hcd : c ≤ d) (hr : 0 < r) (hr1 : r ≤ 1) (hS : 0 ≤ S)
    (hvol : volume (k '' (⋃ u ∈ Icc c d, ball (u : ℂ) r)) ≤ ENNReal.ofReal S) :
    ‖k d - k c‖ ≤ √((2 * (d - c) / r + 1) * (4 * S / π)) := by
  rcases hcd.eq_or_lt with rfl | hlt
  · simp
  set n := ⌈2 * (d - c) / r⌉₊ with hn
  have hpos : 0 < 2 * (d - c) / r := by have := sub_pos.2 hlt; positivity
  have hn1 : 0 < n := Nat.ceil_pos.2 hpos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnle : (n : ℝ) ≤ 2 * (d - c) / r + 1 := (Nat.ceil_lt_add_one hpos.le).le
  set h := (d - c) / n with hh
  have hh0 : 0 < h := div_pos (sub_pos.2 hlt) hn0
  have hnh : n * h = d - c := by rw [hh]; field_simp
  have hhr : 2 * h ≤ r := by
    have h1 := Nat.le_ceil (2 * (d - c) / r)
    rw [div_le_iff₀ hr] at h1
    rw [hh, mul_div_assoc', div_le_iff₀ hn0]
    linarith
  set u : ℕ → ℝ := fun i => c + i * h with hu
  set W := ⋃ u ∈ Icc c d, ball (u : ℂ) r with hWdef
  have hWs : W ⊆ hstrip := iUnion₂_subset fun u _ => ball_subset_hstrip hr1
  have hWo : IsOpen W := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hkopen : ∀ O ⊆ hstrip, IsOpen O → MeasurableSet (k '' O) := fun O hO hOo =>
    hOo.measurableSet.image_of_continuousOn_injOn (hd.continuousOn.mono hO) (hi.mono hO)
  -- cut off the indices beyond `n`
  set B : ℕ → Set ℂ := fun i => if i < n then ball (u i : ℂ) (2 * h) else ∅ with hB
  have hBW : ∀ i, B i ⊆ W := fun i => by
    simp only [hB]
    split_ifs with hin
    · refine Subset.trans (ball_subset_ball hhr) (subset_iUnion₂_of_subset (u i) ?_ Subset.rfl)
      have : (i : ℝ) ≤ n := by exact_mod_cast hin.le
      exact ⟨by simp only [hu]; nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)],
          by simp only [hu]; nlinarith⟩
    · exact empty_subset _
  have hBo : ∀ i, IsOpen (B i) := fun i => by
    simp only [hB]; split_ifs; exacts [isOpen_ball, isOpen_empty]
  have hsum := sum_measure_le_four (A := fun i => k '' B i) (W := k '' W)
    (fun i => hkopen _ ((hBW i).trans hWs) (hBo i)) (fun i => image_mono (hBW i)) (hkopen _ hWs hWo)
    (fun i j hij => by
      have hdj : Disjoint (B i) (B j) := by
        simp only [hB]
        split_ifs
        · refine ball_disjoint_ball ?_
          have : (i : ℝ) + 4 ≤ j := by exact_mod_cast hij
          rw [dist_comm, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
          refine le_trans ?_ (le_abs_self _)
          simp only [hu]; nlinarith
        all_goals simp
      refine disjoint_left.2 ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have := hi (((hBW j).trans hWs) hb) (((hBW i).trans hWs) ha) hab
      exact disjoint_left.1 hdj ha (this ▸ hb)) n
  have hWfin : volume (k '' W) ≠ ⊤ := (hvol.trans_lt ENNReal.ofReal_lt_top).ne
  have hfin : ∀ i, volume (k '' B i) ≠ ⊤ := fun i =>
    ((measure_mono (image_mono (hBW i))).trans_lt (lt_top_iff_ne_top.2 hWfin)).ne
  set v : ℕ → ℝ := fun i => (volume (k '' B i)).toReal with hv
  have hsumv : ∑ i ∈ Finset.range n, v i ≤ 4 * S := by
    have h1 := hsum.trans (mul_le_mul_right hvol 4)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_sum fun i _ => hfin i, ENNReal.toReal_ofReal (by positivity)] at h2
  have hstep : ∀ i ∈ Finset.range n, ‖k (u (i + 1)) - k (u i)‖ ≤ √(v i / π) := fun i hin => by
    have hin' := Finset.mem_range.1 hin
    have e : u (i + 1) = u i + h := by simp only [hu]; push_cast; ring
    have hBi : B i = ball (u i : ℂ) (2 * h) := by simp only [hB, hin', ite_true]
    have := step_len hd hi (u := u i) hh0 (hBi ▸ (hBW i).trans hWs) (hBi ▸ hfin i)
    rw [e]
    simpa only [hv, hBi] using this
  have htel : k d - k c = ∑ i ∈ Finset.range n, (k (u (i + 1)) - k (u i)) := by
    rw [Finset.sum_range_sub (fun i => k (u i))]
    simp only [hu]
    rw [hnh]; simp
  rw [htel]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hstep).trans ?_)
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i => √(v i / π))
  refine hcs.trans ?_
  have hv0 : ∀ i, 0 ≤ v i / π := fun i => div_nonneg ENNReal.toReal_nonneg Real.pi_pos.le
  simp only [Real.sq_sqrt (hv0 _), Finset.card_range]
  rw [← Finset.sum_div]
  have : (∑ i ∈ Finset.range n, v i) / π ≤ 4 * S / π := by gcongr
  exact mul_le_mul hnle this (by rw [Finset.sum_div]; exact Finset.sum_nonneg fun i _ => hv0 i)
      (by positivity)

section geo
variable {E D : Set ℂ} {G k : ℂ → ℂ} {Y : ℝ}

/-- the bound for one piece of the geodesic on which `Re G` is large in the unit neighborhood -/
lemma Horn.piece (H : Horn E G Y)
    (bel : Below E)
    (hd : DifferentiableOn ℂ k hstrip) (hi : InjOn k hstrip) (hkE : ∀ w ∈ hstrip, k w ∈ E) {c d : ℝ}
    (hcd : c ≤ d)
    (hG : ∀ u ∈ Icc c d, ∀ w ∈ hstrip, ‖k w - k u‖ ≤ 1 → 1 < (G (k w)).re) :
    ‖k d - k c‖ ≤ √((16 * Y * (d - c) + 1) * (8 * Y / π)) := by
  have hY := H.one_le
  have hr : 0 < 1 / (8 * Y) := by positivity
  have hr1 : 1 / (8 * Y) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hreal : ∀ u : ℝ, (u : ℂ) ∈ hstrip := fun u => ball_subset_hstrip le_rfl (mem_ball_self
      one_pos)
  set W := ⋃ u ∈ Icc c d, ball (u : ℂ) (1 / (8 * Y)) with hW
  have hWs : W ⊆ hstrip := iUnion₂_subset fun u _ => ball_subset_hstrip hr1
  have hIm : ∀ u ∈ Icc c d, -Y ≤ (k u).im := fun u hu => by
    refine not_lt.1 fun hlt => ?_
    have h3 := (H.lower _ hlt).2
    have h4 := hG u hu u (hreal u) (by simp)
    linarith [(abs_le.1 (abs_re_le_norm (G (k u)))).2]
  have hWG : k '' W ⊆ {z ∈ E | 1 < (G z).re} := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.1 hw
    refine ⟨hkE _ (hWs hw), hG u hu w (hWs hw) ?_⟩
    exact small_move hY hd (fun w hw => H.im_lt (hkE w hw)) (hIm u hu) (mem_ball_iff_norm.1 hwu)
  have hWp : IsPreconnected W := by
    have e : W = Metric.thickening (1 / (8 * Y)) ((fun u : ℝ => (u : ℂ)) '' Icc c d) := by
      rw [Metric.thickening_eq_biUnion_ball, biUnion_image]
    rw [e]
    exact (Convex.thickening ((convex_Icc c d).linear_image ofRealCLM.toLinearMap) _).isPreconnected
  have hmemW : k c ∈ k '' W := mem_image_of_mem k (mem_iUnion₂.2 ⟨c, left_mem_Icc.2 hcd,
      mem_ball_self hr⟩)
  have hsub := (hWp.image k (hd.continuousOn.mono hWs)).subset_connectedComponentIn hmemW hWG
  have hvol := (measure_mono (μ := volume) hsub).trans (H.lemma_21_1 bel (Or.inl rfl)).2.2
  refine (chain_len hd hi hcd hr hr1 (by positivity) hvol).trans (le_of_eq ?_)
  congr 1
  field_simp
  ring

/-- Dichotomy for the geodesic: the statement about the parts to the right of `r₊` and to the left
of `r₋`. -/
lemma Horn.geodesic (H : Horn E G Y)
    (bel : Below E)
    {L : ℝ} {p p' : ℂ} (S : HypSeg D k L p p') (hDE : D ⊆ E) {y₀ M : ℝ}
    (hM : ∀ z ∈ D, ‖G z - z - y₀‖ < M + 1 / 2) :
    |p'.re - p.re| ≤ √((16 * Y * L + 1) * (8 * Y / π)) ∨
    ∀ z ∈ ({p, p'} : Set ℂ), -y₀ - (M + 4) - √((16 * Y * L + 1) * (8 * Y / π)) ≤ z.re ∧
      z.re ≤ -y₀ + (M + 4) + √((16 * Y * L + 1) * (8 * Y / π)) := by
  set ℓ := √((16 * Y * L + 1) * (8 * Y / π)) with hℓ
  have hY := H.one_le
  have hL := S.nonneg
  have hℓ0 : 0 ≤ ℓ := Real.sqrt_nonneg _
  have hkD : ∀ w ∈ hstrip, k w ∈ D := fun w hw => S.image ▸ mem_image_of_mem k hw
  have hreal : ∀ u : ℝ, (u : ℂ) ∈ hstrip := fun u => ball_subset_hstrip le_rfl (mem_ball_self
      one_pos)
  have hGre : ∀ w ∈ hstrip, |(G (k w)).re - (k w).re - y₀| < M + 1 / 2 := fun w hw => by
    have h1 := (abs_re_le_norm (G (k w) - k w - y₀)).trans_lt (hM _ (hkD w hw))
    simpa using h1
  have hre : ∀ {u : ℝ} {w : ℂ}, ‖k w - k u‖ ≤ 1 → |(k w).re - (k u).re| ≤ 1 := fun h => by
    simpa using (abs_re_le_norm _).trans h
  have hmono : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ L → √((16 * Y * (d - c) + 1) * (8 * Y / π)) ≤ ℓ :=
    fun c d h0 h1 h2 => by
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ (by positivity))
      nlinarith
  have hright : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ L → (∀ u ∈ Icc c d, -y₀ + (M + 4) ≤ (k u).re) →
      |(k d).re - (k c).re| ≤ ℓ := fun c d h0 h1 h2 h => by
    have h3 := (H.piece bel S.diff S.inj (fun w hw => hDE (hkD w hw)) h1 fun u hu w hw hwu => by
      have := abs_lt.1 (hGre w hw); have := abs_le.1 (hre hwu); have := h u hu
      linarith).trans (hmono c d h0 h1 h2)
    simpa using (abs_re_le_norm _).trans h3
  have hleft : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ L → (∀ u ∈ Icc c d, (k u).re ≤ -y₀ - (M + 4)) →
      |(k d).re - (k c).re| ≤ ℓ := fun c d h0 h1 h2 h => by
    have h3 := (H.neg.piece bel S.diff S.inj (fun w hw => hDE (hkD w hw)) h1 fun u hu w hw hwu => by
      have := abs_lt.1 (hGre w hw); have := abs_le.1 (hre hwu); have := h u hu
      simp only [neg_re]
      linarith).trans (hmono c d h0 h1 h2)
    simpa using (abs_re_le_norm _).trans h3
  have hcont : ContinuousOn (fun u : ℝ => (k u).re) (Icc 0 L) :=
    continuous_re.comp_continuousOn (S.diff.continuousOn.comp continuous_ofReal.continuousOn fun u
        _ => hreal u)
  have hcont' : ContinuousOn (fun u : ℝ => -(k u).re) (Icc 0 L) := hcont.neg
  have hsym : ∀ {a' b' u r : ℝ}, 0 ≤ a' → b' ≤ L → u ∈ Icc a' b' → r ∈ Icc a' b' →
      ((∀ t ∈ Icc a' b', -y₀ + (M + 4) ≤ (k t).re) ∨ (∀ t ∈ Icc a' b', (k t).re ≤ -y₀ - (M + 4))) →
      |(k u).re - (k r).re| ≤ ℓ := by
    intro a' b' u r h0 hbL hu hr h
    rcases le_total r u with hru | hru
    · have hs := Icc_subset_Icc hr.1 hu.2
      exact h.elim (fun h => hright r u (h0.trans hr.1) hru (hu.2.trans hbL) fun t ht => h t (hs
          ht))
        (fun h => hleft r u (h0.trans hr.1) hru (hu.2.trans hbL) fun t ht => h t (hs ht))
    · have hs := Icc_subset_Icc hu.1 hr.2
      rw [abs_sub_comm]
      exact h.elim (fun h => hright u r (h0.trans hu.1) hru (hr.2.trans hbL) fun t ht => h t (hs
          ht))
        (fun h => hleft u r (h0.trans hu.1) hru (hr.2.trans hbL) fun t ht => h t (hs ht))
  have h0m : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.2 hL
  have hLm : L ∈ Icc (0 : ℝ) L := right_mem_Icc.2 hL
  have ep : p = k ((0 : ℝ):ℂ) := by rw [ofReal_zero]; exact S.left.symm
  have ep' : p' = k (L : ℂ) := S.right.symm
  by_cases hR : ∀ u ∈ Icc 0 L, -y₀ + (M + 4) ≤ (k u).re
  · left; rw [ep, ep']; exact hright 0 L le_rfl hL le_rfl hR
  by_cases hLe : ∀ u ∈ Icc 0 L, (k u).re ≤ -y₀ - (M + 4)
  · left; rw [ep, ep']; exact hleft 0 L le_rfl hL le_rfl hLe
  right
  push Not at hR hLe
  obtain ⟨n, hn, hn'⟩ := hR
  obtain ⟨n', hnn, hnn'⟩ := hLe
  have key : ∀ u ∈ Icc 0 L, -y₀ - (M + 4) - ℓ ≤ (k u).re ∧ (k u).re ≤ -y₀ + (M + 4) + ℓ := by
    intro u hu
    constructor
    · by_contra hlt
      push Not at hlt
      obtain ⟨a', b', r, h1, -, h3, hu', hr, hTr, hTt⟩ := exists_drop hcont'
        (c := -(k u).re - (y₀ + (M + 4))) (by linarith) hu hnn (by linarith)
      have := abs_le.1 (hsym h1 h3 hu' hr (Or.inr fun t ht => by linarith [hTt t ht]))
      linarith
    · by_contra hlt
      push Not at hlt
      obtain ⟨a', b', r, h1, -, h3, hu', hr, hTr, hTt⟩ := exists_drop hcont
        (c := (k u).re - (-y₀ + (M + 4))) (by linarith) hu hn (by linarith)
      have := abs_le.1 (hsym h1 h3 hu' hr (Or.inl fun t ht => by linarith [hTt t ht]))
      linarith
  rintro z (rfl | rfl)
  · rw [ep]; exact key 0 h0m
  · rw [ep']; exact key L hLm

end geo

/-! ### Lemma 21.2 from the results of Section 18 -/

/-- `E`, Section 18.4 -/
def hornDom (F Ψ : ℂ → ℂ) (D₀ : Set ℂ) : Set ℂ := {y | ∃ j : ℕ, F^[j] (Ψ y) ∈ D₀}

open Classical in
/-- `G(y) = y + φ(F^j Ψ(y)) - j` for any `j` with `F^j Ψ(y) ∈ D₀`, Section 18.4 -/
noncomputable def hornG (F Ψ φ : ℂ → ℂ) (D₀ : Set ℂ) (y : ℂ) : ℂ :=
  if h : ∃ j : ℕ, F^[j] (Ψ y) ∈ D₀ then y + φ (F^[Nat.find h] (Ψ y)) - (Nat.find h : ℕ) else 0

/-- `Φ_j(x) = φ(F^j Ψ(x)) - j`, Section 20.1 -/
noncomputable def Phi (F Ψ φ : ℂ → ℂ) (j : ℕ) (x : ℂ) : ℂ := φ (F^[j] (Ψ x)) - j

/-- `V` is simply connected and `S ⊆ V` has diameter at most `r` in the hyperbolic metric of `V`. -/
def HypDiamLe (V S : Set ℂ) (r : ℝ) : Prop :=
  IsSimplyConnected V ∧ ∀ z ∈ S, ∀ w ∈ S, ∃ k L, HypSeg V k L z w ∧ L ≤ r

/-- The objects at the root `r_H` (Section 21.1) and the facts of Section 18 used in Section 21.
`f` is the
quadratic polynomial at `r_H`, `F = f^n` the return, `φ` the incoming coordinate on the basin `D₀`
of `0`, `Ψ` the
outgoing function, `Ω a r` the component of `φ⁻¹(D(a,r))` containing `u_a = F^a(0)`. All fields
are NEW
([Jas26b], numbers below), except `f_diff` and `isOpen_D₀`, which are trivial.
PROVED where used (`RootActual.root_actual`); the labels give the origin. -/
structure Root (f : ℂ → ℂ) (n : ℕ) (Ψ φ : ℂ → ℂ) (D₀ : Set ℂ) (Ω : ℤ → ℝ → Set ℂ) (cΩ aΩ CΩ Y : ℝ)
    : Prop where
  f_diff : Differentiable ℂ f
  isOpen_D₀ : IsOpen D₀
  /-- `D₀` is an invariant basin -/
  maps : MapsTo f^[n] D₀ D₀
  /-- 18.2 -/
  zero_mem : (0 : ℂ) ∈ D₀
  /-- 18.2 -/
  φ_diff : DifferentiableOn ℂ φ D₀
  /-- 18.2 -/
  φ_zero : φ 0 = 0
  /-- 18.2 -/
  φ_add : ∀ z ∈ D₀, φ (f^[n] z) = φ z + 1
  /-- 18.3: components of the open set `φ⁻¹(D(a,r))` in `D₀` -/
  Ω_open : ∀ (a : ℤ) (r : ℝ), aΩ ≤ a → 0 < r → r ≤ 2 * cΩ * a → IsOpen (Ω a r) ∧ Ω a r ⊆ D₀
  /-- 18.3(a) -/
  Ω_conf : ∀ (a : ℤ) (r : ℝ), aΩ ≤ a → 0 < r → r ≤ 2 * cΩ * a → InjOn φ (Ω a r) ∧ φ '' Ω a r =
      ball (a : ℂ) r
  /-- 18.3(c) -/
  Ω_mono : ∀ (a a' : ℤ) (r r' : ℝ), aΩ ≤ a → 0 < r → r ≤ 2 * cΩ * a → aΩ ≤ a' → 0 < r' → r' ≤ 2 *
      cΩ * a' →
    ball (a' : ℂ) r' ⊆ ball (a : ℂ) r → Ω a' r' ⊆ Ω a r
  /-- 18.4(b) -/
  Ψ_diff : Differentiable ℂ Ψ
  /-- 18.4(b) -/
  Ψ_semi : ∀ y, f^[n] (Ψ (y + 1)) = Ψ y
  /-- 18.6 -/
  branch : ∀ V : Set ℂ, IsOpen V → IsSimplyConnected V → Disjoint V (closure {z | ∃ m ≥ 1, z =
      f^[m] 0}) →
    ∀ y₀, Ψ y₀ ∈ V → deriv Ψ y₀ ≠ 0 ∧
      ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ V ∧ Λ (Ψ y₀) = y₀ ∧ ∀ z ∈ V, Ψ (Λ z) = z
  /-- 18.7, `1 ≤ Y` -/
  one_le : 1 ≤ Y
  /-- 18.7(a) -/
  upper : ∀ z : ℂ, Y < z.im → z ∉ hornDom f^[n] Ψ D₀
  /-- 18.7(b) -/
  lower : ∀ z : ℂ, z.im < -Y → z ∈ hornDom f^[n] Ψ D₀ ∧ ‖hornG f^[n] Ψ φ D₀ z‖ ≤ 1
  /-- 18.7(b) -/
  decay : ∃ C, ∀ z : ℂ, z.im < -Y → ‖hornG f^[n] Ψ φ D₀ z‖ ≤ C / |z.im|
  /-- 18.8, for the component `V` that contains `p`; its proof shows that `V` is simply connected -/
  pull : ∀ (a : ℤ) (m' L : ℕ), aΩ ≤ a → 1 ≤ m' → (m' : ℝ) + 1 / 2 ≤ 2 * cΩ * a →
    ∀ p ∈ (f^[n])^[L] ⁻¹' Ω a (m' + 1 / 2),
      HypDiamLe (connectedComponentIn ((f^[n])^[L] ⁻¹' Ω a (m' + 1 / 2)) p)
        (connectedComponentIn ((f^[n])^[L] ⁻¹' Ω a (m' + 1 / 2)) p ∩
          (f^[n])^[L] ⁻¹' {z ∈ Ω a (m' + 1 / 2) | ‖φ z - a‖ ≤ m'}) (CΩ * (m' + 1))
  /-- Proof of 21.2, from Section 18.1: the closure of the critical orbit `z_m`, `m ≥ 1`, consists
  of the `z_m` and
  of the parabolic cycle, which lies in the Julia set; and `z_m` is attracted to `D₀` only if `n ∣
  m`. -/
  post : ∀ w ∈ closure {z | ∃ m ≥ 1, z = f^[m] 0}, ∀ L : ℕ, (f^[n])^[L] w ∈ D₀ → ∃ i ≥ 1, w =
      (f^[n])^[i] 0

/-- The assertion of Lemma 21.2 with the constants `A` and `j₀`: for every `j ≥ j₀` and every
continuous path
`x` on `[s,t]` with `F^j Ψ(x) ∈ Ω_j(cΩ j)` and `|y| ≤ cΩ j/20`, `y = Φ_j(x)`, either `osc Re x ≤
R` or (21.1), and
`osc Re x ≤ X + 2R`, where `h₁ = 1 + sup |Im y|`, `X = osc Re y` and `R = A (h₁ + √(1 + X))`. -/
def InvLemma (f : ℂ → ℂ) (n : ℕ) (Ψ φ : ℂ → ℂ) (Ω : ℤ → ℝ → Set ℂ) (cΩ A : ℝ) (j₀ : ℕ) : Prop :=
  ∀ j : ℕ, j₀ ≤ j → ∀ (s t : ℝ) (x : ℝ → ℂ), s ≤ t → ContinuousOn x (Icc s t) →
    (∀ u ∈ Icc s t, (f^[n])^[j] (Ψ (x u)) ∈ Ω j (cΩ * j)) →
    (∀ u ∈ Icc s t, ‖Phi f^[n] Ψ φ j (x u)‖ ≤ cΩ * j / 20) →
    let y := fun u => Phi f^[n] Ψ φ j (x u)
    let h₁ := 1 + sSup ((fun u => |(y u).im|) '' Icc s t)
    let X := osc (fun u => (y u).re) s t
    let R := A * (h₁ + √(1 + X))
    Alt x y R s t ∧ osc (fun u => (x u).re) s t ≤ X + 2 * R

namespace Root
variable {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ} {cΩ aΩ CΩ Y : ℝ}

lemma F_diff (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (j : ℕ) : Differentiable ℂ (f^[n])^[j] :=
  (T.f_diff.iterate n).iterate j

lemma semi (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (m : ℕ) (y : ℂ) : (f^[n])^[m] (Ψ (y + m)) = Ψ y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', show y + ((m + 1 : ℕ) : ℂ) = (y + 1)
      + m by push_cast; ring,
      ih, T.Ψ_semi]

lemma φ_iter (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (m : ℕ) {z : ℂ} (hz : z ∈ D₀) :
    (f^[n])^[m] z ∈ D₀ ∧ φ ((f^[n])^[m] z) = φ z + m := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨T.maps ih.1, by rw [T.φ_add _ ih.1, ih.2]; push_cast; ring⟩

lemma hornG_eq (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {y : ℂ} {j : ℕ} (h : (f^[n])^[j] (Ψ y) ∈ D₀) :
    hornG f^[n] Ψ φ D₀ y = y + Phi f^[n] Ψ φ j y := by
  classical
  have hex : ∃ j : ℕ, (f^[n])^[j] (Ψ y) ∈ D₀ := ⟨j, h⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.find_min' hex h)
  rw [hornG, dite_eq_left hex, Phi]
  have h1 := (T.φ_iter k (Nat.find_spec hex)).2
  rw [← Function.iterate_add_apply, add_comm k, ← hk] at h1
  rw [h1]
  have h2 : (j : ℂ) = Nat.find hex + k := by exact_mod_cast hk
  rw [h2]; ring

lemma horn (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) : Horn (hornDom f^[n] Ψ D₀) (hornG f^[n] Ψ φ D₀)
    Y where
  isOpen := by
    have : hornDom f^[n] Ψ D₀ = ⋃ j : ℕ, (fun y => (f^[n])^[j] (Ψ y)) ⁻¹' D₀ := by ext; simp
        [hornDom]
    rw [this]
    exact isOpen_iUnion fun j => T.isOpen_D₀.preimage ((T.F_diff j).continuous.comp
        T.Ψ_diff.continuous)
  add_one z := by
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [← T.Ψ_semi z, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact T.maps hj
    · rintro ⟨j, hj⟩
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, T.Ψ_semi]; exact hj
  periodic z := by
    rintro ⟨j, hj⟩
    have h1 : (f^[n])^[j + 1] (Ψ (z + 1)) = (f^[n])^[j] (Ψ z) := by
      rw [Function.iterate_succ_apply, T.Ψ_semi]
    rw [T.hornG_eq hj, T.hornG_eq (j := j + 1) (by rw [h1]; exact hj), Phi, Phi, h1]
    push_cast; ring
  diff := by
    rintro z ⟨j, hj⟩
    have hc : Continuous fun y => (f^[n])^[j] (Ψ y) := (T.F_diff j).continuous.comp
        T.Ψ_diff.continuous
    have hev : hornG f^[n] Ψ φ D₀ =ᶠ[𝓝 z] fun y => y + Phi f^[n] Ψ φ j y := by
      filter_upwards [hc.continuousAt.eventually (T.isOpen_D₀.mem_nhds hj)] with y hy using
          T.hornG_eq hy
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
    have h1 : DifferentiableAt ℂ φ ((f^[n])^[j] (Ψ z)) := T.φ_diff.differentiableAt
        (T.isOpen_D₀.mem_nhds hj)
    have h2 : DifferentiableAt ℂ (fun y => (f^[n])^[j] (Ψ y)) z := ((T.F_diff j) _).comp z
        (T.Ψ_diff z)
    exact differentiableAt_id.add ((h1.comp z h2).sub_const _)
  one_le := T.one_le
  upper := T.upper
  lower := T.lower
  decay := T.decay

lemma Phi_cont (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {j : ℕ} (hcj : 0 < cΩ * j) (hj : aΩ ≤ j)
    {s : Set ℝ}
    {x : ℝ → ℂ} (hx : ContinuousOn x s) (hgood : ∀ u ∈ s, (f^[n])^[j] (Ψ (x u)) ∈ Ω j (cΩ * j)) :
    ContinuousOn (fun u => Phi f^[n] Ψ φ j (x u)) s := by
  have h1 := (T.Ω_open j _ (by simpa using hj) hcj (by push_cast; linarith)).2
  refine ContinuousOn.sub ?_ continuousOn_const
  exact T.φ_diff.continuousOn.comp
    ((T.F_diff j).continuous.comp_continuousOn (T.Ψ_diff.continuous.comp_continuousOn hx))
    fun u hu => h1 (hgood u hu)

/-- The pullback argument in the proof of Lemma 21.2: the path `x` lies in a simply connected
domain `D ⊆ E` with
(21.2), in which any two of its points have hyperbolic distance at most `CΩ (M + 1)`. -/
lemma exists_domain (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {j : ℕ} {y₀ : ℤ} {M : ℕ}
    (hcj : 0 < cΩ * j) (hj : aΩ ≤ j) (ha : aΩ ≤ j + y₀) (hM : 1 ≤ M) (hMa : (M : ℝ)
        + 1 / 2 ≤ 2 * cΩ * (j + y₀))
    (hyM : |(y₀ : ℝ)| + M + 1 / 2 ≤ cΩ * j) {s t : ℝ} (hst : s ≤ t) {x : ℝ → ℂ} (hx : ContinuousOn
        x (Icc s t))
    (hgood : ∀ u ∈ Icc s t, (f^[n])^[j] (Ψ (x u)) ∈ Ω j (cΩ * j))
    (hy : ∀ u ∈ Icc s t, ‖Phi f^[n] Ψ φ j (x u) - y₀‖ ≤ M) {u u' : ℝ} (hu : u ∈ Icc s t)
        (hu' : u' ∈ Icc s t) :
    ∃ D ⊆ hornDom f^[n] Ψ D₀, (∀ z ∈ D, ‖hornG f^[n] Ψ φ D₀ z - z - ((y₀ : ℝ) : ℂ)‖ < (M : ℝ)
        + 1 / 2) ∧
      ∃ k L, HypSeg D k L (x u) (x u') ∧ L ≤ CΩ * (M + 1) := by
  set F := f^[n] with hF
  set r : ℝ := M + 1 / 2 with hr
  set a : ℤ := j + y₀ with hadef
  have har : (a : ℝ) = j + y₀ := by simp [hadef]
  have hr0 : 0 < r := by positivity
  have ha' : aΩ ≤ (a : ℝ) := by rw [har]; exact ha
  have hra : r ≤ 2 * cΩ * a := by rw [har]; exact hMa
  have hj' : aΩ ≤ ((j : ℤ) : ℝ) := by simpa using hj
  have hrj : cΩ * j ≤ 2 * cΩ * ((j : ℤ) : ℝ) := by push_cast; linarith
  obtain ⟨hΩo, hΩD⟩ := T.Ω_open a r ha' hr0 hra
  obtain ⟨-, hΩi⟩ := T.Ω_conf a r ha' hr0 hra
  have hsubΩ : Ω a r ⊆ Ω j (cΩ * j) := T.Ω_mono j a _ _ hj' hcj hrj ha' hr0 hra
    (ball_subset_ball' (by
      rw [dist_eq_norm]
      have : ((a : ℤ) : ℂ) - ((j : ℤ) : ℂ) = ((y₀ : ℝ) : ℂ) := by simp [hadef]
      rw [this, norm_real, Real.norm_eq_abs]; linarith))
  have hΩjD := (T.Ω_open j _ hj' hcj hrj).2
  have hφi := (T.Ω_conf j _ hj' hcj hrj).1
  -- the path in `K_a(M)`
  have hK : ∀ v ∈ Icc s t, F^[j] (Ψ (x v)) ∈ {z ∈ Ω a r | ‖φ z - a‖ ≤ M} := fun v hv => by
    have e : φ (F^[j] (Ψ (x v))) - a = Phi F Ψ φ j (x v) - y₀ := by
      rw [Phi, hadef]; push_cast; ring
    have h1 : ‖φ (F^[j] (Ψ (x v))) - a‖ ≤ M := by rw [e]; exact hy v hv
    obtain ⟨z, hz, hzφ⟩ : φ (F^[j] (Ψ (x v))) ∈ φ '' Ω a r := by
      rw [hΩi, mem_ball_iff_norm]; exact h1.trans_lt (by rw [hr]; linarith)
    rw [← hφi (hsubΩ hz) (hgood v hv) hzφ] at h1 ⊢
    exact ⟨hz, h1⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (|(y₀ : ℝ)| + M + 1)
  have hshift : ∀ z, F^[j + m₀] (Ψ (z + m₀)) = F^[j] (Ψ z) := fun z => by
    rw [Function.iterate_add_apply, T.semi]
  set P := F^[j + m₀] ⁻¹' Ω a r with hP
  have hPo : IsOpen P := hΩo.preimage (T.F_diff _).continuous
  have hsm : s ∈ Icc s t := left_mem_Icc.2 hst
  have hPmem : ∀ v ∈ Icc s t, Ψ (x v + m₀) ∈ P := fun v hv => by
    rw [hP, mem_preimage, hshift]; exact (hK v hv).1
  set V := connectedComponentIn P (Ψ (x s + m₀)) with hV
  have hVo : IsOpen V := hPo.connectedComponentIn
  have hVP : V ⊆ P := connectedComponentIn_subset _ _
  have hpc : ContinuousOn (fun v => Ψ (x v + m₀)) (Icc s t) :=
    T.Ψ_diff.continuous.comp_continuousOn (hx.add continuousOn_const)
  have hVmem : ∀ v ∈ Icc s t, Ψ (x v + m₀) ∈ V := fun v hv =>
    (isPreconnected_Icc.image _ hpc).subset_connectedComponentIn (mem_image_of_mem (fun v => Ψ (x
        v + m₀)) hsm)
      (by rintro _ ⟨w, hw, rfl⟩; exact hPmem w hw) (mem_image_of_mem (fun v => Ψ (x v + m₀)) hv)
  obtain ⟨hsc, hdiam⟩ := T.pull a M (j + m₀) ha' hM hra (Ψ (x s + m₀)) (hPmem s hsm)
  have hKmem : ∀ v ∈ Icc s t, Ψ (x v + m₀) ∈ V ∩ F^[j + m₀] ⁻¹' {z ∈ Ω a r | ‖φ z - a‖ ≤ M} :=
      fun v hv =>
    ⟨hVmem v hv, by rw [mem_preimage, hshift]; exact hK v hv⟩
  obtain ⟨k, L, hkL, hL⟩ := hdiam _ (hKmem u hu) _ (hKmem u' hu')
  have hdisj : Disjoint V (closure {z | ∃ m ≥ 1, z = f^[m] 0}) := by
    refine disjoint_left.2 fun w hw hw' => ?_
    have hwΩ : F^[j + m₀] w ∈ Ω a r := hVP hw
    obtain ⟨i, hi, rfl⟩ := T.post w hw' (j + m₀) (hΩD hwΩ)
    rw [← Function.iterate_add_apply] at hwΩ
    have h1 := (T.φ_iter (j + m₀ + i) T.zero_mem).2
    have h2 : φ (F^[j + m₀ + i] 0) ∈ ball (a : ℂ) r := hΩi ▸ mem_image_of_mem φ hwΩ
    rw [h1, T.φ_zero, zero_add, mem_ball_iff_norm] at h2
    have h3 : (((j + m₀ + i : ℕ) : ℂ) - ((a : ℤ) : ℂ)) = ((m₀ + i - y₀ : ℝ) : ℂ) := by
      rw [hadef]; push_cast; ring
    rw [h3, norm_real, Real.norm_eq_abs] at h2
    have h4 := (le_abs_self _).trans_lt h2
    have h5 := le_abs_self (y₀ : ℝ)
    have h6 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    rw [hr] at h4
    linarith
  have hkV : k '' hstrip = V := hkL.image
  obtain ⟨-, Λ, hΛd, hΛ0, hΛ⟩ := T.branch V hVo hsc hdisj (x s + m₀) (hVmem s hsm)
  have hΛi : InjOn Λ V := fun z hz w hw h => by rw [← hΛ z hz, ← hΛ w hw, h]
  have hΛo : IsOpen (Λ '' V) := by
    rcases (hΛd.analyticOnNhd hVo).is_constant_or_isOpen isPreconnected_connectedComponentIn with
        ⟨w, hw⟩ | h
    · exfalso
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hVo _ (hVmem s hsm)
      have h1 : Ψ (x s + m₀) + (ε / 2 : ℝ) ∈ V := hb (by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by
            positivity)]; linarith)
      have h2 := hΛi h1 (hVmem s hsm) ((hw _ h1).trans (hw _ (hVmem s hsm)).symm)
      have h3 : ((ε / 2 : ℝ) : ℂ) = 0 := by simpa using h2
      have : ε / 2 = 0 := by exact_mod_cast h3
      linarith
    · exact h V Subset.rfl hVo
  -- uniqueness of the lift
  have hlift : ∀ v ∈ Icc s t, Λ (Ψ (x v + m₀)) = x v + m₀ := by
    set S : Set ℝ := {v | v ∈ Icc s t ∧ Λ (Ψ (x v + m₀)) = x v + m₀}
    have hxc : ContinuousOn (fun v => x v + (m₀ : ℂ)) (Icc s t) := hx.add continuousOn_const
    have hS : IsClosed S := by
      have h1 : ContinuousOn (fun v => Λ (Ψ (x v + m₀)) - (x v + m₀)) (Icc s t) :=
        (hΛd.continuousOn.comp hpc hVmem).sub hxc
      have h2 := h1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℂ)))
      convert h2 using 1
      ext v; simp [S, sub_eq_zero]
    have hsub : Icc s t ⊆ S := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (by
        have h0 : S ∩ Icc s t = S := inter_eq_left.2 fun v hv => hv.1
        rwa [h0]) ⟨hsm, hΛ0⟩ ?_
      rintro v ⟨⟨hv, hve⟩, hv'⟩
      have h1 : ∀ᶠ w in 𝓝[Icc s t] v, x w + (m₀ : ℂ) ∈ Λ '' V :=
        (hxc v hv).eventually (hΛo.mem_nhds ⟨_, hVmem v hv, hve⟩)
      have h2 : ∀ᶠ w in 𝓝[>] v, w ∈ Icc s t := by
        filter_upwards [Ioo_mem_nhdsGT hv'.2] with w hw using ⟨hv'.1.trans hw.1.le, hw.2.le⟩
      have h3 : 𝓝[>] v ≤ 𝓝[Icc s t] v := le_inf inf_le_left (le_principal_iff.2 h2)
      filter_upwards [h3 h1, h2] with w ⟨q, hq, hqw⟩ hw
      refine ⟨hw, ?_⟩
      rw [← hqw, hΛ q hq]
    exact fun v hv => (hsub hv).2
  refine ⟨(fun z => z - (m₀ : ℂ)) '' (Λ '' V), ?_, ?_, fun w => Λ (k w) - m₀, L, ⟨?_, ?_, ?_, ?_,
      ?_, hkL.nonneg⟩, hL⟩
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨j, ?_⟩
    rw [← hshift, sub_add_cancel, hΛ v hv]; exact hΩD (hVP hv)
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have h1 : F^[j] (Ψ (Λ v - m₀)) = F^[j + m₀] v := by rw [← hshift, sub_add_cancel, hΛ v hv]
    have h2 : F^[j + m₀] v ∈ Ω a r := hVP hv
    rw [T.hornG_eq (j := j) (by rw [← hF, h1]; exact hΩD h2), Phi, ← hF, h1]
    have h3 : φ (F^[j + m₀] v) ∈ ball (a : ℂ) r := hΩi ▸ mem_image_of_mem φ h2
    rw [mem_ball_iff_norm] at h3
    refine lt_of_eq_of_lt ?_ h3
    congr 1
    rw [hadef]; push_cast; ring
  · exact (hΛd.comp hkL.diff fun w hw => hkV ▸ mem_image_of_mem k hw).sub_const _
  · intro w hw w' hw' h
    have h1 := sub_left_injective h
    exact hkL.inj hw hw' (hΛi (hkV ▸ mem_image_of_mem k hw) (hkV ▸ mem_image_of_mem k hw') h1)
  · rw [← hkV, image_image, image_image]
  · simp only [hkL.left, hlift u hu, add_sub_cancel_right]
  · simp only [hkL.right, hlift u' hu', add_sub_cancel_right]
private lemma sqrt_rounded_height_le {M X h : ℝ} (hX : 0 ≤ X) (hh : 1 ≤ h)
    (hM : M < X / 2 + h + 2) : √(M + 1) ≤ √(1 + X) + h + 2 := by
  have hroot := Real.sqrt_nonneg (1 + X)
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hcross := mul_nonneg hroot hh0
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + X by linarith only [hX])
  refine Real.sqrt_le_iff.2 ⟨by linarith only [hroot, hh], ?_⟩
  nlinarith only [hsq, hM, hX, hh, hroot, hcross, sq_nonneg h]

/-- **Lemma 21.2**, with the topological step `Below` as a hypothesis (removed in
`Julia.lemma_21_2`). The constants `A` and `j₀` depend only on the absolute constants `cΩ, aΩ, CΩ,
Y`. Given: Section
18 (`Root`) and the topological step `Below` of Lemma 21.1. The assumption `cΩ ≤ 1/4` is made in
the proof of 18.3. -/
theorem lemma_21_2 (cΩ aΩ CΩ Y : ℝ) (hc : 0 < cΩ) (hc' : cΩ ≤ 1 / 4) (hCΩ : 0 ≤ CΩ) :
    ∃ A : ℝ, ∃ j₀ : ℕ, 0 < A ∧ ∀ (f : ℂ → ℂ) (n : ℕ) (Ψ φ : ℂ → ℂ) (D₀ : Set ℂ) (Ω : ℤ → ℝ → Set ℂ),
      Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y → Below (hornDom f^[n] Ψ D₀) →
      InvLemma f n Ψ φ Ω cΩ A j₀ := by
  set K := (16 * |Y| * CΩ + 1) * (8 * |Y| / π) with hK
  have hK0 : 0 ≤ K := by positivity
  set C' := √K with hC'
  have hC'0 : 0 ≤ C' := Real.sqrt_nonneg _
  refine ⟨2 * C' + 8, ⌈max (2 * aΩ) (100 / cΩ)⌉₊, by positivity, ?_⟩
  intro f n Ψ φ D₀ Ω T bel j hj s t x hst hx hgood hyb y h₁ X R
  have hY := T.one_le
  have hYa : |Y| = Y := abs_of_nonneg (by linarith)
  have hj1 : max (2 * aΩ) (100 / cΩ) ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have hja : 2 * aΩ ≤ j := (le_max_left _ _).trans hj1
  have hjc : 100 ≤ cΩ * j := by
    have := (le_max_right _ _).trans hj1
    rwa [div_le_iff₀ hc, mul_comm] at this
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hcj4 : cΩ * j ≤ j / 4 := by nlinarith
  have hjr : cΩ * j ≤ 2 * cΩ * ((j : ℤ) : ℝ) := by push_cast; linarith
  have hyc : ContinuousOn y (Icc s t) := by
    have h1 := (T.Ω_open j _ (by push_cast; linarith) (by linarith : 0 < cΩ * (j : ℝ)) hjr).2
    refine ContinuousOn.sub ?_ continuousOn_const
    exact T.φ_diff.continuousOn.comp
      ((T.F_diff j).continuous.comp_continuousOn (T.Ψ_diff.continuous.comp_continuousOn hx))
      fun u hu => h1 (hgood u hu)
  have hyr : ContinuousOn (fun u => (y u).re) (Icc s t) := continuous_re.comp_continuousOn hyc
  have hyi : ContinuousOn (fun u => |(y u).im|) (Icc s t) :=
    (continuous_abs.comp continuous_im).comp_continuousOn hyc
  have hxr : ContinuousOn (fun u => (x u).re) (Icc s t) := continuous_re.comp_continuousOn hx
  obtain ⟨q, hq, hq', hqm⟩ := exists_max hst hyi
  obtain ⟨p, hp, hp', hpm⟩ := exists_max hst hyr
  obtain ⟨l, hl, hl', hlm⟩ := exists_min hst hyr
  have hh₁ : h₁ = 1 + |(y q).im| := by simp only [h₁, hq']
  have hX : X = (y p).re - (y l).re := by simp only [X, osc, hp', hl']
  have hX0 : 0 ≤ X := by rw [hX]; linarith [hlm p hp]
  have hpb := (abs_re_le_norm _).trans (hyb p hp)
  have hlb := (abs_re_le_norm _).trans (hyb l hl)
  have hqb := (abs_im_le_norm _).trans (hyb q hq)
  have hpb' := abs_le.1 hpb
  have hlb' := abs_le.1 hlb
  have hh1 : 1 ≤ h₁ := by rw [hh₁]; linarith [abs_nonneg (y q).im]
  set mid := ((y p).re + (y l).re) / 2 with hmid
  set y₀ : ℤ := round mid with hy₀
  have hry := abs_le.1 (abs_sub_round mid)
  set M : ℕ := ⌈X / 2 + h₁ + 1⌉₊ with hM
  have hM1 : X / 2 + h₁ + 1 ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < X / 2 + h₁ + 1 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hy0b : |(y₀ : ℝ)| ≤ cΩ * j / 20 + 1 / 2 := by
    rw [abs_le]; constructor <;> [skip; skip] <;> · simp only [← hy₀] at hry; linarith [hry.1,
        hry.2, hpb'.1, hpb'.2, hlb'.1, hlb'.2]
  have hXb : X ≤ cΩ * j / 10 := by rw [hX]; linarith [hpb'.2, hlb'.1]
  have hh1b : h₁ ≤ 1 + cΩ * j / 20 := by rw [hh₁]; linarith
  have hy0b' := abs_le.1 hy0b
  have hnorm : ∀ u ∈ Icc s t, ‖y u - y₀‖ ≤ M := fun u hu => by
    have h1 : |(y u - y₀).re| ≤ X / 2 + 1 / 2 := by
      have h2 := hpm u hu; have h3 := hlm u hu
      simp only [sub_re, intCast_re]
      simp only [← hy₀] at hry
      rw [abs_le, hX]; constructor <;> linarith [hry.1, hry.2]
    have h2 : |(y u - y₀).im| ≤ h₁ - 1 := by
      simp only [sub_im, intCast_im, sub_zero]; rw [hh₁]; linarith [hqm u hu]
    linarith [norm_le_abs_re_add_abs_im (y u - y₀)]
  -- the geometric part
  have hgeo : ∀ u ∈ Icc s t, ∀ u' ∈ Icc s t, |(x u').re - (x u).re| ≤ C' * √(M + 1) ∨
      ∀ z ∈ ({x u, x u'} : Set ℂ), -(y₀ : ℝ) - (M + 4) - C' * √(M + 1) ≤ z.re ∧
        z.re ≤ -(y₀ : ℝ) + (M + 4) + C' * √(M + 1) := by
    intro u hu u' hu'
    have hM1' : 1 ≤ M := by
      have : (1 : ℝ) ≤ M := by linarith
      exact_mod_cast this
    obtain ⟨D, hDE, hDG, k, L, hkL, hL⟩ := T.exists_domain (y₀ := y₀) (M := M) (by linarith)
        (by linarith)
      (by linarith [hy0b'.1]) hM1' (by nlinarith [hy0b'.1]) (by linarith) hst hx hgood hnorm hu hu'
    have hle : √((16 * Y * L + 1) * (8 * Y / π)) ≤ C' * √(M + 1) := by
      rw [hC', ← Real.sqrt_mul hK0]
      refine Real.sqrt_le_sqrt ?_
      rw [hK, hYa]
      have h1 : 16 * Y * L + 1 ≤ (16 * Y * CΩ + 1) * (M + 1) := by
        have : 16 * Y * L ≤ 16 * Y * (CΩ * (M + 1)) := by gcongr
        nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      calc _ ≤ ((16 * Y * CΩ + 1) * (M + 1)) * (8 * Y / π) := by gcongr
        _ = _ := by ring
    rcases T.horn.geodesic bel hkL hDE hDG with h | h
    · exact Or.inl (h.trans hle)
    · exact Or.inr fun z hz => ⟨le_trans (by linarith only [hle]) (h z hz).1, (h z hz).2.trans (by
        linarith only [hle])⟩
  have hsq := sqrt_rounded_height_le (M := (M : ℝ)) hX0 hh1 (by linarith only [hM2])
  have hsX : 1 ≤ √(1 + X) := by rw [Real.one_le_sqrt]; linarith only [hX0]
  have hR : C' * √(M + 1) + h₁ + 7 ≤ R := by
    have hs : √((M : ℝ) + 1) ≤ 2 * (h₁ + √(1 + X)) := by
      linarith only [hsq, hh1, hsX]
    have hproduct := mul_le_mul_of_nonneg_left hs hC'0
    simp only [R]
    nlinarith only [hproduct, hh1, hsX]
  have hAlt : Alt x y R s t := by
    obtain ⟨u, hu, hue, hum⟩ := exists_min hst hxr
    obtain ⟨u', hu', hue', hum'⟩ := exists_max hst hxr
    simp only [← hy₀] at hry
    rcases hgeo u hu u' hu' with h | h
    · left
      rw [osc, hue, hue']
      linarith only [h, hR, hh1, le_abs_self ((x u').re - (x u).re)]
    · right
      intro v hv
      have h1 := (h _ (Or.inl rfl)).1
      have h2 := (h _ (Or.inr rfl)).2
      have h3 := hum v hv
      have h4 := hum' v hv
      rw [hp', hl']
      have hy₀p : (y₀ : ℝ) - (y p).re ≤ - X / 2 + 1 / 2 := by
        linarith only [hry.1, hmid, hX]
      have hy₀l : (y l).re - (y₀ : ℝ) ≤ - X / 2 + 1 / 2 := by
        linarith only [hry.2, hmid, hX]
      constructor <;> linarith only [h1, h2, h3, h4, hy₀p, hy₀l, hM2, hR]
  refine ⟨hAlt, ?_⟩
  have hR0 : 0 ≤ R := by
    linarith only [hR, hh1, mul_nonneg hC'0 (Real.sqrt_nonneg ((M : ℝ) + 1))]
  rcases hAlt with h | h
  · linarith only [h, hX0, hR0]
  · refine (osc_le_iff hst hxr).2 fun u hu v hv => ?_
    have h1 := (h u hu).2
    have h2 := (h v hv).1
    rw [hl'] at h1
    rw [hp'] at h2
    rw [hX]; linarith only [h1, h2]

end Root

/-! ### The topological step of Lemma 21.1 -/

/-- A continuous function on a preconnected set with values in `2πiℤ` is constant. -/
lemma log_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {g : X → ℂ}
    (hg : ContinuousOn g S) (h1 : ∀ x ∈ S, exp (g x) = 1) : ∀ x ∈ S, ∀ y ∈ S, g x = g y := by
  have hint : ∀ x ∈ S, ∃ n : ℤ, g x / (2 * π * I) = n := fun x hx => by
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 x hx)
    exact ⟨n, by rw [hn, mul_div_assoc, div_self two_pi_I_ne_zero, mul_one]⟩
  choose! n hn using hint
  have hn' : ContinuousOn n S := by
    have : ContinuousOn (fun t => ((n t : ℤ) : ℂ)) S := (hg.div_const _).congr fun t ht => (hn t
        ht).symm
    exact (Complex.isClosedEmbedding_intCast.isInducing.continuousOn_iff).2 this
  intro x hx y hy
  have h2 : g x / (2 * π * I) = g y / (2 * π * I) := by rw [hn x hx, hn y hy, (hS.image _
      hn').subsingleton (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)]
  rwa [div_left_inj₀ two_pi_I_ne_zero] at h2

lemma norm_log_le {u : ℂ} (hu : ‖u - 1‖ ≤ 1 / 8) : u ∈ slitPlane ∧ ‖log u‖ ≤ 3 / 16 := by
  constructor
  · refine Or.inl ?_
    have := (abs_le.1 ((abs_re_le_norm (u - 1)).trans hu)).1
    simp only [sub_re, one_re] at this; linarith
  · have := norm_log_one_add_half_le_self (z := u - 1) (hu.trans (by norm_num))
    rw [add_sub_cancel] at this
    linarith

/-- A logarithm of a function that is nearly constant is nearly constant. -/
lemma log_var {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {g u : X → ℂ}
    {c : ℂ}
    (hg : ContinuousOn g S) (hu : ContinuousOn u S) (hu1 : ∀ x ∈ S, ‖u x - 1‖ ≤ 1 / 8)
    (h : ∀ x ∈ S, exp (g x) = c * u x) : ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ 1 / 2 := by
  intro x hx y hy
  have hne : ∀ x ∈ S, u x ≠ 0 := fun x hx => slitPlane_ne_zero (norm_log_le (hu1 x hx)).1
  have h1 := log_const hS (g := fun z => (g z - log (u z)) - (g y - log (u y)))
    ((hg.sub (hu.clog fun z hz => (norm_log_le (hu1 z hz)).1)).sub continuousOn_const)
        (fun z hz => by
      have hc : c ≠ 0 := fun h0 => exp_ne_zero (g y) (by rw [h y hy, h0, zero_mul])
      rw [exp_sub, exp_sub, exp_sub, exp_log (hne z hz), exp_log (hne y hy), h z hz, h y hy,
        mul_div_cancel_right₀ _ (hne z hz), mul_div_cancel_right₀ _ (hne y hy), div_self hc])
            x hx y hy
  simp only [sub_self] at h1
  have h2 : g x - g y = log (u x) - log (u y) := by linear_combination h1
  rw [h2]
  linarith [norm_sub_le (log (u x)) (log (u y)), (norm_log_le (hu1 x hx)).2, (norm_log_le (hu1 y
      hy)).2]

/-- `|(z - a)/(z - b) - 1| ≤ |a - b|/|z - b|` -/
lemma ratio_sub_one {z a b : ℂ} (h : z - b ≠ 0) : ‖(z - a) / (z - b) - 1‖ = ‖a - b‖ / ‖z - b‖ := by
  rw [div_sub_one h, norm_div, show z - a - (z - b) = -(a - b) by ring, norm_neg]

/-- If the complement of the compact set `K` is connected, then `(z-a)/(z-b)` has a continuous
logarithm on `K`
for all `a, b ∉ K`. -/
lemma log_on_full {K : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected Kᶜ) {a b : ℂ} (ha : a ∈ Kᶜ)
    (hb : b ∈ Kᶜ) :
    ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ z ∈ K, exp (L z) = (z - a) / (z - b) := by
  have hne : ∀ {z w : ℂ}, z ∈ K → w ∈ Kᶜ → z - w ≠ 0 := fun hz hw h => hw (sub_eq_zero.1 h ▸ hz)
  refine hKc.induction₂ (fun a b => a ∈ Kᶜ → b ∈ Kᶜ → ∃ L : ℂ → ℂ, ContinuousOn L K ∧
    ∀ z ∈ K, exp (L z) = (z - a) / (z - b)) ?_ ?_ ?_ ha hb ha hb
  · intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl x hx
    have h1 : ball x (δ / 16) ∈ 𝓝 x := ball_mem_nhds _ (by positivity)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with y hy _ hyK
    rw [mem_ball_iff_norm] at hy
    have h2 : ∀ z ∈ K, δ / 2 ≤ ‖z - y‖ := fun z hz => by
      by_contra h
      push Not at h
      refine hball (mem_ball_iff_norm.2 ?_) hz
      have := norm_add_le (z - y) (y - x)
      rw [sub_add_sub_cancel] at this
      linarith
    have h3 : ∀ z ∈ K, ‖(z - x) / (z - y) - 1‖ ≤ 1 / 8 := fun z hz => by
      rw [ratio_sub_one (hne hz hyK), div_le_iff₀ (by linarith [h2 z hz]), norm_sub_rev]
      linarith [h2 z hz]
    have hc : ContinuousOn (fun z => (z - x) / (z - y)) K :=
      ContinuousOn.div₀ (continuousOn_id.sub continuousOn_const) (continuousOn_id.sub
          continuousOn_const)
        fun z hz => hne hz hyK
    exact ⟨fun z => log ((z - x) / (z - y)), hc.clog fun z hz => (norm_log_le (h3 z hz)).1,
      fun z hz => exp_log (slitPlane_ne_zero (norm_log_le (h3 z hz)).1)⟩
  · intro x y z hx hy hz h1 h2 _ _
    obtain ⟨L1, c1, e1⟩ := h1 hx hy
    obtain ⟨L2, c2, e2⟩ := h2 hy hz
    refine ⟨fun w => L1 w + L2 w, c1.add c2, fun w hw => ?_⟩
    rw [exp_add, e1 w hw, e2 w hw]
    have := hne hw hy; have := hne hw hz
    field_simp
  · intro x y hx hy h1 _ _
    obtain ⟨L, c, e⟩ := h1 hx hy
    refine ⟨fun w => -L w, c.neg, fun w hw => by rw [exp_neg, e w hw, inv_div]⟩

/-! The line `Γ`: a continuous curve in the plane with `Γ(t+1) = Γ(t) + m`. -/

/-- `Γ` continuous with `Γ(t+1) = Γ(t) + m`, `m > 0`. -/
structure Line (Γ : ℝ → ℂ) (m : ℕ) : Prop where
  cont : Continuous Γ
  pos : 0 < m
  per : ∀ t, Γ (t + 1) = Γ t + m

/-- The points `a` and `b` lie on the same side of `Γ`: `(Γ-a)/(Γ-b)` has a continuous logarithm
that tends to `0` at
both ends. -/
def Same (Γ : ℝ → ℂ) (a b : ℂ) : Prop := ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t, exp (ℓ t) = (Γ t - a)
    / (Γ t - b)) ∧
  Tendsto ℓ atTop (𝓝 0) ∧ Tendsto ℓ atBot (𝓝 0)

namespace Line
variable {Γ : ℝ → ℂ} {m : ℕ}

lemma add_nat (h : Line Γ m) (t : ℝ) (s : ℕ) : Γ (t + s) = Γ t + m * s := by
  induction s with
  | zero => simp
  | succ s ih => push_cast; rw [← add_assoc, h.per, ih]; ring

lemma add_int (h : Line Γ m) (t : ℝ) (s : ℤ) : Γ (t + s) = Γ t + m * s := by
  obtain ⟨n, rfl | rfl⟩ := s.eq_nat_or_neg
  · exact_mod_cast h.add_nat t n
  · have := h.add_nat (t + ((-n : ℤ) : ℝ)) n
    push_cast at this ⊢
    rw [neg_add_cancel_right] at this
    rw [this]; ring

/-- `Γ(t) - m t` is bounded -/
lemma bound (h : Line Γ m) : ∃ M, 0 ≤ M ∧ ∀ t, ‖Γ t - m * t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun t : ℝ => Γ t - m * (t : ℂ)) (h.cont.sub (by fun_prop)).continuousOn
  refine ⟨M, (norm_nonneg _).trans (hM 0 (by simp)), fun t => ?_⟩
  have h1 := hM (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h2 := h.add_int (Int.fract t) ⌊t⌋
  rw [Int.fract_add_floor] at h2
  rw [h2]
  have h3 : (t : ℂ) = ((Int.fract t : ℝ) : ℂ) + ((⌊t⌋ : ℤ) : ℂ) := by
    have := Int.fract_add_floor t
    exact_mod_cast this.symm
  refine le_of_eq_of_le ?_ h1
  congr 1
  rw [h3]; ring

lemma tendsto_div (h : Line Γ m) (a : ℂ) : Tendsto (fun t : ℝ => (Γ t - a) / ((m * t : ℝ) : ℂ))
    (cocompact ℝ) (𝓝 1) := by
  obtain ⟨M, hM0, hM⟩ := h.bound
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  have h1 : Tendsto (fun t : ℝ => (M + ‖a‖) / (m * |t|)) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hm (tendsto_norm_cocompact_atTop (E :=
        ℝ)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h1
  have h2 : ∀ᶠ t : ℝ in cocompact ℝ, t ≠ 0 := by
    have : ({0}ᶜ : Set ℝ) ∈ cocompact ℝ := isCompact_singleton.compl_mem_cocompact
    exact this
  filter_upwards [h2] with t ht
  have h3 : ((m * t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hm.ne' ht
  rw [div_sub_one h3, norm_div, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hm]
  gcongr
  have h4 := norm_sub_le (Γ t - m * t) a
  push_cast
  rw [show Γ t - a - m * t = Γ t - m * t - a by ring]
  linarith [hM t]

lemma tendsto_ratio (h : Line Γ m) (a b : ℂ) : Tendsto (fun t => (Γ t - a) / (Γ t - b))
    (cocompact ℝ) (𝓝 1) := by
  have h1 := (h.tendsto_div a).div (h.tendsto_div b) one_ne_zero
  rw [div_one] at h1
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  refine h1.congr' ?_
  have h2 : ({0}ᶜ : Set ℝ) ∈ cocompact ℝ := isCompact_singleton.compl_mem_cocompact
  filter_upwards [h2] with t ht
  have h3 : ((m * t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hm.ne' ht
  exact div_div_div_cancel_right₀ h3 _ _

lemma isClosed_range (h : Line Γ m) : IsClosed (range Γ) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  have h1 : Tendsto (fun t => ‖Γ t‖) (cocompact ℝ) atTop := by
    obtain ⟨M, hM0, hM⟩ := h.bound
    have h2 : Tendsto (fun t : ℝ => (m : ℝ) * |t| - M) (cocompact ℝ) atTop :=
      tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop hm (tendsto_norm_cocompact_atTop
          (E := ℝ)))
    refine tendsto_atTop_mono (fun t => ?_) h2
    have h3 := norm_sub_le (Γ t) (Γ t - m * t)
    rw [sub_sub_cancel, norm_mul, Complex.norm_natCast, norm_real, Real.norm_eq_abs] at h3
    linarith [hM t]
  have : Tendsto Γ (cocompact ℝ) (cocompact ℂ) := tendsto_norm_atTop_iff_cobounded.1 h1 |>.trans (by
    rw [Metric.cobounded_eq_cocompact])
  exact (isProperMap_iff_tendsto_cocompact.2 ⟨h.cont, this⟩).isClosedMap.isClosed_range

lemma same_of_preconnected (h : Line Γ m) {A : Set ℂ} (hA : IsPreconnected A) (hAΓ : A ⊆ (range
    Γ)ᶜ) {a b : ℂ}
    (ha : a ∈ A) (hb : b ∈ A) : Same Γ a b := by
  have hne : ∀ {t : ℝ} {w : ℂ}, w ∈ A → Γ t - w ≠ 0 := fun {t w} hw h0 =>
    hAΓ hw ⟨t, sub_eq_zero.1 h0⟩
  refine hA.induction₂ (fun a b => a ∈ A → b ∈ A → Same Γ a b) ?_ ?_ ?_ ha hb ha hb
  · intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 h.isClosed_range.isOpen_compl x (hAΓ hx)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (show 0 < δ / 16 by positivity))]
        with y hy _ hyA
    rw [mem_ball_iff_norm] at hy
    have h2 : ∀ t, δ / 2 ≤ ‖Γ t - y‖ := fun t => by
      by_contra h
      push Not at h
      refine hball (mem_ball_iff_norm.2 ?_) (mem_range_self t)
      have := norm_add_le (Γ t - y) (y - x)
      rw [sub_add_sub_cancel] at this
      linarith
    have h3 : ∀ t, ‖(Γ t - x) / (Γ t - y) - 1‖ ≤ 1 / 8 := fun t => by
      rw [ratio_sub_one (hne hyA), div_le_iff₀ (by linarith [h2 t]), norm_sub_rev]
      linarith [h2 t]
    have hc : Continuous (fun t => (Γ t - x) / (Γ t - y)) :=
      (h.cont.sub continuous_const).div₀ (h.cont.sub continuous_const) fun t => hne hyA
    have hlim : Tendsto (fun t => log ((Γ t - x) / (Γ t - y))) (cocompact ℝ) (𝓝 0) := by
      have := (h.tendsto_ratio x y).clog one_mem_slitPlane
      rwa [log_one] at this
    exact ⟨fun t => log ((Γ t - x) / (Γ t - y)), hc.clog fun t => (norm_log_le (h3 t)).1,
      fun t => exp_log (slitPlane_ne_zero (norm_log_le (h3 t)).1), hlim.mono_left
          atTop_le_cocompact,
      hlim.mono_left atBot_le_cocompact⟩
  · intro x y z hx hy hz h1 h2 _ _
    obtain ⟨L1, c1, e1, t1, b1⟩ := h1 hx hy
    obtain ⟨L2, c2, e2, t2, b2⟩ := h2 hy hz
    refine ⟨fun w => L1 w + L2 w, c1.add c2, fun w => ?_, by simpa using t1.add t2,
        by simpa using b1.add b2⟩
    rw [exp_add, e1 w, e2 w]
    have := hne (t := w) hy; have := hne (t := w) hz
    field_simp
  · intro x y hx hy h1 _ _
    obtain ⟨L, c, e, t, b⟩ := h1 hx hy
    exact ⟨fun w => -L w, c.neg, fun w => by rw [exp_neg, e w, inv_div], by simpa using t.neg,
        by simpa using b.neg⟩

/-- A point below `Γ` and a point above `Γ` are not on the same side. -/
lemma not_same (h : Line Γ m) {a b : ℂ} (ha : ∀ t, a.im < (Γ t).im)
    (hb : ∀ t, (Γ t).im < b.im) : ¬Same Γ a b :=
  by
  rintro ⟨ℓ, hℓc, hℓ, htop, hbot⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  have h1 : ∀ t, -I * (Γ t - a) ∈ slitPlane := fun t =>
    Or.inl (by simp only [mul_re, neg_re, neg_im, I_re, I_im, sub_im]; linarith [ha t])
  have h2 : ∀ t, I * (Γ t - b) ∈ slitPlane := fun t =>
    Or.inl (by simp only [mul_re, I_re, I_im, sub_im]; linarith [hb t])
  set ℓ₀ : ℝ → ℂ := fun t => log (-I * (Γ t - a)) - log (I * (Γ t - b)) with hℓ₀
  have hc₀ : Continuous ℓ₀ :=
    ((continuous_const.mul (h.cont.sub continuous_const)).clog h1).sub
      ((continuous_const.mul (h.cont.sub continuous_const)).clog h2)
  have hconst :=
    log_const isPreconnected_univ (g := fun t => ℓ t - ℓ₀ t - π * I)
      ((hℓc.sub hc₀).sub continuous_const).continuousOn
      (fun t _ => by
        have h3 := slitPlane_ne_zero (h1 t); have h4 := slitPlane_ne_zero (h2 t)
        rw [exp_sub, exp_sub, exp_sub, exp_log h3, exp_log h4, hℓ, exp_pi_mul_I]
        have h5 : Γ t - a ≠ 0 := right_ne_zero_of_mul h3
        have h6 : Γ t - b ≠ 0 := right_ne_zero_of_mul h4
        field_simp)
        -- the limits of `ℓ₀`
  have hmul : ∀ {r : ℝ} {x : ℂ}, 0 < r → x ≠ 0 → log x = Real.log r + log (x / r) :=
    fun {r x} hr hx =>
    by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [← log_ofReal_mul hr (div_ne_zero hx hr'), mul_div_cancel₀ _ hr']
  have hlim :
    ∀ (F : Filter ℝ) (σ : ℝ),
      F ≤ cocompact ℝ →
        (∀ᶠ t in F, 0 < σ * t) →
          (σ = 1 ∨ σ = -1) → Tendsto ℓ₀ F (𝓝 (log (-I * σ) - log (I * σ))) :=
    by
    intro F σ hF hσt hσ
    have hσ2 : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ0 : (σ : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hσ2
    have h3 :
      ∀ (c w : ℂ),
        Tendsto (fun t : ℝ => c * (Γ t - w) / ((m * (σ * t) : ℝ) : ℂ)) F (𝓝 (c * σ)) :=
      by
      intro c w
      have h4 := ((h.tendsto_div w).mono_left hF).const_mul (c * σ)
      rw [mul_one] at h4
      refine h4.congr fun t => ?_
      push_cast
      rcases eq_or_ne (t : ℂ) 0 with h0 | h0
      · simp [h0]
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
      linear_combination (c * (Γ t - w)) * hσ2
    have hs1 : -I * (σ : ℂ) ∈ slitPlane := Or.inr (by rcases hσ with rfl | rfl <;> simp)
    have hs2 : I * (σ : ℂ) ∈ slitPlane := Or.inr (by rcases hσ with rfl | rfl <;> simp)
    refine (((h3 (-I) a).clog hs1).sub ((h3 I b).clog hs2)).congr' ?_
    filter_upwards [hσt] with t ht
    have hr : 0 < m * (σ * t) := mul_pos hm ht
    simp only [hℓ₀]
    rw [hmul hr (slitPlane_ne_zero (h1 t)), hmul hr (slitPlane_ne_zero (h2 t))]
    ring
  have htop₀ :=
    hlim atTop 1 atTop_le_cocompact
      (by simpa only [one_mul] using eventually_gt_atTop (0 : ℝ)) (Or.inl rfl)
  have hbot₀ :=
    hlim atBot (-1) atBot_le_cocompact
      ((eventually_lt_atBot (0 : ℝ)).mono fun t ht => by linarith) (Or.inr rfl)
  have e1 : log (-I * ((1 : ℝ) : ℂ)) - log (I * ((1 : ℝ) : ℂ)) = -(π * I) := by
    simp only [ofReal_one, mul_one, log_neg_I, log_I]; ring
  have e2 : log (-I * ((-1 : ℝ) : ℂ)) - log (I * ((-1 : ℝ) : ℂ)) = π * I :=
    by
    have : -I * ((-1 : ℝ) : ℂ) = I := by push_cast; ring
    have h' : I * ((-1 : ℝ) : ℂ) = -I := by push_cast; ring
    rw [this, h', log_neg_I, log_I]; ring
  rw [e1] at htop₀
  rw [e2] at hbot₀
  have h5 : Tendsto (fun _ : ℝ => ℓ 0 - ℓ₀ 0 - π * I) atTop (𝓝 (0 - -(π * I) - π * I)) :=
    ((htop.sub htop₀).sub_const _).congr fun t => hconst t (mem_univ _) 0 (mem_univ _)
  have h6 : Tendsto (fun _ : ℝ => ℓ 0 - ℓ₀ 0 - π * I) atBot (𝓝 (0 - π * I - π * I)) :=
    ((hbot.sub hbot₀).sub_const _).congr fun t => hconst t (mem_univ _) 0 (mem_univ _)
  have h7 := tendsto_nhds_unique h5 tendsto_const_nhds
  have h8 := tendsto_nhds_unique h6 tendsto_const_nhds
  rw [← h8] at h7
  have h9 : (2 * π * I : ℂ) = 0 := by linear_combination h7
  exact two_pi_I_ne_zero h9

end Line

/-- Limit of a continuous logarithm of a function that tends to `1`. -/
lemma log_lim {F : Filter ℝ} {S : Set ℝ} (hSF : S ∈ F) (hS : IsPreconnected S) (hne : S.Nonempty)
    {g u : ℝ → ℂ}
    (hg : ContinuousOn g S) (hu : ContinuousOn u S) (hu1 : ∀ x ∈ S, ‖u x - 1‖ ≤ 1 / 8)
    (h : ∀ x ∈ S, exp (g x) = u x) (hlim : Tendsto u F (𝓝 1)) : ∃ k : ℤ, Tendsto g F (𝓝 (k * (2 *
        π * I))) := by
  obtain ⟨y, hy⟩ := hne
  have hne : ∀ x ∈ S, u x ≠ 0 := fun x hx => slitPlane_ne_zero (norm_log_le (hu1 x hx)).1
  have h0 : ∀ x ∈ S, exp (g x - log (u x)) = 1 := fun x hx => by
    rw [exp_sub, exp_log (hne x hx), h x hx, div_self (hne x hx)]
  have h1 := log_const hS (g := fun x => g x - log (u x))
    (hg.sub (hu.clog fun z hz => (norm_log_le (hu1 z hz)).1)) h0
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (h0 y hy)
  refine ⟨k, ?_⟩
  have h2 : Tendsto (fun x => log (u x) + k * (2 * π * I)) F (𝓝 (k * (2 * π * I))) := by
    have := (hlim.clog one_mem_slitPlane).add_const (k * (2 * π * I))
    rwa [log_one, zero_add] at this
  refine h2.congr' ?_
  filter_upwards [hSF] with x hx
  rw [← hk, ← h1 x hx y hy]; ring

lemma near_one_mul {u v : ℂ} {a b : ℝ} (hu : ‖u - 1‖ ≤ a) (hv : ‖v - 1‖ ≤ b) : ‖u * v - 1‖ ≤ a + b
    + a * b := by
  have : u * v - 1 = (u - 1) + (v - 1) + (u - 1) * (v - 1) := by ring
  rw [this]
  have h1 := norm_add_le ((u - 1) + (v - 1)) ((u - 1) * (v - 1))
  have h2 := norm_add_le (u - 1) (v - 1)
  rw [norm_mul] at h1
  have h3 : ‖u - 1‖ * ‖v - 1‖ ≤ a * b := mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)
  linarith

/-- `(w - a)/(w - b)` is near `1` when `a, b` are near `α` and `w` is not. -/
lemma ratio_near {w a b α : ℂ} {δ : ℝ} (hδ : 0 < δ) (ha : ‖a - α‖ ≤ δ / 128) (hb : ‖b - α‖ ≤ δ /
    128)
    (hw : δ ≤ ‖w - α‖) : w - a ≠ 0 ∧ w - b ≠ 0 ∧ ‖(w - a) / (w - b) - 1‖ ≤ 1 / 32 := by
  have h1 : δ / 2 ≤ ‖w - a‖ := by
    have := norm_add_le (w - a) (a - α); rw [sub_add_sub_cancel] at this; linarith
  have h2 : δ / 2 ≤ ‖w - b‖ := by
    have := norm_add_le (w - b) (b - α); rw [sub_add_sub_cancel] at this; linarith
  have h3 : w - b ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨norm_pos_iff.1 (by linarith), h3, ?_⟩
  rw [ratio_sub_one h3, div_le_iff₀ (by linarith)]
  have h4 := norm_sub_le (a - α) (b - α)
  rw [sub_sub_sub_cancel_right] at h4
  linarith

/-- A continuous logarithm of the divided difference `(Ψ(z) - Ψ(w))/(z - w)` on a convex open set
on which `Ψ` is
injective with nonzero derivative. -/
lemma exists_log_ddiff {Ψ : ℂ → ℂ} (hΨ : Differentiable ℂ Ψ) {U : Set ℂ}
    (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUn : U.Nonempty) (hinj : InjOn Ψ U) (hd : ∀ z ∈ U, deriv Ψ z ≠ 0) :
    ∃ H : ℂ × ℂ → ℂ, ContinuousOn H (U ×ˢ U) ∧
      ∀ z ∈ U, ∀ w ∈ U, exp (H (z, w)) * (z - w) = Ψ z - Ψ w := by
  set Δ : ℂ × ℂ → ℂ := fun p => ∫ s in (0:ℝ)..1, deriv Ψ (p.2 + s * (p.1 - p.2)) with hΔ
  have hdc : Continuous (deriv Ψ) := (hΨ.contDiff (n := 1)).continuous_deriv le_rfl
  have hΔc : Continuous Δ := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact hdc.comp (by fun_prop)
  have hΔe : ∀ z w, Δ (z, w) * (z - w) = Ψ z - Ψ w := by
    intro z w
    have h1 : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Ψ (w + s * (z - w))) (deriv Ψ (w + s * (z - w)) * (z - w)) s := by
      intro s _
      have h2 : HasDerivAt (fun s : ℝ => w + (s : ℂ) * (z - w)) (z - w) s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (z - w)).const_add w
      exact (hΨ _).hasDerivAt.comp s h2
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      (Continuous.intervalIntegrable ((hdc.comp (by fun_prop)).mul continuous_const) _ _)
    rw [intervalIntegral.integral_mul_const] at h3
    simpa using h3
  have hne : (0 : ℂ) ∉ Δ '' (U ×ˢ U) := by
    rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, h0⟩
    by_cases hzw : z = w
    · subst hzw
      apply hd z hz
      simpa [hΔ] using h0
    · have := hΔe z w
      rw [h0, zero_mul] at this
      exact hzw (hinj hz hw (sub_eq_zero.1 this.symm))
  have hsc : IsSimplyConnected (U ×ˢ U) := by
    have := (hUc.prod hUc).contractibleSpace (hUn.prod hUn)
    change SimplyConnectedSpace _
    infer_instance
  obtain ⟨H, hHc, hH⟩ := exists_continuousOn_eqOn_exp_comp hsc (hUo.prod hUo) hΔc.continuousOn hne
  exact ⟨H, hHc, fun z hz w hw => by rw [← hΔe z w]; congr 1; exact hH ⟨hz, hw⟩⟩

namespace Same
lemma symm {Γ : ℝ → ℂ} {a b : ℂ} (h : Same Γ a b) : Same Γ b a := by
  obtain ⟨L, c, e, t, b⟩ := h
  exact ⟨fun w => -L w, c.neg, fun w => by rw [exp_neg, e w, inv_div], by simpa using t.neg,
      by simpa using b.neg⟩

lemma trans {Γ : ℝ → ℂ} {a b c : ℂ} (hb : ∀ t, Γ t ≠ b) (h1 : Same Γ a b) (h2 : Same Γ b c) :
    Same Γ a c := by
  obtain ⟨L1, c1, e1, t1, b1⟩ := h1
  obtain ⟨L2, c2, e2, t2, b2⟩ := h2
  refine ⟨fun w => L1 w + L2 w, c1.add c2, fun w => ?_, by simpa using t1.add t2,
      by simpa using b1.add b2⟩
  rw [exp_add, e1 w, e2 w, div_mul_div_cancel₀ (sub_ne_zero.2 (hb w))]
end Same

/-- Facts on the filled Julia set and on the outgoing function near the vertex `α` that the proof
of Lemma 21.1 uses.
`compact` and `full` are ACCEPTED (textbook facts for polynomials, [Mil06, §9, §18]); the others
are NEW.
PROVED where used (`RootActual.root_actual`); the labels give the origin. -/
structure Julia (f : ℂ → ℂ) (n : ℕ) (Ψ : ℂ → ℂ) (D₀ : Set ℂ) : Prop where
  compact : IsCompact {z | Bornology.IsBounded (range fun k : ℕ => f^[k] z)}
  full : IsPreconnected {z | Bornology.IsBounded (range fun k : ℕ => f^[k] z)}ᶜ
  /-- the definition of `D₀`, Section 18.1 -/
  comp : D₀ = connectedComponentIn (interior {z | Bornology.IsBounded (range fun k : ℕ => f^[k]
      z)}) 0
  /-- `α` is a fixed point of `F` with `F'(α) = 1` (18.1(a)); 18.4(c) and 18.4(d) -/
  vertex : ∃ α, f^[n] α = α ∧ deriv f^[n] α = 1 ∧ ∃ c > 0,
    (∃ l₀ : ℕ, ∀ l ≥ l₀, InjOn Ψ (ball (l : ℂ) (c * l)) ∧ ∀ y ∈ ball (l : ℂ) (c * l),
        deriv Ψ y ≠ 0) ∧
    ∀ ε > 0, ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ y ∈ ball (l : ℂ) (c * l), ‖Ψ y - α‖ < ε

/-- the filled Julia set -/
def fill (f : ℂ → ℂ) : Set ℂ := {z | Bornology.IsBounded (range fun k : ℕ => f^[k] z)}

/-- the band `|Im z| < H`, `Re z > X` -/
def band (H X : ℝ) : Set ℂ := {z | |z.im| < H ∧ X < z.re}

lemma band_open (H X : ℝ) : IsOpen (band H X) :=
  (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).inter (isOpen_lt
      continuous_const continuous_re)

lemma band_convex (H X : ℝ) : Convex ℝ (band H X) := by
  have : band H X = {z : ℂ | z.im < H} ∩ {z : ℂ | -H < z.im} ∩ {z : ℂ | X < z.re} := by
    ext z; simp only [band, mem_ofPred_eq, mem_inter_iff, abs_lt]; tauto
  rw [this]
  exact ((convex_halfSpace_im_lt H).inter (convex_halfSpace_im_gt (-H))).inter
      (convex_halfSpace_re_gt X)

lemma band_ball {c H : ℝ} (hc : 0 < c) (l₀ : ℕ) : ∃ X, ∀ z ∈ band H X, ∃ l ≥ l₀, z ∈ ball (l : ℂ)
    (c * l) := by
  refine ⟨max (l₀ + 1) ((H + 1) / c + 1), fun z hz => ?_⟩
  have h1 := (le_max_left _ _).trans hz.2.le
  have h2 := (le_max_right _ _).trans_lt hz.2
  have h0 : 0 ≤ z.re := le_trans (by positivity) h1
  have h3 := Nat.lt_floor_add_one z.re
  have h4 := Nat.floor_le h0
  refine ⟨⌊z.re⌋₊, Nat.le_floor (by linarith), ?_⟩
  rw [mem_ball_iff_norm]
  have h5 := norm_le_abs_re_add_abs_im (z - (⌊z.re⌋₊ : ℂ))
  simp only [sub_re, natCast_re, sub_im, natCast_im, sub_zero] at h5
  rw [abs_of_nonneg (by linarith)] at h5
  have h6 : (H + 1) / c < ⌊z.re⌋₊ := by linarith
  rw [div_lt_iff₀ hc] at h6
  linarith [hz.1]

namespace Julia
variable {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ} {cΩ aΩ CΩ Y : ℝ}

/-- The outgoing function near `α` (the paragraph "Injectivity on the right"). -/
lemma right (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (H : ℝ) :
    ∃ α X, α ∉ D₀ ∧ InjOn Ψ (band H X) ∧ (∀ z ∈ band H X, deriv Ψ z ≠ 0 ∧ Ψ z ≠ α) ∧
      ∀ ε > 0, ∃ X', ∀ z ∈ band H X', ‖Ψ z - α‖ < ε := by
  obtain ⟨α, hα, hα', c, hc, ⟨l₀, hl₀⟩, hlim⟩ := J.vertex
  have hlim' : ∀ ε > 0, ∃ X', ∀ z ∈ band H X', ‖Ψ z - α‖ < ε := fun ε hε => by
    obtain ⟨l₁, hl₁⟩ := hlim ε hε
    obtain ⟨X, hX⟩ := band_ball (H := H) hc l₁
    exact ⟨X, fun z hz => by obtain ⟨l, hl, hzl⟩ := hX z hz; exact hl₁ l hl z hzl⟩
  have hαD : α ∉ D₀ := fun h => by
    have := T.φ_add α h
    rw [hα] at this
    exact one_ne_zero (left_eq_add.1 this)
  -- `F` is injective near `α`
  have hst : HasStrictDerivAt f^[n] 1 α := by
    have h1 := ((T.F_diff 1).contDiff (n := 1)).contDiffAt (x := α) |>.hasStrictDerivAt_deriv
        one_ne_zero
    simpa [hα'] using h1
  have hst' : HasStrictFDerivAt f^[n] ((ContinuousLinearEquiv.refl ℂ ℂ : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ)
      α := by
    convert hst.hasStrictFDerivAt using 1
    ext; simp
  obtain ⟨S, hS, hSi⟩ : ∃ S ∈ 𝓝 α, InjOn f^[n] S :=
    ⟨_, (hst'.toOpenPartialHomeomorph f^[n]).open_source.mem_nhds
        hst'.mem_toOpenPartialHomeomorph_source,
      (hst'.toOpenPartialHomeomorph f^[n]).injOn⟩
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS
  obtain ⟨X₁, hX₁⟩ := hlim' ε hε
  obtain ⟨X₂, hX₂⟩ := band_ball (H := H) hc l₀
  set X := max X₁ X₂
  have hsub1 : ∀ z ∈ band H X, ∀ k : ℕ, Ψ (z + k) ∈ S := fun z hz k => hεS (by
    rw [mem_ball_iff_norm]
    refine hX₁ _ ⟨by simpa using hz.1, ?_⟩
    have := (le_max_left X₁ X₂).trans_lt hz.2
    simp only [add_re, natCast_re]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hsem : ∀ (z : ℂ) (k : ℕ), f^[n] (Ψ (z + (k + 1 : ℕ))) = Ψ (z + k) := fun z k => by
    rw [← T.Ψ_semi (z + k)]; push_cast; rw [add_assoc]
  have hinj : InjOn Ψ (band H X) := by
    intro z hz w hw hzw
    have h1 : ∀ k : ℕ, Ψ (z + k) = Ψ (w + k) := fun k => by
      induction k with
      | zero => simpa using hzw
      | succ k ih => exact hSi (hsub1 z hz _) (hsub1 w hw _) (by rw [hsem, hsem, ih])
    obtain ⟨M, hM⟩ := exists_nat_gt (max (max (‖z‖ / c) (‖w‖ / c)) l₀)
    have hM1 := (le_max_left _ _).trans_lt hM
    have hM2 := (le_max_left _ _).trans_lt hM1
    have hM3 := (le_max_right _ _).trans_lt hM1
    rw [div_lt_iff₀ hc] at hM2 hM3
    have hM4 : l₀ ≤ M := by exact_mod_cast ((le_max_right _ _).trans_lt hM).le
    have := (hl₀ M hM4).1 (show z + M ∈ _ by rw [mem_ball_iff_norm, add_sub_cancel_right]; linarith)
      (show w + M ∈ _ by rw [mem_ball_iff_norm, add_sub_cancel_right]; linarith) (h1 M)
    exact add_right_cancel this
  refine ⟨α, X, hαD, hinj, fun z hz => ⟨?_, fun h => ?_⟩, hlim'⟩
  · obtain ⟨l, hl, hzl⟩ := hX₂ z ⟨hz.1, (le_max_right _ _).trans_lt hz.2⟩
    exact (hl₀ l hl).2 z hzl
  · have h1 : Ψ (z + 1) = α := by
      refine hSi (by simpa using hsub1 z hz 1) (mem_of_mem_nhds hS) ?_
      rw [T.Ψ_semi, h, hα]
    have h2 : z + 1 ∈ band H X := ⟨by simpa using hz.1, by simp only [add_re, one_re]; linarith
        [hz.2]⟩
    have := hinj h2 hz (h1.trans h.symm)
    simp at this

lemma iter_mem_fill (z : ℂ) (k : ℕ) : f^[k] z ∈ fill f ↔ z ∈ fill f := by
  have h1 : (range fun j : ℕ => f^[j] (f^[k] z)) ⊆ range fun j : ℕ => f^[j] z := by
    rintro _ ⟨j, rfl⟩; exact ⟨j + k, by simp only [Function.iterate_add_apply]⟩
  constructor
  · intro h
    have h2 : (range fun j : ℕ => f^[j] z) ⊆ (range fun j : ℕ => f^[j] (f^[k] z))
        ∪ (fun j : ℕ => f^[j] z) '' (Iio k) := by
      rintro _ ⟨j, rfl⟩
      rcases lt_or_ge j k with hj | hj
      · exact Or.inr ⟨j, hj, rfl⟩
      · left; refine ⟨j - k, ?_⟩
        simp only [← Function.iterate_add_apply]; rw [Nat.sub_add_cancel hj]
    exact (Bornology.IsBounded.union (show Bornology.IsBounded (range fun j : ℕ => f^[j] (f^[k]
        z)) from h) ((finite_Iio k).image _).isBounded).subset h2
  · intro h; exact Bornology.IsBounded.subset (show Bornology.IsBounded (range fun j : ℕ => f^[j]
      z) from h) h1

lemma Fiter_mem_fill (z : ℂ) (k : ℕ) : (f^[n])^[k] z ∈ fill f ↔ z ∈ fill f := by
  rw [← Function.iterate_mul]; exact iter_mem_fill z _

lemma F_open (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (k : ℕ) {U : Set ℂ}
    (hU : IsOpen U)
    (hUK : U ⊆ interior (fill f)) : (f^[n])^[k] '' U ⊆ interior (fill f) := by
  refine interior_maximal ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact (Fiter_mem_fill z k).2 (interior_subset (hUK hz))
  · have h1 : AnalyticOnNhd ℂ (f^[n])^[k] univ := (T.F_diff k).differentiableOn.analyticOnNhd
      isOpen_univ
    rcases h1.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
    · exfalso
      have h2 : fill f = univ ∨ fill f = ∅ := by
        by_cases hwK : w ∈ fill f
        · left; ext z; simp only [mem_univ, iff_true]
          rw [← Fiter_mem_fill (n := n) z k, hw z trivial]; exact hwK
        · right; ext z; simp only [mem_empty_iff_false, iff_false]
          rw [← Fiter_mem_fill (n := n) z k, hw z trivial]; exact hwK
      rcases h2 with h2 | h2
      · exact noncompact_univ ℂ (h2 ▸ J.compact)
      · have := T.zero_mem
        rw [J.comp] at this
        have := interior_subset (connectedComponentIn_subset _ _ this)
        change (0 : ℂ) ∈ fill f at this
        rw [h2] at this; exact this
    · exact h U (subset_univ _) hU

lemma D₀_sub (J : Julia f n Ψ D₀) : D₀ ⊆ interior (fill f) := by
  rw [J.comp]; exact connectedComponentIn_subset _ _

lemma sub_D₀ (J : Julia f n Ψ D₀) {S : Set ℂ} (hS : IsPreconnected S) (hSK : S ⊆ interior (fill
    f)) {z : ℂ}
    (hz : z ∈ S) (hzD : z ∈ D₀) : S ⊆ D₀ := by
  have h := J.comp
  rw [h] at hzD
  rw [h, connectedComponentIn_eq hzD]
  exact hS.subset_connectedComponentIn hz hSK

/-- An open connected set whose image under `Ψ` lies in the filled Julia set and that meets `E`
lies in `E`. -/
lemma sub_E (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {A : Set ℂ} (hA :
    IsPreconnected A)
    (hAK : Ψ '' A ⊆ interior (fill f)) {z : ℂ} (hz : z ∈ A) (hzE : z ∈ hornDom f^[n] Ψ D₀) :
    A ⊆ hornDom f^[n] Ψ D₀ := by
  obtain ⟨j, hj⟩ := hzE
  have h1 : IsPreconnected ((f^[n])^[j] '' (Ψ '' A)) :=
    (hA.image _ T.Ψ_diff.continuous.continuousOn).image _ (T.F_diff j).continuous.continuousOn
  have h2 : (f^[n])^[j] '' (Ψ '' A) ⊆ interior (fill f) := (image_mono hAK).trans (J.F_open T j
      isOpen_interior Subset.rfl)
  have h3 := J.sub_D₀ h1 h2 ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hj
  exact fun w hw => ⟨j, h3 ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩

lemma E_fill (J : Julia f n Ψ D₀) {z : ℂ} (hz : z ∈ hornDom f^[n] Ψ D₀) : Ψ z ∈ fill f := by
  obtain ⟨j, hj⟩ := hz
  exact (Fiter_mem_fill _ j).1 (interior_subset (J.D₀_sub hj))

lemma nonconst (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {U : Set ℂ} (hU : IsOpen U)
    : IsOpen (Ψ '' U) := by
  have h1 : AnalyticOnNhd ℂ Ψ univ := T.Ψ_diff.differentiableOn.analyticOnNhd isOpen_univ
  rcases h1.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨α, X, -, hinj, -, -⟩ := J.right T 1
    have h2 : ((X + 1 : ℝ) : ℂ) ∈ band 1 X := ⟨by simp, by simp⟩
    have h3 : ((X + 2 : ℝ) : ℂ) ∈ band 1 X := ⟨by simp, by simp⟩
    have h4 := hinj h2 h3 ((hw _ trivial).trans (hw _ trivial).symm)
    have h5 : X + 1 = X + 2 := by exact_mod_cast h4
    linarith
  · exact h U (subset_univ _) hU

/-- "The images of the lines": `Ψ(Γ) ⊆ D₀`. -/
lemma line_D₀ (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {Γ : ℝ → ℂ} {m : ℕ}
    (h : Line Γ m)
    (hE : ∀ t, Γ t ∈ hornDom f^[n] Ψ D₀) (t : ℝ) : Ψ (Γ t) ∈ D₀ := by
  have hEo : IsOpen (hornDom f^[n] Ψ D₀) := T.horn.isOpen
  have hΨE : Ψ '' hornDom f^[n] Ψ D₀ ⊆ interior (fill f) :=
    interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact J.E_fill hz) (J.nonconst T hEo)
  set S := Ψ '' range Γ
  have hS : IsPreconnected S := (isPreconnected_range h.cont).image _
      T.Ψ_diff.continuous.continuousOn
  have hSK : S ⊆ interior (fill f) := (image_mono (by rintro _ ⟨t, rfl⟩; exact hE t)).trans hΨE
  have hFS : ∀ k : ℕ, (f^[n])^[m * k] (Ψ (Γ (t + k))) = Ψ (Γ t) := fun k => by
    rw [h.add_nat]
    have := T.semi (m * k) (Γ t)
    rwa [Nat.cast_mul] at this
  obtain ⟨j, hj⟩ := hE t
  -- the point `F^{mj}(Ψ(Γ t))` lies in `D₀` and in `S`
  have h1 : (f^[n])^[m * j] (Ψ (Γ t)) ∈ D₀ := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left j h.pos)
    rw [hi, add_comm, Function.iterate_add_apply]
    exact (T.φ_iter i hj).1
  have h2 : (f^[n])^[m * j] (Ψ (Γ t)) = Ψ (Γ (t - j)) := by
    have := h.add_nat (t - j) j
    rw [sub_add_cancel] at this
    rw [this]
    have := T.semi (m * j) (Γ (t - j))
    rwa [Nat.cast_mul] at this
  rw [h2] at h1
  exact J.sub_D₀ hS hSK ⟨_, mem_range_self _, rfl⟩ h1 ⟨_, mem_range_self _, rfl⟩

/-- A point outside `E` is on the same side of `Γ` as some point that `Ψ` maps outside the filled
Julia set. -/
lemma escape (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {Γ : ℝ → ℂ} {m : ℕ}
    (h : Line Γ m)
    (hE : ∀ t, Γ t ∈ hornDom f^[n] Ψ D₀) {b : ℂ} (hb : b ∉ hornDom f^[n] Ψ D₀) :
    ∃ b', Ψ b' ∉ fill f ∧ Same Γ b b' := by
  have hbΓ : b ∈ (range Γ)ᶜ := by rintro ⟨t, rfl⟩; exact hb (hE t)
  set A := connectedComponentIn (range Γ)ᶜ b
  have hbA : b ∈ A := mem_connectedComponentIn hbΓ
  have hAo : IsOpen A := h.isClosed_range.isOpen_compl.connectedComponentIn
  by_contra hcon
  push Not at hcon
  have hAK : Ψ '' A ⊆ interior (fill f) := by
    refine interior_maximal ?_ (J.nonconst T hAo)
    rintro _ ⟨z, hz, rfl⟩
    by_contra hz'
    exact hcon z hz' (h.same_of_preconnected isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) hbA hz)
  obtain ⟨g, hg⟩ : (frontier A).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨b, hbA⟩, fun hu => ?_⟩
    exact connectedComponentIn_subset _ _ (hu ▸ mem_univ (Γ 0) : Γ 0 ∈ A) (mem_range_self 0)
  have hgA : g ∉ A := fun h => by rw [hAo.frontier_eq] at hg; exact hg.2 h
  have hgΓ : g ∈ range Γ := by
    by_contra hgΓ
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 h.isClosed_range.isOpen_compl g hgΓ
    obtain ⟨w, hw, hwg⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hg) δ hδ
    have h1 : ball g δ ⊆ connectedComponentIn (range Γ)ᶜ w :=
      (convex_ball g δ).isPreconnected.subset_connectedComponentIn (by rwa [mem_ball, dist_comm])
          hball
    rw [← connectedComponentIn_eq hw] at h1
    exact hgA (h1 (mem_ball_self hδ))
  obtain ⟨t, rfl⟩ := hgΓ
  obtain ⟨w, hwE, hwA⟩ := mem_closure_iff.1 (frontier_subset_closure hg) _ T.horn.isOpen (hE t)
  exact hb (J.sub_E T isPreconnected_connectedComponentIn hAK hwA hwE hbA)

end Julia

/-- One line in the proof of `Julia.transfer`: the logarithm along the line, shifted by `N`, is
the sum of the
logarithm `L` in the dynamical plane and of the logarithms of the divided differences, up to a
constant. -/
lemma line_log {Ψ : ℂ → ℂ} {K U : Set ℂ} {Γ : ℝ → ℂ} {m : ℕ} (h : Line Γ m) (hΨ : Continuous Ψ)
    {L : ℂ → ℂ}
    {ℓ₁ : ℝ → ℂ} {H : ℂ × ℂ → ℂ} {b d : ℂ} {N : ℕ} {T₀ : ℝ}
    (hH : ContinuousOn H (U ×ˢ U)) (hHe : ∀ z ∈ U, ∀ w ∈ U, exp (H (z, w)) * (z - w) = Ψ z - Ψ w)
    (hU : ∀ t ≥ T₀, Γ t ∈ U) (hb : b + m * N ∈ U) (hd : d + m * N ∈ U)
    (hbK : Ψ (b + m * N) ∉ K) (hdK : Ψ (d + m * N) ∉ K) (hK : ∀ t, Ψ (Γ t) ∈ K)
    (hL : ContinuousOn L K) (hLe : ∀ z ∈ K, exp (L z) = (z - Ψ (b + m * N)) / (z - Ψ (d + m * N)))
    (hℓ : Continuous ℓ₁) (hℓe : ∀ t, exp (ℓ₁ t) = (Γ t - b) / (Γ t - d)) :
    ∀ t ≥ T₀, ℓ₁ (t - N) - L (Ψ (Γ t)) + (H (Γ t, b + m * N) - H (Γ t, d + m * N)) =
      ℓ₁ (T₀ - N) - L (Ψ (Γ T₀)) + (H (Γ T₀, b + m * N) - H (Γ T₀, d + m * N)) := by
  intro t ht
  have hHc : ∀ w ∈ U, ContinuousOn (fun t => H (Γ t, w)) (Ici T₀) := fun w hw =>
    hH.comp (h.cont.continuousOn.prodMk continuousOn_const) fun t ht => ⟨hU t ht, hw⟩
  refine log_const (S := Ici T₀) isPreconnected_Ici (g := fun t => ℓ₁ (t - N) - L (Ψ (Γ t)) +
    (H (Γ t, b + m * N) - H (Γ t, d + m * N))) ?_ ?_ t ht T₀ self_mem_Ici
  · exact ((hℓ.comp (continuous_id.sub continuous_const)).continuousOn.sub
      (hL.comp (hΨ.comp h.cont).continuousOn fun t _ => hK t)).add ((hHc _ hb).sub (hHc _ hd))
  · intro t ht
    have hs : Γ (t - N) = Γ t - m * N := by
      have := h.add_nat (t - N) N; rw [sub_add_cancel] at this; rw [this]; ring
    have h1 : Ψ (Γ t) - Ψ (b + m * N) ≠ 0 := sub_ne_zero.2 fun h => hbK (h ▸ hK t)
    have h2 : Ψ (Γ t) - Ψ (d + m * N) ≠ 0 := sub_ne_zero.2 fun h => hdK (h ▸ hK t)
    have h3 := hHe _ (hU t ht) _ hb
    have h4 := hHe _ (hU t ht) _ hd
    have h5 : Γ t - (b + m * N) ≠ 0 := right_ne_zero_of_mul (h3 ▸ h1)
    have h6 : Γ t - (d + m * N) ≠ 0 := right_ne_zero_of_mul (h4 ▸ h2)
    rw [exp_add, exp_sub, exp_sub, hℓe, hLe _ (hK t), hs, eq_div_of_mul_eq h5 h3,
        eq_div_of_mul_eq h6 h4,
      show Γ t - m * N - b = Γ t - (b + m * N) by ring, show Γ t - m * N - d = Γ t - (d + m * N)
          by ring]
    field_simp

/-- the difference of the two logarithms of divided differences has a small variation where the
quotient is nearly
constant -/
lemma h_var {Ψ : ℂ → ℂ} {U S : Set ℂ} (hS : IsPreconnected S) (hSU : S ⊆ U) {H : ℂ × ℂ → ℂ}
    {b d c : ℂ}
    (hH : ContinuousOn H (U ×ˢ U)) (hHe : ∀ z ∈ U, ∀ w ∈ U, exp (H (z, w)) * (z - w) = Ψ z - Ψ w)
    (hb : b ∈ U) (hd : d ∈ U) (hΨ : Continuous Ψ) (hc : c ≠ 0)
    (hbS : ∀ z ∈ S, z - b ≠ 0) (hdS : ∀ z ∈ S, z - d ≠ 0) (hdS' : ∀ z ∈ S, Ψ z - Ψ d ≠ 0)
    (h1 : ∀ z ∈ S, ‖(Ψ z - Ψ b) / (Ψ z - Ψ d) / c - 1‖ ≤ 1 / 20) (h2 : ∀ z ∈ S, ‖(z - d) / (z - b)
        - 1‖ ≤ 1 / 20) :
    ∀ z ∈ S, ∀ w ∈ S, ‖(H (z, b) - H (z, d)) - (H (w, b) - H (w, d))‖ ≤ 1 / 2 := by
  have hHc : ∀ w ∈ U, ContinuousOn (fun z => H (z, w)) S := fun w hw =>
    hH.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨hSU ht, hw⟩
  refine log_var hS (g := fun z => H (z, b) - H (z, d))
    (u := fun z => (Ψ z - Ψ b) / (Ψ z - Ψ d) / c * ((z - d) / (z - b))) (c := c) ((hHc b hb).sub
        (hHc d hd)) ?_ ?_ ?_
  · have e1 : ContinuousOn (fun z => (Ψ z - Ψ b) / (Ψ z - Ψ d)) S :=
      ContinuousOn.div₀ (hΨ.continuousOn.sub continuousOn_const) (hΨ.continuousOn.sub
          continuousOn_const) hdS'
    have e2 : ContinuousOn (fun z : ℂ => (z - d) / (z - b)) S :=
      ContinuousOn.div₀ (continuousOn_id.sub continuousOn_const) (continuousOn_id.sub
          continuousOn_const) hbS
    exact (e1.div_const c).mul e2
  · intro z hz
    exact (near_one_mul (h1 z hz) (h2 z hz)).trans (by norm_num)
  · intro z hz
    have h3 := hHe _ (hSU hz) _ hb
    have h4 := hHe _ (hSU hz) _ hd
    have h5 := hbS z hz; have h6 := hdS z hz; have h7 := hdS' z hz
    rw [exp_sub, eq_div_of_mul_eq h5 h3, eq_div_of_mul_eq h6 h4]
    field_simp

lemma log_exists {Γ : ℝ → ℂ} {m : ℕ} (h : Line Γ m) {b d : ℂ} (hb : ∀ t, Γ t ≠ b) (hd : ∀ t,
    Γ t ≠ d) :
    ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t, exp (ℓ t) = (Γ t - b) / (Γ t - d)) ∧ Tendsto ℓ atBot (𝓝 0) ∧
      ∃ k : ℤ, Tendsto ℓ atTop (𝓝 (k * (2 * π * I))) := by
  have hc : Continuous (fun t => (Γ t - b) / (Γ t - d)) :=
    (h.cont.sub continuous_const).div₀ (h.cont.sub continuous_const) fun t => sub_ne_zero.2 (hd t)
  have hsc : IsSimplyConnected (univ : Set ℝ) := by
    have := (convex_univ (𝕜 := ℝ) (E := ℝ)).contractibleSpace univ_nonempty
    change SimplyConnectedSpace _
    infer_instance
  obtain ⟨g, hg, hge⟩ := exists_continuousOn_eqOn_exp_comp hsc isOpen_univ (g := fun t => (Γ t -
      b) / (Γ t - d))
    hc.continuousOn (by
      rintro ⟨t, -, ht⟩
      exact div_ne_zero (sub_ne_zero.2 (hb t)) (sub_ne_zero.2 (hd t)) ht)
  have hlim := h.tendsto_ratio b d
  have hnear := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (ge_mem_nhds (show (0 : ℝ)
      < 1 / 8 by norm_num))
  obtain ⟨s, hs⟩ := eventually_atTop.1 (hnear.filter_mono atTop_le_cocompact)
  obtain ⟨r, hr⟩ := eventually_atBot.1 (hnear.filter_mono atBot_le_cocompact)
  obtain ⟨k, hk⟩ := log_lim (Ici_mem_atTop s) isPreconnected_Ici nonempty_Ici (hg.mono
      (subset_univ _)) hc.continuousOn hs
    (fun x _ => hge trivial) (hlim.mono_left atTop_le_cocompact)
  obtain ⟨k', hk'⟩ := log_lim (Iic_mem_atBot r) isPreconnected_Iic nonempty_Iic (hg.mono
      (subset_univ _)) hc.continuousOn hr
    (fun x _ => hge trivial) (hlim.mono_left atBot_le_cocompact)
  refine ⟨fun t => g t - k' * (2 * π * I), (continuousOn_univ.1 hg).sub continuous_const,
      fun t => ?_, ?_, k - k', ?_⟩
  · rw [exp_sub, exp_int_mul_two_pi_mul_I, div_one]; exact hge trivial
  · simpa using hk'.sub_const (k' * (2 * π * I))
  · have := hk.sub_const (k' * (2 * π * I))
    rwa [← sub_mul, ← Int.cast_sub] at this

namespace Julia
variable {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ} {cΩ aΩ CΩ Y : ℝ}
private lemma line_mem_band {m : ℕ} {HH : ℝ} :
    ∀ (Γ : ℝ → ℂ) (M : ℝ), (∀ t, ‖Γ t - m * t‖ ≤ M) → M < HH →
      ∀ X' t : ℝ, X' + M < m * t → Γ t ∈ band HH X' := by
  intro Γ M hM hMH X' t ht
  have h1 := (abs_im_le_norm _).trans (hM t)
  have h2 := (abs_le.1 ((abs_re_le_norm _).trans (hM t))).1
  simp only [sub_im, sub_re, mul_im, mul_re, natCast_re, natCast_im, ofReal_re, ofReal_im,
      mul_zero, zero_mul,
    add_zero, sub_zero] at h1 h2
  exact ⟨h1.trans_lt hMH, by linarith⟩

private lemma translate_mem_band {m : ℕ} {HH : ℝ} (hm1 : (1 : ℝ) ≤ m) :
    ∀ (b : ℂ), |b.im| < HH → ∀ (X' : ℝ) (N : ℕ),
      X' + ‖b‖ < N → b + m * N ∈ band HH X' := by
  intro b hb X' N hN
  refine ⟨by simpa using hb, ?_⟩
  have h1 := (abs_le.1 (abs_re_le_norm b)).1
  have h2 : (N : ℝ) ≤ m * N := le_mul_of_one_le_left (Nat.cast_nonneg N) hm1
  simp only [add_re, mul_re, natCast_re, natCast_im, mul_zero, sub_zero]
  linarith

private lemma exists_compact_preconnected_subset {S : Set ℂ} (hSopen : IsOpen S)
    (hSconn : IsConnected S) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ κ : Set ℂ, IsCompact κ ∧ IsPreconnected κ ∧ κ ⊆ S ∧ x ∈ κ ∧ y ∈ κ := by
  obtain ⟨γ, hγ⟩ := (hSopen.isConnected_iff_isPathConnected.1 hSconn).joinedIn x hx y hy
  exact ⟨range γ, isCompact_range γ.continuous, isPreconnected_range γ.continuous,
    by rintro _ ⟨t, rfl⟩; exact hγ t, ⟨0, γ.source⟩, ⟨1, γ.target⟩⟩

private lemma exists_separation_radius {κ σ : Set ℂ} {Ψ : ℂ → ℂ} {α : ℂ}
    (hκc : IsCompact κ) (hσc : IsCompact σ) (hΨc : Continuous Ψ)
    (hα : α ∉ κ ∪ Ψ '' σ) :
    ∃ δ > 0, (∀ w ∈ κ, δ ≤ ‖w - α‖) ∧ ∀ z ∈ σ, δ ≤ ‖Ψ z - α‖ := by
  have hc := hκc.union (hσc.image hΨc)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hc.isClosed.isOpen_compl α hα
  refine ⟨δ, hδ, fun w hw => ?_, fun z hz => ?_⟩ <;> by_contra hcon <;> push Not at hcon
  · exact hball (mem_ball_iff_norm.2 hcon) (Or.inl hw)
  · exact hball (mem_ball_iff_norm.2 hcon) (Or.inr ⟨z, hz, rfl⟩)

private lemma eventually_norm_shift_lt_half {ℓ : ℝ → ℂ} (hℓ : Tendsto ℓ atBot (𝓝 0))
    (t : ℝ) : ∀ᶠ N : ℕ in atTop, ‖ℓ (t - N)‖ < 1 / 2 := by
  have h1 : Tendsto (fun N : ℕ => ℓ (t - N)) atTop (𝓝 0) :=
    hℓ.comp (tendsto_atBot_add_const_left _ t
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  simpa using h1.eventually (ball_mem_nhds 0 (show (0 : ℝ) < 1 / 2 by norm_num))

private lemma translate_norm_lower {m N : ℕ} (hm1 : (1 : ℝ) ≤ m) {z a : ℂ} {B C : ℝ}
    (hz : ‖z‖ ≤ B) (hN : B + C < (N : ℝ)) :
    C - ‖a‖ < ‖z - (a + m * N)‖ := by
  have h2 : (N : ℝ) ≤ m * N := le_mul_of_one_le_left (Nat.cast_nonneg N) hm1
  have h3 : ‖(m * N : ℂ)‖ = m * N := by simp
  have h4 : ‖(m * N : ℂ)‖ ≤ ‖z - (a + m * N)‖ + ‖z‖ + ‖a‖ := by
    have : (m * N : ℂ) = -(z - (a + m * N)) + z - a := by ring
    calc ‖(m * N : ℂ)‖ = ‖-(z - (a + m * N)) + z - a‖ := by rw [← this]
      _ ≤ ‖-(z - (a + m * N)) + z‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ ‖-(z - (a + m * N))‖ + ‖z‖ + ‖a‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_neg]
  linarith only [h2, h3, h4, hz, hN]

private lemma exists_log_neighborhood {K : Set ℂ} {L : ℂ → ℂ} {α b d : ℂ}
    (hLc : ContinuousWithinAt L K α) (hαb : α - b ≠ 0) (hαd : α - d ≠ 0) :
    ∃ δ' > 0, δ' ≤ ‖α - b‖ / 100 ∧ δ' ≤ ‖α - d‖ / 100 ∧
      ∀ w ∈ K, ‖w - α‖ < δ' → ‖L w - L α‖ < 1 / 4 := by
  obtain ⟨δ₁, h1, h2⟩ := Metric.continuousWithinAt_iff.1 hLc (1 / 4) (by norm_num)
  have := norm_pos_iff.2 hαb; have := norm_pos_iff.2 hαd
  refine ⟨min δ₁ (min (‖α - b‖ / 100) (‖α - d‖ / 100)), by positivity,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
        fun w hw hwα => ?_⟩
  have := h2 hw (by rw [dist_eq_norm]; exact hwα.trans_le (min_le_left _ _))
  rwa [dist_eq_norm] at this

/-- Two points that `Ψ` maps outside the filled Julia set and that lie on the same side of one
line in `E` lie on
the same side of every other. This replaces the paragraphs "A Jordan curve" and "The region
between the lines". -/
lemma transfer (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {Γ Γ' : ℝ → ℂ} {m : ℕ}
    (h : Line Γ m)
    (h' : Line Γ' m) (hE : ∀ t, Γ t ∈ hornDom f^[n] Ψ D₀) (hE' : ∀ t, Γ' t ∈ hornDom f^[n] Ψ D₀)
        {b d : ℂ}
    (hb : Ψ b ∉ fill f) (hd : Ψ d ∉ fill f) (hs : Same Γ' b d) : Same Γ b d := by
  have hΨc := T.Ψ_diff.continuous
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h.pos
  have hbΓ : ∀ t, Γ t ≠ b := fun t e => hb (e ▸ J.E_fill (hE t))
  have hdΓ : ∀ t, Γ t ≠ d := fun t e => hd (e ▸ J.E_fill (hE t))
  obtain ⟨ℓ, hℓc, hℓe, hℓbot, k, hℓtop⟩ := log_exists h hbΓ hdΓ
  obtain ⟨ℓ', hℓc', hℓe', hℓtop', hℓbot'⟩ := hs
  obtain ⟨M, hM0, hM⟩ := h.bound
  obtain ⟨M', hM0', hM'⟩ := h'.bound
  -- the band
  set HH := M + M' + |b.im| + |d.im| + 1 with hHH
  have hbi := abs_nonneg b.im
  have hdi := abs_nonneg d.im
  obtain ⟨α, X, hαD, hinj, hder, hlim⟩ := J.right T HH
  have hl_mem := line_mem_band (m := m) (HH := HH)
  have hp_mem := translate_mem_band (HH := HH) hm1
  obtain ⟨H, hH, hHe⟩ := exists_log_ddiff T.Ψ_diff (band_open HH X) (band_convex HH X)
    ⟨_, hp_mem b (by rw [hHH]; linarith) X (⌊|X| + ‖b‖⌋₊ + 1) (by
      have := Nat.lt_floor_add_one (|X| + ‖b‖); push_cast; linarith [le_abs_self X])⟩
          hinj fun z hz => (hder z hz).1
  -- the starting parameter
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, ∀ t ≥ T₀, Γ t ∈ band HH X ∧ Γ' t ∈ band HH X := by
    refine ⟨(X + M + M' + 1) / m, fun t ht => ?_⟩
    have ht' : X + M + M' + 1 ≤ m * t := by rwa [ge_iff_le, div_le_iff₀ hm, mul_comm] at ht
    exact ⟨hl_mem Γ M hM (by linarith) X t (by linarith), hl_mem Γ' M' hM' (by linarith)
        X t (by linarith)⟩
  have hK : ∀ t, Ψ (Γ t) ∈ fill f := fun t => J.E_fill (hE t)
  have hK' : ∀ t, Ψ (Γ' t) ∈ fill f := fun t => J.E_fill (hE' t)
  have hD : IsConnected D₀ :=
    ⟨⟨0, T.zero_mem⟩, by rw [J.comp]; exact isPreconnected_connectedComponentIn⟩
  obtain ⟨κ, hκc, hκp, hκD, hκ1, hκ2⟩ :=
    exists_compact_preconnected_subset T.isOpen_D₀ hD
      (J.line_D₀ T h hE T₀) (J.line_D₀ T h' hE' T₀)
  -- the segment between the lines
  set σ := segment ℝ (Γ T₀) (Γ' T₀) with hσ
  have hσU : σ ⊆ band HH X := (band_convex HH X).segment_subset (hT₀ T₀ le_rfl).1 (hT₀ T₀ le_rfl).2
  have hσc : IsCompact σ := by rw [hσ, segment_eq_image_lineMap]; exact isCompact_Icc.image (by
      fun_prop)
  obtain ⟨δ, hδ, hδκ, hδσ⟩ := exists_separation_radius hκc hσc hΨc (α := α) (by
    rintro (hw | ⟨z, hz, he⟩)
    · exact hαD (hκD hw)
    · exact (hder z (hσU hz)).2 he)
  obtain ⟨X₁, hX₁⟩ := hlim (δ / 128) (by positivity)
  obtain ⟨B, hB⟩ := hσc.isBounded.exists_norm_le
  -- the choice of `N`
  have hN1 := eventually_norm_shift_lt_half hℓbot T₀
  have hN2 := eventually_norm_shift_lt_half hℓbot' T₀
  obtain ⟨N, hN1, hN2, hN3⟩ := (hN1.and (hN2.and (tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (|X| + |X₁| + B + 41 * ‖b‖ + 41 * ‖d‖ + 1)))).exists
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ (left_mem_segment ℝ _ _))
  have hXa := le_abs_self X; have hXb := abs_nonneg X; have hXc := le_abs_self X₁; have hXd :=
      abs_nonneg X₁
  have hbn := norm_nonneg b; have hdn := norm_nonneg d
  have hbH : |b.im| < HH := by rw [hHH]; linarith
  have hdH : |d.im| < HH := by rw [hHH]; linarith
  set bN := b + m * N with hbN
  set dN := d + m * N with hdN
  have hbU : bN ∈ band HH X := hp_mem b hbH X N (by linarith)
  have hdU : dN ∈ band HH X := hp_mem d hdH X N (by linarith)
  have hbα := (hX₁ bN (hp_mem b hbH X₁ N (by linarith))).le
  have hdα := (hX₁ dN (hp_mem d hdH X₁ N (by linarith))).le
  have hbK : Ψ bN ∈ (fill f)ᶜ := fun h1 => hb (by
    rw [← T.semi (m * N) b, Nat.cast_mul]; exact (Fiter_mem_fill _ _).2 h1)
  have hdK : Ψ dN ∈ (fill f)ᶜ := fun h1 => hd (by
    rw [← T.semi (m * N) d, Nat.cast_mul]; exact (Fiter_mem_fill _ _).2 h1)
  obtain ⟨L, hLc, hLe⟩ := log_on_full (K := fill f) J.compact J.full hbK hdK
  have e1 := line_log h hΨc (K := fill f) (U := band HH X) hH hHe (fun t ht => (hT₀ t ht).1)
    hbU hdU hbK hdK hK hLc hLe hℓc hℓe
  have e2 := line_log h' hΨc (K := fill f) (U := band HH X) hH hHe (fun t ht => (hT₀ t ht).2)
    hbU hdU hbK hdK hK' hLc hLe hℓc' hℓe'
  rw [← hbN, ← hdN] at e1 e2
  -- the part at `T₀`
  have hκK : κ ⊆ fill f := hκD.trans (J.D₀_sub.trans interior_subset)
  have v1 : ‖L (Ψ (Γ T₀)) - L (Ψ (Γ' T₀))‖ ≤ 1 / 2 := by
    refine log_var hκp (u := fun w => (w - Ψ bN) / (w - Ψ dN)) (c := 1) (hLc.mono hκK)
        ?_ (fun w hw => ?_)
      (fun w hw => by rw [one_mul]; exact hLe w (hκK hw)) _ hκ1 _ hκ2
    · exact ContinuousOn.div₀ (continuousOn_id.sub continuousOn_const) (continuousOn_id.sub
        continuousOn_const)
        fun w hw => (ratio_near hδ hbα hdα (hδκ w hw)).2.1
    · exact (ratio_near hδ hbα hdα (hδκ w hw)).2.2.trans (by norm_num)
  have hfar (z : ℂ) (hz : z ∈ σ) (a : ℂ) :
      41 * ‖b‖ + 41 * ‖d‖ + 1 - ‖a‖ < ‖z - (a + m * N)‖ :=
    translate_norm_lower hm1 (hB z hz) (by linarith only [hN3, hXb, hXd])
  have hbd : ‖dN - bN‖ ≤ ‖b‖ + ‖d‖ := by
    rw [hbN, hdN, add_sub_add_right_eq_sub]; linarith [norm_sub_le d b]
  have v2 := h_var (convex_segment (𝕜 := ℝ) (Γ T₀) (Γ' T₀)).isPreconnected hσU (c := 1)
      hH hHe hbU hdU hΨc one_ne_zero
    (fun z hz => norm_pos_iff.1 (by linarith [hfar z hz b])) (fun z hz => norm_pos_iff.1 (by
        linarith [hfar z hz d]))
    (fun z hz => (ratio_near hδ hbα hdα (hδσ z hz)).2.1)
    (fun z hz => by rw [div_one]; exact (ratio_near hδ hbα hdα (hδσ z hz)).2.2.trans (by norm_num))
    (fun z hz => by
      have h1 : 0 < ‖z - bN‖ := by linarith [hfar z hz b]
      rw [ratio_sub_one (norm_pos_iff.1 h1), div_le_iff₀ h1]
      linarith [hfar z hz b]) _ (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)
  -- the part at the right end
  have hαK : α ∈ fill f := by
    have hcl : IsClosed (fill f) := J.compact.isClosed
    refine hcl.mem_of_tendsto (f := fun t : ℝ => Ψ (Γ t)) (b := atTop) ?_ (Eventually.of_forall hK)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨X', hX'⟩ := hlim ε hε
    refine ⟨(X' + M + 1) / m, fun t ht => ?_⟩
    rw [ge_iff_le, div_le_iff₀ hm, mul_comm] at ht
    rw [dist_eq_norm]; exact hX' _ (hl_mem Γ M hM (by linarith) X' t (by linarith))
  have hαb : α - Ψ bN ≠ 0 := sub_ne_zero.2 fun h => hbK (h ▸ hαK)
  have hαd : α - Ψ dN ≠ 0 := sub_ne_zero.2 fun h => hdK (h ▸ hαK)
  obtain ⟨δ', hδ', hδb, hδd, hδL⟩ := exists_log_neighborhood (hLc α hαK) hαb hαd
  obtain ⟨X₂, hX₂⟩ := hlim δ' hδ'
  set X₃ := max X (max X₂ (bN.re + 41 * (‖b‖ + ‖d‖) + |dN.re| + |bN.re| + 1)) with hX₃
  have w1 : ∀ t : ℝ, X₃ + M + M' + 1 ≤ m * t →
      ‖L (Ψ (Γ t)) - L (Ψ (Γ' t))‖ ≤ 1 / 2 ∧
      ‖(H (Γ t, bN) - H (Γ t, dN)) - (H (Γ' t, bN) - H (Γ' t, dN))‖ ≤ 1 / 2 := by
    intro t ht
    have h1 := hl_mem Γ M hM (by linarith) X₃ t (by linarith)
    have h2 := hl_mem Γ' M' hM' (by linarith) X₃ t (by linarith)
    have hsub : segment ℝ (Γ t) (Γ' t) ⊆ band HH X₃ := (band_convex HH X₃).segment_subset h1 h2
    have hΨα : ∀ z ∈ band HH X₃, ‖Ψ z - α‖ < δ' := fun z hz =>
      hX₂ z ⟨hz.1, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hz.2⟩
    constructor
    · have h3 := hδL _ (hK t) (hΨα _ h1)
      have h4 := hδL _ (hK' t) (hΨα _ h2)
      have h5 := norm_sub_le (L (Ψ (Γ t)) - L α) (L (Ψ (Γ' t)) - L α)
      rw [sub_sub_sub_cancel_right] at h5
      linarith
    · have hre : ∀ z ∈ band HH X₃, bN.re + 41 * (‖b‖ + ‖d‖) + |dN.re| + |bN.re| + 1 < z.re :=
        fun z hz =>
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hz.2
      have hzb : ∀ z ∈ band HH X₃, 41 * (‖b‖ + ‖d‖) + 1 ≤ ‖z - bN‖ := fun z hz => by
        have := (le_abs_self _).trans (abs_re_le_norm (z - bN))
        rw [sub_re] at this
        linarith [hre z hz, abs_nonneg dN.re, abs_nonneg bN.re]
      have hzd : ∀ z ∈ band HH X₃, z - dN ≠ 0 := fun z hz h0 => by
        have h3 := congrArg re h0
        rw [sub_re, zero_re] at h3
        linarith [hre z hz, le_abs_self dN.re, neg_abs_le bN.re]
      have hq : ∀ z ∈ band HH X₃, ∀ c : ℂ, δ' ≤ ‖α - c‖ / 100 → α - c ≠ 0 →
          ‖(Ψ z - c) / (α - c) - 1‖ ≤ 1 / 100 := fun z hz c hc hc0 => by
        have h0 := norm_pos_iff.2 hc0
        rw [div_sub_one hc0, norm_div, sub_sub_sub_cancel_right, div_le_iff₀ h0]
        linarith [hΨα z hz]
      have hzd' : ∀ z ∈ band HH X₃, Ψ z - Ψ dN ≠ 0 := fun z hz h0 => by
        have := hq z hz _ hδd hαd
        rw [h0, zero_div, zero_sub, norm_neg, norm_one] at this
        norm_num at this
      refine h_var (convex_segment (𝕜 := ℝ) (Γ t) (Γ' t)).isPreconnected (U := band HH X)
        (hsub.trans fun z hz => ⟨hz.1, (le_max_left _ _).trans_lt hz.2⟩) (c := (α - Ψ bN)
            / (α - Ψ dN)) hH hHe hbU hdU
        hΨc (div_ne_zero hαb hαd) (fun z hz => norm_pos_iff.1 (by linarith [hzb z (hsub hz)]))
            (fun z hz => hzd z (hsub hz))
        (fun z hz => hzd' z (hsub hz)) (fun z hz => ?_) (fun z hz => ?_) _ (left_mem_segment ℝ _
            _) _
        (right_mem_segment ℝ _ _)
      · have h3 := hq z (hsub hz) _ hδb hαb
        have h4 := hq z (hsub hz) _ hδd hαd
        set v := (Ψ z - Ψ dN) / (α - Ψ dN) with hv
        have hv0 : v ≠ 0 := div_ne_zero (hzd' z (hsub hz)) hαd
        have h5 : 99 / 100 ≤ ‖v‖ := by
          have := norm_sub_norm_le (1 : ℂ) v
          rw [norm_one, norm_sub_rev] at this; linarith
        have h6 : (Ψ z - Ψ bN) / (Ψ z - Ψ dN) / ((α - Ψ bN) / (α - Ψ dN)) = (Ψ z - Ψ bN)
            / (α - Ψ bN) / v := by
          rw [hv]; have := hzd' z (hsub hz); field_simp
        rw [h6, div_sub_one hv0, norm_div, div_le_iff₀ (by linarith)]
        have h7 := norm_sub_le ((Ψ z - Ψ bN) / (α - Ψ bN) - 1) (v - 1)
        rw [sub_sub_sub_cancel_right] at h7
        linarith
      · have h1 := hzb z (hsub hz)
        have h3 : 0 < ‖z - bN‖ := by linarith
        rw [ratio_sub_one (norm_pos_iff.1 h3), div_le_iff₀ h3]
        linarith
  -- the limit
  have hsh : ∀ {g : ℝ → ℂ} {c : ℂ}, Tendsto g atTop (𝓝 c) → Tendsto (fun t : ℝ => g (t - N))
      atTop (𝓝 c) := fun hg =>
    hg.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hfin : ‖(k * (2 * π * I) : ℂ) - 0‖ ≤ 3 := by
    refine le_of_tendsto ((hsh hℓtop).sub (hsh hℓtop')).norm ?_
    filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop ((X₃ + M + M' + 1) / m)]
        with t ht1 ht2
    rw [div_le_iff₀ hm, mul_comm] at ht2
    obtain ⟨w1, w2⟩ := w1 t ht2
    have e : ℓ (t - N) - ℓ' (t - N) = ℓ (T₀ - N) - ℓ' (T₀ - N) - (L (Ψ (Γ T₀)) - L (Ψ (Γ' T₀)))
        + ((H (Γ T₀, bN) - H (Γ T₀, dN)) - (H (Γ' T₀, bN) - H (Γ' T₀, dN))) + (L (Ψ (Γ t))
            - L (Ψ (Γ' t)))
        - ((H (Γ t, bN) - H (Γ t, dN)) - (H (Γ' t, bN) - H (Γ' t, dN))) := by
      linear_combination e1 t ht1 - e2 t ht1
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) w2).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) w1) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (norm_sub_le _ _) v2) le_rfl) le_rfl).trans ?_
    linarith [norm_sub_le (ℓ (T₀ - N)) (ℓ' (T₀ - N))]
  have hk : k = 0 := by
    by_contra hk
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    rw [sub_zero, norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_intCast, norm_real,
        Real.norm_of_nonneg Real.pi_pos.le] at hfin
    simp only [Complex.norm_ofNat, mul_one] at hfin
    nlinarith [Real.pi_gt_three]
  rw [hk, Int.cast_zero, zero_mul] at hℓtop
  exact ⟨ℓ, hℓc, hℓe, hℓtop, hℓbot⟩

end Julia

/-! ### The part of the cylinder below a loop -/

lemma cylMap_add_int (z : ℂ) (k : ℤ) : cylMap (z + k) = cylMap z := by
  rw [cylMap, cylMap, exp_eq_exp_iff_exists_int]
  exact ⟨-k, by push_cast; ring⟩

lemma cylMap_eq {z w : ℂ} (h : cylMap z = cylMap w) : ∃ k : ℤ, z = w + k := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨-k, mul_left_cancel₀ two_pi_I_ne_zero ?_⟩
  push_cast
  linear_combination -hk

lemma norm_cylMap (z : ℂ) : ‖cylMap z‖ = Real.exp (2 * π * z.im) := by
  rw [cylMap, norm_exp]; congr 1; simp

lemma cylMap_cont : Continuous cylMap := by unfold cylMap; fun_prop

lemma cylMap_open : IsOpenMap cylMap := by
  have h0 : (-2 * π * I : ℂ) ≠ 0 := by
    have := two_pi_I_ne_zero; intro h; apply this; linear_combination -h
  exact Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ _ h0).isOpenMap

/-- A point of the component of the lower end of the cylinder in the complement of the image of
`Γ` is on the same side
of `Γ` as the points far below. -/
lemma same_of_component {Γ : ℝ → ℂ} {m : ℕ} (h : Line Γ m) {K₀ : Set ℂ} (hK₀ : IsClosed K₀)
    (h0 : (0 : ℂ) ∉ K₀)
    (hΓ : ∀ t, cylMap (Γ t) ∈ K₀) {c : ℂ} (hc : ∀ t, c.im < (Γ t).im) {b : ℂ}
    (hb : cylMap b ∈ connectedComponentIn K₀ᶜ 0) : Same Γ b c := by
  set W := connectedComponentIn K₀ᶜ 0
  have hWK : W ⊆ K₀ᶜ := connectedComponentIn_subset _ _
  have hball : ∀ z₀, ∀ δ, ball z₀ δ ⊆ cylMap ⁻¹' K₀ᶜ → ∀ w ∈ ball z₀ δ, ∀ k : ℤ,
      Same Γ (z₀ + k) (w + k) ∧ Same Γ (w + k) (z₀ + k) := by
    intro z₀ δ hb w hw k
    have hsub : ball (z₀ + k) δ ⊆ (range Γ)ᶜ := by
      rintro _ hv ⟨t, rfl⟩
      have h1 : Γ t - k ∈ ball z₀ δ := by
        rw [mem_ball_iff_norm] at hv ⊢; rwa [sub_sub, add_comm (k : ℂ)]
      have h2 := hb h1
      rw [mem_preimage, ← cylMap_add_int _ k, sub_add_cancel] at h2
      exact h2 (hΓ t)
    have h1 : w + k ∈ ball (z₀ + k) δ := by
      rw [mem_ball_iff_norm] at hw ⊢; rwa [add_sub_add_right_eq_sub]
    have h2 : z₀ + k ∈ ball (z₀ + k) δ := mem_ball_self ((norm_nonneg _).trans_lt
        (mem_ball_iff_norm.1 hw))
    exact ⟨h.same_of_preconnected (convex_ball _ _).isPreconnected hsub h2 h1,
      h.same_of_preconnected (convex_ball _ _).isPreconnected hsub h1 h2⟩
  have hne : ∀ {z}, cylMap z ∈ K₀ᶜ → ∀ t, Γ t ≠ z := fun hz t e => hz (e ▸ hΓ t)
  have key := isPreconnected_connectedComponentIn.induction₂ (s := W)
    (fun ξ ξ' => (∀ z, cylMap z = ξ → Same Γ z c) ↔ (∀ z, cylMap z = ξ' → Same Γ z c)) ?_
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm) (mem_connectedComponentIn
        h0) hb
  · exact key.1 (fun z hz => absurd hz (exp_ne_zero _)) b rfl
  · intro ξ hξ
    by_cases hξ0 : ξ = 0
    · subst hξ0
      -- points far below
      have h1 : ball (0 : ℂ) (Real.exp (2 * π * c.im)) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _
          (Real.exp_pos _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with ξ' hξ'
      refine ⟨fun _ z hz => ?_, fun _ z hz => absurd hz (exp_ne_zero _)⟩
      rw [mem_ball_zero_iff, ← hz, norm_cylMap, Real.exp_lt_exp] at hξ'
      have h2 : z.im < c.im := lt_of_mul_lt_mul_left hξ' (by positivity)
      refine h.same_of_preconnected (A := {z | z.im ≤ c.im}) (convex_halfSpace_im_le
          c.im).isPreconnected ?_ h2.le (show c.im ≤ c.im from le_rfl)
      rintro _ hv ⟨t, rfl⟩
      exact absurd (hc t) (not_lt.2 hv)
    · obtain ⟨z₀, rfl⟩ : ∃ z₀, cylMap z₀ = ξ := by
        refine ⟨log ξ / (-2 * π * I), ?_⟩
        have h0 : (-2 * π * I : ℂ) ≠ 0 := by
          have := two_pi_I_ne_zero; intro h; apply this; linear_combination -h
        rw [cylMap, mul_div_cancel₀ _ h0, exp_log hξ0]
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hK₀.isOpen_compl.preimage cylMap_cont) z₀ (hWK hξ)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (cylMap_open.image_mem_nhds (ball_mem_nhds z₀
          hδ))] with ξ' hξ'
      obtain ⟨w, hw, rfl⟩ := hξ'
      constructor
      · intro hQ z hz
        obtain ⟨k, rfl⟩ := cylMap_eq hz
        exact (hball z₀ δ hb w hw k).2.trans (hne (by rw [cylMap_add_int]; exact hWK hξ))
            (hQ _ (cylMap_add_int _ _))
      · intro hQ z hz
        obtain ⟨k, rfl⟩ := cylMap_eq hz
        exact (hball z₀ δ hb w hw k).1.trans (hne (by rw [cylMap_add_int]; exact hb hw))
            (hQ _ (cylMap_add_int _ _))

namespace Julia
variable {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ} {cΩ aΩ CΩ Y : ℝ}

lemma below_pos (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {p : ℝ → ℂ} {m : ℕ}
    (hm : 0 < m)
    (hp : ContinuousOn p (Icc 0 1)) (hpE : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ hornDom f^[n] Ψ D₀)
        (h01 : p 1 = p 0 + m) :
    connectedComponentIn (cylMap ∘ p '' Icc (0 : ℝ) 1)ᶜ 0 ⊆ cyl (hornDom f^[n] Ψ D₀) := by
  set E := hornDom f^[n] Ψ D₀ with hE
  set K₀ := cylMap ∘ p '' Icc (0 : ℝ) 1 with hK₀
  set Γ : ℝ → ℂ := fun t => (p (Int.fract t) - m * ((Int.fract t : ℝ) : ℂ)) + m * t with hΓ
  have hΓe : ∀ t, Γ t = p (Int.fract t) + ((m * ⌊t⌋ : ℤ) : ℂ) := fun t => by
    have : (t : ℂ) = ((Int.fract t : ℝ) : ℂ) + ((⌊t⌋ : ℤ) : ℂ) := by
      have := Int.fract_add_floor t
      exact_mod_cast this.symm
    simp only [hΓ]
    conv_lhs => rw [this]
    push_cast
    rw [show ((Int.fract t : ℝ) : ℂ) = (Int.fract t : ℝ) from rfl]
    simp only [← ofReal_intCast, ← ofReal_add, Int.fract_add_floor]
    push_cast
    linear_combination (m : ℂ) * this
  have hfr : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t => ⟨Int.fract_nonneg t, (Int.fract_lt_one
      t).le⟩
  have hL : Line Γ m := by
    refine ⟨?_, hm, fun t => ?_⟩
    · refine Continuous.add ?_ (by fun_prop)
      exact ContinuousOn.comp_fract'' (f := fun s : ℝ => p s - m * (s : ℂ)) (hp.sub (by fun_prop))
          (by simp [h01])
    · simp only [hΓ, Int.fract_add_one]; push_cast; ring
  have hΓE : ∀ t, Γ t ∈ E := fun t => by rw [hΓe]; exact (T.horn.add_int _ _).2 (hpE _ (hfr t))
  have hΓK : ∀ t, cylMap (Γ t) ∈ K₀ := fun t => by rw [hΓe, cylMap_add_int]; exact ⟨_, hfr t, rfl⟩
  have hK₀c : IsClosed K₀ := (isCompact_Icc.image_of_continuousOn (cylMap_cont.comp_continuousOn
      hp)).isClosed
  have h0 : (0 : ℂ) ∉ K₀ := by rintro ⟨t, -, ht⟩; exact exp_ne_zero _ ht
  intro ξ hξ
  by_contra hξE
  have hξ0 : ξ ≠ 0 := fun h => hξE (Or.inl h)
  obtain ⟨b, rfl⟩ : ∃ z₀, cylMap z₀ = ξ := by
    refine ⟨log ξ / (-2 * π * I), ?_⟩
    have h0 : (-2 * π * I : ℂ) ≠ 0 := by
      have := two_pi_I_ne_zero; intro h; apply this; linear_combination -h
    rw [cylMap, mul_div_cancel₀ _ h0, exp_log hξ0]
  have hbE : b ∉ E := fun h => hξE (Or.inr ⟨b, h, rfl⟩)
  obtain ⟨M, hM0, hM⟩ := hL.bound
  have hMi : ∀ t, |(Γ t).im| ≤ M := fun t => by
    have := (abs_im_le_norm _).trans (hM t)
    simpa using this
  have hY := T.one_le
  set c : ℂ := (-(M + Y + 1) : ℝ) * I with hc
  set d : ℂ := ((M + Y + 1 : ℝ) : ℂ) * I with hd
  have hci : c.im = -(M + Y + 1) := by simp [hc]
  have hdi : d.im = M + Y + 1 := by simp [hd]
  have hdE : d ∉ E := T.upper d (by rw [hdi]; linarith)
  have hcΓ : ∀ t, c.im < (Γ t).im := fun t => by rw [hci]; linarith [(abs_le.1 (hMi t)).1]
  have hdΓ : ∀ t, (Γ t).im < d.im := fun t => by rw [hdi]; linarith [(abs_le.1 (hMi t)).2]
  have hbc : Same Γ b c := same_of_component hL hK₀c h0 hΓK hcΓ hξ
  have hne : ∀ {z}, z ∉ E → ∀ t, Γ t ≠ z := fun hz t e => hz (e ▸ hΓE t)
  obtain ⟨b', hb', hbb⟩ := J.escape T hL hΓE hbE
  obtain ⟨d', hd', hdd⟩ := J.escape T hL hΓE hdE
  have hb'E : b' ∉ E := fun h => hb' (J.E_fill h)
  have hd'E : d' ∉ E := fun h => hd' (J.E_fill h)
  -- the line `Γ'` far below
  set h₁ := Y + |b'.im| + |d'.im| + 1 with hh₁
  have hL' : Line (fun t : ℝ => (m : ℂ) * t + ((-h₁ : ℝ) : ℂ) * I) m :=
    ⟨by fun_prop, hm, fun t => by push_cast; ring⟩
  have him : ∀ t : ℝ, ((m : ℂ) * t + ((-h₁ : ℝ) : ℂ) * I).im = -h₁ := fun t => by simp
  have hs' : Same (fun t : ℝ => (m : ℂ) * t + ((-h₁ : ℝ) : ℂ) * I) b' d' := by
    refine hL'.same_of_preconnected (A := {z | -h₁ < z.im}) (convex_halfSpace_im_gt
        _).isPreconnected ?_ ?_ ?_
    · rintro _ hv ⟨t, rfl⟩
      rw [mem_ofPred_eq, him] at hv; exact lt_irrefl _ hv
    · rw [mem_ofPred_eq]; linarith [neg_abs_le b'.im, abs_nonneg d'.im]
    · rw [mem_ofPred_eq]; linarith [neg_abs_le d'.im, abs_nonneg b'.im]
  have hs := J.transfer T hL hL' hΓE (fun t => (T.lower _ (by
    rw [him]; linarith [abs_nonneg d'.im, abs_nonneg b'.im])).1) hb' hd' hs'
  have hbd : Same Γ b d := (hbb.trans (hne hb'E) hs).trans (hne hd'E) hdd.symm
  exact hL.not_same hcΓ hdΓ (hbc.symm.trans (hne hbE) hbd)

/-- **The topological step of Lemma 21.1** ("We show that the part of the plane below `Γ` lies in
`E`"). -/
theorem below (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) : Below (hornDom f^[n] Ψ D₀)
    := by
  intro p m hp hpE hm h01
  rcases lt_or_gt_of_ne hm with h | h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -k := ⟨m.natAbs, by omega⟩
    have hr : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2],
        by linarith [ht.1]⟩
    have := J.below_pos T (p := fun t => p (1 - t)) (m := k) (by omega) (hp.comp (by fun_prop) hr)
      (fun t ht => hpE _ (hr ht)) (by simp only [sub_self, sub_zero, h01]; push_cast; ring)
    convert this using 3
    ext ξ
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, hr ht, by simp [cylMap]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, hr ht, by simp [cylMap]⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.natAbs, by omega⟩
    exact J.below_pos T (m := k) (by omega) hp hpE (by simpa using h01)

end Julia

namespace Julia
variable {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ} {cΩ aΩ CΩ Y : ℝ}

/-- **Lemma 21.1** for the horn map at the root: `V` is the component of `z₀` in `{z ∈ E : Re G(z)
> 1}` or in
`{z ∈ E : Re G(z) < -1}`. -/
theorem lemma_21_1 (J : Julia f n Ψ D₀) (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {V : Set ℂ} {z₀ : ℂ}
    (hV : V = connectedComponentIn {z ∈ hornDom f^[n] Ψ D₀ | 1 < (hornG f^[n] Ψ φ D₀ z).re} z₀ ∨
      V = connectedComponentIn {z ∈ hornDom f^[n] Ψ D₀ | (hornG f^[n] Ψ φ D₀ z).re < -1} z₀) :
    (∀ z ∈ V, ∀ z' ∈ V, ∀ m : ℤ, z' - z = m → z' = z) ∧ (∀ z ∈ V, -Y ≤ z.im ∧ z.im < Y) ∧
      volume V ≤ ENNReal.ofReal (2 * Y) :=
  T.horn.lemma_21_1 (J.below T) hV

/-- **Lemma 21.2** for the objects at the root. `A` and `j₀` depend only on `cΩ, aΩ, CΩ, Y`. -/
theorem lemma_21_2 (cΩ aΩ CΩ Y : ℝ) (hc : 0 < cΩ) (hc' : cΩ ≤ 1 / 4) (hCΩ : 0 ≤ CΩ) :
    ∃ A : ℝ, ∃ j₀ : ℕ, 0 < A ∧ ∀ (f : ℂ → ℂ) (n : ℕ) (Ψ φ : ℂ → ℂ) (D₀ : Set ℂ) (Ω : ℤ → ℝ → Set ℂ),
      Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y → Julia f n Ψ D₀ → InvLemma f n Ψ φ Ω cΩ A j₀ := by
  obtain ⟨A, j₀, hA, h⟩ := Root.lemma_21_2 cΩ aΩ CΩ Y hc hc' hCΩ
  exact ⟨A, j₀, hA, fun f n Ψ φ D₀ Ω T J => h f n Ψ φ D₀ Ω T (J.below T)⟩

end Julia

/-! ### Proposition 21.3 -/

lemma Alt.mono {x y : ℝ → ℂ} {R R' s t : ℝ} (h : Alt x y R s t) (hR : R ≤ R') : Alt x y R' s t := by
  rcases h with h | h
  · exact Or.inl (h.trans hR)
  · exact Or.inr fun u hu => ⟨by linarith [(h u hu).1], by linarith [(h u hu).2]⟩

lemma sSup_abs_mono {g : ℝ → ℝ} {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hg : ContinuousOn g (Icc a b)) : sSup (g '' Icc c d) ≤ sSup (g '' Icc a b) :=
  csSup_le_csSup (isCompact_Icc.image_of_continuousOn hg).bddAbove ((nonempty_Icc.2 hcd).image _)
    (image_mono (Icc_subset_Icc hac hdb))

/-- From Lemma 21.2 on `[a,b]` to all closed subintervals, "where the number `R` of the lemma is
not larger". -/
lemma InvLemma.sub {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {Ω : ℤ → ℝ → Set ℂ} {cΩ A : ℝ} {j₀ : ℕ}
    (h : InvLemma f n Ψ φ Ω cΩ A j₀) (hA : 0 ≤ A) {j : ℕ} (hj : j₀ ≤ j) {a b : ℝ} {x : ℝ → ℂ}
    (hx : ContinuousOn x (Icc a b)) (hgood : ∀ u ∈ Icc a b, (f^[n])^[j] (Ψ (x u)) ∈ Ω j (cΩ * j))
    (hyc : ContinuousOn (fun u => Phi f^[n] Ψ φ j (x u)) (Icc a b))
    (hy : ∀ u ∈ Icc a b, ‖Phi f^[n] Ψ φ j (x u)‖ ≤ cΩ * j / 20) {R : ℝ}
    (hR : A * (1 + sSup ((fun u => |(Phi f^[n] Ψ φ j (x u)).im|) '' Icc a b) +
      √(1 + osc (fun u => (Phi f^[n] Ψ φ j (x u)).re) a b)) ≤ R)
    (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    Alt x (fun u => Phi f^[n] Ψ φ j (x u)) R s t := by
  have hsub := Icc_subset_Icc hs ht
  refine (h j hj s t x hst (hx.mono hsub) (fun u hu => hgood u (hsub hu)) fun u hu => hy u (hsub
      hu)).1.mono
    (le_trans ?_ hR)
  have h1 := sSup_abs_mono hs hst ht ((continuous_abs.comp continuous_im).comp_continuousOn hyc)
  have h2 := osc_mono (hs.trans (hst.trans ht)) (continuous_re.comp_continuousOn hyc) hs hst ht
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h1) (Real.sqrt_le_sqrt
      (add_le_add le_rfl h2))) hA

/-- **Proposition 21.3**, with the constants `A`, `j₀` of Lemma 21.2 (`hinv`, provided by
`Julia.lemma_21_2`). The
interval is `[a,b]`, `y i = Φ_j(x i)`. The hypothesis `aΩ ≤ j`, `0 < cΩ j` is part of `j ≥ j₀` in
the paper. -/
theorem prop_21_3 {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ}
    {cΩ aΩ CΩ Y A : ℝ} {j₀ : ℕ}
    (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (hA : 0 ≤ A) (hinv : InvLemma f n Ψ φ Ω cΩ A j₀)
    {j m : ℕ} (hj : j₀ ≤ j) (hj1 : aΩ ≤ j) (hj2 : 0 < cΩ * j) (hm : 1 ≤ m) {B R a b : ℝ}
        (hB : 1 ≤ B)
    (hab : a ≤ b) {τ : ℝ → ℂ} {β x : ℕ → ℝ → ℂ} (hτ : ContinuousOn τ (Icc a b))
    (hβ : ∀ i ≤ m, ContinuousOn (β i) (Icc a b)) (hx : ∀ i, 1 ≤ i → i ≤ m → ContinuousOn (x i)
        (Icc a b))
    (hgood : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, (f^[n])^[j] (Ψ (x i t)) ∈ Ω j (cΩ * j))
    (hβ0 : ∀ t ∈ Icc a b, β 0 t = 0)
    (h1 : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, ‖x i t - τ t + β (i - 1) t‖ ≤ B)
    (h2 : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, ‖Phi f^[n] Ψ φ j (x i t) - β i t‖ ≤ B)
    (h3 : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ Icc a b, ‖β i t‖ + B ≤ cΩ * j / 20) (hRB : 2 * B ≤ R)
    (hR : ∀ i, 1 ≤ i → i ≤ m → A * (1 + sSup ((fun u => |(Phi f^[n] Ψ φ j (x i u)).im|)
        '' Icc a b) +
      √(1 + osc (fun u => (Phi f^[n] Ψ φ j (x i u)).re) a b)) ≤ R) :
    osc (fun t => (τ t).re) a b ≤ osc (fun t => (τ t - β m t).re) a b / (m + 1) + 6 * (m + 1) * R ∧
    ∀ i, 1 ≤ i → i ≤ m → osc (fun t => (β (i - 1) t).re) a b
      ≤ osc (fun t => (τ t).re) a b + osc (fun t => (β i t).re) a b + 4 * B + 2 * R := by
  have hyc := fun i hi hi' => T.Phi_cont hj2 hj1 (hx i hi hi') (hgood i hi hi')
  refine chain_core (y := fun i t => Phi f^[n] Ψ φ j (x i t)) hm hB hRB hab hτ hβ hx hyc hβ0 h1 h2
      ?_
  intro i hi hi' s t hs hst ht
  refine hinv.sub hA hj (hx i hi hi') (hgood i hi hi') (hyc i hi hi') (fun u hu => ?_)
      (hR i hi hi') s t hs hst ht
  have := norm_add_le (Phi f^[n] Ψ φ j (x i u) - β i u) (β i u)
  rw [sub_add_cancel] at this
  linarith [h2 i hi hi' u hu, h3 i hi hi' u hu]

/-! ### Proposition 21.5: the estimates on one block -/
/-- The estimates on an initial interval `[s,t]` of a block, from Proposition 21.3: the bounds on
the imaginary parts,
the choice of `R`, and the variation of `τ` and of the `β i`. The numerical hypotheses are `hR`,
`hN1`-`hN3`. -/
lemma block_estimate {m : ℕ} (hm : 1 ≤ m) {B C₀ C₇ Y l Λ H r R ρ s t : ℝ} (hB : 1 ≤ B)
    (hC₀ : 0 ≤ C₀) (hY : 1 ≤ Y) (hl : 0 ≤ l) (hst : s ≤ t) (hmΛ : (m : ℝ) + 1 ≤ Λ)
    (hH : H = l + Λ * (3 * C₀ + Y + 3 * B + 1)) (hRB : 2 * B ≤ R)
    (hN1 : 6 * Λ ^ 2 * R + Λ * C₀ ≤ ρ) (hN2 : 6 * Λ ^ 2 * R + Λ * (4 * B + 2 * R) ≤ ρ)
        (hN3 : 2 * H ≤ ρ)
    {τ : ℝ → ℂ} {β x y : ℕ → ℝ → ℂ} (hτ : ContinuousOn τ (Icc s t))
    (hβ : ∀ i ≤ m, ContinuousOn (β i) (Icc s t))
    (hy : ∀ i, 1 ≤ i → i ≤ m → ContinuousOn (y i) (Icc s t))
    (h1 : ∀ i, 1 ≤ i → i ≤ m → ∀ u ∈ Icc s t, ‖x i u - τ u + β (i - 1) u‖ ≤ B)
    (h2 : ∀ i, 1 ≤ i → i ≤ m → ∀ u ∈ Icc s t, ‖y i u - β i u‖ ≤ B)
    (hτi : ∀ u ∈ Icc s t, 0 ≤ (τ u).im ∧ (τ u).im ≤ C₀)
    (hβm : ∀ u ∈ Icc s t, ‖β m u - τ u‖ ≤ C₇ * ρ ∧ |(β m u - τ u).im| ≤ l)
    (hβr : ∀ i ≤ m, ∀ u ∈ Icc s t, ‖β i u‖ ≤ r)
    (hdich : ∀ i, 1 ≤ i → i ≤ m → ∀ u ∈ Icc s t, |(x i u).im| ≤ Y ∨ |(x i u + y i u).im| ≤ 1)
    (h213 : (∀ i, 1 ≤ i → i ≤ m → (∀ u ∈ Icc s t, |(y i u).im| ≤ H + B) ∧ osc (fun u => (y i
        u).re) s t ≤ 2 * (r + B)) →
      osc (fun t => (τ t).re) s t ≤ osc (fun t => (τ t - β m t).re) s t / (m + 1) + 6 * (m + 1)
          * R ∧
      ∀ i, 1 ≤ i → i ≤ m → osc (fun t => (β (i - 1) t).re) s t
        ≤ osc (fun t => (τ t).re) s t + osc (fun t => (β i t).re) s t + 4 * B + 2 * R) :
    ∀ u ∈ Icc s t, ‖τ u - τ s‖ ≤ (2 * C₇ + 1) * ρ / (m + 1) ∧
      ∀ i ≤ m, ‖β i u - β i s‖ ≤ (4 * C₇ + 2) * ρ := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR0 : 0 < R := by linarith
  -- imaginary parts, by descending induction
  have him : ∀ k ≤ m, ∀ u ∈ Icc s t,
      |(β (m - k) u).im| ≤ C₀ + l + k * (C₀ + 2 * B + 1) + (C₀ + Y + B) := by
    intro k
    induction k with
    | zero =>
      intro _ u hu
      have h3 := abs_le.1 (hβm u hu).2
      have h4 := hτi u hu
      simp only [sub_im] at h3
      simp only [Nat.sub_zero, Nat.cast_zero]
      rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    | succ k ih =>
      intro hk u hu
      have ih := abs_le.1 (ih (by omega) u hu)
      have hi1 : 1 ≤ m - k := by omega
      have e : m - k - 1 = m - (k + 1) := by omega
      have h3 := abs_le.1 ((abs_im_le_norm _).trans (h1 (m - k) hi1 (by omega) u hu))
      have h4 := abs_le.1 ((abs_im_le_norm _).trans (h2 (m - k) hi1 (by omega) u hu))
      rw [e] at h3
      have h5 := hτi u hu
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h6 : 0 ≤ k * (C₀ + 2 * B + 1) := by positivity
      simp only [add_im, sub_im] at h3 h4
      push_cast
      rcases hdich (m - k) hi1 (by omega) u hu with h | h
      · have h := abs_le.1 h
        rw [abs_le]; constructor <;> nlinarith [h.1, h.2, h3.1, h3.2, h5.1, h5.2]
      · have h := abs_le.1 h
        simp only [add_im] at h
        rw [abs_le]
        constructor <;> nlinarith [h.1, h.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, ih.1, ih.2]
  have himH : ∀ i ≤ m, ∀ u ∈ Icc s t, |(β i u).im| ≤ H := fun i hi u hu => by
    have h3 := him (m - i) (by omega) u hu
    rw [show m - (m - i) = i by omega] at h3
    refine h3.trans ?_
    have h4 : ((m - i : ℕ) : ℝ) ≤ Λ - 1 := by
      have : ((m - i : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m i
      linarith
    have h5 : ((m - i : ℕ) : ℝ) * (C₀ + 2 * B + 1) ≤ (Λ - 1) * (C₀ + 2 * B + 1) := by gcongr
    rw [hH]
    nlinarith
  have hyR : ∀ i, 1 ≤ i → i ≤ m →
      (∀ u ∈ Icc s t, |(y i u).im| ≤ H + B) ∧ osc (fun u => (y i u).re) s t ≤ 2 * (r + B) := by
    intro i hi hi'
    constructor
    · intro u hu
      have h3 := abs_le.1 (himH i hi' u hu)
      have h4 := abs_le.1 ((abs_im_le_norm _).trans (h2 i hi hi' u hu))
      simp only [sub_im] at h4
      rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    · have h3 : ∀ u ∈ Icc s t, |(y i u).re| ≤ r + B := fun u hu => by
        have h4 := norm_add_le (y i u - β i u) (β i u)
        rw [sub_add_cancel] at h4
        linarith [abs_re_le_norm (y i u), h2 i hi hi' u hu, hβr i hi' u hu]
      have hyc : ContinuousOn (fun u => (y i u).re) (Icc s t) := continuous_re.comp_continuousOn
          (hy i hi hi')
      refine (osc_le_iff hst hyc).2 fun u hu v hv => ?_
      linarith [(abs_le.1 (h3 u hu)).2, (abs_le.1 (h3 v hv)).1]
  obtain ⟨h3, h4⟩ := h213 hyR
  have hτr : ContinuousOn (fun u => (τ u).re) (Icc s t) := continuous_re.comp_continuousOn hτ
  have hβr' : ∀ i ≤ m, ContinuousOn (fun u => (β i u).re) (Icc s t) := fun i hi =>
    continuous_re.comp_continuousOn (hβ i hi)
  have hsub : ∀ u ∈ Icc s t, |(τ u).re - (β m u).re| ≤ C₇ * ρ := fun u hu => by
    have := (abs_re_le_norm _).trans (hβm u hu).1
    rw [sub_re] at this
    rwa [abs_sub_comm]
  have h5 : osc (fun t => (τ t - β m t).re) s t ≤ 2 * C₇ * ρ := by
    have hc : ContinuousOn (fun t => (τ t - β m t).re) (Icc s t) :=
      continuous_re.comp_continuousOn (hτ.sub (hβ m le_rfl))
    refine (osc_le_iff hst hc).2 fun u hu v hv => ?_
    simp only [sub_re]
    linarith [(abs_le.1 (hsub u hu)).2, (abs_le.1 (hsub v hv)).1]
  have hm1 : (0 : ℝ) < m + 1 := by linarith
  set O := osc (fun t => (τ t).re) s t with hO
  have hO0 : 0 ≤ O := osc_nonneg hst hτr
  have h6 : (m + 1) * O ≤ 2 * C₇ * ρ + 6 * (m + 1) ^ 2 * R := by
    have : (m + 1) * O ≤ (m + 1) * (2 * C₇ * ρ / (m + 1) + 6 * (m + 1) * R) := by
      gcongr
      exact h3.trans (by gcongr)
    refine this.trans (le_of_eq ?_)
    field_simp
  have hΛ2 : 6 * ((m : ℝ) + 1) ^ 2 * R ≤ 6 * Λ ^ 2 * R := by gcongr
  have hosc : ∀ k ≤ m, osc (fun u => (β (m - k) u).re) s t ≤ k * (O + 4 * B + 2 * R)
      + (O + 2 * C₇ * ρ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add]
      refine (osc_le_iff hst (hβr' m le_rfl)).2 fun u hu v hv => ?_
      have := sub_le_osc hst hτr hu hv
      simp only [← hO] at this
      linarith [(abs_le.1 (hsub u hu)).1, (abs_le.1 (hsub v hv)).2]
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have h7 := h4 (m - k) (by omega) (by omega)
      rw [show m - k - 1 = m - (k + 1) by omega] at h7
      push_cast
      linarith
  have hosc' : ∀ i ≤ m, osc (fun u => (β i u).re) s t ≤ (4 * C₇ + 1) * ρ := fun i hi => by
    have h7 := hosc (m - i) (by omega)
    rw [show m - (m - i) = i by omega] at h7
    have h8 : ((m - i : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m i
    have h9 : ((m - i : ℕ) : ℝ) * (O + 4 * B + 2 * R) ≤ m * (O + 4 * B + 2 * R) := by gcongr
    have h10 : (m : ℝ) * (4 * B + 2 * R) ≤ Λ * (4 * B + 2 * R) := by gcongr; linarith
    nlinarith
  have hsm : s ∈ Icc s t := left_mem_Icc.2 hst
  intro u hu
  constructor
  · have h7 : |(τ u - τ s).re| ≤ O := by
      rw [sub_re, abs_le]
      exact ⟨by linarith [sub_le_osc hst hτr hsm hu], sub_le_osc hst hτr hu hsm⟩
    have h8 : |(τ u - τ s).im| ≤ C₀ := by
      have h9 := hτi u hu; have h10 := hτi s hsm
      rw [sub_im, abs_le]; constructor <;> linarith [h9.1, h9.2, h10.1, h10.2]
    refine (norm_le_abs_re_add_abs_im _).trans ((add_le_add h7 h8).trans ?_)
    rw [le_div_iff₀ hm1]
    have : (m + 1) * C₀ ≤ Λ * C₀ := by gcongr
    nlinarith
  · intro i hi
    have h7 : |(β i u - β i s).re| ≤ (4 * C₇ + 1) * ρ := by
      rw [sub_re, abs_le]
      have h8 := sub_le_osc hst (hβr' i hi) hsm hu
      have h9 := sub_le_osc hst (hβr' i hi) hu hsm
      have h10 := hosc' i hi
      constructor <;> linarith
    have h8 : |(β i u - β i s).im| ≤ 2 * H := by
      have h9 := abs_le.1 (himH i hi u hu); have h10 := abs_le.1 (himH i hi s hsm)
      rw [sub_im, abs_le]; constructor <;> linarith [h9.1, h9.2, h10.1, h10.2]
    refine (norm_le_abs_re_add_abs_im _).trans ((add_le_add h7 h8).trans ?_)
    linarith

/-! ### The radii `ρ_m` and the continuity test -/

/-- `ρ_1 = ρ`, `ρ_{m+1} = ρ_m (1 + C₉/(m+1))`; the value at `0` is not used. -/
noncomputable def rho (C₉ ρ : ℝ) : ℕ → ℝ
  | 0 => ρ
  | 1 => ρ
  | (m + 2) => rho C₉ ρ (m + 1) * (1 + C₉ / ((m : ℝ) + 2))

lemma rho_one (C₉ ρ : ℝ) : rho C₉ ρ 1 = ρ := by rw [rho]

lemma rho_succ (C₉ ρ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    rho C₉ ρ (m + 1) = rho C₉ ρ m * (1 + C₉ / ((m : ℝ) + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [rho]; push_cast; ring_nf

/-- `ρ₁ ≤ ρ_m ≤ ρ₁ m^{C₉}` -/
lemma rho_bounds {C₉ ρ : ℝ} (hC : 1 ≤ C₉) (hρ : 0 < ρ) {m : ℕ} (hm : 1 ≤ m) :
    ρ ≤ rho C₉ ρ m ∧ rho C₉ ρ m ≤ ρ * (m : ℝ) ^ C₉ := by
  induction m, hm using Nat.le_induction with
  | base => simp [rho_one]
  | succ m hm ih =>
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [rho_succ _ _ hm]
    have h1 : 0 ≤ C₉ / ((m : ℝ) + 1) := by positivity
    constructor
    · nlinarith [ih.1]
    · have h2 : 1 + C₉ / ((m : ℝ) + 1) ≤ (1 + 1 / (m : ℝ)) ^ C₉ := by
        have h3 := one_add_mul_self_le_rpow_one_add (s := 1 / (m : ℝ)) (by
          have : 0 ≤ 1 / (m : ℝ) := by positivity
          linarith) hC
        refine le_trans ?_ h3
        have : C₉ / ((m : ℝ) + 1) ≤ C₉ / m := by gcongr; linarith
        rw [mul_one_div]; linarith
      calc rho C₉ ρ m * (1 + C₉ / ((m : ℝ) + 1)) ≤ ρ * (m : ℝ) ^ C₉ * (1 + 1 / (m : ℝ)) ^ C₉ := by
            gcongr; exact ih.2
        _ = ρ * (((m + 1 : ℕ) : ℝ)) ^ C₉ := by
            rw [mul_assoc, ← Real.mul_rpow hm0.le (by positivity)]
            congr 2; push_cast; field_simp

/-- The continuity test: a closed set `Z` of depths in `[a,b]` that contains `a`, and that is a
neighborhood of `t`
whenever it contains `[a,t]`, is the whole interval. -/
lemma bootstrap {a b : ℝ} {Z : Set ℝ} (hZ : IsClosed (Z ∩ Icc a b)) (ha : a ∈ Z)
    (h : ∀ t ∈ Icc a b, Icc a t ⊆ Z → Z ∈ 𝓝[Icc a b] t) : Icc a b ⊆ Z := by
  by_contra hcon
  obtain ⟨w, hw, hwZ⟩ := not_subset.1 hcon
  set W := Icc a b \ Z with hW
  have hne : W.Nonempty := ⟨w, hw, hwZ⟩
  have hbd : BddBelow W := ⟨a, fun u hu => hu.1.1⟩
  set c := sInf W with hc
  have hac : a ≤ c := le_csInf hne fun u hu => hu.1.1
  have hcb : c ≤ b := (csInf_le hbd ⟨hw, hwZ⟩).trans hw.2
  have hlt : ∀ u, a ≤ u → u < c → u ∈ Z := fun u h1 h2 => by
    by_contra hu
    exact absurd (csInf_le hbd ⟨⟨h1, h2.le.trans hcb⟩, hu⟩) (not_le.2 h2)
  have hcZ : c ∈ Z := by
    rcases hac.eq_or_lt with h1 | h1
    · rwa [← h1]
    · have h2 : c ∈ closure (Ico a c) := by
        rw [closure_Ico h1.ne]; exact ⟨hac, le_rfl⟩
      have h5 : Ico a c ⊆ Z ∩ Icc a b := fun u hu => ⟨hlt u hu.1 hu.2, hu.1, hu.2.le.trans hcb⟩
      exact (closure_minimal h5 hZ h2).1
  have h3 := h c ⟨hac, hcb⟩ fun u hu => by
    rcases hu.2.eq_or_lt with h4 | h4
    · rwa [h4]
    · exact hlt u hu.1 h4
  have h4 : c ∈ closure W := csInf_mem_closure hne hbd
  obtain ⟨O, hO, hcO, hOZ⟩ := mem_nhdsWithin.1 h3
  obtain ⟨u, huO, hu⟩ := mem_closure_iff.1 h4 O hO hcO
  exact hu.2 (hOZ ⟨huO, hu.1⟩)

/-! ### Proposition 21.5: constants and exponents -/

/-- The constants of Proposition 21.5, in the order of the paper: all are fixed before `p`. `θ` is
the exponent of
(1.2); `C₀, RT` are those of Lemma 2.3, `C₁, C₂₄` those of (2.2), (2.5); `η` of Lemma 20.4 (`η ≤
c'ω/10`), `C₇` of
20.6, `C₁₂` of 20.2, `c₂, C₁₆` of 16.9(a), `C₁₇` of 17.14, `C₈ ≥ max(1, C±)` of 17.11. The
function `ε → 0` is the
`o(1)` of (20.7), uniform over the nests and records. They may depend on `θ`, but not on the
component, `p`, `q`,
or the number `m` of a block. -/
structure Consts where
  /-- The contraction factor in the estimates along the chain. -/
  θ : ℝ
  /-- The positive margin factor for the proximity estimates. -/
  η : ℝ
  /-- The additive bound on errors in the log-strip estimates. -/
  C₀ : ℝ
  /-- The bound controlling growth at the passage step. -/
  C₇ : ℝ
  /-- The uniform additive allowance in the ray-position bounds. -/
  C₁₂ : ℝ
  /-- The coefficient of the logarithmic-depth cutoff for the deep tail. -/
  C₈ : ℝ
  /-- The constant in the exponential estimate used for the deep tail. -/
  C₁ : ℝ
  /-- The positive coefficient in the starting comparison. -/
  c₂ : ℝ
  /-- The uniform bound used for the initial ray estimates. -/
  C₁₆ : ℝ
  /-- The coefficient of the logarithmic term in the starting comparison. -/
  C₁₇ : ℝ
  /-- The uniform bound on the displacement of the deep tail. -/
  C₂₄ : ℝ
  /-- The radius outside which the parameter chart is used. -/
  RT : ℝ
  /-- The error function tending to zero at large argument. -/
  ε : ℝ → ℝ
  θ_pos : 0 < θ
  θ_lt : θ < 1
  η_pos : 0 < η
  η_le : η ≤ 1
  C₀_nonneg : 0 ≤ C₀
  C₇_nonneg : 0 ≤ C₇
  C₁₂_one : 1 ≤ C₁₂
  C₈_one : 1 ≤ C₈
  C₁_pos : 0 < C₁
  c₂_pos : 0 < c₂
  C₁₆_nonneg : 0 ≤ C₁₆
  C₁₇_nonneg : 0 ≤ C₁₇
  ε_lim : Tendsto ε atTop (𝓝 0)

/-- `U = 1 + log²(2p)`, Section 14.1 -/
noncomputable def UU (p : ℕ) : ℝ := 1 + (Real.log (2 * p)) ^ 2
/-- `l = ⌊q^{1/10}⌋`, Section 19.3 -/
noncomputable def ll (q : ℕ) : ℕ := ⌊(q : ℝ) ^ (1 / 10 : ℝ)⌋₊
/-- `J = ⌊q^{2/5}⌋`, Section 20.1 -/
noncomputable def JJ (q : ℕ) : ℕ := ⌊(q : ℝ) ^ (2 / 5 : ℝ)⌋₊
/-- `C₉ = 2(2C₇ + 2)/η` -/
noncomputable def Consts.C₉ (K : Consts) : ℝ := 2 * (2 * K.C₇ + 2) / K.η

lemma Consts.one_le_C₉ (K : Consts) : 1 ≤ K.C₉ := by
  rw [Consts.C₉, le_div_iff₀ K.η_pos]
  linarith [K.C₇_nonneg, K.η_le]

/-- Every comparison "for large `p`" in the proof of Proposition 21.5. `Λ` bounds `m_* + 1`, `R`
is the number of
Proposition 21.3, `H` bounds the imaginary parts of the `β_i`. -/
structure Num (K : Consts) (cΩ aΩ Y A : ℝ) (j₀ : ℕ) (p q : ℕ) (Λ R : ℝ) : Prop where
  ms : K.C₈ * UU p + 4 ≤ Λ
  pow : Λ ^ K.C₉ * (q : ℝ) ^ (1 / 5 : ℝ) < (q : ℝ) ^ (1 / 4 : ℝ)
  c10 : (5 * K.C₇ + 3) * Λ * (q : ℝ) ^ (1 / 4 : ℝ) < (q : ℝ) ^ (1 / 3 : ℝ)
  J1 : (q : ℝ) ^ (1 / 3 : ℝ) + K.C₁₂ ≤ cΩ * JJ q / 20
  J2 : j₀ ≤ JJ q ∧ aΩ ≤ JJ q ∧ (0 : ℝ) < JJ q
  R1 : A * (1 + (ll q + Λ * (3 * K.C₀ + Y + 3 * K.C₁₂ + 1) + K.C₁₂) +
    √(1 + 2 * ((q : ℝ) ^ (1 / 3 : ℝ) + K.C₁₂))) ≤ R
  R2 : 2 * K.C₁₂ ≤ R
  N1 : 6 * Λ ^ 2 * R + Λ * K.C₀ ≤ (q : ℝ) ^ (1 / 5 : ℝ)
  N2 : 6 * Λ ^ 2 * R + Λ * (4 * K.C₁₂ + 2 * R) ≤ (q : ℝ) ^ (1 / 5 : ℝ)
  N3 : 2 * (ll q + Λ * (3 * K.C₀ + Y + 3 * K.C₁₂ + 1)) ≤ (q : ℝ) ^ (1 / 5 : ℝ)
  start : K.C₁₇ * UU p < K.c₂ * ll q
  first : K.C₁₆ / ll q + K.ε q * ll q ≤ K.c₂ * ll q / 2
  first' : K.c₂ * ll q ≤ K.η * (q : ℝ) ^ (1 / 5 : ℝ)
  l0 : (0 : ℝ) < ll q
  RT1 : K.RT + (q : ℝ) ^ (1 / 3 : ℝ) < q
  e1 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (1 / 3 : ℝ)
  e2 : (q : ℝ) ^ (3 / 20 : ℝ) ≤ (q : ℝ) ^ (1 / 5 : ℝ)
  e3 : (q : ℝ) ^ (1 / 5 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ)
  e4 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ q
  q0 : (1 : ℝ) < q
  tail : π + 1 / 4 < Real.log (1 + 1 / K.C₁) * (UU p / 2 - 1)
  tail' : 2 < UU p
  c24 : K.C₂₄ < (q : ℝ) ^ (1 / 4 : ℝ)

/-- powers beat constants -/
lemma ev_pow (K : ℝ) {a b : ℝ} (hab : a < b) : ∀ᶠ x : ℝ in atTop, K * x ^ a ≤ x ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop K
  filter_upwards [h, eventually_gt_atTop 0] with x hx h0
  calc K * x ^ a ≤ x ^ (b - a) * x ^ a := by gcongr
    _ = x ^ b := by rw [← Real.rpow_add h0]; congr 1; ring

lemma ev_const (K : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ x : ℝ in atTop, K ≤ x ^ b := by
  simpa using ev_pow K hb

/-- `C U + 4 ≤ q^e` although `U` is defined by `p ≤ (q+1)^{2/θ}` -/
lemma ev_log {C θ e : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ) (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, C * (1 + (Real.log 2 + 2 / θ * Real.log (x + 1)) ^ 2) + 4 ≤ x ^ e := by
  set κ := Real.log 2 + 2 / θ * (Real.log 2 + 4 / e) with hκ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [ev_pow (C * (1 + κ ^ 2) + 4) (show e / 2 < e by linarith), eventually_ge_atTop
      1] with x hx h1
  have hx0 : 0 < x := by linarith
  set y := x ^ (e / 4) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow h1 (by positivity)
  have hy2 : y ^ 2 = x ^ (e / 2) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have hlog : Real.log (x + 1) ≤ Real.log 2 + 4 / e * y := by
    have h2 : Real.log (x + 1) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at h2
    have h3 := Real.log_le_rpow_div hx0.le (show 0 < e / 4 by positivity)
    have h4 : x ^ (e / 4) / (e / 4) = 4 / e * y := by rw [hy]; field_simp
    linarith
  have h5 : Real.log 2 + 2 / θ * Real.log (x + 1) ≤ κ * y := by
    have h6 : 2 / θ * Real.log (x + 1) ≤ 2 / θ * (Real.log 2 * y + 4 / e * y) := by
      gcongr; nlinarith
    rw [hκ]; nlinarith
  have h7 : 0 ≤ Real.log 2 + 2 / θ * Real.log (x + 1) := by
    have := Real.log_nonneg (show 1 ≤ x + 1 by linarith)
    positivity
  have h8 : (Real.log 2 + 2 / θ * Real.log (x + 1)) ^ 2 ≤ κ ^ 2 * y ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ h7 h5 2
  have h9 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
  refine le_trans ?_ hx
  rw [← hy2]
  have : C * (1 + (Real.log 2 + 2 / θ * Real.log (x + 1)) ^ 2) ≤ C * ((1 + κ ^ 2) * y ^ 2) := by
    gcongr; nlinarith
  nlinarith

private lemma sqrt_add_rpow_le {x C : ℝ} (hx : 1 ≤ x) (hC : 0 ≤ C) :
    √(1 + 2 * (x ^ (1 / 3 : ℝ) + C)) ≤ √(3 + 2 * C) * x ^ (1 / 6 : ℝ) := by
  have hx0 := zero_le_one.trans hx
  have hpow : 1 ≤ x ^ (1 / 3 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hsq : (x ^ (1 / 6 : ℝ)) ^ 2 = x ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  have hmul := mul_le_mul_of_nonneg_left hpow hC
  calc
    _ ≤ √((3 + 2 * C) * x ^ (1 / 3 : ℝ)) := Real.sqrt_le_sqrt (by linarith only [hpow, hmul])
    _ = _ := by rw [Real.sqrt_mul (by positivity), ← hsq, Real.sqrt_sq (Real.rpow_nonneg hx0 _)]

private lemma weighted_height_le {s t D C A : ℝ} (ht : 1 ≤ t) (hst : s ≤ t)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hA : 0 ≤ A) {u v : ℝ}
    (hu : u ≤ (1 + D) * s) (hv : v ≤ √(3 + 2 * C) * t) :
    A * (1 + (u + C) + v) ≤ (A * (2 + D + C + √(3 + 2 * C)) + 2 * C) * t := by
  have hst' := mul_le_mul_of_nonneg_left hst (show 0 ≤ 1 + D by linarith only [hD])
  have hCt := mul_le_mul_of_nonneg_left ht hC
  have h : 1 + (u + C) + v ≤ (2 + D + C + √(3 + 2 * C)) * t := by
    linarith only [ht, hst', hCt, hu, hv]
  have h' := mul_le_mul_of_nonneg_left h hA
  have hCt' := mul_nonneg hC (zero_le_one.trans ht)
  rw [add_mul]
  linarith only [h', hCt']

private lemma weighted_height_lower {C D A t : ℝ} (ht : 1 ≤ t) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : 0 ≤ A) : 2 * C ≤ (A * (2 + D + C + √(3 + 2 * C)) + 2 * C) * t := by
  have h : 0 ≤ A * (2 + D + C + √(3 + 2 * C)) := by positivity
  have h' := mul_nonneg h (zero_le_one.trans ht)
  have hCt := mul_le_mul_of_nonneg_left ht hC
  rw [add_mul]
  linarith only [h', hCt]

private lemma start_of_power_comparison {M U s t c L : ℝ}
    (hU : M * U ≤ M * s) (hs : 0 < s) (hc : 0 < c)
    (hst : (2 * M / c + 1) * s ≤ t) (hL : t / 2 ≤ L) : M * U < c * L := by
  have hst' := mul_le_mul_of_nonneg_left hst hc.le
  have hL' := mul_le_mul_of_nonneg_left hL hc.le
  have heq : c * ((2 * M / c + 1) * s) = 2 * M * s + c * s := by field_simp
  have hpos := mul_pos hc hs
  linarith only [hU, hst', hL', heq, hpos]

private lemma first_of_power_comparison {C c ε s l : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hl : 1 ≤ l) (hε : ε ≤ c / 4) (hs : 8 * C / c ≤ s) (hsl : s / 2 ≤ l) :
    C / l + ε * l ≤ c * l / 2 := by
  have hd := div_le_self hC hl
  have hs' := (div_le_iff₀ hc).1 hs
  have hsl' := mul_le_mul_of_nonneg_left hsl hc.le
  have hε' := mul_le_mul_of_nonneg_right hε (zero_le_one.trans hl)
  linarith only [hd, hs', hsl', hε']

private lemma first'_of_power_comparison {c η s t l : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hst : (c / η) * s ≤ t) (hl : l ≤ s) : c * l ≤ η * t := by
  have h := mul_le_mul_of_nonneg_left hl hc.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hη] at hst
  simpa only [mul_comm t η] using h.trans hst

private lemma tail_of_log_comparison {b L U : ℝ} (hL : 0 < L) (hb : 0 ≤ b)
    (h : 2 * (b / L + 1) + 2 ≤ U) : b < L * (U / 2 - 1) ∧ 2 < U := by
  have h1 : b / L < U / 2 - 1 := by linarith only [h]
  have h2 : 0 ≤ b / L := div_nonneg hb hL.le
  exact ⟨by simpa only [mul_comm (U / 2 - 1) L] using (div_lt_iff₀ hL).1 h1,
    by linarith only [h, h2]⟩

private lemma num_of_power_bounds (K : Consts) {cΩ aΩ Y A : ℝ} {j₀ p q : ℕ}
    (hc : 0 < cΩ) (hY : 0 ≤ Y) (hA : 0 ≤ A) {e : ℝ}
    (he0 : 0 < e) (he1 : e ≤ 1 / 100) (heC : e * K.C₉ = 1 / 100) :
    let x : ℝ := q
    let Ch := 3 * K.C₀ + Y + 3 * K.C₁₂ + 1
    let CR := A * (2 + Ch + K.C₁₂ + √(3 + 2 * K.C₁₂)) + 2 * K.C₁₂
    (p : ℝ) ^ (K.θ / 2) < x + 1 → x ≤ p →
    K.C₈ * (1 + (Real.log 2 + 2 / K.θ * Real.log (x + 1)) ^ 2) + 4 ≤ x ^ e →
    1 < x →
    (5 * K.C₇ + 4) * x ^ (1 / 100 + 1 / 4 : ℝ) ≤ x ^ (1 / 3 : ℝ) →
    (40 * (1 + K.C₁₂) / cΩ) * x ^ (1 / 3 : ℝ) ≤ x ^ (2 / 5 : ℝ) →
    2 * (max (j₀ : ℝ) aΩ + 1) ≤ x ^ (2 / 5 : ℝ) →
    (6 * CR + K.C₀ + 4 * K.C₁₂ + 2 * CR) * x ^ (1 / 50 + 1 / 6 : ℝ) ≤ x ^ (1 / 5 : ℝ) →
    2 * (1 + Ch) * x ^ (1 / 10 : ℝ) ≤ x ^ (1 / 5 : ℝ) →
    (2 * K.C₁₇ / K.c₂ + 1) * x ^ (1 / 100 : ℝ) ≤ x ^ (1 / 10 : ℝ) →
    max 2 (8 * K.C₁₆ / K.c₂) ≤ x ^ (1 / 10 : ℝ) →
    (K.c₂ / K.η) * x ^ (1 / 10 : ℝ) ≤ x ^ (1 / 5 : ℝ) →
    (|K.RT| + 2) * x ^ (1 / 3 : ℝ) ≤ x ^ (1 : ℝ) →
    K.C₂₄ + 1 ≤ x ^ (1 / 4 : ℝ) →
    K.ε x ≤ K.c₂ / 4 →
    2 * ((π + 1 / 4) / Real.log (1 + 1 / K.C₁) + 1) + 2 ≤ Real.log x ^ 2 →
    ∃ Λ R : ℝ, Num K cΩ aΩ Y A j₀ p q Λ R := by
  have hθ := K.θ_pos
  intro x Ch CR hpx hxp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have hB := K.C₁₂_one
  have hC0 := K.C₀_nonneg
  have hη := K.η_pos
  have hc2 := K.c₂_pos
  have hCh0 : 0 ≤ Ch := by positivity
  have hCR0 : 0 ≤ CR := by positivity
  have hlogC : 0 < Real.log (1 + 1 / K.C₁) :=
    Real.log_pos (lt_add_of_pos_right _ (one_div_pos.mpr K.C₁_pos))
  have hx0 : 0 < x := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have mono {a b : ℝ} (h : a ≤ b) : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le h2.le h
  have one {b : ℝ} (h : 0 ≤ b) : 1 ≤ x ^ b := Real.one_le_rpow h2.le h
  -- bounds for `U`
  have hUlow : Real.log x ^ 2 ≤ UU p := by
    have h15 : Real.log x ≤ Real.log (2 * p) := Real.log_le_log hx0 (by linarith)
    have h16 := pow_le_pow_left₀ (Real.log_nonneg h2.le) h15 2
    rw [UU]; linarith
  have htail := tail_of_log_comparison hlogC (by positivity) (h14.trans hUlow)
  have hUup : UU p ≤ 1 + (Real.log 2 + 2 / K.θ * Real.log (x + 1)) ^ 2 := by
    have h15 : K.θ / 2 * Real.log p ≤ Real.log (x + 1) := by
      rw [← Real.log_rpow hp0]; exact Real.log_le_log (by positivity) hpx.le
    have h16 : Real.log (2 * p) ≤ Real.log 2 + 2 / K.θ * Real.log (x + 1) := by
      rw [Real.log_mul (by norm_num) hp0.ne']
      have : Real.log p = 2 / K.θ * (K.θ / 2 * Real.log p) := by field_simp
      rw [this]; gcongr
    have h17 : 0 ≤ Real.log (2 * p) := Real.log_nonneg (by linarith)
    rw [UU]
    linarith [pow_le_pow_left₀ h17 h16 2]
  have hU0 : 0 ≤ UU p := by rw [UU]; positivity
  have hms : K.C₈ * UU p + 4 ≤ x ^ e := by
    refine le_trans ?_ h1
    have := mul_le_mul_of_nonneg_left hUup (zero_le_one.trans K.C₈_one)
    linarith
  have hUΛ : UU p ≤ x ^ e := by nlinarith [K.C₈_one]
  have hΛ1 : x ^ e ≤ x ^ (1 / 100 : ℝ) := mono he1
  have hΛ0 : 1 ≤ x ^ e := one he0.le
  -- floors
  have hl2 : x ^ (1 / 10 : ℝ) / 2 ≤ ll q := by
    have := Nat.lt_floor_add_one (x ^ (1 / 10 : ℝ))
    have h15 := (le_max_left _ _).trans h9
    rw [ll]; linarith
  have hl3 : (ll q : ℝ) ≤ x ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hJ2 : x ^ (2 / 5 : ℝ) / 2 ≤ JJ q := by
    have := Nat.lt_floor_add_one (x ^ (2 / 5 : ℝ))
    have h15 : (0 : ℝ) ≤ max (j₀ : ℝ) aΩ := le_max_of_le_left (Nat.cast_nonneg _)
    rw [JJ]; linarith
  have hJj : max (j₀ : ℝ) aΩ + 1 ≤ JJ q := by linarith
  have hl1 : (1 : ℝ) ≤ ll q := by linarith [(le_max_left _ _).trans h9]
  have hΛ2 : (x ^ e) ^ 2 ≤ x ^ (1 / 50 : ℝ) := by
    calc (x ^ e) ^ 2 ≤ (x ^ (1 / 100 : ℝ)) ^ 2 := by gcongr
      _ = x ^ (1 / 50 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; norm_num
  have hadd : x ^ (1 / 50 : ℝ) * x ^ (1 / 6 : ℝ) = x ^ (1 / 50 + 1 / 6 : ℝ) := (Real.rpow_add
      hx0 _ _).symm
  have hH : ll q + x ^ e * Ch ≤ (1 + Ch) * x ^ (1 / 10 : ℝ) := by
    have : x ^ e * Ch ≤ x ^ (1 / 10 : ℝ) * Ch := by
      gcongr ?_ * _; exact hΛ1.trans (mono (by norm_num))
    linarith
  have hR6 : 6 * (x ^ e) ^ 2 * (CR * x ^ (1 / 6 : ℝ)) ≤ 6 * CR * x ^ (1 / 50 + 1 / 6 : ℝ) := by
    rw [← hadd]
    calc 6 * (x ^ e) ^ 2 * (CR * x ^ (1 / 6 : ℝ)) ≤ 6 * x ^ (1 / 50 : ℝ) * (CR * x ^ (1 / 6 :
        ℝ)) := by gcongr
      _ = _ := by ring
  have hΛ5 : x ^ e ≤ x ^ (1 / 50 + 1 / 6 : ℝ) := hΛ1.trans (mono (by norm_num))
  have hΛR : x ^ e * (CR * x ^ (1 / 6 : ℝ)) ≤ CR * x ^ (1 / 50 + 1 / 6 : ℝ) := by
    rw [← hadd]
    calc x ^ e * (CR * x ^ (1 / 6 : ℝ)) ≤ x ^ (1 / 50 : ℝ) * (CR * x ^ (1 / 6 : ℝ)) := by
          gcongr ?_ * _; exact hΛ1.trans (mono (by norm_num))
      _ = _ := by ring
  have hE0 : 0 < x ^ (1 / 50 + 1 / 6 : ℝ) := by positivity
  refine ⟨x ^ e, CR * x ^ (1 / 6 : ℝ), ?_⟩
  refine
    { ms := hms
      pow := ?_, c10 := ?_, J1 := ?_, J2 := ?_, R1 := ?_, R2 := ?_, N1 := ?_, N2 := ?_, N3 := ?_
      start := ?_, first := ?_, first' := ?_, l0 := zero_lt_one.trans_le hl1, RT1 := ?_
      e1 := mono (by norm_num), e2 := mono (by norm_num), e3 := mono (by norm_num)
      e4 := by simpa only [Real.rpow_one] using mono (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      q0 := h2, tail := htail.1, tail' := htail.2, c24 := (by linarith only [h12]) }
  · rw [← Real.rpow_mul hx0.le, heC, ← Real.rpow_add hx0]
    exact Real.rpow_lt_rpow_of_exponent_lt h2 (by norm_num)
  · have h15 : x ^ (1 / 100 + 1 / 4 : ℝ) = x ^ (1 / 100 : ℝ) * x ^ (1 / 4 : ℝ) :=
      Real.rpow_add hx0 _ _
    have h16 : 0 < x ^ (1 / 100 : ℝ) * x ^ (1 / 4 : ℝ) := by positivity
    rw [h15] at h3
    have h17 : (5 * K.C₇ + 3) * x ^ e * x ^ (1 / 4 : ℝ) ≤
        (5 * K.C₇ + 3) * x ^ (1 / 100 : ℝ) * x ^ (1 / 4 : ℝ) := by
      have := K.C₇_nonneg
      gcongr
    linarith only [h3, h16, h17]
  · have h15 := one (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h4
    have h16 := mul_le_mul_of_nonneg_left hJ2 hc.le
    have h17 := mul_le_mul_of_nonneg_left h15 (show 0 ≤ K.C₁₂ by linarith only [hB])
    linarith only [h4, h15, h16, h17]
  · have hj₀le : (j₀ : ℝ) ≤ max (j₀ : ℝ) aΩ := le_max_left _ _
    have hale : aΩ ≤ max (j₀ : ℝ) aΩ := le_max_right _ _
    have hj₀0 : (0 : ℝ) ≤ j₀ := Nat.cast_nonneg j₀
    refine ⟨?_, by linarith only [hale, hJj], by linarith only [hj₀le, hJj, hj₀0]⟩
    have : (j₀ : ℝ) ≤ JJ q := by linarith only [hj₀le, hJj]
    exact_mod_cast this
  · exact weighted_height_le (one (by norm_num)) (mono (by norm_num))
      hCh0 (zero_le_one.trans hB) hA hH (sqrt_add_rpow_le h2.le (zero_le_one.trans hB))
  · exact weighted_height_lower (one (by norm_num)) (zero_le_one.trans hB) hCh0 hA
  · have h15 := mul_le_mul_of_nonneg_left hΛ5 hC0
    have h16 := mul_nonneg (show 0 ≤ 4 * K.C₁₂ + 2 * CR by linarith only [hB, hCR0]) hE0.le
    linarith only [h15, h16, h6, hR6]
  · have h15 := mul_le_mul_of_nonneg_left hΛ5 (show 0 ≤ 4 * K.C₁₂ by linarith only [hB])
    have h16 := mul_nonneg hC0 hE0.le
    linarith only [h15, h16, h6, hR6, hΛR]
  · linarith only [hH, h7]
  · exact start_of_power_comparison
      (mul_le_mul_of_nonneg_left (hUΛ.trans hΛ1) K.C₁₇_nonneg) (by positivity) hc2 h8 hl2
  · exact first_of_power_comparison K.C₁₆_nonneg hc2 hl1 h13 ((le_max_right _ _).trans h9) hl2
  · exact first'_of_power_comparison hc2 hη h10 hl3
  · rw [Real.rpow_one] at h11
    have h15 : 0 < x ^ (1 / 3 : ℝ) := by positivity
    have h16 := one (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have h17 := mul_le_mul_of_nonneg_left h16 (abs_nonneg K.RT)
    linarith only [h11, h15, h17, le_abs_self K.RT]

/-- **All exponent comparisons of Proposition 21.5 hold for large `p`.** -/
lemma exists_num (K : Consts) {cΩ aΩ Y A : ℝ} (j₀ : ℕ) (hc : 0 < cΩ) (hY : 0 ≤ Y) (hA : 0 ≤ A) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ q : ℕ, q = ⌊(p : ℝ) ^ (K.θ / 2)⌋₊ →
      ∃ Λ R : ℝ, Num K cΩ aΩ Y A j₀ p q Λ R := by
  have hC9 := K.one_le_C₉
  have hθ := K.θ_pos
  set e : ℝ := 1 / (100 * K.C₉) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 100 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have heC : e * K.C₉ = 1 / 100 := by rw [he]; field_simp
  set Ch := 3 * K.C₀ + Y + 3 * K.C₁₂ + 1 with hCh
  set CR := A * (2 + Ch + K.C₁₂ + √(3 + 2 * K.C₁₂)) + 2 * K.C₁₂ with hCR
  -- the comparisons in the real variable `x = q`
  have hev : ∀ᶠ x : ℝ in atTop, ∀ p : ℕ, ∀ q : ℕ, (q : ℝ) = x → (p : ℝ) ^ (K.θ / 2)
      < x + 1 → x ≤ p →
      ∃ Λ R : ℝ, Num K cΩ aΩ Y A j₀ p q Λ R := by
    have hUt : Tendsto (fun x : ℝ => (Real.log x) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop
    filter_upwards [ev_log (zero_le_one.trans K.C₈_one) hθ he0, eventually_gt_atTop 1,
      ev_pow (5 * K.C₇ + 4) (show (1 / 100 + 1 / 4 : ℝ) < 1 / 3 by norm_num),
      ev_pow (40 * (1 + K.C₁₂) / cΩ) (show (1 / 3 : ℝ) < 2 / 5 by norm_num),
      ev_const (2 * (max (j₀ : ℝ) aΩ + 1)) (show (0 : ℝ) < 2 / 5 by norm_num),
      ev_pow (6 * CR + K.C₀ + 4 * K.C₁₂ + 2 * CR) (show (1 / 50 + 1 / 6 : ℝ) < 1 / 5 by norm_num),
      ev_pow (2 * (1 + Ch)) (show (1 / 10 : ℝ) < 1 / 5 by norm_num),
      ev_pow (2 * K.C₁₇ / K.c₂ + 1) (show (1 / 100 : ℝ) < 1 / 10 by norm_num),
      ev_const (max 2 (8 * K.C₁₆ / K.c₂)) (show (0 : ℝ) < 1 / 10 by norm_num),
      ev_pow (K.c₂ / K.η) (show (1 / 10 : ℝ) < 1 / 5 by norm_num),
      ev_pow (|K.RT| + 2) (show (1 / 3 : ℝ) < 1 by norm_num),
      ev_const (K.C₂₄ + 1) (show (0 : ℝ) < 1 / 4 by norm_num),
      K.ε_lim.eventually (eventually_le_nhds (show (0 : ℝ) < K.c₂ / 4 by linarith [K.c₂_pos])),
      hUt.eventually_ge_atTop (2 * ((π + 1 / 4) / Real.log (1 + 1 / K.C₁) + 1) + 2)] with
      x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 p q hq hpx hxp
    subst hq
    exact num_of_power_bounds K hc hY hA he0 he1 heC hpx hxp h1 h2 h3 h4 h5
      h6 h7 h8 h9 h10 h11 h12 h13 h14
  -- from `p` to `q`
  have ht : Tendsto (fun p : ℕ => ((⌊(p : ℝ) ^ (K.θ / 2)⌋₊ : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop))
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 ((ht.eventually hev).and (eventually_ge_atTop 1))
  refine ⟨p₀, fun p hp q hq => ?_⟩
  obtain ⟨h, hp1⟩ := hp₀ p hp
  have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  refine h p q (by rw [hq]) (Nat.lt_floor_add_one _) ?_
  refine (Nat.floor_le (by positivity)).trans ?_
  calc (p : ℝ) ^ (K.θ / 2) ≤ (p : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1' (by linarith [K.θ_lt])
    _ = p := Real.rpow_one _

/-! ### Proposition 21.5: the ray of the sibling -/

/-- The parameter `c d` of depth `nd` on the ray has the coordinate `T = q + τ`, with `|T| > RT`. -/
def At (RT : ℝ) (q : ℕ) (chart : ℂ → ℂ) (c : ℝ → ℂ) (d : ℝ) (τ : ℂ) : Prop :=
  RT < ‖(q : ℂ) + τ‖ ∧ c d = chart (q + τ)

/-- The depths `d ≥ q - 4` at which `T` is defined with `|T - q| ≤ r`. -/
def Near (RT : ℝ) (q : ℕ) (chart : ℂ → ℂ) (c : ℝ → ℂ) (r : ℝ) : Set ℝ :=
  {d | (q : ℝ) - 4 ≤ d ∧ ∃ τ, At RT q chart c d τ ∧ ‖τ‖ ≤ r}

/-- The ray of the sibling `S` at the angle `γ`, and the results used in the proof of Proposition
21.5, each at the
parameters and for the depths at which it is used there. `chart` is `T ↦ ψ_H(e^{2πi/T})`, `ψS` is
`ψ_S`, `c d` is the
point of depth `nd` on the ray and `land` its landing point. `pos i d` is the position of
`z_{(iq+J)n}` in the chart
at the turn `J`, at the parameter `c d`, and `AJ d` is the incoming coordinate `A_J` there, so
`β_i = AJ d (pos i d)`, defined when `|pos i d| < 1/50`; `b d` is `b_l(ζ_l(s))` for `d = q + s`.
All fields are NEW
([Jas26b], numbers below) or elementary.
PROVED where used (`Sib21.ray_items`); the labels give the origin. -/
structure Ray (K : Consts) (p q : ℕ) (f : ℂ → ℂ) (n : ℕ) (Ψ φ : ℂ → ℂ) (Ω : ℤ → ℝ → Set ℂ) (cΩ : ℝ)
    (chart ψS : ℂ → ℂ) (c : ℝ → ℂ) (land : ℂ) (pos : ℕ → ℝ → ℂ) (AJ : ℝ → ℂ → ℂ) (b : ℝ → ℂ)
        : Prop where
  /-- Section 14.1 -/
  q_def : q = ⌊(p : ℝ) ^ (K.θ / 2)⌋₊
  /-- Lemma 2.3(a) -/
  chart_inj : InjOn chart {T | K.RT < ‖T‖}
  /-- `ψ_H` is holomorphic (Theorem 2.1) -/
  chart_diff : DifferentiableOn ℂ chart {T | K.RT < ‖T‖}
  /-- a parameter ray is a continuous curve -/
  c_cont : ContinuousOn c (Ici ((q : ℝ) - 4))
  /-- Lemma 2.3(c), as the ray lies outside `M` -/
  im_tau : ∀ d, (q : ℝ) - 4 ≤ d → ∀ τ, At K.RT q chart c d τ → 0 ≤ τ.im ∧ τ.im ≤ K.C₀
  /-- Lemma 17.14 -/
  start : ∃ τ, At K.RT q chart c ((q : ℝ) - 4) τ ∧ ‖τ‖ ≤ K.C₁₇ * UU p
  /-- Proposition 16.9(a) with `j = l`, `β = 0`, and (20.1) with `m = 0`: `b_l(u_{q-l}) = τ +
  O(1/l)` -/
  passage : ∀ d, (q : ℝ) - 4 ≤ d → d ≤ 2 * q → ∀ τ, At K.RT q chart c d τ → ‖τ‖ ≤ K.c₂ * ll q →
    ‖b d - τ‖ ≤ K.C₁₆ / ll q
  /-- Lemma 20.5, (20.7) -/
  lem205 : ∀ ρ, (q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ → ρ ≤ (q : ℝ) ^ (1 / 4 : ℝ) → ∀ d, (q : ℝ)
      - 4 ≤ d → d ≤ 2 * q - ρ →
    ∀ τ, At K.RT q chart c d τ → ‖τ‖ ≤ K.η * ρ → ‖b d‖ ≤ K.ε q * ll q
  /-- Lemma 20.6, for the depths `d = (m+1)q + s`, `-ρ' ≤ s ≤ s₁` -/
  lem206 : ∀ m : ℕ, 1 ≤ m → ∀ ρ' ρ, (q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ' → ρ' ≤ ρ → ρ ≤ (q : ℝ)
      ^ (1 / 4 : ℝ) →
    ∀ d₁, (m + 1) * q - ρ' ≤ d₁ → d₁ ≤ (m + 2) * q - ρ →
    (∀ d ∈ Icc ((m + 1) * q - ρ') d₁, ∃ τ, At K.RT q chart c d τ ∧ ‖τ‖ ≤ K.η * ρ) →
    ∀ d ∈ Icc ((m + 1) * q - ρ') d₁, ∀ τ, At K.RT q chart c d τ →
      ‖pos m d‖ < 1 / 50 ∧ ‖AJ d (pos m d) - τ‖ ≤ K.C₇ * ρ' ∧ |(AJ d (pos m d) - τ).im| ≤ ll q
  /-- Lemma 20.2, on an interval of the ray -/
  lem202 : ∀ m : ℕ, 1 ≤ m → ∀ s t, s ≤ t → Icc s t ⊆ Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)) →
    (∀ d ∈ Icc s t, ∀ i ≤ m, ‖pos i d‖ < 1 / 50 ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ)) →
    ∃ x : ℕ → ℝ → ℂ, ∀ i, 1 ≤ i → i ≤ m → ContinuousOn (x i) (Icc s t) ∧ ∀ d ∈ Icc s t,
      (f^[n])^[JJ q] (Ψ (x i d)) ∈ Ω (JJ q) (cΩ * JJ q) ∧ ∀ τ, At K.RT q chart c d τ →
        ‖x i d - τ + AJ d (pos (i - 1) d)‖ ≤ K.C₁₂ ∧ ‖Phi f^[n] Ψ φ (JJ q) (x i d)
            - AJ d (pos i d)‖ ≤ K.C₁₂
  /-- `z_{(iq+J)n}`, `u_J` and `e_J ≠ 0` depend continuously on `c` -/
  pos_cont : ∀ i, ContinuousOn (pos i) (Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)))
  /-- `β_0 = 0`: `z_{Jn} = u_J` is the origin of the chart -/
  pos_zero : ∀ d, pos 0 d = 0
  /-- `A_J(u_J) = 0` -/
  AJ_zero : ∀ d, AJ d 0 = 0
  /-- `A_J = ∫ω` depends continuously on the parameter and the point (Section 16.5) -/
  AJ_cont : ContinuousOn (Function.uncurry AJ)
    (Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)) ×ˢ ball 0 (1 / 50))
  /-- Lemma 16.7(b), the lower Lipschitz bound, at the origin of the chart -/
  AJ_lower : ∀ d ∈ Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)), ∀ x ∈ ball (0 : ℂ) (1 / 50),
    π * JJ q * ‖x‖ ≤ ‖AJ d x‖
  /-- Proposition 17.11(b),(c) for `S`: the point of depth `nqd'`, `d' ≥ C₈U` -/
  tail : ∀ d, K.C₈ * UU p * q ≤ d → ∃ w : ℂ, ‖w‖ ≤ (π + 1 / 4) / ⌊d / q / 2⌋₊ ∧ c d = ψS (exp w)
  /-- Lemma 2.4, (2.5) -/
  lem24 : ∀ ν : ℂ, ‖ν‖ < 1 + 1 / K.C₁ → ∃ T, K.RT < ‖T‖ ∧ ψS ν = chart T ∧ ‖T - q‖ ≤ K.C₂₄
  /-- Lemma 2.4: the root of `S` is at `T = q` -/
  land_eq : land = chart q

section chart
variable {RT : ℝ} {q : ℕ} {chart : ℂ → ℂ} {c : ℝ → ℂ}

lemma isOpen_far : IsOpen {T : ℂ | RT < ‖T‖} := isOpen_lt continuous_const continuous_norm

lemma open_image {g : ℂ → ℂ} {U V : Set ℂ} (hd : DifferentiableOn ℂ g U) (hi : InjOn g U)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsOpen (g '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV v hv
  rcases ((hd.mono (hb.trans hVU)).analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball v ε).isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    have h1 : v + (ε / 2 : ℝ) ∈ ball v ε := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)];
          linarith
    have h2 := hi (hVU (hb h1)) (hVU hv) ((hw _ h1).trans (hw _ (mem_ball_self hε)).symm)
    have h3 : ((ε / 2 : ℝ) : ℂ) = 0 := by simpa using h2
    have : ε / 2 = 0 := by exact_mod_cast h3
    linarith
  · exact mem_of_superset ((h _ Subset.rfl isOpen_ball).mem_nhds (mem_image_of_mem g
      (mem_ball_self hε)))
      (image_mono hb)

lemma At.uniq (hi : InjOn chart {T | RT < ‖T‖}) {d : ℝ} {τ τ' : ℂ} (h : At RT q chart c d τ)
    (h' : At RT q chart c d τ') : τ = τ' := add_left_cancel (hi h.1 h'.1 (h.2.symm.trans h'.2))

lemma Near.mono {r r' : ℝ} (h : r ≤ r') : Near RT q chart c r ⊆ Near RT q chart c r' :=
  fun _ ⟨h1, τ, h2, h3⟩ => ⟨h1, τ, h2, h3.trans h⟩

lemma far_of_le {r : ℝ} (hr : RT + r < q) {τ : ℂ} (hτ : ‖τ‖ ≤ r) : RT < ‖(q : ℂ) + τ‖ := by
  have h1 : ‖(q : ℂ)‖ ≤ ‖(q : ℂ) + τ‖ + ‖τ‖ := by
    have := norm_sub_le ((q : ℂ) + τ) τ; rwa [add_sub_cancel_right] at this
  rw [Complex.norm_natCast] at h1
  linarith

/-- the depths with `|T - q| ≤ r` in a closed interval form a closed set -/
lemma Near.isClosed (hd : DifferentiableOn ℂ chart {T | RT < ‖T‖}) (hc : ContinuousOn c (Ici ((q :
    ℝ) - 4)))
    {r : ℝ} (hr : RT + r < q) {a b : ℝ} (ha : (q : ℝ) - 4 ≤ a) : IsClosed (Near RT q chart c r ∩
        Icc a b) := by
  have hsub : closedBall (q : ℂ) r ⊆ {T | RT < ‖T‖} := fun T hT => by
    have := far_of_le (τ := T - q) hr (by rwa [mem_closedBall_iff_norm] at hT)
    simpa using this
  have h1 : IsClosed (chart '' closedBall (q : ℂ) r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hd.continuousOn.mono hsub)).isClosed
  have h2 := (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2
      ha))).preimage_isClosed_of_isClosed
    (isClosed_Icc (a := a) (b := b)) h1
  convert h2 using 1
  ext d
  constructor
  · rintro ⟨⟨-, τ, h3, h4⟩, h5⟩
    exact ⟨h5, q + τ, by simpa [mem_closedBall_iff_norm] using h4, h3.2.symm⟩
  · rintro ⟨h5, T, hT, h6⟩
    refine ⟨⟨ha.trans h5.1, T - q, ⟨?_, ?_⟩, by rwa [mem_closedBall_iff_norm] at hT⟩, h5⟩
    · simpa using hsub hT
    · simpa using h6.symm

/-- if `|T - q| < r` at `d`, then also at the depths near `d` -/
lemma Near.nhds (hi : InjOn chart {T | RT < ‖T‖}) (hd : DifferentiableOn ℂ chart {T | RT < ‖T‖})
    (hc : ContinuousOn c (Ici ((q : ℝ) - 4))) {d : ℝ} (hdq : (q : ℝ) - 4 ≤ d) {τ : ℂ}
    (h : At RT q chart c d τ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d' in 𝓝[Ici ((q : ℝ) - 4)] d, ∃ τ', At RT q chart c d' τ' ∧ ‖τ' - τ‖ < ε := by
  have hO : IsOpen (chart '' (ball ((q : ℂ) + τ) ε ∩ {T | RT < ‖T‖})) :=
    open_image hd hi (isOpen_ball.inter isOpen_far) inter_subset_right
  have h1 : c d ∈ chart '' (ball ((q : ℂ) + τ) ε ∩ {T | RT < ‖T‖}) :=
    ⟨q + τ, ⟨mem_ball_self hε, h.1⟩, h.2.symm⟩
  filter_upwards [(hc d hdq).eventually (hO.mem_nhds h1)] with d' ⟨T, ⟨hT, hT'⟩, hT''⟩
  refine ⟨T - q, ⟨by simpa using hT', by simpa using hT''.symm⟩, ?_⟩
  rw [mem_ball_iff_norm] at hT
  rwa [sub_sub]

/-- `τ = T - q` as a continuous function of the depth -/
lemma exists_tau (hi : InjOn chart {T | RT < ‖T‖}) (hd : DifferentiableOn ℂ chart {T | RT < ‖T‖})
    (hc : ContinuousOn c (Ici ((q : ℝ) - 4))) (r : ℝ) :
    ∃ τ : ℝ → ℂ, (∀ d ∈ Near RT q chart c r, At RT q chart c d (τ d) ∧ ‖τ d‖ ≤ r) ∧
      ContinuousOn τ (Near RT q chart c r) := by
  classical
  choose! τ hτ using fun (d : ℝ) (h : d ∈ Near RT q chart c r) => h.2
  refine ⟨τ, hτ, fun d hdN => ?_⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 := (Near.nhds hi hd hc hdN.1 (hτ d hdN).1 hε).filter_mono
    (nhdsWithin_mono d fun d' (h : d' ∈ Near RT q chart c r) => h.1)
  filter_upwards [h1, self_mem_nhdsWithin] with d' ⟨τ', h2, h3⟩ hd'
  rw [(hτ d' hd').1.uniq hi h2, dist_eq_norm]; exact h3

end chart

namespace Ray
variable {K : Consts} {p q : ℕ} {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ}
  {cΩ aΩ CΩ Y A : ℝ} {j₀ : ℕ} {chart ψS : ℂ → ℂ} {c : ℝ → ℂ} {land : ℂ} {pos : ℕ → ℝ → ℂ}
      {AJ : ℝ → ℂ → ℂ}
  {b : ℝ → ℂ} {Λ R : ℝ}

/-- The first block: `|τ| < c₂ l` for the depths `q - 4 ≤ d ≤ 2q - ρ₁`, and `|τ| ≤ η ρ₁/2` there. -/
lemma first_block (W : Ray K p q f n Ψ φ Ω cΩ chart ψS c land pos AJ b) (N : Num K cΩ aΩ Y A j₀ p
    q Λ R) :
    ∀ d ∈ Icc ((q : ℝ) - 4) (2 * q - (q : ℝ) ^ (1 / 5 : ℝ)),
      ∃ τ, At K.RT q chart c d τ ∧ ‖τ‖ ≤ K.η * (q : ℝ) ^ (1 / 5 : ℝ) / 2 := by
  have hc2l : 0 < K.c₂ * ll q := mul_pos K.c₂_pos N.l0
  have h15 : (0 : ℝ) < (q : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos (by linarith [N.q0]) _
  have hle : K.c₂ * ll q ≤ (q : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 := N.first'; have h2 := N.e1; have h3 := N.e3
    nlinarith [K.η_le]
  have hRT : K.RT + K.c₂ * ll q < q := by linarith [N.RT1]
  have hest : ∀ d ∈ Icc ((q : ℝ) - 4) (2 * q - (q : ℝ) ^ (1 / 5 : ℝ)), ∀ τ, At K.RT q chart c d τ →
      ‖τ‖ ≤ K.c₂ * ll q → ‖τ‖ ≤ K.c₂ * ll q / 2 := by
    intro d hd τ hτ hτl
    have h1 := W.passage d hd.1 (by linarith [hd.2]) τ hτ hτl
    have h2 := W.lem205 _ N.e2 N.e3 d hd.1 hd.2 τ hτ (hτl.trans N.first')
    have h3 : ‖τ‖ ≤ ‖b d‖ + ‖b d - τ‖ := by
      have := norm_sub_le (b d) (b d - τ); rwa [sub_sub_cancel] at this
    linarith [N.first]
  have hall : Icc ((q : ℝ) - 4) (2 * q - (q : ℝ) ^ (1 / 5 : ℝ)) ⊆ Near K.RT q chart c (K.c₂ * ll
      q) := by
    refine bootstrap (Near.isClosed W.chart_diff W.c_cont hRT le_rfl) ?_ fun t ht htZ => ?_
    · obtain ⟨τ, h1, h2⟩ := W.start
      exact ⟨le_rfl, τ, h1, h2.trans N.start.le⟩
    · obtain ⟨-, τ, h1, h2⟩ := htZ (right_mem_Icc.2 ht.1)
      have h3 := hest t ht τ h1 h2
      have h4 := (Near.nhds W.chart_inj W.chart_diff W.c_cont ht.1 h1
        (show 0 < K.c₂ * ll q / 2 by positivity)).filter_mono
        (nhdsWithin_mono t (Icc_subset_Ici_self : Icc ((q : ℝ) - 4) (2 * (q : ℝ) - (q : ℝ)
            ^ (1 / 5 : ℝ)) ⊆ _))
      filter_upwards [h4, self_mem_nhdsWithin] with d' ⟨τ', h5, h6⟩ hd'
      refine ⟨hd'.1, τ', h5, ?_⟩
      have := norm_add_le (τ' - τ) τ
      rw [sub_add_cancel] at this
      linarith
  intro d hd
  obtain ⟨-, τ, h1, h2⟩ := hall hd
  exact ⟨τ, h1, (hest d hd τ h1 h2).trans (by linarith [N.first'])⟩
/-- The variation of `τ` and of the `β_i` on an initial interval `[a,t]` of the block `m`, from
Lemma 20.2 and
Proposition 21.3. -/
lemma block_var (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (hA : 0 ≤ A) (hinv : InvLemma f n Ψ φ Ω cΩ A j₀)
    (hcΩ : 0 < cΩ) (W : Ray K p q f n Ψ φ Ω cΩ chart ψS c land pos AJ b)
    (N : Num K cΩ aΩ Y A j₀ p q Λ R) {m : ℕ} (hm : 1 ≤ m) (hmΛ : (m : ℝ) + 1 ≤ Λ) {ρ : ℝ}
    (hρ : (q : ℝ) ^ (1 / 5 : ℝ) ≤ ρ) {a t : ℝ} (hat : a ≤ t) {τ : ℝ → ℂ}
    (hsub3 : Icc a t ⊆ Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)))
    (hτs : ∀ d ∈ Icc a t, At K.RT q chart c d (τ d)) (hτc : ContinuousOn τ (Icc a t))
    (hβall : ∀ d ∈ Icc a t, ∀ i ≤ m, ‖pos i d‖ < 1 / 50 ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ))
    (h206 : ∀ d ∈ Icc a t, ‖AJ d (pos m d) - τ d‖ ≤ K.C₇ * ρ ∧ |(AJ d (pos m d) - τ d).im| ≤ ll q) :
    ∀ u ∈ Icc a t, ‖τ u - τ a‖ ≤ (2 * K.C₇ + 1) * ρ / (m + 1) ∧
      ∀ i ≤ m, ‖AJ u (pos i u) - AJ a (pos i a)‖ ≤ (4 * K.C₇ + 2) * ρ := by
  obtain ⟨x, hx⟩ := W.lem202 m hm a t hat hsub3 hβall
  have hJ0 : 0 < cΩ * JJ q := mul_pos hcΩ N.J2.2.2
  have hβc : ∀ i ≤ m, ContinuousOn (fun d => AJ d (pos i d)) (Icc a t) := fun i hi =>
    W.AJ_cont.comp (continuousOn_id.prodMk ((W.pos_cont i).mono hsub3)) fun d hd =>
      ⟨hsub3 hd, by simpa using (hβall d hd i hi).1⟩
  have hxc := fun i (hi : 1 ≤ i) (hi' : i ≤ m) => (hx i hi hi').1
  have hgood := fun i (hi : 1 ≤ i) (hi' : i ≤ m) d (hd : d ∈ Icc a t) => ((hx i hi hi').2 d hd).1
  have hyc := fun i (hi : 1 ≤ i) (hi' : i ≤ m) => T.Phi_cont hJ0 N.J2.2.1 (hxc i hi hi')
      (hgood i hi hi')
  have h1 := fun i (hi : 1 ≤ i) (hi' : i ≤ m) d (hd : d ∈ Icc a t) =>
    (((hx i hi hi').2 d hd).2 (τ d) (hτs d hd)).1
  have h2 := fun i (hi : 1 ≤ i) (hi' : i ≤ m) d (hd : d ∈ Icc a t) =>
    (((hx i hi hi').2 d hd).2 (τ d) (hτs d hd)).2
  have hΩD := (T.Ω_open (JJ q) _ (by simpa using N.J2.2.1) hJ0 (by push_cast; linarith only
      [hJ0])).2
  refine block_estimate (β := fun i d => AJ d (pos i d)) (x := x) (y := fun i d => Phi f^[n]
      Ψ φ (JJ q) (x i d))
    (r := (q : ℝ) ^ (1 / 3 : ℝ)) (R := R) (l := ll q) (ρ := ρ) (Y := Y) (B := K.C₁₂) (C₀ := K.C₀)
        (Λ := Λ)
    hm K.C₁₂_one K.C₀_nonneg T.one_le
    N.l0.le hat hmΛ rfl N.R2 (N.N1.trans hρ) (N.N2.trans hρ) (N.N3.trans hρ) hτc hβc hyc h1 h2
    (fun d hd => W.im_tau d (hsub3 hd).1 _ (hτs d hd))
    h206 (fun i hi d hd => (hβall d hd i hi).2) ?_ ?_
  · intro i hi hi' d hd
    have h3 := hΩD (hgood i hi hi' d hd)
    by_cases h4 : (x i d).im < -Y
    · right
      have h5 := (T.lower _ h4).2
      rw [T.hornG_eq h3] at h5
      exact (abs_im_le_norm _).trans h5
    · left
      exact abs_le.2 ⟨not_lt.1 h4, (T.horn.im_lt ⟨_, h3⟩).le⟩
  · intro hyb
    have h0 : ∀ d ∈ Icc a t, (fun (i : ℕ) (d : ℝ) => AJ d (pos i d)) 0 d = 0 := fun d _ => by
      simp only [W.pos_zero, W.AJ_zero]
    have key := prop_21_3 (β := fun i d => AJ d (pos i d)) (x := x) (τ := τ) (B := K.C₁₂) (R := R)
        (j := JJ q)
      T hA hinv N.J2.1 N.J2.2.1 hJ0 hm K.C₁₂_one hat hτc hβc hxc hgood h0 h1 h2
    refine key ?_ N.R2 ?_
    · intro i _ hi' d hd
      have := (hβall d hd i hi').2
      exact (add_le_add this le_rfl).trans N.J1
    · intro i hi hi'
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_)
        (Real.sqrt_le_sqrt (add_le_add le_rfl (hyb i hi hi').2))) hA) N.R1
      refine csSup_le ((nonempty_Icc.2 hat).image _) ?_
      rintro _ ⟨d, hd, rfl⟩
      exact (hyb i hi hi').1 d hd
/-- The estimates at the end of an initial interval `[a,t]` of the block `m`, on which `|τ| ≤ η
ρ_{m+1}` and
`|β_i| ≤ q^{1/3}` for `i < m`: all bounds improve. `ρ = ρ_m`, `ρ' = ρ_{m+1}`. -/
lemma block_improve (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (hA : 0 ≤ A) (hinv : InvLemma f n Ψ φ Ω cΩ
    A j₀)
    (hcΩ : 0 < cΩ) (W : Ray K p q f n Ψ φ Ω cΩ chart ψS c land pos AJ b)
    (N : Num K cΩ aΩ Y A j₀ p q Λ R) {m : ℕ} (hm : 1 ≤ m) (hmΛ : (m : ℝ) + 1 ≤ Λ) {ρ ρ' : ℝ}
    (hρ : (q : ℝ) ^ (1 / 5 : ℝ) ≤ ρ) (hρ' : ρ' = ρ * (1 + K.C₉ / (m + 1))) (hρ'' : ρ' ≤ (q : ℝ)
        ^ (1 / 4 : ℝ))
    {t : ℝ} (hat : (m + 1) * (q : ℝ) - ρ ≤ t) (htb : t ≤ (m + 2) * (q : ℝ) - ρ')
    (hτa : ∃ τ, At K.RT q chart c ((m + 1) * q - ρ) τ ∧ ‖τ‖ ≤ K.η * ρ / 2)
    (hβa : ∀ i < m, ‖AJ ((m + 1) * q - ρ) (pos i ((m + 1) * q - ρ))‖ ≤ (5 * K.C₇ + 3) * m * ρ)
    (hτ : Icc ((m + 1) * (q : ℝ) - ρ) t ⊆ Near K.RT q chart c (K.η * ρ'))
    (hβ : ∀ d ∈ Icc ((m + 1) * (q : ℝ) - ρ) t, ∀ i < m, ‖pos i d‖ < 1 / 50 ∧
      ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ)) :
    (∃ τ, At K.RT q chart c t τ ∧ ‖τ‖ ≤ K.η * ρ' / 2) ∧
      ∀ i ≤ m, ‖pos i t‖ < 1 / 50 ∧ ‖AJ t (pos i t)‖ ≤ (5 * K.C₇ + 3) * (m + 1) * ρ' := by
  set a := (m + 1) * (q : ℝ) - ρ with ha
  have hq0 : (0 : ℝ) < q := by linarith [N.q0]
  have hC7 := K.C₇_nonneg
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hC9 := K.one_le_C₉
  have h15 : (0 : ℝ) < (q : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hρ0 : 0 < ρ := h15.trans_le hρ
  have hfrac : 0 ≤ K.C₉ / ((m : ℝ) + 1) := by positivity
  have hρρ' : ρ ≤ ρ' := by rw [hρ']; exact le_mul_of_one_le_right hρ0.le (by linarith only [hfrac])
  have hρ'0 : 0 < ρ' := hρ0.trans_le hρρ'
  have hη1 : K.η * ρ' ≤ ρ' := mul_le_of_le_one_left hρ'0.le K.η_le
  have hηρ : K.η * ρ' ≤ (q : ℝ) ^ (1 / 3 : ℝ) := hη1.trans (hρ''.trans N.e1)
  have hC7ρ : K.C₇ * ρ ≤ K.C₇ * ρ' := mul_le_mul_of_nonneg_left hρρ' hC7
  have hC10 : (K.C₇ + 1) * ρ' ≤ (5 * K.C₇ + 3) * (m + 1) * ρ' := by
    refine mul_le_mul_of_nonneg_right ?_ hρ'0.le
    have : (5 * K.C₇ + 3) * 1 ≤ (5 * K.C₇ + 3) * ((m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm0]) (by linarith only [hC7])
    linarith only [this, hC7]
  have hsub3 := hτ.trans (Near.mono hηρ)
  have hΛρ : (5 * K.C₇ + 3) * (m + 1) * ρ' < (q : ℝ) ^ (1 / 3 : ℝ) := by
    refine lt_of_le_of_lt ?_ N.c10
    have : 0 ≤ Λ := by linarith
    gcongr
  obtain ⟨τ, hτs, hτc⟩ := exists_tau W.chart_inj W.chart_diff W.c_cont (r := (q : ℝ) ^ (1 / 3 : ℝ))
  have hτn : ∀ d ∈ Icc a t, ‖τ d‖ ≤ K.η * ρ' := fun d hd => by
    obtain ⟨-, τ', h1, h2⟩ := hτ hd
    rwa [(hτs d (hsub3 hd)).1.uniq W.chart_inj h1]
  -- Lemma 20.6
  have h206 := fun d (hd : d ∈ Icc a t) => W.lem206 m hm ρ ρ' (N.e2.trans hρ) hρρ' hρ'' t hat htb
    (fun d hd => (hτ hd).2) d hd (τ d) (hτs d (hsub3 hd)).1
  have hβall : ∀ d ∈ Icc a t, ∀ i ≤ m, ‖pos i d‖ < 1 / 50 ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ)
      ^ (1 / 3 : ℝ) := by
    intro d hd i hi
    rcases hi.lt_or_eq with h | rfl
    · exact hβ d hd i h
    · refine ⟨(h206 d hd).1, ?_⟩
      have h1 := norm_add_le (AJ d (pos i d) - τ d) (τ d)
      rw [sub_add_cancel] at h1
      have h2 := (h206 d hd).2.1
      have h3 := hτn d hd
      linarith only [h1, h2, h3, hη1, hC7ρ, hC10, hΛρ]
  have hest := W.block_var T hA hinv hcΩ N hm hmΛ hρ hat hsub3 (fun d hd => (hτs d (hsub3 hd)).1)
    (hτc.mono hsub3) hβall (fun d hd => (h206 d hd).2)
  have htm : t ∈ Icc a t := right_mem_Icc.2 hat
  have ham : a ∈ Icc a t := left_mem_Icc.2 hat
  obtain ⟨h3, h4⟩ := hest t htm
  have hm1 : (0 : ℝ) < m + 1 := by linarith
  refine ⟨⟨τ t, (hτs t (hsub3 htm)).1, ?_⟩, fun i hi => ⟨(hβall t htm i hi).1, ?_⟩⟩
  · obtain ⟨τ₀, h5, h6⟩ := hτa
    rw [← (hτs a (hsub3 ham)).1.uniq W.chart_inj h5] at h6
    have h7 := norm_add_le (τ t - τ a) (τ a)
    rw [sub_add_cancel] at h7
    have h8 : K.η * ρ' / 2 = K.η * ρ / 2 + (2 * K.C₇ + 2) * ρ / (m + 1) := by
      rw [hρ', Consts.C₉]
      have := K.η_pos.ne'
      field_simp
    have h9 : (2 * K.C₇ + 1) * ρ / (m + 1) ≤ (2 * K.C₇ + 2) * ρ / (m + 1) := by gcongr; linarith
    linarith only [h3, h6, h7, h8, h9]
  · rcases hi.lt_or_eq with h | rfl
    · have h5 := hβa i h
      have h6 := h4 i hi
      have h7 := norm_add_le (AJ t (pos i t) - AJ a (pos i a)) (AJ a (pos i a))
      rw [sub_add_cancel] at h7
      have h8 : (5 * K.C₇ + 3) * (m + 1) * ρ ≤ (5 * K.C₇ + 3) * (m + 1) * ρ' := by gcongr
      have h9 : 0 ≤ K.C₇ * ρ := mul_nonneg hC7 hρ0.le
      linarith only [h5, h6, h7, h8, h9, hρ0]
    · have h5 := norm_add_le (AJ t (pos i t) - τ t) (τ t)
      rw [sub_add_cancel] at h5
      have h6 := (h206 t htm).2.1
      have h7 := hτn t htm
      linarith only [h5, h6, h7, hη1, hC7ρ, hC10]
/-- One block `(m+1)q - ρ_m ≤ d ≤ (m+2)q - ρ_{m+1}`, `1 ≤ m ≤ m_*`: the bounds at its left end
give the bounds on the
whole block, by the continuity test. -/
lemma block (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (hA : 0 ≤ A) (hinv : InvLemma f n Ψ φ Ω cΩ A j₀)
    (hcΩ : 0 < cΩ) (hcΩ' : cΩ ≤ 1 / 4) (W : Ray K p q f n Ψ φ Ω cΩ chart ψS c land pos AJ b)
    (N : Num K cΩ aΩ Y A j₀ p q Λ R) {m : ℕ} (hm : 1 ≤ m) (hmΛ : (m : ℝ) + 1 ≤ Λ) {ρ ρ' : ℝ}
    (hρ : (q : ℝ) ^ (1 / 5 : ℝ) ≤ ρ) (hρ' : ρ' = ρ * (1 + K.C₉ / (m + 1))) (hρ'' : ρ' ≤ (q : ℝ)
        ^ (1 / 4 : ℝ))
    (hτa : ∃ τ, At K.RT q chart c ((m + 1) * q - ρ) τ ∧ ‖τ‖ ≤ K.η * ρ / 2)
    (hβa : ∀ i < m, ‖pos i ((m + 1) * q - ρ)‖ < 1 / 50 ∧
      ‖AJ ((m + 1) * q - ρ) (pos i ((m + 1) * q - ρ))‖ ≤ (5 * K.C₇ + 3) * m * ρ) :
    ∀ t ∈ Icc ((m + 1) * (q : ℝ) - ρ) ((m + 2) * (q : ℝ) - ρ'),
      (∃ τ, At K.RT q chart c t τ ∧ ‖τ‖ ≤ K.η * ρ' / 2) ∧
      ∀ i ≤ m, ‖pos i t‖ < 1 / 50 ∧ ‖AJ t (pos i t)‖ ≤ (5 * K.C₇ + 3) * (m + 1) * ρ' := by
  set a := (m + 1) * (q : ℝ) - ρ with ha
  set e := (m + 2) * (q : ℝ) - ρ' with he
  have hq0 : (0 : ℝ) < q := by linarith [N.q0]
  have hC7 := K.C₇_nonneg
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hC9 := K.one_le_C₉
  have h15 : (0 : ℝ) < (q : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hρ0 : 0 < ρ := h15.trans_le hρ
  have hfrac : 0 ≤ K.C₉ / ((m : ℝ) + 1) := by positivity
  have hρρ' : ρ ≤ ρ' := by rw [hρ']; nlinarith
  have hρ'0 : 0 < ρ' := hρ0.trans_le hρρ'
  have hηρ0 : 0 < K.η * ρ' := mul_pos K.η_pos hρ'0
  have hηρ : K.η * ρ' ≤ (q : ℝ) ^ (1 / 3 : ℝ) := by nlinarith [K.η_le, N.e1]
  have haq : (q : ℝ) - 4 ≤ a := by have := N.e4; rw [ha]; nlinarith
  have hΛρ : (5 * K.C₇ + 3) * (m + 1) * ρ' < (q : ℝ) ^ (1 / 3 : ℝ) := by
    refine lt_of_le_of_lt ?_ N.c10
    have : 0 ≤ Λ := by linarith
    gcongr
  have hRT : K.RT + K.η * ρ' < q := by linarith [N.RT1]
  have hJ := N.J2.2.2
  -- `|β| ≤ q^{1/3}` keeps the point well inside the chart
  set δ := (q : ℝ) ^ (1 / 3 : ℝ) / (π * JJ q) with hδ
  have hδ1 : δ < 1 / 50 := by
    rw [hδ, div_lt_iff₀ (by positivity)]
    have h1 := N.J1
    have h2 : cΩ * JJ q ≤ 1 / 4 * JJ q := by gcongr
    have h3 := Real.pi_gt_three
    have h4 : 3 * (JJ q : ℝ) ≤ π * JJ q := by gcongr
    linarith [K.C₁₂_one]
  set Z : Set ℝ := {d | d ∈ Near K.RT q chart c (K.η * ρ') ∧
    ∀ i < m, ‖pos i d‖ < 1 / 50 ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ)} with hZ
  have hZδ : ∀ d ∈ Near K.RT q chart c (K.η * ρ'), ∀ i, (‖pos i d‖ < 1 / 50 ∧ ‖AJ d (pos i d)‖ ≤
      (q : ℝ) ^ (1 / 3 : ℝ)) →
      ‖pos i d‖ ≤ δ := fun d hd i h => by
    have h1 := W.AJ_lower d (Near.mono hηρ hd) (pos i d) (by simpa using h.1)
    rw [hδ, le_div_iff₀ (by positivity), mul_comm]
    exact h1.trans h.2
  have hβcont : ∀ i, ContinuousOn (fun d => AJ d (pos i d))
      (Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)) ∩ {d | ‖pos i d‖ < 1 / 50}) := fun i =>
    W.AJ_cont.comp (continuousOn_id.prodMk ((W.pos_cont i).mono inter_subset_left)) fun d hd =>
      ⟨hd.1, by simpa using hd.2⟩
  have hNcl := Near.isClosed W.chart_diff W.c_cont hRT (b := e) haq
  have hZcl : IsClosed (Z ∩ Icc a e) := by
    have h1 : Z ∩ Icc a e = ⋂ i : ℕ, {d ∈ Near K.RT q chart c (K.η * ρ') ∩ Icc a e |
        i < m → ‖pos i d‖ ≤ δ ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ)} := by
      ext d
      simp only [hZ, mem_inter_iff, Set.mem_ofPred_eq, mem_iInter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩ i
        exact ⟨⟨h1, h3⟩, fun hi => ⟨hZδ d h1 i (h2 i hi), (h2 i hi).2⟩⟩
      · intro h
        exact ⟨⟨(h 0).1.1, fun i hi => ⟨((h i).2 hi).1.trans_lt hδ1, ((h i).2 hi).2⟩⟩, (h 0).1.2⟩
    rw [h1]
    refine isClosed_iInter fun i => ?_
    by_cases hi : i < m
    swap
    · have h2 : {d ∈ Near K.RT q chart c (K.η * ρ') ∩ Icc a e |
          i < m → ‖pos i d‖ ≤ δ ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ)} =
          Near K.RT q chart c (K.η * ρ') ∩ Icc a e := by
        ext d; exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' hi⟩⟩
      rw [h2]; exact hNcl
    have h2 : IsClosed ((Near K.RT q chart c (K.η * ρ') ∩ Icc a e) ∩ (fun d => ‖pos i d‖)
        ⁻¹' Iic δ) :=
      (((W.pos_cont i).mono (inter_subset_left.trans (Near.mono
          hηρ))).norm).preimage_isClosed_of_isClosed
        hNcl isClosed_Iic
    have h3 := (((hβcont i).mono (t := (Near K.RT q chart c (K.η * ρ') ∩ Icc a e)
        ∩ (fun d => ‖pos i d‖) ⁻¹' Iic δ)
      (fun d hd => ⟨Near.mono hηρ hd.1.1, lt_of_le_of_lt hd.2
          hδ1⟩)).norm).preimage_isClosed_of_isClosed
        h2 (isClosed_Iic (a := (q : ℝ) ^ (1 / 3 : ℝ)))
    convert h3 using 1
    ext d
    simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, hi, true_implies]
    tauto
  have himp := fun t (ht : t ∈ Icc a e) (htZ : Icc a t ⊆ Z) =>
    W.block_improve T hA hinv hcΩ N hm hmΛ hρ hρ' hρ'' ht.1 ht.2 hτa (fun i hi => (hβa i hi).2)
      (fun d hd => (htZ hd).1) (fun d hd => (htZ hd).2)
  have hall : Icc a e ⊆ Z := by
    refine bootstrap hZcl ?_ fun t ht htZ => ?_
    · obtain ⟨τ, h1, h2⟩ := hτa
      refine ⟨⟨haq, τ, h1, h2.trans ?_⟩, fun i hi => ⟨(hβa i hi).1, (hβa i hi).2.trans ?_⟩⟩
      · nlinarith [K.η_pos]
      · refine le_trans ?_ hΛρ.le
        have : (5 * K.C₇ + 3) * m * ρ ≤ (5 * K.C₇ + 3) * (m + 1) * ρ' := by gcongr; linarith
        exact this
    · obtain ⟨⟨τ, h1, h2⟩, h3⟩ := himp t ht htZ
      have htq := haq.trans ht.1
      have htN : t ∈ Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)) := ⟨htq, τ, h1, by linarith⟩
      have h4 := (Near.nhds W.chart_inj W.chart_diff W.c_cont htq h1
        (show 0 < K.η * ρ' / 2 by positivity)).filter_mono
        (nhdsWithin_mono t (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 haq) : Icc a e ⊆ _))
      have h5 : ∀ᶠ d in 𝓝[Icc a e] t, d ∈ Near K.RT q chart c (K.η * ρ') := by
        filter_upwards [h4, self_mem_nhdsWithin] with d ⟨τ', h5, h6⟩ hd
        refine ⟨haq.trans hd.1, τ', h5, ?_⟩
        have := norm_add_le (τ' - τ) τ
        rw [sub_add_cancel] at this
        linarith
      have hN3 : 𝓝[Icc a e] t ≤ 𝓝[Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ))] t :=
        le_inf inf_le_left (le_principal_iff.2 (h5.mono fun d hd => Near.mono hηρ hd))
      have h6 : ∀ i < m, ∀ᶠ d in 𝓝[Icc a e] t, ‖pos i d‖ < 1 / 50 ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ)
          ^ (1 / 3 : ℝ) := by
        intro i hi
        obtain ⟨h7, h8⟩ := h3 i hi.le
        have h9 : ∀ᶠ d in 𝓝[Icc a e] t, ‖pos i d‖ < 1 / 50 :=
          hN3 (((W.pos_cont i).norm t htN).eventually (eventually_lt_nhds h7))
        have hN4 : 𝓝[Icc a e] t ≤
            𝓝[Near K.RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ)) ∩ {d | ‖pos i d‖ < 1 / 50}] t :=
          le_inf inf_le_left (le_principal_iff.2 (by
            filter_upwards [h5, h9] with d hd hd' using ⟨Near.mono hηρ hd, hd'⟩))
        have h10 : ∀ᶠ d in 𝓝[Icc a e] t, ‖AJ d (pos i d)‖ < (q : ℝ) ^ (1 / 3 : ℝ) :=
          hN4 (((hβcont i).norm t ⟨htN, h7⟩).eventually (eventually_lt_nhds (h8.trans_lt hΛρ)))
        filter_upwards [h9, h10] with d h11 h12 using ⟨h11, h12.le⟩
      have h7 : ∀ᶠ d in 𝓝[Icc a e] t, ∀ i ∈ Finset.range m,
          ‖pos i d‖ < 1 / 50 ∧ ‖AJ d (pos i d)‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) :=
        (Finset.eventually_all _).2 fun i hi => h6 i (Finset.mem_range.1 hi)
      filter_upwards [h5, h7] with d hd hd' using ⟨hd, fun i hi => hd' i (Finset.mem_range.2 hi)⟩
  exact fun t ht => himp t ht ((Icc_subset_Icc le_rfl ht.2).trans hall)

/-- The tail `d ≥ C₈ U q`. -/
lemma tail_bound (W : Ray K p q f n Ψ φ Ω cΩ chart ψS c land pos AJ b) (N : Num K cΩ aΩ Y A j₀ p q
    Λ R) {d : ℝ}
    (hd : K.C₈ * UU p * q ≤ d) : ∃ τ, At K.RT q chart c d τ ∧ ‖τ‖ ≤ K.C₂₄ := by
  obtain ⟨w, hw, hcw⟩ := W.tail d hd
  have hq0 : (0 : ℝ) < q := by linarith [N.q0]
  have hU := N.tail'
  have h1 : UU p ≤ d / q := by
    rw [le_div_iff₀ hq0]
    refine le_trans ?_ hd
    have := K.C₈_one
    have h2 : 0 ≤ UU p := by linarith
    gcongr; nlinarith
  have h2 := Nat.lt_floor_add_one (d / q / 2)
  have h3 : UU p / 2 - 1 < ⌊d / q / 2⌋₊ := by linarith
  have h4 : (0 : ℝ) < ⌊d / q / 2⌋₊ := by linarith
  have hC1 : 0 < 1 + 1 / K.C₁ := by have := K.C₁_pos; positivity
  have hlog : 0 < Real.log (1 + 1 / K.C₁) := Real.log_pos (by have := K.C₁_pos; simp [this])
  have h5 : ‖w‖ < Real.log (1 + 1 / K.C₁) := by
    refine hw.trans_lt ?_
    rw [div_lt_iff₀ h4]
    exact N.tail.trans (by gcongr)
  have h6 : ‖exp w‖ < 1 + 1 / K.C₁ := by
    rw [norm_exp, ← Real.lt_log_iff_exp_lt hC1]
    exact (re_le_norm w).trans_lt h5
  obtain ⟨T, hT, hT', hT''⟩ := W.lem24 _ h6
  exact ⟨T - q, ⟨by simpa using hT, by simpa using hcw.trans hT'⟩, hT''⟩

/-- **Proposition 21.5.** For every choice of the constants (which may depend on `θ`) there is
`p₀` such that for
`p ≥ p₀` every point of the ray of the sibling of depth at least `n(q-4)`, and its landing point,
have a coordinate
`T`, `|T| > RT` (it is unique, by `Ray.chart_inj`), with `|T - q| < q^{1/4}`. Given: the facts at
the root (`Root`),
the filled Julia set and the vertex (`Julia`), and the facts along the ray (`Ray`). -/
theorem prop_21_5 (K : Consts) (cΩ aΩ CΩ Y : ℝ) (hcΩ : 0 < cΩ) (hcΩ' : cΩ ≤ 1 / 4) (hCΩ : 0 ≤ CΩ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ (q : ℕ) (f : ℂ → ℂ) (n : ℕ) (Ψ φ : ℂ → ℂ) (D₀ : Set ℂ)
        (Ω : ℤ → ℝ → Set ℂ)
      (chart ψS : ℂ → ℂ) (c : ℝ → ℂ) (land : ℂ) (pos : ℕ → ℝ → ℂ) (AJ : ℝ → ℂ → ℂ) (b : ℝ → ℂ),
      Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y → Julia f n Ψ D₀ →
      Ray K p q f n Ψ φ Ω cΩ chart ψS c land pos AJ b →
      (∀ d : ℝ, (q : ℝ) - 4 ≤ d →
        ∃ T : ℂ, K.RT < ‖T‖ ∧ c d = chart T ∧ ‖T - q‖ < (q : ℝ) ^ (1 / 4 : ℝ)) ∧
      ∃ T : ℂ, K.RT < ‖T‖ ∧ land = chart T ∧ ‖T - q‖ < (q : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨A, j₀, hA, hinv⟩ := Root.lemma_21_2 cΩ aΩ CΩ Y hcΩ hcΩ' hCΩ
  obtain ⟨p₀, hp₀⟩ := exists_num K (aΩ := aΩ) (Y := |Y|) (A := A) j₀ hcΩ (abs_nonneg Y) hA.le
  refine ⟨p₀, fun p hp q f n Ψ φ D₀ Ω chart ψS c land pos AJ b T Jul W => ?_⟩
  obtain ⟨Λ, R, N⟩ := hp₀ p hp q W.q_def
  rw [abs_of_nonneg (by linarith [T.one_le] : 0 ≤ Y)] at N
  have hinv := hinv f n Ψ φ D₀ Ω T (Jul.below T)
  have hq0 : (0 : ℝ) < q := by linarith [N.q0]
  have h15 : (0 : ℝ) < (q : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have h14 : (0 : ℝ) < (q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hC7 := K.C₇_nonneg
  have fin : ∀ {d r : ℝ}, r < (q : ℝ) ^ (1 / 4 : ℝ) → (∃ τ, At K.RT q chart c d τ ∧ ‖τ‖ ≤ r) →
      ∃ T : ℂ, K.RT < ‖T‖ ∧ c d = chart T ∧ ‖T - q‖ < (q : ℝ) ^ (1 / 4 : ℝ) := by
    rintro d r hr ⟨τ, h1, h2⟩
    exact ⟨q + τ, h1.1, h1.2, by rw [add_sub_cancel_left]; exact h2.trans_lt hr⟩
  constructor
  swap
  · refine ⟨q, ?_, W.land_eq, by simpa using h14⟩
    have h3 : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 3 : ℝ) := by positivity
    rw [Complex.norm_natCast]; linarith [N.RT1]
  -- the radii
  set ρ := rho K.C₉ ((q : ℝ) ^ (1 / 5 : ℝ)) with hρdef
  have hρl : ∀ m, 1 ≤ m → (q : ℝ) ^ (1 / 5 : ℝ) ≤ ρ m := fun m hm => (rho_bounds K.one_le_C₉ h15
      hm).1
  have hρu : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Λ → ρ m < (q : ℝ) ^ (1 / 4 : ℝ) := fun m hm hmΛ => by
    refine (rho_bounds K.one_le_C₉ h15 hm).2.trans_lt (lt_of_le_of_lt ?_ N.pow)
    rw [mul_comm]
    have := K.one_le_C₉
    gcongr
  have hηhalf : ∀ {r : ℝ}, 0 < r → r ≤ (q : ℝ) ^ (1 / 4 : ℝ) → K.η * r / 2 < (q : ℝ) ^ (1 / 4 : ℝ)
      :=
    fun h1 h2 => by nlinarith [K.η_le]
  set ms := ⌈K.C₈ * UU p⌉₊ + 2 with hms
  have hU0 : 0 ≤ K.C₈ * UU p := mul_nonneg (zero_le_one.trans K.C₈_one) (by linarith [N.tail'])
  have hmsΛ : (ms : ℝ) + 1 ≤ Λ := by
    have h1 := Nat.ceil_lt_add_one hU0
    have h2 := N.ms
    rw [hms]; push_cast; linarith
  have hblock : ∀ m, 1 ≤ m → m ≤ ms + 1 →
      (∀ d ∈ Icc ((q : ℝ) - 4) ((m + 1) * q - ρ m), ∃ τ, At K.RT q chart c d τ ∧ ‖τ‖ ≤ K.η * ρ m /
          2) ∧
      ∀ i < m, ‖pos i ((m + 1) * q - ρ m)‖ < 1 / 50 ∧
        ‖AJ ((m + 1) * q - ρ m) (pos i ((m + 1) * q - ρ m))‖ ≤ (5 * K.C₇ + 3) * m * ρ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      have e : (((1 : ℕ) : ℝ) + 1) * q = 2 * q := by norm_num
      rw [e, hρdef, rho_one]
      refine ⟨W.first_block N, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      rw [W.pos_zero, W.AJ_zero]
      simp only [norm_zero]
      exact ⟨by norm_num, by positivity⟩
    | succ m hm ih =>
      intro hm'
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hmΛ : (m : ℝ) + 1 ≤ Λ := by
        have : (m : ℝ) ≤ ms := by exact_mod_cast (by omega : m ≤ ms)
        linarith
      have hρs : ρ (m + 1) = ρ m * (1 + K.C₉ / (m + 1)) := rho_succ _ _ hm
      have hρ1 := hρl m hm
      have hρ1' := hρl (m + 1) (by omega)
      have hρ2 := hρu (m + 1) (by omega) (by push_cast; exact hmΛ)
      have hρm : ρ m ≤ ρ (m + 1) := by
        rw [hρs]
        have : 0 ≤ K.C₉ / ((m : ℝ) + 1) := div_nonneg (zero_le_one.trans K.one_le_C₉)
            (by positivity)
        nlinarith
      have h4 := N.e4
      have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hle : (q : ℝ) - 4 ≤ (m + 1) * q - ρ m := by nlinarith
      have hb := W.block T hA.le hinv hcΩ hcΩ' N hm hmΛ hρ1 hρs hρ2.le (ih1 _ ⟨hle, le_rfl⟩) ih2
      have e : (((m + 1 : ℕ) : ℝ) + 1) * q - ρ (m + 1) = (m + 2) * q - ρ (m + 1) :=
          by push_cast; ring
      rw [e]
      constructor
      · intro d hd
        rcases le_total d ((m + 1) * q - ρ m) with h | h
        · obtain ⟨τ, h5, h6⟩ := ih1 d ⟨hd.1, h⟩
          exact ⟨τ, h5, h6.trans (by have := K.η_pos; gcongr)⟩
        · exact (hb d ⟨h, hd.2⟩).1
      · intro i hi
        have := (hb ((m + 2) * q - ρ (m + 1)) ⟨by nlinarith, le_rfl⟩).2 i (by omega)
        push_cast
        exact this
  intro d hd
  -- the overlap
  rcases le_total d (((ms + 1 : ℕ) + 1) * q - ρ (ms + 1)) with h | h
  · have h1 := hρl (ms + 1) (by omega)
    have h2 := hρu (ms + 1) (by omega) (by push_cast; exact hmsΛ)
    exact fin (hηhalf (h15.trans_le h1) h2.le) ((hblock (ms + 1) (by omega) le_rfl).1 d ⟨hd, h⟩)
  · refine fin N.c24 (W.tail_bound N (le_trans ?_ h))
    have h2 := hρu (ms + 1) (by omega) (by push_cast; exact hmsΛ)
    have h3 := Nat.le_ceil (K.C₈ * UU p)
    have h4 := N.e4
    have h5 : K.C₈ * UU p * q ≤ ms * q := by
      gcongr; rw [hms]; push_cast; linarith
    push_cast
    nlinarith

end Ray

end MLC.Chains
