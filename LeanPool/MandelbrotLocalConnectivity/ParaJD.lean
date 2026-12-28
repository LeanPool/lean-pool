/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ParaJA
public import LeanPool.MandelbrotLocalConnectivity.ParaJB
public import LeanPool.MandelbrotLocalConnectivity.ParaJC

/-!
# The Böttcher map of a parabolic polynomial extends to the circle

`F = f_c^n`, `A` a finite set of fixed points of `F` with multiplier one, and the critical values
`c, f(c), …, f^(n-1)(c)` of `F` are attracted to points of `A` (without meeting them).
* `exists_trap`: a trap for `F` that touches the Julia set only at `A`: petals at `A` and finitely
  many disks around the critical orbits;
* `exists_metr`: a metric on the points of potential `≤ 1` that `F` expands by the factor `1 + κ
  |F(z) - z|^p`, `p < 1`: the inverse of the size of the holomorphic disks outside the trap, and
  Euclidean near `A`;
* `ext_para`: **the Böttcher map extends continuously to the circle.**

The proof is written out in `notes-review/ParaJordan-proof.md`, sections 4 and 6.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.ParaJ
open MLC.FinOrb MLC.ArcOrder MLC.CoverFacts MLC.HypJ MLC.RayL MLC.Centers

variable {c : ℂ} {n m : ℕ} {A : Finset ℂ} {η R₀ : ℝ} {L : Set ℂ}

/-! ## 1. Auxiliary facts -/

lemma fin_min (A : Finset ℂ) (h : ℂ → ℝ) (hp : ∀ a ∈ A, 0 < h a) :
    ∃ ε > 0, ∀ a ∈ A, ε ≤ h a :=
  by
  have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ A, ε ≤ h a :=
    (Filter.eventually_all_finset _).2 fun a ha =>
      nhdsWithin_le_nhds ((gt_mem_nhds (hp a ha)).mono fun _ h => h.le)
  obtain ⟨ε, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

lemma pos_min {Y : Set ℂ} (hY : IsCompact Y) {h : ℂ → ℝ} (hc : Continuous h)
    (hp : ∀ z ∈ Y, 0 < h z) : ∃ ε > 0, ∀ z ∈ Y, ε ≤ h z :=
  by
  rcases Y.eq_empty_or_nonempty with rfl | hn
  · exact ⟨1, one_pos, fun z hz => hz.elim⟩
  · obtain ⟨z, hz, h1⟩ := hY.exists_isMinOn hn hc.continuousOn
    exact ⟨h z, hp z hz, fun w hw => h1 hw⟩

lemma intK_pre {k : ℕ} {z : ℂ} (h : (f c)^[k] z ∈ intK c) : z ∈ intK c :=
  by
  refine
    interior_maximal (t := (f c)^[k] ⁻¹' intK c) (fun w hw => ?_)
      ((isOpen_intK c).preimage (iter_diff c k).continuous) h
  have h1 : Gr c ((f c)^[k] w) = 0 := interior_subset hw
  rw [Gr_iter] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by positivity)

/-- far from `0` the iterates grow -/
lemma far_iter {z : ℂ} (hz : ‖c‖ + 3 ≤ ‖z‖) {k : ℕ} (hk : 0 < k) : ‖z‖ + 1 ≤ ‖(f c)^[k] z‖ := by
  have h1 : ∀ w : ℂ, ‖c‖ + 3 ≤ ‖w‖ → ‖w‖ + 1 ≤ ‖f c w‖ := fun w hw => by
    have h2 := norm_sub_norm_le (w ^ 2) (-c)
    rw [norm_neg, norm_pow, sub_neg_eq_add] at h2
    have h3 := norm_nonneg c
    have h4 : ‖w‖ ^ 2 - ‖c‖ ≤ ‖f c w‖ := h2
    nlinarith
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · exact h1 z hz
    · have h2 := ih hk'; have h3 := h1 ((f c)^[k] z) (by linarith); linarith

/-- the local data at the points of `A` -/
structure Loc (c : ℂ) (n : ℕ) (A : Finset ℂ) (G : ℂ → ℂ → ℂ) (N : ℂ → ℕ) (B : ℂ → ℂ) : Prop where
  fix : ∀ a ∈ A, (f c)^[n] a = a
  par : ∀ a ∈ A, Par (fun u => (f c)^[n] (a + u) - a) (G a) (N a) (B a)

variable {G : ℂ → ℂ → ℂ} {N : ℂ → ℕ} {B : ℂ → ℂ}

/-- the petals are in the filled Julia set -/
lemma Loc.sub_K (D : Loc c n A G N B) (hn : 0 < n) {a : ℂ} (ha : a ∈ A) :
    ∃ R₁ > 0, ∀ R ≥ R₁, ∀ u ∈ W (N a) (B a) R, Gr c (a + u) = 0 :=
  by
  obtain ⟨R₁, h1, h2⟩ := (D.par a ha).W_step
  obtain ⟨R₂, -, h3⟩ := (D.par a ha).W_small one_pos
  refine ⟨max R₁ R₂, lt_max_of_lt_left h1, fun R hR u hu => ?_⟩
  have h4 : ∀ k : ℕ, (f c)^[n * k] (a + u) - a ∈ W (N a) (B a) R := fun k => by
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      have h5 := h2 R ((le_max_left _ _).trans hR) _ ih
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply]
      simp only [add_sub_cancel] at h5
      exact ⟨h5.1, by linarith [h5.2]⟩
  refine Gr_zero_of hn (B := 1 + ‖a‖) fun k => ?_
  have h5 := h3 R ((le_max_right _ _).trans hR) _ (h4 k)
  have := norm_sub_norm_le ((f c)^[n * k] (a + u)) a; linarith

/-! ## 2. The trap -/

lemma Gp_le (A : Finset ℂ) (m : ℕ) {R₀ : ℝ} (hR : 1 ≤ 2 * R₀) (hA : ∀ a ∈ A, ‖a‖ ≤ R₀)
    {y : ℂ} (hy : ‖y‖ ≤ R₀) :
    ‖Gp A m y‖ ≤ ((2 * R₀) ^ m) ^ A.card ∧
      ∀ a ∈ A, ‖Gp A m y‖ ≤ ((2 * R₀) ^ m) ^ A.card * ‖y - a‖ ^ m :=
  by
  have h1 : ∀ a ∈ A, ‖y - a‖ ≤ 2 * R₀ := fun a ha => by
    have hsub := norm_sub_le y a
    have ha' := hA a ha
    linarith
  have h2 : ∀ S ⊆ A, ∏ a ∈ S, ‖(y - a) ^ m‖ ≤ ((2 * R₀) ^ m) ^ A.card := fun S hS =>
    by
    have h3 : ∏ a ∈ S, ‖(y - a) ^ m‖ ≤ ∏ _a ∈ S, (2 * R₀) ^ m :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a ha => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h1 a (hS ha)) m
    rw [Finset.prod_const] at h3
    exact h3.trans (pow_le_pow_right₀ (one_le_pow₀ hR) (Finset.card_le_card hS))
  constructor
  · rw [Gp, norm_prod]; exact h2 A subset_rfl
  · intro a ha
    rw [Gp, norm_prod, ← Finset.prod_erase_mul _ _ ha, norm_pow]
    exact mul_le_mul_of_nonneg_right (h2 _ (Finset.erase_subset _ _)) (by positivity)

/-- the trap `L` touches the Julia set only at `A` -/
def Tch (c : ℂ) (A : Finset ℂ) (R₀ : ℝ) (L : Set ℂ) : Prop := ∀ z ∈ L, ‖z‖ < R₀ → z ∈ intK c ∨ z ∈ A

/-- the petals and the neighbourhood of infinity -/
theorem Loc.base (D : Loc c n A G N B) (hn : 0 < n) (M : ℝ) : ∃ R₀ > M, ∃ (m : ℕ) (η : ℝ)
    (L : Set ℂ), 0 < R₀ ∧ Tr₀ c n A m R₀ η L ∧ Tch c A R₀ L ∧ (∀ a ∈ A, a ∈ L ∧ ‖a‖ < R₀) ∧
    ∀ a ∈ A, ∃ R, {z : ℂ | z - a ≠ 0 ∧ R < (Zc (N a) (B a) (z - a)).re + |(Zc (N a) (B a)
        (z - a)).im|} ⊆ interior L := by
  classical
  -- the sizes of the petals
  have h1 : ∀ a, ∃ (R : ℝ) (η : ℝ), a ∈ A → 0 < η ∧ (∀ u ∈ W (N a) (B a) R, (f c)^[n] (a + u)
      - a ∈ W (N a) (B a) R) ∧ (∀ u ∈ W (N a) (B a) (R - 1), Gr c (a + u) = 0) ∧ (∀ u ∈ W (N a)
      (B a) R, ‖u‖ < 1 / 2) ∧
      ∀ v, ‖v‖ < 1 → (f c)^[n] (a + v) - a ∉ insert 0 (W (N a) (B a) R) → ∀ l ∈ insert 0 (W (N a)
          (B a) R), η * ‖v‖ ^ (N a + 1) ≤ ‖v - l‖ := fun a => by
    by_cases ha : a ∈ A
    · obtain ⟨R₁, -, a1⟩ := (D.par a ha).W_step
      obtain ⟨R₂, -, a2⟩ := (D.par a ha).W_small (ρ := 1 / 2) (by norm_num)
      obtain ⟨R₃, -, a3⟩ := (D.par a ha).W_gap
      obtain ⟨R₄, -, a4⟩ := D.sub_K hn ha
      set R := max (max R₁ R₂) (max R₃ R₄) + 1
      have r1 : R₁ ≤ R := by
        have := (le_max_left R₁ R₂).trans (le_max_left _ (max R₃ R₄))
        simp only [R]
        linarith
      have r2 : R₂ ≤ R := by have := (le_max_right R₁ R₂).trans (le_max_left
              _ (max R₃ R₄)); simp only [R]; linarith
      have r3 : R₃ ≤ R := by have := (le_max_left R₃ R₄).trans (le_max_right
              (max R₁ R₂) _); simp only [R]; linarith
      have r4 : R₄ ≤ R - 1 := by
        have := (le_max_right R₃ R₄).trans (le_max_right (max R₁ R₂) _)
        simp only [R]
        linarith
      obtain ⟨η, hη, a5⟩ := a3 R r3
      exact ⟨R, η, fun _ => ⟨hη, fun u hu => ⟨(a1 R r1 u hu).1, by linarith [(a1 R r1 u hu).2]⟩,
          a4 _ r4, a2 R r2, a5⟩⟩
    · exact ⟨0, 0, fun h => absurd h ha⟩
  choose Rf ηf h1 using h1
  -- the radius of the large disk
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ a ∈ A, ‖a‖ ≤ b := by
    obtain ⟨b, hb⟩ := (A.finite_toSet.isBounded).exists_norm_le; exact ⟨b, fun a ha => hb a ha⟩
  set R₀ := max M (max b (‖c‖ + 4)) + 1 with hR₀
  have r1 : M < R₀ := by have := le_max_left M (max b (‖c‖ + 4)); linarith
  have r2 : b < R₀ := by have := (le_max_left b (‖c‖ + 4)).trans (le_max_right M _); linarith
  have r3 : ‖c‖ + 4 < R₀ := by have := (le_max_right b (‖c‖ + 4)).trans (le_max_right M _); linarith
  have hc0 := norm_nonneg c
  set m := ∑ a ∈ A, N a + 1 with hm
  have hmN : ∀ a ∈ A, N a + 1 ≤ m := fun a ha => by
    have hsum := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) ha
    omega
  set C := ((2 * R₀) ^ m) ^ A.card with hC
  have hC1 : 1 ≤ C := one_le_pow₀ (one_le_pow₀ (by linarith))
  obtain ⟨ε, hε, hεf⟩ := fin_min A ηf fun a ha => (h1 a ha).1
  let Pt : ℂ → Set ℂ := fun a => {z | z - a ∈ insert 0 (W (N a) (B a) (Rf a))}
  let L : Set ℂ := {z | R₀ ≤ ‖z‖} ∪ ⋃ a ∈ A, Pt a
  have hPL : ∀ a ∈ A, Pt a ⊆ L := fun a ha z hz => Or.inr (mem_biUnion ha hz)
  have hfar : ∀ z : ℂ, R₀ - 1 ≤ ‖z‖ → R₀ ≤ ‖(f c)^[n] z‖ := fun z hz => by
      have := far_iter (c := c) (z := z) (by linarith) hn; linarith
  have hWo : ∀ a ∈ A, ∀ R, IsOpen {z : ℂ | z - a ≠ 0 ∧ R < (Zc (N a) (B a) (z - a)).re + |(Zc (N
      a) (B a) (z - a)).im|} := fun a ha R =>
    ((D.par a ha).W_open R).preimage (f := fun z : ℂ => z - a) (by fun_prop)
  refine ⟨R₀, r1, m, min (1 / (2 * C)) (ε / C), L, by linarith, ⟨by positivity, ?_, ?_,
      fun z hz => Or.inl hz, ?_⟩, ?_, fun a ha => ⟨hPL a ha (by simp [Pt]), (hb a ha).trans_lt
      r2⟩, fun a ha => ⟨Rf a, ?_⟩⟩
  · refine (isClosed_le continuous_const continuous_norm).union (Set.Finite.isClosed_biUnion
      A.finite_toSet fun a ha => ?_)
    exact ((D.par a ha).W_closed (Rf a)).preimage (f := fun z : ℂ => z - a) (by fun_prop)
  · rintro z (hz | hz)
    · have hz' : R₀ ≤ ‖z‖ := hz
      exact Or.inl (hfar z (by linarith))
    · obtain ⟨a, ha, hz⟩ := mem_iUnion₂.1 hz
      refine hPL a ha ?_
      rcases hz with hz | hz
      · rw [sub_eq_zero.1 hz, show (f c)^[n] a = a from D.fix a ha]; simp [Pt]
      · have := (h1 a ha).2.1 _ hz
        rw [add_sub_cancel] at this; exact Or.inr this
  · intro y hy l hl
    have hyR : ‖y‖ < R₀ - 1 := not_le.1 fun h => hy (Or.inl (hfar y h))
    obtain ⟨g1, g2⟩ := Gp_le A m (R₀ := R₀) (by linarith) (fun a ha => (hb a ha).trans r2.le)
        (y := y) (by linarith)
    rw [← hC] at g1 g2
    have hC0 : 0 < C := by linarith
    have e1 : min (1 / (2 * C)) (ε / C) * ‖Gp A m y‖ ≤ 1 / 2 := by
      calc _ ≤ 1 / (2 * C) * C := by gcongr; exact min_le_left _ _
        _ = 1 / 2 := by field_simp
    rcases hl with hl | hl
    · have hl' : R₀ ≤ ‖l‖ := hl
      have := norm_sub_norm_le l y; rw [norm_sub_rev] at this; linarith
    · obtain ⟨a, ha, hl⟩ := mem_iUnion₂.1 hl
      have hl' : l - a ∈ insert 0 (W (N a) (B a) (Rf a)) := hl
      rcases lt_or_ge ‖y - a‖ 1 with h2 | h2
      · have h3 := (h1 a ha).2.2.2.2 (y - a) h2 (by rw [add_sub_cancel]; exact fun h => hy (hPL a
          ha h)) _ hl'
        rw [sub_sub_sub_cancel_right] at h3
        refine le_trans ?_ h3
        have h4 : ‖y - a‖ ^ m ≤ ‖y - a‖ ^ (N a + 1) := pow_le_pow_of_le_one (norm_nonneg _)
            h2.le (hmN a ha)
        calc _ ≤ ε / C * (C * ‖y - a‖ ^ m) := by gcongr; exacts [min_le_right _ _, g2 a ha]
          _ = ε * ‖y - a‖ ^ m := by field_simp
          _ ≤ ηf a * ‖y - a‖ ^ (N a + 1) := mul_le_mul (hεf a ha) h4 (by positivity)
              (hε.le.trans (hεf a ha))
      · have h3 : ‖l - a‖ < 1 / 2 := by
          rcases hl' with h | h
          · rw [h, norm_zero]; norm_num
          · exact (h1 a ha).2.2.2.1 _ h
        have h4 := norm_sub_norm_le (y - a) (l - a)
        rw [sub_sub_sub_cancel_right] at h4; linarith
  · rintro z (hz | hz) hzR
    · exact absurd hzR (not_lt.2 hz)
    · obtain ⟨a, ha, hz⟩ := mem_iUnion₂.1 hz
      rcases hz with hz | hz
      · right; rw [sub_eq_zero.1 hz]; exact ha
      · left
        refine interior_maximal (fun w hw => ?_) (hWo a ha (Rf a - 1)) (show z ∈ _ from ⟨hz.1,
            by linarith [hz.2]⟩)
        have := (h1 a ha).2.2.1 (w - a) ⟨hw.1, hw.2.le⟩
        rwa [add_sub_cancel] at this
  · exact interior_maximal (fun w hw => hPL a ha (Or.inr ⟨hw.1, hw.2.le⟩)) (hWo a ha (Rf a))

/-- a point with image in the interior of the trap can be added -/
lemma add_pt (T : Tr₀ c n A m R₀ η L) (hT : Tch c A R₀ L) {y : ℂ} (hy : y ∈ intK c)
    (hF : (f c)^[n] y ∈ interior L) :
    ∃ η' L', Tr₀ c n A m R₀ η' L' ∧ Tch c A R₀ L' ∧ L ⊆ L' ∧ y ∈ interior L' :=
  by
  have h1 : (f c)^[n] ⁻¹' interior L ∩ intK c ∈ 𝓝 y :=
    (((isOpen_interior).preimage (iter_diff c n).continuous).inter (isOpen_intK c)).mem_nhds
      ⟨hF, hy⟩
  obtain ⟨ε, hε, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
      (Gp_diff A m).continuous.continuousOn
  set t := ε / 2 with ht
  have ht0 : 0 < t := by positivity
  have hsub : closedBall y t ⊆ closedBall y ε := closedBall_subset_closedBall (by linarith)
  refine
    ⟨min η (t / (|C| + 1)), L ∪ closedBall y t,
      ⟨lt_min T.pos (by positivity), T.cl.union isClosed_closedBall, ?_, fun z hz =>
        Or.inl (T.out z hz), ?_⟩,
      ?_, subset_union_left,
      interior_mono subset_union_right
        (mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds y ht0))⟩
  · rintro z (hz | hz)
    · exact Or.inl (T.inv z hz)
    · exact Or.inl (interior_subset (h2 (hsub hz)).1)
  · intro z hz l hl
    have hz' : (f c)^[n] z ∉ L := fun h => hz (Or.inl h)
    rcases hl with hl | hl
    · exact
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
          (T.gap z hz' l hl)
    · have h3 : ε < ‖z - y‖ := by
        by_contra! h; exact hz' (interior_subset (h2 (mem_closedBall_iff_norm.2 h)).1)
      have h4 : ‖z‖ ≤ R₀ := by by_contra! h; exact hz' (T.inv _ (T.out z h.le))
      have h5 := (hC z (mem_closedBall_zero_iff.2 h4)).trans (le_abs_self C)
      have h6 := mem_closedBall_iff_norm.1 hl
      have h7 := norm_sub_norm_le (z - y) (l - y)
      rw [sub_sub_sub_cancel_right] at h7
      have h8 : min η (t / (|C| + 1)) * ‖Gp A m z‖ ≤ t := by
        calc
          _ ≤ t / (|C| + 1) * (|C| + 1) := by gcongr; exacts [min_le_right _ _, by linarith]
          _ = t := by field_simp
      linarith
  · rintro z (hz | hz) hzR
    · exact hT z hz hzR
    · exact Or.inl (h2 (hsub hz)).2

lemma add_orbit (k : ℕ) {η : ℝ} {L : Set ℂ} (T : Tr₀ c n A m R₀ η L) (hT : Tch c A R₀ L)
    {y : ℂ} (hy : ∀ j, (f c)^[n * j] y ∈ intK c) (hF : (f c)^[n * k] y ∈ interior L) :
    ∃ η' L', Tr₀ c n A m R₀ η' L' ∧ Tch c A R₀ L' ∧ L ⊆ L' ∧ y ∈ interior L' := by
  induction k generalizing η L y with
  | zero => exact ⟨η, L, T, hT, subset_rfl, by simpa using hF⟩
  | succ k
    ih =>
    obtain ⟨η₁, L₁, T₁, h1, h2, h3⟩ :=
      ih T hT (y := (f c)^[n] y)
        (fun j => by have := hy (j + 1); rwa [Nat.mul_succ, Function.iterate_add_apply] at this)
        (by rwa [Nat.mul_succ, Function.iterate_add_apply] at hF)
    obtain ⟨η₂, L₂, T₂, h4, h5, h6⟩ := add_pt T₁ h1 (by simpa using hy 0) h3
    exact ⟨η₂, L₂, T₂, h4, h2.trans h5, h6⟩

/-- the critical values of `F` are attracted to `A` -/
def Crt (c : ℂ) (n : ℕ) (A : Finset ℂ) : Prop :=
  ∀ i < n,
    ∃ a ∈ A,
      Tendsto (fun k => (f c)^[n * k] ((f c)^[i] c)) atTop (𝓝 a) ∧
        ∀ k, (f c)^[n * k] ((f c)^[i] c) ≠ a

/-- **The trap.** -/
theorem Loc.exists_trap (D : Loc c n A G N B) (hn : 0 < n) (hcr : Crt c n A) (M : ℝ) : ∃ R₀ > M,
    ∃ (m : ℕ) (η : ℝ) (L : Set ℂ), 0 < R₀ ∧ Tr c n A m R₀ η L ∧ Tch c A R₀ L ∧ (∀ a ∈ A, a ∈ L)
    ∧ c ∈ intK c := by
  obtain ⟨R₀, hM, m, η, L, hR₀, T, hT, hAL, hint⟩ := D.base hn M
  -- the critical orbits enter the interior of the trap
  have h1 : ∀ i < n, (∀ j, (f c)^[n * j] ((f c)^[i] c) ∈ intK c) ∧ ∃ k, (f c)^[n * k] ((f c)^[i]
      c) ∈ interior L := fun i hi => by
    obtain ⟨a, ha, h2, h3⟩ := hcr i hi
    obtain ⟨R, hR⟩ := hint a ha
    have h4 := (D.par a ha).absorb R (u := fun k => (f c)^[n * k] ((f c)^[i] c) - a) (fun k => by
      simp only [add_sub_cancel]; rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply])
          (fun k => sub_ne_zero.2 (h3 k)) (by have := h2.sub_const a; rwa [sub_self] at this)
    have h5 : ∀ᶠ k in atTop, ‖(f c)^[n * k] ((f c)^[i] c)‖ < R₀ := h2.norm.eventually (gt_mem_nhds
        (hAL a ha).2)
    obtain ⟨J, hJ⟩ := (h4.and h5).exists_forall_of_atTop
    have h6 : ∀ k ≥ J, (f c)^[n * k] ((f c)^[i] c) ∈ interior L := fun k hk => hR ⟨sub_ne_zero.2
        (h3 k), (hJ k hk).1⟩
    refine ⟨fun j => ?_, J, h6 J le_rfl⟩
    -- a point of the interior of the trap is in the interior of `K`
    have h7 : (f c)^[n * (J + j)] ((f c)^[i] c) ∈ intK c := by
      have h8 : interior L ∩ {z : ℂ | ‖z‖ < R₀} ∩ ({a}ᶜ : Set ℂ) ∈ 𝓝 ((f c)^[n * (J + j)]
          ((f c)^[i] c)) :=
        ((isOpen_interior.inter (isOpen_lt continuous_norm continuous_const)).inter
            isOpen_compl_singleton).mem_nhds ⟨⟨h6 _ (by omega), (hJ _ (by omega)).2⟩, h3 _⟩
      rcases hT _ (interior_subset (h6 (J + j) (by omega))) (hJ _ (by omega)).2 with h | h
      · exact h
      · -- the point is in `A`, but fixed points are not attracted to other points
        exfalso
        have h9 : ∀ k, (f c)^[n * (J + j + k)] ((f c)^[i] c) = (f c)^[n * (J + j)] ((f c)^[i] c)
            := fun k => by
          rw [Nat.mul_add n (J + j), Nat.add_comm, Function.iterate_add_apply,
              Function.iterate_mul, Function.iterate_fixed (D.fix _ h)]
        have h10 := h2.comp (tendsto_add_atTop_nat (J + j))
        refine h3 (J + j) (tendsto_nhds_unique (tendsto_const_nhds.congr fun k => ?_) h10)
        rw [Function.comp, Nat.add_comm k, h9]
    rw [show n * (J + j) = n * J + n * j by ring, Function.iterate_add_apply] at h7
    exact intK_pre h7
  have h2 : ∀ k ≤ n, ∃ η' L', Tr₀ c n A m R₀ η' L' ∧ Tch c A R₀ L' ∧ L ⊆ L' ∧ ∀ i < k, (f c)^[i]
      c ∈ L' := fun k => by
    induction k with
    | zero => exact fun _ => ⟨η, L, T, hT, subset_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ k ih =>
      intro hk
      obtain ⟨η₁, L₁, T₁, a1, a2, a3⟩ := ih (by omega)
      obtain ⟨b1, J, b2⟩ := h1 k (by omega)
      obtain ⟨η₂, L₂, T₂, a4, a5, a6⟩ := add_orbit J T₁ a1 b1 (interior_mono a2 b2)
      refine ⟨η₂, L₂, T₂, a4, a2.trans a5, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      exacts [a5 (a3 i h), interior_subset a6]
  obtain ⟨η', L', T', a1, a2, a3⟩ := h2 n le_rfl
  exact ⟨R₀, hM, m, η', L', hR₀, ⟨T', a3⟩, a1, fun a ha => a2 (hAL a ha).1,
      by simpa using (h1 0 hn).1 0⟩

/-! ## 3. The metric -/

lemma ann_bdd (c : ℂ) : ∃ R > 0, ∀ z ∈ Ann c, ‖z‖ ≤ R :=
  ⟨_, Real.exp_pos (1 + Real.log (1 + ‖c‖)), fun z hz =>
    (norm_le_exp_Lp z).trans
      (Real.exp_le_exp.2 ((Lp_le c z).trans (add_le_add_left hz.2 _)))⟩

lemma rpow_cmp {δ D p q : ℝ} (hδ : 0 ≤ δ) (hδD : δ ≤ D) (hD : 1 ≤ D) (hp : 0 < p) (hpq : p ≤ q)
    (hq : q ≤ 1) : δ ^ q ≤ D * δ ^ p := by
  rcases hδ.eq_or_lt with rfl | h
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow hp.ne', mul_zero]
  · have h1 : δ ^ q = δ ^ (q - p) * δ ^ p := by rw [← Real.rpow_add h]; congr 1; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc δ ^ (q - p) ≤ D ^ (q - p) := Real.rpow_le_rpow hδ hδD (by linarith)
      _ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD (by linarith)
      _ = D := Real.rpow_one D

/-- **The expanding metric.** -/
theorem Loc.exists_metr (D : Loc c n A G N B) (hn : 0 < n) (hcr : Crt c n A) : ∃ (s : ℂ → ℝ)
    (s₀ s₁ κ p : ℝ), Metr c n s s₀ s₁ κ p := by
  classical
  obtain ⟨RX, hRX, hX⟩ := ann_bdd c
  obtain ⟨R₀, hR, m, η, L, hR₀, T, hT, hAL, hcK⟩ := D.exists_trap hn hcr RX
  have hη := T.pos
  let Y : Set ℂ := closedBall 0 RX ∩ (intK c)ᶜ
  have hY : IsCompact Y := (isCompact_closedBall _ _).inter_right (isOpen_intK c).isClosed_compl
  have hAnnY : Ann c ⊆ Y := fun z hz => ⟨mem_closedBall_zero_iff.2 (hX z hz), fun h => hz.1.ne'
      (interior_subset h : Gr c z = 0)⟩
  have hYL : ∀ z ∈ Y, z ∉ A → z ∉ L := fun z hz hzA h => (hT z h ((mem_closedBall_zero_iff.1
      hz.1).trans_lt hR)).elim hz.2 hzA
  have hAnnL : ∀ z ∈ Ann c, z ∉ L := fun z hz => hYL z (hAnnY hz) fun h => by
    have h1 : Gr c z = 0 := Gr_zero_of hn (B := ‖z‖) fun j => by rw [Function.iterate_mul,
        Function.iterate_fixed (D.fix z h)]
    exact hz.1.ne' h1
  -- the exponents
  have h1 : ∀ a, ∃ ρ κ : ℝ, a ∈ A → 0 < ρ ∧ 0 < κ ∧ ∀ z ∈ Ann c, ‖z - a‖ < ρ → 1 + κ * ‖(f c)^[n]
      z - z‖ ^ ((N a : ℝ) / (N a + 1)) ≤ ‖deriv (f c)^[n] z‖ := fun a => by
    by_cases ha : a ∈ A
    · obtain ⟨R₁, -, a1⟩ := D.sub_K hn ha
      obtain ⟨ρ, hρ, κ, hκ, a2⟩ := (D.par a ha).expand R₁
      refine ⟨ρ, κ, fun _ => ⟨hρ, hκ, fun z hz hza => ?_⟩⟩
      have h2 := a2 (z - a) hza fun h => hz.1.ne' (by have := a1 R₁ le_rfl _ h; rwa
          [add_sub_cancel] at this)
      have h3 : deriv (fun u => (f c)^[n] (a + u) - a) (z - a) = deriv (f c)^[n] z := by
        have h4 := ((iter_diff c n (a + (z - a))).hasDerivAt.comp_const_add a (z - a)).sub_const a
        rw [h4.deriv, add_sub_cancel]
      rwa [h3, add_sub_cancel, sub_sub_sub_cancel_right] at h2
    · exact ⟨0, 0, fun h => absurd h ha⟩
  choose ρf κf h1 using h1
  obtain ⟨r, hr, hrf⟩ := fin_min A ρf fun a ha => (h1 a ha).1
  obtain ⟨κ₁, hκ₁, hκf⟩ := fin_min A κf fun a ha => (h1 a ha).2.1
  set q : ℕ := ∑ a ∈ A, N a + 1 with hq
  set p : ℝ := (q : ℝ) / (q + 1) with hp
  have hq0 : (0 : ℝ) < q := by rw [hq]; positivity
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one (by positivity)]; linarith
  have hpa : ∀ a ∈ A, 0 < (N a : ℝ) / (N a + 1) ∧ (N a : ℝ) / (N a + 1) ≤ p := fun a ha => by
    have h2 : (0 : ℝ) < N a := by exact_mod_cast (D.par a ha).hN
    have h3 : (N a : ℝ) ≤ q := by
      have hsum := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) ha
      exact_mod_cast (by omega : N a ≤ q)
    refine ⟨by positivity, ?_⟩
    rw [hp, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  -- lower bounds away from `A`
  have hfar : ∀ t : ℝ, IsCompact (Y ∩ {z | ∀ a ∈ A, t ≤ ‖z - a‖}) := fun t => by
    refine hY.inter_right ?_
    have : {z : ℂ | ∀ a ∈ A, t ≤ ‖z - a‖} = ⋂ a ∈ A, {z : ℂ | t ≤ ‖z - a‖} := by ext; simp
    rw [this]; exact isClosed_biInter fun a _ => isClosed_le continuous_const (by fun_prop)
  have hnA : ∀ t > 0, ∀ z, (∀ a ∈ A, t ≤ ‖z - a‖) → z ∉ A := fun t ht z hz h => by
      have := hz z h; rw [sub_self, norm_zero] at this; linarith
  have hLne : L.Nonempty := ⟨((R₀ : ℝ) : ℂ), T.out _ (by rw [norm_real, Real.norm_of_nonneg
      hR₀.le])⟩
  obtain ⟨d, hd, hd'⟩ := pos_min (hfar r) (h := fun z => infDist z L) (continuous_infDist_pt L)
      fun z hz => (T.cl.notMem_iff_infDist_pos hLne).1 (hYL z hz.1 (hnA r hr z hz.2))
  have hSd : ∀ z ∈ Ann c, (∀ a ∈ A, r ≤ ‖z - a‖) → d ≤ Sz L z := fun z hz h => le_size T.out hd
      fun y hy hyL => by
    have h2 := infDist_le_dist_of_mem (x := z) hyL
    have h3 := hd' z ⟨hAnnY hz, h⟩
    rw [mem_ball'] at hy; linarith
  have h0K : (0 : ℂ) ∈ intK c := intK_pre (k := 1) (by simpa [f] using hcK)
  obtain ⟨m₀, hm₀, hm₀'⟩ := pos_min hY (h := fun z => ‖deriv (f c)^[n] z‖) ((iter_diff c
      n).contDiff.continuous_deriv le_rfl).norm fun z hz => by
    refine norm_pos_iff.2 fun h => hz.2 ?_
    rw [(FinOrb.iter_deriv c z n).deriv, Finset.prod_eq_zero_iff] at h
    obtain ⟨j, -, h⟩ := h
    exact intK_pre (k := j) (by rw [(mul_eq_zero.1 h).resolve_left two_ne_zero]; exact h0K)
  set σ := d * m₀ / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  -- near `A` the size is small
  have h2 : ∀ a, ∃ ρ : ℝ, a ∈ A → 0 < ρ ∧ ∀ z ∉ L, ‖z - a‖ < ρ → Sz L z ≤ σ / 2 := fun a => by
    by_cases ha : a ∈ A
    · obtain ⟨ρ, h3, h4⟩ := size_small T.out (hAL a ha) (half_pos hσ0); exact ⟨ρ, fun _ => ⟨h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose ρg h2 using h2
  obtain ⟨r₁, hr₁, hrg⟩ := fin_min A ρg fun a ha => (h2 a ha).1
  set r' := min r r₁ with hr'
  have hr'0 : 0 < r' := lt_min hr hr₁
  obtain ⟨g₀, hg₀, hg₀'⟩ := pos_min (hfar r') (h := fun z => ‖Gp A m z‖) (Gp_diff A
      m).continuous.norm fun z hz => by
    rw [Gp, norm_pos_iff, Finset.prod_ne_zero_iff]
    exact fun a ha => pow_ne_zero _ fun e => by
      have hza := hz.2 a ha
      rw [e, norm_zero] at hza
      linarith
  set θ := η * g₀ / (2 * R₀) with hθ
  have hθ0 : 0 < θ := by positivity
  set E := 2 * RX + 1 with hE
  have hE1 : 1 ≤ E := by linarith
  set κ := min (κ₁ / E) (min θ 1 / E) with hκ
  have hκ0 : 0 < κ := by positivity
  let s : ℂ → ℝ := fun z => if ∃ a ∈ A, ‖z - a‖ < r then max (Sz L z) σ else Sz L z
  have sS : ∀ z, Sz L z ≤ s z := fun z => by simp only [s]; split_ifs; exacts [le_max_left _ _,
      le_rfl]
  have sle : ∀ z ∈ Ann c, min d σ ≤ s z := fun z hz => by
    by_cases h : ∃ a ∈ A, ‖z - a‖ < r
    · simp only [s, ite_eq_left h]; exact (min_le_right _ _).trans (le_max_right _ _)
    · push Not at h
      exact (min_le_left _ _).trans ((hSd z hz h).trans (sS z))
  refine ⟨s, min d σ, 2 * R₀ + σ, κ, p, ⟨lt_min hd hσ0, hκ0, hp0, hp1, sle, fun z hz => ?_,
      fun z hz hFz => ?_⟩⟩
  · have := size_le T.out (hAnnL z hz)
    simp only [s]; split_ifs
    · exact max_le (by linarith) (by linarith)
    · linarith
  · set δ := ‖(f c)^[n] z - z‖ with hδ
    have hδ0 : 0 ≤ δ := norm_nonneg _
    have hδE : δ ≤ E := by
      have hsub := norm_sub_le ((f c)^[n] z) z
      have hz' := hX z hz
      have hFz' := hX _ hFz
      linarith
    have hFL := hAnnL _ hFz
    have hd0 := norm_pos_iff.2 (T.deriv_ne hFL)
    have hstep := T.size_step hFL
    set F' := ‖deriv (f c)^[n] z‖ with hF'
    have hSz0 : 0 ≤ Sz L z := le_csSup (adm_bdd T.out z) (adm_zero (hAnnL z hz))
    have hS1 : Sz L ((f c)^[n] z) ≤ F' * (Sz L z - η * ‖Gp A m z‖) :=
        by rw [← div_le_iff₀' hd0]; linarith
    have hs0 : 0 ≤ s z := hSz0.trans (sS z)
    -- the factor is at most `1 + min θ 1`
    have hE2 : 1 + κ * δ ^ p ≤ 1 + min θ 1 := by
      have h3 := rpow_cmp hδ0 hδE hE1 hp0 le_rfl hp1.le
      have h4 : δ ^ p ≤ E := by
        calc δ ^ p ≤ E ^ p := Real.rpow_le_rpow hδ0 hδE hp0.le
          _ ≤ E ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hE1 hp1.le
          _ = E := Real.rpow_one E
      have h5 : κ * δ ^ p ≤ min θ 1 / E * E := by gcongr; exact min_le_right _ _
      rw [div_mul_cancel₀ _ (by linarith)] at h5; linarith
    have hE0 : 0 < 1 + κ * δ ^ p := by positivity
    have t1 : min θ 1 ≤ θ := min_le_left _ _
    have t2 : min θ 1 ≤ 1 := min_le_right _ _
    -- the two values of `s (F z)`
    have T1 : Sz L ((f c)^[n] z) * (1 + κ * δ ^ p) ≤ s z * F' := by
      by_cases h : ∃ a ∈ A, ‖z - a‖ < r'
      · obtain ⟨a, ha, h⟩ := h
        have h3 := (h2 a ha).2 z (hAnnL z hz) (h.trans_le ((min_le_right _ _).trans (hrg a ha)))
        have h4 : σ ≤ s z := by
          simp only [s, ite_eq_left (show ∃ a ∈ A, ‖z - a‖ < r from ⟨a, ha, h.trans_le
              (min_le_left _ _)⟩)]; exact le_max_right _ _
        have h5 : Sz L ((f c)^[n] z) ≤ F' * (σ / 2) :=
          hS1.trans (by gcongr; have := mul_nonneg hη.le (norm_nonneg (Gp A m z)); linarith)
        calc _ ≤ F' * (σ / 2) * 2 := mul_le_mul h5 (by linarith) hE0.le (by positivity)
          _ = σ * F' := by ring
          _ ≤ s z * F' := by gcongr
      · push Not at h
        have h3 := hg₀' z ⟨hAnnY hz, h⟩
        have h4 : Sz L z * θ ≤ η * ‖Gp A m z‖ := by
          calc Sz L z * θ ≤ 2 * R₀ * θ := by gcongr; exact size_le T.out (hAnnL z hz)
            _ = η * g₀ := by rw [hθ]; field_simp
            _ ≤ _ := by gcongr
        have h5 : Sz L ((f c)^[n] z) ≤ F' * (Sz L z * (1 - θ)) := hS1.trans (by gcongr; linarith)
        have h6 : (1 - θ) * (1 + κ * δ ^ p) ≤ 1 := by
          rcases le_total θ 1 with h7 | h7
          · nlinarith
          · nlinarith
        calc _ ≤ F' * (Sz L z * (1 - θ)) * (1 + κ * δ ^ p) := by gcongr
          _ = F' * Sz L z * ((1 - θ) * (1 + κ * δ ^ p)) := by ring
          _ ≤ F' * Sz L z * 1 := by gcongr
          _ ≤ s z * F' := by rw [mul_one, mul_comm]; gcongr; exact sS z
    have T2 : σ * (1 + κ * δ ^ p) ≤ s z * F' := by
      by_cases h : ∃ a ∈ A, ‖z - a‖ < r
      · have h4 : σ ≤ s z := by simp only [s, ite_eq_left h]; exact le_max_right _ _
        obtain ⟨a, ha, h⟩ := h
        have h3 := (h1 a ha).2.2 z hz (h.trans_le (hrf a ha))
        have h5 := rpow_cmp hδ0 hδE hE1 (hpa a ha).1 (hpa a ha).2 hp1.le
        have h6 : κ * δ ^ p ≤ κf a * δ ^ ((N a : ℝ) / (N a + 1)) := by
          calc κ * δ ^ p ≤ κ₁ / E * (E * δ ^ ((N a : ℝ) / (N a + 1))) :=
              by gcongr; exact min_le_left _ _
            _ = κ₁ * δ ^ ((N a : ℝ) / (N a + 1)) := by field_simp
            _ ≤ _ := by gcongr; exact hκf a ha
        exact mul_le_mul h4 (by linarith) hE0.le hs0
      · push Not at h
        have h3 := (hSd z hz h).trans (sS z)
        have h4 : m₀ ≤ F' := hm₀' z (hAnnY hz)
        calc _ ≤ σ * 2 := by gcongr; linarith
          _ = d * m₀ := by rw [hσ]; ring
          _ ≤ s z * F' := by gcongr
    change (if ∃ a ∈ A, ‖(f c)^[n] z - a‖ < r then max (Sz L ((f c)^[n] z)) σ else Sz L ((f c)^[n]
        z)) * _ ≤ _
    split_ifs
    · rw [max_mul_of_nonneg _ _ hE0.le]; exact max_le T1 T2
    · exact T1

/--
**The Böttcher map extends continuously to the circle** if the critical values of `f_c^n` are
attracted to fixed points of `f_c^n` with multiplier one.
-/
theorem ext_para {Φ : ℂ → ℂ} (hΦ : Boettcher c Φ) (hn : 0 < n)
    (hA : ∀ a ∈ A, (f c)^[n] a = a ∧ HasDerivAt (f c)^[n] 1 a) (hcr : Crt c n A) :
    ∃ ψ : ℂ → ℂ,
      ContinuousOn ψ {z | 1 ≤ ‖z‖} ∧
        EqOn ψ Φ {z | 1 < ‖z‖} ∧ frontier {z | Gr c z = 0} ⊆ ψ '' sphere 0 1 :=
  by
  have h1 :
    ∀ a,
      ∃ (G : ℂ → ℂ) (N : ℕ) (B : ℂ), a ∈ A → Par (fun u => (f c)^[n] (a + u) - a) G N B :=
    fun a => by
    by_cases ha : a ∈ A
    · obtain ⟨N, g, hN, hg, hg0, he, -⟩ :=
        SatRoot.exists_expansion hn (hA a ha).1 (hA a ha).2
      refine ⟨g, N, g 0, fun _ => ⟨hN, hg0, hg, rfl, he.mono fun u hu => ?_⟩⟩
      linear_combination hu
    · exact ⟨id, 0, 0, fun h => absurd h ha⟩
  choose G N B h1 using h1
  obtain ⟨s, s₀, s₁, κ, p, M⟩ :=
    (show Loc c n A G N B from ⟨fun a ha => (hA a ha).1, h1⟩).exists_metr hn hcr
  exact ext_of_metric hΦ hn M

end MLC.ParaJ
