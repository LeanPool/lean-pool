/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Flags.Lemma52

/-! # Disjoint sweep intervals for the activity comparison -/

@[expose] public section

namespace Halving.Flags

open Finset

theorem exists_three_lt (s : Finset ℕ) (hs : 2 < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a < b ∧ b < c := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have h1 : 0 < ((s.erase (s.min' hne)).erase (s.max' hne)).card := by
    have := Finset.pred_card_le_card_erase (s := s) (a := s.min' hne)
    have := Finset.pred_card_le_card_erase (s := s.erase (s.min' hne)) (a := s.max' hne)
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp h1
  rw [Finset.mem_erase, Finset.mem_erase] at hb
  obtain ⟨hbM, hbm, hbs⟩ := hb
  exact ⟨_, Finset.min'_mem s hne, b, hbs, _, Finset.max'_mem s hne,
    lt_of_le_of_ne (Finset.min'_le s b hbs) (Ne.symm hbm),
    lt_of_le_of_ne (Finset.le_max' s b hbs) hbM⟩

theorem small_interval_bound (a a' c : ℕ) (ha : a ≤ c) (ha' : a' ≤ c)
    (h : ¬(c ≤ 2 * a ∧ c ≤ 2 * a')) : a * c ≤ 2 * (a * (c - a') + (c - a) * a') := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le ha'
  have e1 : a + b - a' = b' := by omega
  have e2 : a + b - a = b := by omega
  rw [e1, e2]
  rw [not_and_or] at h
  rcases h with h | h
  · push Not at h; nlinarith
  · push Not at h; nlinarith

namespace FlagSetup

variable {N : ℕ} (F : FlagSetup N)

/-- The interval given by `Set.Ioo (F.σ (F.u t)) (F.σ (F.v t))`. -/
def itv (t : ℕ) : Set ℝ := Set.Ioo (F.σ (F.u t)) (F.σ (F.v t))

theorem L_inter_sub_active {t : ℕ} (ht : t < F.m) (U : Finset (Fin N)) :
    F.L t ∩ U ⊆ F.active (F.itv t) ∩ U := by
  intro P hP
  rw [mem_inter] at hP ⊢
  refine ⟨?_, hP.2⟩
  obtain ⟨hx, hPo⟩ := F.exit_isEx ht hP.1
  obtain ⟨h1, h2⟩ := F.exit_mem ht hP.1
  have hm := F.exSlope_mem hx
  have hT := F.vT t ht
  rw [StepSys.mem_active]
  refine ⟨F.exit t P, (StepSys.mem_exSteps _).mpr ⟨hx, ?_, ?_⟩, Or.inl hPo⟩
  · exact (F.σ_le_σ h1 (by omega)).trans_lt hm.1
  · exact hm.2.trans_le (F.σ_le_σ (by omega) hT)

theorem itv_disjoint {t t' : ℕ} (ht : t < F.m) (ht' : t' < F.m) (hne : t ≠ t') :
    Disjoint (F.itv t) (F.itv t') := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := F.σ_le_σ (F.v_le_u h ht') ((F.uv t' ht').le.trans (F.vT t' ht'))
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd (hx.2.trans_le this) (not_lt.mpr hx'.1.le)
  · have := F.σ_le_σ (F.v_le_u h ht) ((F.uv t ht).le.trans (F.vT t ht))
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd (hx'.2.trans_le this) (not_lt.mpr hx.1.le)

theorem c_le_N (hm : 0 < F.m) : F.c ≤ N := by
  rw [← F.card_L hm]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

theorem cross_interval {t : ℕ} (ht : t < F.m) (U : Finset (Fin N)) :
    F.cross (F.u t) (F.v t) U = (((F.L t ∩ U).card * (F.c - (F.G t ∩ U).card) +
      (F.c - (F.L t ∩ U).card) * (F.G t ∩ U).card : ℕ) : ℝ) / ((N : ℝ) * F.c) := by
  have h1 := Finset.card_sdiff_add_card_inter (F.L t) U
  have h2 := Finset.card_sdiff_add_card_inter (F.G t) U
  rw [F.card_L ht] at h1
  rw [F.card_G ht] at h2
  have e1 : (F.L t \ U).card = F.c - (F.L t ∩ U).card := by omega
  have e2 : (F.G t \ U).card = F.c - (F.G t ∩ U).card := by omega
  unfold StepSys.cross
  change (((F.L t ∩ U).card * (F.G t \ U).card + (F.L t \ U).card * (F.G t ∩ U).card : ℕ) : ℝ) /
    ((N : ℝ) * (F.L t).card) = _
  rw [e1, e2, F.card_L ht]

open Classical in
theorem sum_cross_intervals_le (I : Set ℝ) (U : Finset (Fin N)) (hm : 0 < F.m) :
    ∑ t ∈ (range F.m).filter (fun t => Set.Icc (F.σ (F.u t)) (F.σ (F.v t)) ⊆ I),
      F.cross (F.u t) (F.v t) U ≤ F.B' I U := by
  classical
  rw [Finset.sum_filter]
  unfold B'
  have hρ0 : ∀ t, F.ρ (2 * t) = F.u t := fun t => by
    simp only [ρ]; rw [ite_eq_left (by omega)]; congr 1; omega
  have hρ1 : ∀ t, F.ρ (2 * t + 1) = F.v t := fun t => by
    simp only [ρ]; rw [ite_eq_right (by omega)]; congr 1; omega
  let emb : ℕ ↪ ℕ := ⟨fun t => 2 * t, fun a b h => by simpa using h⟩
  have hsub : (range F.m).map emb ⊆ range (2 * F.m - 1) := by
    intro s hs
    rw [Finset.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [Finset.mem_range] at ht ⊢
    change 2 * t < 2 * F.m - 1
    omega
  calc ∑ t ∈ range F.m, (if Set.Icc (F.σ (F.u t)) (F.σ (F.v t)) ⊆ I then
          F.cross (F.u t) (F.v t) U else 0)
      = ∑ s ∈ (range F.m).map emb, (if Set.Icc (F.σ (F.ρ s)) (F.σ (F.ρ (s + 1))) ⊆ I then
          F.cross (F.ρ s) (F.ρ (s + 1)) U else 0) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun t _ => ?_
        change _ = (if Set.Icc (F.σ (F.ρ (2 * t))) (F.σ (F.ρ (2 * t + 1))) ⊆ I then
          F.cross (F.ρ (2 * t)) (F.ρ (2 * t + 1)) U else 0)
        rw [hρ0, hρ1]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => by
        split_ifs <;> [exact F.cross_nonneg _ _ _; exact le_rfl])

end FlagSetup

theorem prob_le {p : ℝ} (h4 : Prop_eq2_1 p) {q : ℝ} (hq : p < q) (hq0 : 0 < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} (F : FlagSetup N) (I : Set ℝ), I.OrdConnected →
      ∀ (U : Finset (Fin N)) (E : Finset (ℕ × Fin N)),
      (∀ f ∈ E, f ∈ F.flags → F.flagSlope f ∈ I ∧ f.2 ∈ U) → 0 < F.m →
      F.prob E ≤ 2 * F.r I U / (F.m * F.b) + K * (F.r I U / F.b) ^ q / F.m := by
  obtain ⟨C, hC0, hC⟩ := StepSys.Xc_bound h4 hq hq0
  refine ⟨C * 2 ^ q + 1, by positivity, ?_⟩
  intro N F I hI U E hE hm
  classical
  have hcN := F.c_le_N hm
  have hc : 0 < F.c := F.c_pos
  have hN : 0 < N := lt_of_lt_of_le hc hcN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcr : (0 : ℝ) < F.c := by exact_mod_cast hc
  have hmr : (0 : ℝ) < F.m := by exact_mod_cast hm
  set A := (F.active I ∩ U).card with hA
  let Φ : ℕ → Finset (Fin N) := fun t => (F.L t).filter (fun P => P ∈ U ∧ F.flagSlope (t, P) ∈ I)
  let Cmp := (range F.m).filter (fun t => Set.Icc (F.σ (F.u t)) (F.σ (F.v t)) ⊆ I)
  let Tset := (range F.m).filter (fun t => ¬ Set.Icc (F.σ (F.u t)) (F.σ (F.v t)) ⊆ I ∧
      (Φ t).Nonempty)
  let Big := Cmp.filter (fun t => F.c ≤ 2 * (F.L t ∩ U).card ∧ F.c ≤ 2 * (F.G t ∩ U).card)
  have h1 : (E ∩ F.flags).card ≤ ∑ t ∈ range F.m, (Φ t).card := by
    have hsub : E ∩ F.flags ⊆ (range F.m).biUnion
        (fun t => (Φ t).map ⟨fun P => (t, P), fun a b h => by simpa using h⟩) := by
      intro f hf
      rw [Finset.mem_inter] at hf
      have hfl := F.mem_flags.mp hf.2
      obtain ⟨hS, hU⟩ := hE f hf.1 hf.2
      rw [Finset.mem_biUnion]
      refine ⟨f.1, Finset.mem_range.mpr hfl.1, Finset.mem_map.mpr ⟨f.2, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨hfl.2, hU, hS⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    exact le_of_eq (Finset.sum_congr rfl fun t _ => Finset.card_map _)
  have h2 : Tset.card ≤ 2 := by
    by_contra hc3
    push Not at hc3
    obtain ⟨t1, ht1, t2, ht2, t3, ht3, h12, h23⟩ := exists_three_lt Tset hc3
    simp only [Tset, Finset.mem_filter, Finset.mem_range] at ht1 ht2 ht3
    obtain ⟨P1, hP1⟩ := ht1.2.2
    obtain ⟨P3, hP3⟩ := ht3.2.2
    simp only [Φ, Finset.mem_filter] at hP1 hP3
    have hf1 : (t1, P1) ∈ F.flags := F.mem_flags.mpr ⟨ht1.1, hP1.1⟩
    have hf3 : (t3, P3) ∈ F.flags := F.mem_flags.mpr ⟨ht3.1, hP3.1⟩
    obtain ⟨w, hw, hwI⟩ := Set.not_subset.mp ht2.2.1
    have a1 := (F.flagSlope_mem hf1).2
    have a3 := (F.flagSlope_mem hf3).1
    have b1 := F.σ_le_σ (F.v_le_u h12 ht2.1) ((F.uv t2 ht2.1).le.trans (F.vT t2 ht2.1))
    have b2 := F.σ_le_σ (F.v_le_u h23 ht3.1) ((F.uv t3 ht3.1).le.trans (F.vT t3 ht3.1))
    exact hwI (hI.out hP1.2.2 hP3.2.2 ⟨by simp only at a1; linarith [hw.1],
      by simp only at a3; linarith [hw.2]⟩)
  have h3 : ∀ t ∈ range F.m, ((Φ t).card : ℝ) ≤
      (if t ∈ Cmp then ((F.L t ∩ U).card : ℝ) else 0) + (if t ∈ Tset then (A : ℝ) else 0) := by
    intro t ht
    by_cases hc1 : Set.Icc (F.σ (F.u t)) (F.σ (F.v t)) ⊆ I
    · have : t ∈ Cmp := Finset.mem_filter.mpr ⟨ht, hc1⟩
      rw [ite_eq_left this]
      have hsub : Φ t ⊆ F.L t ∩ U := fun P hP => by
        simp only [Φ, Finset.mem_filter] at hP; exact Finset.mem_inter.mpr ⟨hP.1, hP.2.1⟩
      have := Finset.card_le_card hsub
      have h0 : (0 : ℝ) ≤ (if t ∈ Tset then (A : ℝ) else 0) := by split_ifs <;> positivity
      have : ((Φ t).card : ℝ) ≤ (F.L t ∩ U).card := by exact_mod_cast this
      linarith
    · have hnC : t ∉ Cmp := fun h => hc1 (Finset.mem_filter.mp h).2
      rw [ite_eq_right hnC, zero_add]
      by_cases hne : (Φ t).Nonempty
      · have : t ∈ Tset := Finset.mem_filter.mpr ⟨ht, hc1, hne⟩
        rw [ite_eq_left this]
        have hsub : Φ t ⊆ F.active I ∩ U := by
          intro P hP
          simp only [Φ, Finset.mem_filter] at hP
          have htm := Finset.mem_range.mp ht
          obtain ⟨hx, hPo⟩ := F.exit_isEx htm hP.1
          refine Finset.mem_inter.mpr ⟨(StepSys.mem_active _).mpr ⟨F.exit t P,
            (StepSys.mem_exSteps _).mpr ⟨hx, hP.2.2⟩, Or.inl hPo⟩, hP.2.1⟩
        exact_mod_cast Finset.card_le_card hsub
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp only [Finset.card_empty, Nat.cast_zero]
        split_ifs <;> positivity
  have h4' : ∑ t ∈ range F.m, ((Φ t).card : ℝ) ≤
      ∑ t ∈ Cmp, ((F.L t ∩ U).card : ℝ) + 2 * A := by
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    have hT : (Finset.filter (fun t => t ∈ Tset) (range F.m)) = Tset := by
      ext t; simp only [Finset.mem_filter, Tset]; tauto
    have hCm : (Finset.filter (fun t => t ∈ Cmp) (range F.m)) = Cmp := by
      ext t; simp only [Finset.mem_filter, Cmp]; tauto
    rw [hT, hCm, Finset.sum_const, nsmul_eq_mul]
    have : (Tset.card : ℝ) ≤ 2 := by exact_mod_cast h2
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    nlinarith
  have h5 : ∀ t ∈ Cmp, ((F.L t ∩ U).card : ℝ) ≤
      (if t ∈ Big then (F.c : ℝ) else 0) + 2 * N * F.cross (F.u t) (F.v t) U := by
    intro t ht
    have htm : t < F.m := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have hcr0 := F.cross_nonneg (F.u t) (F.v t) U
    have hLc : (F.L t ∩ U).card ≤ F.c := (F.card_L htm) ▸ Finset.card_le_card
        Finset.inter_subset_left
    have hGc : (F.G t ∩ U).card ≤ F.c := (F.card_G htm) ▸ Finset.card_le_card
        Finset.inter_subset_left
    by_cases hB : t ∈ Big
    · rw [ite_eq_left hB]
      have : ((F.L t ∩ U).card : ℝ) ≤ F.c := by exact_mod_cast hLc
      nlinarith
    · rw [ite_eq_right hB, zero_add]
      have hnb : ¬(F.c ≤ 2 * (F.L t ∩ U).card ∧ F.c ≤ 2 * (F.G t ∩ U).card) := fun h =>
        hB (Finset.mem_filter.mpr ⟨ht, h⟩)
      have key := small_interval_bound _ _ _ hLc hGc hnb
      rw [F.cross_interval htm]
      have key' : (((F.L t ∩ U).card * F.c : ℕ) : ℝ) ≤ ((2 * ((F.L t ∩ U).card *
          (F.c - (F.G t ∩ U).card) + (F.c - (F.L t ∩ U).card) * (F.G t ∩ U).card) : ℕ) : ℝ) := by
        exact_mod_cast key
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      push_cast at key' ⊢
      nlinarith
  have h5' : ∑ t ∈ Cmp, ((F.L t ∩ U).card : ℝ) ≤ Big.card * F.c + 2 * N * F.B' I U := by
    refine (Finset.sum_le_sum h5).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hBf : Cmp.filter (fun t => t ∈ Big) = Big := by
      ext t; simp only [Finset.mem_filter, Big]; tauto
    rw [hBf]
    have := F.sum_cross_intervals_le I U hm
    have h2N : (0 : ℝ) ≤ 2 * N := by positivity
    nlinarith
  have h7 : (Big.card : ℝ) * ((F.c : ℝ) / 2) ^ q ≤ C * (N * F.r I U) ^ q := by
    have hJI : ∀ t : {t // t ∈ Big}, F.itv t.val ⊆ I := fun t => by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp t.property).1).2
      exact Set.Ioo_subset_Icc_self.trans this
    have htm : ∀ t : {t // t ∈ Big}, t.val < F.m := fun t =>
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp t.property).1).1
    have hdisj : Pairwise fun (t t' : {t // t ∈ Big}) => Disjoint (F.itv t.val) (F.itv t'.val) :=
      fun t t' h => F.itv_disjoint (htm t) (htm t') (fun e => h (Subtype.ext e))
    have hX := hC F.toStepSys U I hI {t // t ∈ Big} (fun t => F.itv t.val)
      (fun _ => Set.ordConnected_Ioo) hJI hdisj
    have hlow : ∀ t : {t // t ∈ Big}, (F.c : ℝ) / 2 ≤ F.Xc (F.itv t.val) U := by
      intro t
      have hb := (Finset.mem_filter.mp t.property).2.1
      have hsub := Finset.card_le_card (F.L_inter_sub_active (htm t) U)
      have : (F.c : ℝ) ≤ 2 * (F.L t.val ∩ U).card := by exact_mod_cast hb
      have : ((F.L t.val ∩ U).card : ℝ) ≤ (F.active (F.itv t.val) ∩ U).card := by
          exact_mod_cast hsub
      unfold StepSys.Xc
      have : (0 : ℝ) ≤ (F.crossSteps (F.itv t.val) U).card := Nat.cast_nonneg _
      linarith
    have hsum : (Big.card : ℝ) * ((F.c : ℝ) / 2) ^ q ≤ ∑ t : {t // t ∈ Big},
        F.Xc (F.itv t.val) U ^ q := by
      calc (Big.card : ℝ) * ((F.c : ℝ) / 2) ^ q = ∑ _t : {t // t ∈ Big}, ((F.c : ℝ) / 2) ^ q := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun t _ =>
            Real.rpow_le_rpow (by positivity) (hlow t) hq0.le
    have hXI : F.Xc I U ≤ N * F.r I U := by
      rw [F.r_eq, mul_add, mul_div_cancel₀ _ hNr.ne']
      have := F.B'_nonneg I U
      nlinarith
    have hXq : F.Xc I U ^ q ≤ (N * F.r I U) ^ q :=
      Real.rpow_le_rpow (F.Xc_nonneg I U) hXI hq0.le
    calc _ ≤ _ := hsum
      _ ≤ C * F.Xc I U ^ q := hX
      _ ≤ C * (N * F.r I U) ^ q := mul_le_mul_of_nonneg_left hXq hC0
  have hr0 := F.r_nonneg I U
  have hrA : (A : ℝ) / N + F.B' I U ≤ F.r I U := by
    unfold FlagSetup.r; have := F.Bm_nonneg I U; rw [hA]; linarith
  have hb : F.b = F.c / N := rfl
  have hBig : (Big.card : ℝ) ≤ C * 2 ^ q * (F.r I U / F.b) ^ q := by
    have hc2 : (0 : ℝ) < ((F.c : ℝ) / 2) ^ q := by positivity
    have hb0 : 0 ≤ F.b := by rw [hb]; positivity
    have hrb0 : 0 ≤ F.r I U / F.b := div_nonneg hr0 hb0
    have e0 : (N : ℝ) * F.r I U = ((F.c : ℝ) / 2) * (2 * (F.r I U / F.b)) := by
      rw [hb]; field_simp
    have e : (N * F.r I U) ^ q = ((F.c : ℝ) / 2) ^ q * (2 ^ q * (F.r I U / F.b) ^ q) := by
      rw [e0, Real.mul_rpow (by positivity) (mul_nonneg (by norm_num) hrb0),
        Real.mul_rpow (by norm_num) hrb0]
    rw [e] at h7
    have h7' : (Big.card : ℝ) * ((F.c : ℝ) / 2) ^ q ≤
        (C * 2 ^ q * (F.r I U / F.b) ^ q) * ((F.c : ℝ) / 2) ^ q := by
      calc _ ≤ _ := h7
        _ = _ := by ring
    exact le_of_mul_le_mul_right h7' hc2
  have hEc : ((E ∩ F.flags).card : ℝ) ≤ 2 * N * F.r I U + F.c * (C * 2 ^ q * (F.r I U /
      F.b) ^ q) := by
    have h1' : ((E ∩ F.flags).card : ℝ) ≤ ∑ t ∈ range F.m, ((Φ t).card : ℝ) := by
      exact_mod_cast h1
    have hAN : (A : ℝ) = N * ((A : ℝ) / N) := by field_simp
    have hcB := mul_le_mul_of_nonneg_left hBig hcr.le
    nlinarith
  unfold FlagSetup.prob
  rw [div_le_iff₀ (by positivity)]
  have hrb : 0 ≤ (F.r I U / F.b) ^ q := Real.rpow_nonneg (div_nonneg hr0 (by rw [hb]; positivity)) _
  have e1 : 2 * F.r I U / (F.m * F.b) * (F.m * F.c) = 2 * N * F.r I U := by
    rw [hb]; field_simp
  have e2 : (C * 2 ^ q + 1) * (F.r I U / F.b) ^ q / F.m * (F.m * F.c) =
      F.c * (C * 2 ^ q * (F.r I U / F.b) ^ q) + F.c * (F.r I U / F.b) ^ q := by
    field_simp
  rw [add_mul, e1, e2]
  have : (0 : ℝ) ≤ F.c * (F.r I U / F.b) ^ q := mul_nonneg hcr.le hrb
  linarith

open Filter in
theorem lemma5_2_eq5_2_unif {p : ℝ} (hp : 1 < p) (h4 : Prop_eq2_1 p) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∀ {N : ℕ} (F : FlagSetup N),
      F.m = m → (m : ℝ) ^ (-(1 / p + δ)) ≤ F.b → ∀ (I : Set ℝ), I.OrdConnected →
      ∀ (U : Finset (Fin N)) (E : Finset (ℕ × Fin N)),
      (∀ f ∈ E, f ∈ F.flags → F.flagSlope f ∈ I ∧ f.2 ∈ U) → 0 < F.prob E →
      -Real.logb 2 (F.r I U) ≤ (1 / p) * (-Real.logb 2 (F.prob E)) +
        (1 - 1 / p) * max (-Real.logb 2 (F.prob E) - Real.logb 2 m) 0 +
          ε * Real.logb 2 m := by
  intro ε hε
  set q := p + ε / 3 with hqdef
  have hpq : p < q := by linarith
  have hq0 : 0 < q := by linarith
  have hgap : 1 / p - 1 / q ≤ ε / 3 := by
    have hpq1 : 1 ≤ p * q := by nlinarith
    rw [div_sub_div _ _ (by linarith) (by linarith), div_le_iff₀ (by positivity)]
    have h3 : (0 : ℝ) ≤ ε / 3 := by positivity
    have := mul_le_mul_of_nonneg_left hpq1 h3
    rw [hqdef] at this ⊢
    nlinarith
  obtain ⟨K, hK0, hK⟩ := prob_le h4 hpq hq0
  have hlog : Tendsto (fun m : ℕ => Real.logb 2 m) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp ((hlog.eventually_ge_atTop
    ((2 + |Real.logb 2 (2 * K)| / q) / (ε / 3))).and (eventually_ge_atTop 1))
  refine ⟨ε / 3, by positivity, m0, fun m hm N F hFm hbm I hI U E hE hz => ?_⟩
  obtain ⟨h2m, hm1⟩ := hm0 m hm
  have hmF : 0 < F.m := by rw [hFm]; omega
  have key := hK F I hI U E hE hmF
  rw [hFm] at key
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hb0 : 0 < F.b := by
    have := F.c_le_N hmF
    unfold FlagSetup.b
    have hN : 0 < N := F.c_pos.trans_le (F.c_le_N hmF)
    exact div_pos (by exact_mod_cast F.c_pos) (by exact_mod_cast hN)
  have hz1 : F.prob E ≤ 1 := by
    unfold FlagSetup.prob
    rw [div_le_one (by have := F.c_pos; positivity)]
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := E) (s₂ := F.flags))
    rw [F.card_flags] at this
    exact_mod_cast this
  have hr0 := F.r_nonneg I U
  have hr : 0 < F.r I U := by
    rcases hr0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_div, Real.zero_rpow hq0.ne'] at key
      simp at key
      linarith
  have hmain := neglog_r_le p q K m F.b (F.r I U) (F.prob E) (ε / 3) hp hpq hK0 hmr
    hb0 hbm hr hz hz1 key
  have hL0 : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) hmr
  have h2' : 2 + |Real.logb 2 (2 * K)| / q ≤ ε / 3 * Real.logb 2 m := by
    rw [div_le_iff₀ (by positivity)] at h2m; linarith
  nlinarith [mul_le_mul_of_nonneg_right hgap hL0]

end Halving.Flags
