/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Topology.Algebra.Module.Cardinality
public import LeanPool.PlanarHalvingLines.SlopeTree.FlagTree
public import LeanPool.PlanarHalvingLines.Flags.Basic

/-! # Flags, root conditions and their slope intervals -/

@[expose] public section

noncomputable section

open Finset Real

namespace Halving.SlopeTree

open Segments Flags Forks

section Setup

variable {N : ℕ} (F : FlagSetup N)

open scoped Classical in
/-- The fl given by `{f : ℕ × Fin N // f ∈ F.flags}`. -/
abbrev Fl := {f : ℕ × Fin N // f ∈ F.flags}

open scoped Classical in
/-- The point f given by `f.1.2`. -/
def ptF (f : Fl F) : Fin N := f.val.2

open scoped Classical in
/-- The root ok given by `θ ≤ 0 ∧ 1 < θ + 2 ∧ ∀ j ≤ F.T, θ ≤ F.σ j ∧ F.σ j < θ + 2`. -/
def RootOK (θ : ℝ) : Prop := θ ≤ 0 ∧ 1 < θ + 2 ∧ ∀ j ≤ F.T, θ ≤ F.σ j ∧ F.σ j < θ + 2

open scoped Classical in
theorem flag_itv_lt (f : Fl F) : f.val.1 < F.m := (F.mem_flags.1 f.property).1

open scoped Classical in
theorem u_le_T {t : ℕ} (ht : t < F.m) : F.u t ≤ F.T := (F.uv t ht).le.trans (F.vT t ht)
open scoped Classical in
theorem flagSlope_root {θ : ℝ} (hθ : RootOK F θ) (f : Fl F) :
    θ ≤ F.flagSlope f.val ∧ F.flagSlope f.val < θ + 2 := by
  have h := F.flagSlope_mem f.property
  have ht := flag_itv_lt F f
  have h1 := hθ.2.2 (F.u f.val.1) (u_le_T F ht)
  have h2 := hθ.2.2 (F.v f.val.1) (F.vT f.val.1 ht)
  exact ⟨h1.1.trans h.1.le, h.2.trans h2.2⟩

open scoped Classical in
theorem flagSlope_inj : Function.Injective (fun f : Fl F => F.flagSlope f.val) := by
  intro f g hfg
  simp only at hfg
  unfold FlagSetup.flagSlope at hfg
  have hf := F.mem_flags.1 f.property
  have hg := F.mem_flags.1 g.property
  obtain ⟨hxf, hPf⟩ := F.exit_isEx hf.1 hf.2
  obtain ⟨hxg, hPg⟩ := F.exit_isEx hg.1 hg.2
  have hje : F.exit f.val.1 f.val.2 = F.exit g.val.1 g.val.2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hfg (F.exSlope_lt hxf hxg h).ne
    · exact absurd hfg (F.exSlope_lt hxg hxf h).ne'
  have hP : f.val.2 = g.val.2 := by rw [hPf, hPg, hje]
  have ht : f.val.1 = g.val.1 := by
    obtain ⟨a1, a2⟩ := F.exit_mem hf.1 hf.2
    obtain ⟨b1, b2⟩ := F.exit_mem hg.1 hg.2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := F.v_le_u h hg.1; omega
    · have := F.v_le_u h hf.1; omega
  exact Subtype.ext (Prod.ext ht hP)

open scoped Classical in
theorem rep_inj : Function.Injective (fun t : Fin F.m => F.σ (F.u t)) := by
  intro t t' h
  simp only at h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have h1 := F.uv t t.isLt
    have h2 := F.v_le_u (show (t : ℕ) < t' from hl) t'.isLt
    have := F.σ_lt_σ (show F.u t < F.u t' by omega) (u_le_T F t'.isLt)
    linarith
  · have h1 := F.uv t' t'.isLt
    have h2 := F.v_le_u (show (t' : ℕ) < t from hl) t.isLt
    have := F.σ_lt_σ (show F.u t' < F.u t by omega) (u_le_T F t.isLt)
    linarith

open scoped Classical in
theorem exists_sep_depth_unif {ι : Type*} [Finite ι] (x : ι → ℝ) (hx : Function.Injective x) :
    ∃ D : ℕ, ∀ D' : ℕ, D ≤ D' → ∀ θ : ℝ, ∀ i j, cidx θ D' (x i) = cidx θ D' (x j) → i = j := by
  let := Fintype.ofFinite ι
  set P := (Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2) with hP
  by_cases hPe : P = ∅
  · refine ⟨0, fun D' _ θ i j _ => ?_⟩
    by_contra hne
    have : (i, j) ∈ P := by rw [hP, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hne⟩
    rw [hPe] at this; simp at this
  have hPn : P.Nonempty := Finset.ne_empty_iff_nonempty.mp hPe
  set g := P.inf' hPn (fun p => |x p.1 - x p.2|) with hg
  have hgpos : 0 < g := by
    rw [hg, Finset.lt_inf'_iff]
    intro p hp
    simp only [hP, Finset.mem_filter] at hp
    exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hp.2 (hx h)))
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one (show 0 < g / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨D, fun D' hDD' θ i j hij => ?_⟩
  by_contra hne
  have hgap : g ≤ |x i - x j| := by
    have hmem : (i, j) ∈ P := by rw [hP, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hne⟩
    rw [hg]
    exact Finset.inf'_le (fun p : ι × ι => |x p.1 - x p.2|) hmem
  have mi := @mem_cell θ D' (x i)
  have mj := @mem_cell θ D' (x j)
  rw [hij] at mi
  have hw : cw D' < g := by
    have e : cw D' = 2 * (1 / 2) ^ D' := by unfold cw; rw [one_div_pow]; ring
    have hmono : (1 / 2 : ℝ) ^ D' ≤ (1 / 2) ^ D :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hDD'
    rw [e]; linarith
  have e2 : ((cidx θ D' (x j) : ℝ) + 1) * cw D' = (cidx θ D' (x j) : ℝ) * cw D' + cw D' := by ring
  have : |x i - x j| < cw D' := by
    rw [abs_lt]; constructor <;> linarith
  linarith

open scoped Classical in
theorem exists_sepD : ∃ D : ℕ,
    (∀ θ (f g : Fl F), cidx θ D (F.flagSlope f.val) = cidx θ D (F.flagSlope g.val) → f = g) ∧
    (∀ θ (t t' : Fin F.m), cidx θ D (F.σ (F.u t)) = cidx θ D (F.σ (F.u t')) → t = t') := by
  obtain ⟨D1, h1⟩ := exists_sep_depth_unif _ (flagSlope_inj F)
  obtain ⟨D2, h2⟩ := exists_sep_depth_unif _ (rep_inj F)
  exact ⟨max D1 D2, fun θ f g h => h1 _ (le_max_left _ _) θ f g h,
    fun θ t t' h => h2 _ (le_max_right _ _) θ t t' h⟩

open scoped Classical in
/-- The sep d given by `Classical.choose (exists_sepD F)`. -/
noncomputable def sepD : ℕ := Classical.choose (exists_sepD F)

open scoped Classical in
theorem sepD_spec : (∀ θ (f g : Fl F), cidx θ (sepD F) (F.flagSlope f.val) =
      cidx θ (sepD F) (F.flagSlope g.val) → f = g) ∧
    (∀ θ (t t' : Fin F.m), cidx θ (sepD F) (F.σ (F.u t)) = cidx θ (sepD F) (F.σ (F.u t')) →
      t = t') :=
  Classical.choose_spec (exists_sepD F)

open scoped Classical in
theorem hitv_aux (t : Fin F.m) :
    (Finset.univ.filter (fun f : Fl F => (⟨f.val.1, flag_itv_lt F f⟩ : Fin F.m) = t)).card =
      F.c := by
  rw [← F.card_L t.isLt]
  apply Finset.card_bij (fun f _ => f.val.2)
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hf
    have := (F.mem_flags.1 f.property).2
    rw [hf] at this; exact this
  · intro f hf g hg h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hf hg
    exact Subtype.ext (Prod.ext (hf.trans hg.symm) h)
  · intro P hP
    refine ⟨⟨((t : ℕ), P), F.mem_flags.2 ⟨t.isLt, hP⟩⟩, ?_, rfl⟩
    simp

open scoped Classical in
/-- The cfg data in the slope tree construction. -/
noncomputable def cfg (hm : 0 < F.m) (θ : ℝ) (hθ : RootOK F θ) : FlagConfig (Fl F) where
  m := F.m
  F := F.c
  hm := hm
  hF := F.c_pos
  u := fun t => F.σ (F.u t)
  v := fun t => F.σ (F.v t)
  disj := fun _t t' htt => F.σ_le_σ (F.v_le_u htt t'.isLt) (u_le_T F t'.isLt)
  itv := fun f => ⟨f.val.1, flag_itv_lt F f⟩
  hitv := fun t => hitv_aux F t
  S := fun f => F.flagSlope f.val
  hS := fun f => ⟨(F.flagSlope_mem f.property).1.le, (F.flagSlope_mem f.property).2.le⟩
  r := fun t => F.σ (F.u t)
  hr := fun t => ⟨le_rfl, F.σ_le_σ (F.uv t t.isLt).le (F.vT t t.isLt)⟩
  θ := θ
  rootS := fun f => flagSlope_root F hθ f
  rootr := fun t => hθ.2.2 _ (u_le_T F t.isLt)
  D := sepD F
  sepS := fun f g h => (sepD_spec F).1 θ f g h
  sepr := fun t t' h => (sepD_spec F).2 θ t t' h

variable (hm : 0 < F.m) (θ : ℝ) (hθ : RootOK F θ)

open scoped Classical in
theorem card_Fl : Fintype.card (Fl F) = F.m * F.c := by
  rw [Fintype.card_coe, F.card_flags]

open scoped Classical in
theorem c_le_N (hm' : 0 < F.m) : F.c ≤ N := by
  rw [← F.card_L hm']
  calc (F.L 0).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
    _ = N := by simp

open scoped Classical in
theorem ptF_inj (f g : Fl F) : (cfg F hm θ hθ).itv f = (cfg F hm θ hθ).itv g →
    ptF F f = ptF F g → f = g := by
  intro h1 h2
  simp only [cfg, Fin.mk.injEq] at h1
  exact Subtype.ext (Prod.ext h1 h2)

open scoped Classical in
theorem fiber_card_le (f : Fl F) :
    (univ.filter fun g : Fl F => ptF F g = ptF F f).card ≤ F.m := by
  have : (univ.filter fun g : Fl F => ptF F g = ptF F f).card ≤
      (univ : Finset (Fin F.m)).card := by
    apply Finset.card_le_card_of_injOn (fun g => (⟨g.val.1, flag_itv_lt F g⟩ : Fin F.m))
    · intro g _; simp
    · intro g hg g' hg' h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
      simp only [Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h (hg.trans hg'.symm))
  simpa using this

open scoped Classical in
theorem logb_le_two_pow (m : ℕ) : Real.logb 2 m ≤ 2 ^ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  have hm : (0 : ℝ) < m := by exact_mod_cast h
  have h1 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h2 : Real.logb 2 m ≤ m := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hm]
    have : (2 : ℝ) ^ (m : ℝ) = 2 ^ m := Real.rpow_natCast 2 m
    rw [this]; exact h1
  linarith

open scoped Classical in
theorem exists_good_shift (h18 : Eq32DiscHyp) (hσ : ∀ j ≤ F.T, 0 < F.σ j ∧ F.σ j < 1)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ θ : ℝ, ∃ hθ : RootOK F θ, ∀ {τ : ℝ} (hτ : 1 ≤ τ * Fintype.card (Fl F)),
      (tree (cfg F hm θ hθ)).E (fun f => ∑ i ∈ range ((cfg F hm θ hθ).stopD hτ f),
        if (tree (cfg F hm θ hθ)).Near (xn (cfg F hm θ hθ)) κ i f then
          (tree (cfg F hm θ hθ)).infoP (ptF F) i f else 0) ≤
        2 + 36 * κ * (1 + Real.logb 2 (1 / κ)) * Real.logb 2 F.m := by
  set D := sepD F with hD
  set J := D + F.m + 3 with hJ
  set Sf : Fl F → ℝ := fun g => F.flagSlope g.val with hSf
  set B : Set ℝ := Set.range (fun q : Fl F × ℤ => Sf q.1 / 2 - q.2 / 2 ^ J) with hB
  have hBc : B.Countable := Set.countable_range _
  obtain ⟨w₀, hw₀B, _⟩ := (hBc.dense_compl ℝ).exists_between
    (show (-1 : ℝ) < 0 by norm_num)
  set ω₀ : Fin 1 → ℝ := fun _ => w₀ with hω₀
  set D₀ : ℝ := Real.logb 2 F.m with hD₀
  have hmR : (0 : ℝ) < F.m := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < Fintype.card (Fl F) := by
    rw [card_Fl]; push_cast; exact mul_pos hmR (by exact_mod_cast F.c_pos)
  set R : ℝ := 36 * ((1 : ℕ) : ℝ) * κ * (1 + Real.logb 2 (1 / κ)) * D₀ +
    8 * ((1 : ℕ) : ℝ) * D₀ * 2 ^ D / 2 ^ J with hR
  have hflag : ∀ f : Fl F, (∑ a : Fin 1 → Fin (2 ^ J), ∑ j ∈ range D,
      Boundary.countedFull (condLaw Sf (ptF F) f) κ (dsh ω₀ J a) (zpt Sf f) j) /
        (2 ^ J) ^ 1 ≤ R := by
    intro f
    refine h18 (condLaw Sf (ptF F) f) (condLaw_mono Sf (ptF F) f)
      (condLaw_univ Sf (ptF F) f).le hκ0 hκ1 ω₀ (zpt Sf f) ?_ (by omega) ?_
    · have h1 : (2 : ℝ) ^ (-D₀) = 1 / F.m := by
        rw [Real.rpow_neg (by norm_num), hD₀, Real.rpow_logb (by norm_num) (by norm_num) hmR,
          one_div]
      rw [h1]
      exact condLaw_atom Sf (ptF F) f (by exact_mod_cast fiber_card_le F f)
    · intro c n h
      apply hw₀B
      refine ⟨(f, n), ?_⟩
      simp only [zpt, hω₀, hSf] at h ⊢
      linarith
  set X : (Fin 1 → Fin (2 ^ J)) → ℝ := fun a => ∑ f : Fl F,
    (∑ j ∈ range D, Boundary.countedFull (condLaw Sf (ptF F) f) κ (dsh ω₀ J a) (zpt Sf f) j) /
      Fintype.card (Fl F) with hX
  have hJpos : (0 : ℝ) < (2 ^ J) ^ 1 := by positivity
  have hsumX : ∑ a, X a ≤ ∑ _a : Fin 1 → Fin (2 ^ J), R := by
    have hcard : (Finset.univ : Finset (Fin 1 → Fin (2 ^ J))).card = (2 ^ J) ^ 1 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    simp only [hX]
    rw [Finset.sum_comm]
    have hf : ∀ f : Fl F, ∑ a : Fin 1 → Fin (2 ^ J), (∑ j ∈ range D,
        Boundary.countedFull (condLaw Sf (ptF F) f) κ (dsh ω₀ J a) (zpt Sf f) j) /
          Fintype.card (Fl F) ≤ R * (2 ^ J) ^ 1 / Fintype.card (Fl F) := by
      intro f
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ hNpos.le
      have := hflag f
      rw [div_le_iff₀ hJpos] at this
      exact this
    calc _ ≤ ∑ _f : Fl F, R * (2 ^ J) ^ 1 / Fintype.card (Fl F) := Finset.sum_le_sum fun f _ => hf f
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        push_cast
        field_simp
  obtain ⟨a, -, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsumX
  set w' : ℝ := dsh ω₀ J a 0 with hw'
  set n : ℤ := ⌈2 * w'⌉ with hn
  set θ : ℝ := 2 * w' - (n : ℝ) with hθdef
  have hθ0 : θ ≤ 0 := by
    have h1 : 2 * w' ≤ (n : ℝ) := Int.le_ceil (2 * w')
    linarith only [hθdef, h1]
  have hθ1 : 1 < θ + 2 := by
    have h2 : (n : ℝ) < 2 * w' + 1 := Int.ceil_lt_add_one (2 * w')
    linarith only [hθdef, h2]
  have hroot : RootOK F θ := by
    refine ⟨hθ0, hθ1, fun j hj => ?_⟩
    obtain ⟨h1, h2⟩ := hσ j hj
    exact ⟨hθ0.trans h1.le, h2.trans hθ1⟩
  refine ⟨θ, hroot, ?_⟩
  · intro τ hτ
    set C := cfg F hm θ hroot with hC
    have hshift : (fun _ : Fin 1 => C.θ / 2 + (n : ℝ) / 2) = dsh ω₀ J a := by
      funext c
      have hc : c = 0 := Subsingleton.elim c 0
      rw [hc]
      change θ / 2 + (n : ℝ) / 2 = w'
      rw [hθdef]
      ring
    have hper : ∀ f, (∑ i ∈ range (C.stopD hτ f),
        if (tree C).Near (xn C) κ i f then (tree C).infoP (ptF F) i f else 0) ≤
        (tree C).infoP (ptF F) 0 f + ∑ j ∈ range D,
          Boundary.countedFull (condLaw Sf (ptF F) f) κ (dsh ω₀ J a) (zpt Sf f) j := by
      intro f
      have := near_sum_le (ptF F) C hτ κ n f
      rw [hshift] at this
      exact this
    have hE0 := E_infoP_le_one (ptF F) C 0
    rw [E_eq] at hE0 ⊢
    have hsum : (∑ f, ∑ i ∈ range (C.stopD hτ f),
        if (tree C).Near (xn C) κ i f then (tree C).infoP (ptF F) i f else 0) /
          Fintype.card (Fl F) ≤
        (∑ f, (tree C).infoP (ptF F) 0 f) / Fintype.card (Fl F) + X a := by
      simp only [hX]
      rw [← Finset.sum_div, ← add_div, ← Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun f _ => hper f) hNpos.le
    have hRle : R ≤ 1 + 36 * κ * (1 + Real.logb 2 (1 / κ)) * D₀ := by
      have hpow : (2 : ℝ) ^ J = 2 ^ D * 2 ^ F.m * 8 := by
        rw [hJ, pow_add, pow_add]; norm_num
      have hD0 : D₀ ≤ 2 ^ F.m := logb_le_two_pow F.m
      have h2D : (0 : ℝ) < 2 ^ D := by positivity
      have h2m : (0 : ℝ) < 2 ^ F.m := by positivity
      have e : 8 * ((1 : ℕ) : ℝ) * D₀ * 2 ^ D / 2 ^ J = D₀ / 2 ^ F.m := by
        rw [hpow]; push_cast; field_simp
      have h3 : D₀ / 2 ^ F.m ≤ 1 := by rw [div_le_one h2m]; exact hD0
      rw [hR, e]
      push_cast
      linarith
    linarith

end Setup

end Halving.SlopeTree
