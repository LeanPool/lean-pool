/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Forks.Transfer

/-! # Stopping times for the activity tree -/

@[expose] public section

namespace Halving.Forks

open Finset Real

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)

include C in
theorem card_pos' : (0 : ℝ) < Fintype.card Φ := by
  rw [C.card_flags]; push_cast
  exact mul_pos (by exact_mod_cast C.hm) (by exact_mod_cast C.hF)

theorem stop_exists {τ : ℝ} (hτ : 1 ≤ τ * Fintype.card Φ) (f : Φ) :
    ∃ n, ((C.realTree.node n f).card : ℝ) ≤ τ * Fintype.card Φ :=
  ⟨C.D, by
    have : C.realTree.node C.D f = {f} := C.realTree.node_D f
    rw [this, Finset.card_singleton]; exact_mod_cast hτ⟩

/-- The stop d given by `Nat.find (C.stop_exists hτ f)`. -/
noncomputable def stopD {τ : ℝ} (hτ : 1 ≤ τ * Fintype.card Φ) (f : Φ) : ℕ :=
  Nat.find (C.stop_exists hτ f)

/-- The term given by `C.realTree.node (C.stopD hτ f) f`. -/
noncomputable def term {τ : ℝ} (hτ : 1 ≤ τ * Fintype.card Φ) (f : Φ) : Finset Φ :=
  C.realTree.node (C.stopD hτ f) f
variable {τ : ℝ} (hτ : 1 ≤ τ * Fintype.card Φ)

theorem stopD_spec (f : Φ) : ((C.term hτ f).card : ℝ) ≤ τ * Fintype.card Φ :=
  Nat.find_spec (C.stop_exists hτ f)

theorem stopD_min (f : Φ) {n : ℕ} (hn : n < C.stopD hτ f) :
    τ * Fintype.card Φ < (C.realTree.node n f).card := by
  have := Nat.find_min (C.stop_exists hτ f) hn
  push Not at this; exact this

theorem stopD_le_D (f : Φ) : C.stopD hτ f ≤ C.D :=
  Nat.find_min' (C.stop_exists hτ f) (by
    have : C.realTree.node C.D f = {f} := C.realTree.node_D f
    rw [this, Finset.card_singleton]; exact_mod_cast hτ)

theorem stopD_pos (hτ1 : τ < 1) (f : Φ) : 0 < C.stopD hτ f := by
  by_contra h
  push Not at h
  have h0 : C.stopD hτ f = 0 := by omega
  have := C.stopD_spec hτ f
  unfold term at this
  rw [h0, C.realTree.node_zero, Finset.card_univ] at this
  have hN := C.card_pos'
  nlinarith

theorem term_congr {f g : Φ} (hg : g ∈ C.term hτ f) :
    C.stopD hτ g = C.stopD hτ f ∧ C.term hτ g = C.term hτ f := by
  have hc : ∀ n, n ≤ C.stopD hτ f → C.realTree.node n g = C.realTree.node n f :=
    fun n hn => C.realTree.node_eq_of_mem_le hn hg
  have hle : C.stopD hτ g ≤ C.stopD hτ f := by
    apply Nat.find_min' (C.stop_exists hτ g)
    rw [hc _ le_rfl]; exact C.stopD_spec hτ f
  have hge : C.stopD hτ f ≤ C.stopD hτ g := by
    apply Nat.find_min' (C.stop_exists hτ f)
    rw [← hc _ hle]; exact C.stopD_spec hτ g
  have he : C.stopD hτ g = C.stopD hτ f := le_antisymm hle hge
  refine ⟨he, ?_⟩
  unfold term; rw [he]; exact hc _ le_rfl

theorem mem_term (f : Φ) : f ∈ C.term hτ f := C.realTree.mem_node _ _

theorem term_eq_iff {f g : Φ} : C.term hτ g = C.term hτ f ↔ g ∈ C.term hτ f := by
  constructor
  · intro h; rw [← h]; exact C.mem_term hτ g
  · intro h; exact (C.term_congr hτ h).2

/-- The sum over `f` of `Real.log (Fintype.card Φ / (C.term hτ f).card)`. -/
noncomputable def SE : ℝ := ∑ f, Real.log (Fintype.card Φ / (C.term hτ f).card)

/-- The last hop given by `C.realTree.inc (C.stopD hτ f - 1) f`. -/
noncomputable def lastHop (f : Φ) : ℝ := C.realTree.inc (C.stopD hτ f - 1) f

theorem SE_ge (hτ0 : 0 < τ) : Fintype.card Φ * Real.log (1 / τ) ≤ C.SE hτ := by
  unfold SE
  have e : ∑ _f : Φ, Real.log (1 / τ) = Fintype.card Φ * Real.log (1 / τ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← e]
  apply Finset.sum_le_sum
  intro f _
  have hN := C.card_pos'
  have hE : (0 : ℝ) < (C.term hτ f).card := by exact_mod_cast Finset.card_pos.mpr ⟨f,
      C.mem_term hτ f⟩
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ hτ0 hE]
  have := C.stopD_spec hτ f
  linarith

theorem log_term (hτ1 : τ < 1) (hτ0 : 0 < τ) (f : Φ) :
    Real.log (Fintype.card Φ / (C.term hτ f).card) < Real.log (1 / τ) + C.lastHop hτ f := by
  have hpos := C.stopD_pos hτ hτ1 f
  have hN := C.card_pos'
  set s := C.stopD hτ f with hs
  have hW := C.stopD_min hτ f (n := s - 1) (by omega)
  have hWp : (0 : ℝ) < (C.realTree.node (s - 1) f).card :=
      by exact_mod_cast C.realTree.node_card_pos _ _
  have hE : (0 : ℝ) < (C.term hτ f).card := by exact_mod_cast Finset.card_pos.mpr ⟨f,
      C.mem_term hτ f⟩
  unfold lastHop NodeTree.inc
  have hs1 : s - 1 + 1 = s := by omega
  rw [hs1]
  change Real.log (Fintype.card Φ / (C.term hτ f).card) < Real.log (1 / τ) +
    Real.log ((C.realTree.node (s - 1) f).card / (C.term hτ f).card)
  rw [Real.log_div hN.ne' hE.ne', Real.log_div hWp.ne' hE.ne', Real.log_div one_ne_zero hτ0.ne',
    Real.log_one]
  have : Real.log (Fintype.card Φ) < Real.log (1 / τ) +
      Real.log ((C.realTree.node (s - 1) f).card) := by
    rw [← Real.log_mul (by positivity) hWp.ne']
    apply Real.log_lt_log hN
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hτ0]
    linarith
  rw [Real.log_div one_ne_zero hτ0.ne', Real.log_one] at this
  linarith

theorem sum_lastHop (hτ1 : τ < 1) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    ∑ f, C.lastHop hτ f ≤ Fintype.card Φ * Real.log (1 / l) + C.RR l τ := by
  have hN := C.card_pos'
  have key : ∀ f, C.lastHop hτ f ≤ Real.log (1 / l) +
      ∑ n ∈ Finset.range C.D, (if τ * Fintype.card Φ < (C.realTree.node n f).card ∧
          C.realTree.rare l n f
        then C.realTree.inc n f else 0) := by
    intro f
    have hpos := C.stopD_pos hτ hτ1 f
    set s := C.stopD hτ f with hs
    have hsD : s - 1 < C.D := by have := C.stopD_le_D hτ f; omega
    have hpre := C.stopD_min hτ f (n := s - 1) (by omega)
    have hterms : ∀ n ∈ Finset.range C.D, 0 ≤ (if τ * Fintype.card Φ < (C.realTree.node n f).card ∧
        C.realTree.rare l n f then C.realTree.inc n f else 0) := by
      intro n _; split_ifs
      · exact inc_nonneg _ n f
      · exact le_rfl
    have hsingle := Finset.single_le_sum hterms (Finset.mem_range.mpr hsD)
    have hlog0 : 0 ≤ Real.log (1 / l) := Real.log_nonneg (by rw [le_div_iff₀ hl0]; linarith)
    by_cases hr : C.realTree.rare l (s - 1) f
    · rw [ite_eq_left ⟨hpre, hr⟩] at hsingle
      unfold lastHop; linarith
    · unfold NodeTree.rare at hr
      push Not at hr
      have hle : l * (C.realTree.node (s - 1) f).card ≤ (C.realTree.node s f).card := by
        have h1 := min_le_left ((C.realTree.node (s - 1 +
            1) f).card : ℝ) ((C.realTree.sib (s - 1) f).card)
        have hs1 : s - 1 + 1 = s := by omega
        rw [hs1] at hr h1
        linarith
      have hEp : (0 : ℝ) < (C.realTree.node s f).card :=
          by exact_mod_cast C.realTree.node_card_pos _ _
      have hWp : (0 : ℝ) < (C.realTree.node (s - 1) f).card :=
          by exact_mod_cast C.realTree.node_card_pos _ _
      have : C.lastHop hτ f ≤ Real.log (1 / l) := by
        unfold lastHop NodeTree.inc
        have hs1 : s - 1 + 1 = s := by omega
        rw [hs1]
        apply Real.log_le_log (by positivity)
        rw [div_le_div_iff₀ hEp hl0]
        linarith
      have hsum0 : 0 ≤ ∑ n ∈ Finset.range C.D, (if τ * Fintype.card Φ < (C.realTree.node n f).card ∧
          C.realTree.rare l n f then C.realTree.inc n f else 0) := Finset.sum_nonneg hterms
      linarith
  calc ∑ f, C.lastHop hτ f ≤ ∑ f, (Real.log (1 / l) + ∑ n ∈ Finset.range C.D,
        (if τ * Fintype.card Φ < (C.realTree.node n f).card ∧ C.realTree.rare l n f
          then C.realTree.inc n f else 0)) := Finset.sum_le_sum (fun f _ => key f)
    _ = Fintype.card Φ * Real.log (1 / l) + C.RR l τ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl

theorem SE_le (hτ1 : τ < 1) (hτ0 : 0 < τ) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    C.SE hτ ≤ Fintype.card Φ * (Real.log (1 / τ) + Real.log (1 / l)) + C.RR l τ := by
  have h1 : C.SE hτ ≤ ∑ f, (Real.log (1 / τ) + C.lastHop hτ f) := by
    unfold SE
    exact Finset.sum_le_sum (fun f _ => (C.log_term hτ hτ1 hτ0 f).le)
  have h2 := C.sum_lastHop hτ hτ1 hl0 hl1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  linarith

end FlagConfig

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)
variable {τ : ℝ} (hτ : 1 ≤ τ * Fintype.card Φ)

/-- The sum defining the sep in the flag config calculation. -/
noncomputable def SEP {Np : ℕ} (pt : Φ → Fin Np) : ℝ :=
  ∑ f, Real.log (((Finset.univ.filter (fun g => pt g = pt f)).card : ℝ) /
    (Finset.univ.filter (fun g => pt g = pt f ∧ C.term hτ g = C.term hτ f)).card)

theorem term_fiber (f : Φ) : Finset.univ.filter (fun g => C.term hτ g = C.term hτ f) =
    C.term hτ f := by
  ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact C.term_eq_iff hτ
theorem cond_indep {Np : ℕ} (pt : Φ → Fin Np)
    (hinj : ∀ f g, C.itv f = C.itv g → pt f = pt g → f = g) :
    ∑ f, (Real.log ((Finset.univ.filter (fun g => C.itv g = C.itv f ∧ C.term hτ g =
        C.term hτ f)).card : ℝ)
      + Real.log ((Finset.univ.filter (fun g => pt g = pt f ∧ C.term hτ g = C.term hτ f)).card : ℝ)
      - Real.log ((C.term hτ f).card : ℝ)) ≤ 0 := by
  classical
  set E := C.term hτ with hE
  have hq : ∀ f, (0 : ℝ) < (E f).card := fun f => by exact_mod_cast Finset.card_pos.mpr ⟨f,
      C.mem_term hτ f⟩
  set q : Finset Φ → Fin C.m × Fin Np → ℝ := fun e tp =>
    ((e.filter (fun h => C.itv h = tp.1)).card : ℝ) / e.card * (((e.filter (fun h => pt h =
        tp.2)).card : ℝ) / e.card)
    with hqdef
  have hfil1 : ∀ f, (E f).filter (fun h => C.itv h = C.itv f) =
      Finset.univ.filter (fun g => C.itv g = C.itv f ∧ E g = E f) := by
    intro f; ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← C.term_eq_iff hτ (f := f) (g := g)]; tauto
  have hfil2 : ∀ f, (E f).filter (fun h => pt h = pt f) =
      Finset.univ.filter (fun g => pt g = pt f ∧ E g = E f) := by
    intro f; ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← C.term_eq_iff hτ (f := f) (g := g)]; tauto
  have h := gibbs_cond (Finset.univ : Finset Φ) E (fun g => (C.itv g, pt g)) q
    (by
      intro f _
      simp only [hqdef]
      have h1 : (0 : ℝ) < ((E f).filter (fun h => C.itv h = C.itv f)).card := by
        exact_mod_cast Finset.card_pos.mpr ⟨f, by simp [C.mem_term hτ f, hE]⟩
      have h2 : (0 : ℝ) < ((E f).filter (fun h => pt h = pt f)).card := by
        exact_mod_cast Finset.card_pos.mpr ⟨f, by simp [C.mem_term hτ f, hE]⟩
      have := hq f
      positivity)
    (by
      intro f _
      have hsub : (Finset.univ.filter (fun g => E g = E f)).image (fun g => (C.itv g, pt g)) ⊆
          ((E f).image C.itv) ×ˢ ((E f).image pt) := by
        intro tp htp
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp htp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        have hgE : g ∈ E f := by rw [← hg]; exact C.mem_term hτ g
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hgE, Finset.mem_image_of_mem _ hgE⟩
      calc ∑ tp ∈ (Finset.univ.filter (fun g => E g = E f)).image (fun g => (C.itv g, pt g)),
          q (E f) tp
          ≤ ∑ tp ∈ ((E f).image C.itv) ×ˢ ((E f).image pt), q (E f) tp := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro tp _ _; simp only [hqdef]; positivity
        _ = (∑ t ∈ (E f).image C.itv, ((E f).filter (fun h => C.itv h = t)).card /
            ((E f).card : ℝ)) *
            (∑ P ∈ (E f).image pt, ((E f).filter (fun h => pt h = P)).card / ((E f).card : ℝ)) := by
            rw [Finset.sum_product, Finset.sum_mul_sum]
        _ = 1 := by
            have s1 : (∑ i ∈ (E f).image C.itv, (((E f).filter (fun h => C.itv h = i)).card : ℝ)) =
                (E f).card := by exact_mod_cast (Finset.card_eq_sum_card_image C.itv (E f)).symm
            have s2 : (∑ i ∈ (E f).image pt, (((E f).filter (fun h => pt h = i)).card : ℝ)) =
                (E f).card := by exact_mod_cast (Finset.card_eq_sum_card_image pt (E f)).symm
            rw [← Finset.sum_div, ← Finset.sum_div, s1, s2, div_self (hq f).ne', one_mul])
  have hX : ∀ f, Finset.univ.filter (fun g => E g = E f) = E f := C.term_fiber hτ
  have hXY : ∀ f, Finset.univ.filter (fun g => E g = E f ∧ (C.itv g, pt g) = (C.itv f, pt f)) =
      {f} := by
    intro f; ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h1, h2⟩; exact hinj g f h1 h2
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  simp only [hX, hXY, Finset.card_singleton, Nat.cast_one, div_one] at h
  have e : ∀ f, Real.log (1 / q (E f) (C.itv f, pt f)) = 2 * Real.log ((E f).card : ℝ)
      - Real.log ((Finset.univ.filter (fun g => C.itv g = C.itv f ∧ E g = E f)).card : ℝ)
      - Real.log ((Finset.univ.filter (fun g => pt g = pt f ∧ E g = E f)).card : ℝ) := by
    intro f
    simp only [hqdef]
    rw [hfil1, hfil2]
    have h1 : (0 : ℝ) < (Finset.univ.filter (fun g => C.itv g = C.itv f ∧ E g = E f)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨f, by simp⟩
    have h2 : (0 : ℝ) < (Finset.univ.filter (fun g => pt g = pt f ∧ E g = E f)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨f, by simp⟩
    have h3 := hq f
    rw [one_div, Real.log_inv, Real.log_mul (by positivity) (by positivity),
        Real.log_div h1.ne' h3.ne',
      Real.log_div h2.ne' h3.ne']
    ring
  rw [Finset.sum_congr rfl (fun f _ => e f)] at h
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

end FlagConfig

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)
variable {τ : ℝ} (hτ : 1 ≤ τ * Fintype.card Φ)

theorem IT_le {Np : ℕ} (hNp : 0 < Np) (pt : Φ → Fin Np) :
    ∑ f, Real.log ((Fintype.card Φ : ℝ) / (C.F * (Finset.univ.filter (fun g => pt g = pt f)).card))
      ≤ Fintype.card Φ * Real.log ((Np : ℝ) / C.F) := by
  have hN := C.card_pos'
  have hF : (0 : ℝ) < C.F := by exact_mod_cast C.hF
  have hNp' : (0 : ℝ) < Np := by exact_mod_cast hNp
  have hent := ent_le_log_card (Finset.univ : Finset Φ) pt
  have himg : (((Finset.univ : Finset Φ).image pt).card : ℝ) ≤ Np := by
    have := Finset.card_le_univ ((Finset.univ : Finset Φ).image pt)
    rw [Fintype.card_fin] at this; exact_mod_cast this
  have himg0 : (0 : ℝ) < ((Finset.univ : Finset Φ).image pt).card := by
    exact_mod_cast
      (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by exact_mod_cast hN))).image pt
      |>.card_pos
  have hlog : Real.log (((Finset.univ : Finset Φ).image pt).card) ≤ Real.log Np :=
    Real.log_le_log himg0 himg
  rw [Finset.card_univ] at hent
  have key : ∀ f, Real.log ((Fintype.card Φ : ℝ) / (C.F * (Finset.univ.filter (fun g => pt g =
      pt f)).card))
      = Real.log ((Fintype.card Φ : ℝ) / (Finset.univ.filter (fun g => pt g =
          pt f)).card) - Real.log C.F := by
    intro f
    have h2 : (0 : ℝ) < (Finset.univ.filter (fun g => pt g = pt f)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨f, by simp⟩
    rw [Real.log_div hN.ne' (by positivity), Real.log_mul hF.ne' h2.ne', Real.log_div hN.ne' h2.ne']
    ring
  rw [Finset.sum_congr rfl (fun f _ => key f), Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ,
    nsmul_eq_mul, Real.log_div hNp'.ne' hF.ne']
  nlinarith

theorem itv_meet_card {X : Finset Φ} {α β : ℝ} (hX : ∀ g, g ∈ X ↔ α ≤ C.S g ∧ C.S g < β) :
    ((X.image C.itv).card : ℝ) ≤ X.card / C.F + 2 := by
  classical
  have hF : (0 : ℝ) < C.F := by exact_mod_cast C.hF
  set M := X.image C.itv with hM
  set Full := M.filter (fun t => ∀ g, C.itv g = t → g ∈ X) with hFull
  set Part := M.filter (fun t => ¬ ∀ g, C.itv g = t → g ∈ X) with hPart
  have hsplit : (M.card : ℝ) = Full.card + Part.card := by
    have := Finset.card_filter_add_card_filter_not (s := M) (fun t => ∀ g, C.itv g = t → g ∈ X)
    exact_mod_cast this.symm
  have hPsub : Part ⊆ (Finset.univ.filter (fun t : Fin C.m => C.u t < α ∧ α ≤ C.v t)) ∪
      (Finset.univ.filter (fun t : Fin C.m => C.u t < β ∧ β ≤ C.v t)) := by
    intro t ht
    rw [hPart, Finset.mem_filter, hM, Finset.mem_image] at ht
    obtain ⟨⟨g, hgX, hgt⟩, hnot⟩ := ht
    push Not at hnot
    obtain ⟨g', hg't, hg'X⟩ := hnot
    have hg := (hX g).1 hgX
    have hg' : ¬ (α ≤ C.S g' ∧ C.S g' < β) := fun h => hg'X ((hX g').2 h)
    have h1 := C.hS g
    have h2 := C.hS g'
    rw [hgt] at h1
    rw [hg't] at h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : C.S g' < α
    · left; exact ⟨by linarith [h2.1], by linarith [hg.1, h1.2]⟩
    · right
      push Not at hlt
      have hb : β ≤ C.S g' := by
        by_contra h
        push Not at h
        exact hg' ⟨hlt, h⟩
      exact ⟨by linarith [h1.1, hg.2], by linarith [h2.2]⟩
  have hPc : (Part.card : ℝ) ≤ 2 := by
    have h1 := Finset.card_le_card hPsub
    have h2 := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (C.straddle_le_one α) (C.straddle_le_one β))
    exact_mod_cast h1.trans h2
  have hFc : (C.F : ℝ) * Full.card ≤ X.card := by
    have e : X.card = ∑ t ∈ M, (X.filter (fun g => C.itv g = t)).card :=
      Finset.card_eq_sum_card_image C.itv X
    have h1 : ∑ t ∈ Full, (X.filter (fun g => C.itv g = t)).card ≤
        ∑ t ∈ M, (X.filter (fun g => C.itv g = t)).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h2 : ∀ t ∈ Full, (X.filter (fun g => C.itv g = t)).card = C.F := by
      intro t ht
      rw [hFull, Finset.mem_filter] at ht
      rw [← C.hitv t]
      congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨ht.2 g h, h⟩⟩
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, ← e] at h1
    have h3 : ((Full.card * C.F : ℕ) : ℝ) ≤ X.card := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hFull' : (Full.card : ℝ) ≤ X.card / C.F := by
    rw [le_div_iff₀ hF]; linarith
  linarith

theorem term_itv_card (f : Φ) : (((C.term hτ f).image C.itv).card : ℝ) ≤ τ * C.m + 2 := by
  have hX : ∀ g, g ∈ C.term hτ f ↔
      C.θ + (cidx C.θ (C.stopD hτ f) (C.S f) : ℝ) * cw (C.stopD hτ f) ≤ C.S g ∧
      C.S g < C.θ + ((cidx C.θ (C.stopD hτ f) (C.S f) : ℝ) + 1) * cw (C.stopD hτ f) := by
    intro g
    unfold term
    rw [show C.realTree.node (C.stopD hτ f) f = Finset.univ.filter
      (fun j => cidx C.θ (C.stopD hτ f) (C.S j) = cidx C.θ (C.stopD hτ f) (C.S f)) from rfl]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact cidx_eq_iff
  have h1 := C.itv_meet_card hX
  have h2 := C.stopD_spec hτ f
  have hF : (0 : ℝ) < C.F := by exact_mod_cast C.hF
  have hN : (Fintype.card Φ : ℝ) = C.m * C.F := by rw [C.card_flags]; push_cast; ring
  have h3 : ((C.term hτ f).card : ℝ) / C.F ≤ τ * C.m := by
    rw [div_le_iff₀ hF]; rw [hN] at h2; linarith
  linarith

theorem HtE_le (hτ0 : 0 < τ) :
    ∑ f, Real.log (((C.term hτ f).card : ℝ) /
        (Finset.univ.filter (fun g => C.itv g = C.itv f ∧ C.term hτ g = C.term hτ f)).card)
      ≤ Fintype.card Φ * Real.log (τ * C.m + 2) := by
  classical
  have hm : (0 : ℝ) < C.m := by exact_mod_cast C.hm
  have hpos : (0 : ℝ) < τ * C.m + 2 := by positivity
  have h := gibbs_cond (Finset.univ : Finset Φ) (C.term hτ) C.itv (fun _ _ => 1 / (τ * C.m + 2))
    (fun f _ => by positivity)
    (by
      intro f _
      rw [Finset.sum_const, nsmul_eq_mul, C.term_fiber hτ f, mul_one_div, div_le_one hpos]
      exact C.term_itv_card hτ f)
  have e1 : ∀ f, Finset.univ.filter (fun g => C.term hτ g = C.term hτ f ∧ C.itv g = C.itv f) =
      Finset.univ.filter (fun g => C.itv g = C.itv f ∧ C.term hτ g = C.term hτ f) := by
    intro f
    apply Finset.filter_congr
    intro g _
    exact And.comm
  simp only [C.term_fiber hτ, e1, one_div_one_div] at h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h

theorem SEP_ge_itv {Np : ℕ} (pt : Φ → Fin Np)
    (hinj : ∀ f g, C.itv f = C.itv g → pt f = pt g → f = g) :
    ∑ f, Real.log ((Finset.univ.filter (fun g => pt g = pt f)).card : ℝ)
      - ∑ f, Real.log (((C.term hτ f).card : ℝ) /
          (Finset.univ.filter (fun g => C.itv g = C.itv f ∧ C.term hτ g = C.term hτ f)).card)
      ≤ C.SEP hτ pt := by
  have hci := C.cond_indep hτ pt hinj
  unfold SEP
  have key : ∀ f, Real.log ((Finset.univ.filter (fun g => pt g = pt f)).card : ℝ)
      - Real.log (((C.term hτ f).card : ℝ) /
          (Finset.univ.filter (fun g => C.itv g = C.itv f ∧ C.term hτ g = C.term hτ f)).card)
      - Real.log (((Finset.univ.filter (fun g => pt g = pt f)).card : ℝ) /
          (Finset.univ.filter (fun g => pt g = pt f ∧ C.term hτ g = C.term hτ f)).card)
      = Real.log ((Finset.univ.filter (fun g => C.itv g = C.itv f ∧ C.term hτ g =
          C.term hτ f)).card : ℝ)
        + Real.log ((Finset.univ.filter (fun g => pt g = pt f ∧ C.term hτ g =
            C.term hτ f)).card : ℝ)
        - Real.log ((C.term hτ f).card : ℝ) := by
    intro f
    have h1 : (0 : ℝ) < (C.term hτ f).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨f, C.mem_term hτ f⟩
    have h2 : (0 : ℝ) < (Finset.univ.filter (fun g => pt g = pt f)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨f, by simp⟩
    have h3 : (0 : ℝ) <
        (Finset.univ.filter (fun g => C.itv g = C.itv f ∧ C.term hτ g = C.term hτ f)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨f, by simp⟩
    have h4 : (0 : ℝ) <
        (Finset.univ.filter (fun g => pt g = pt f ∧ C.term hτ g = C.term hτ f)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨f, by simp⟩
    rw [Real.log_div h1.ne' h3.ne', Real.log_div h2.ne' h4.ne']
    ring
  have hsum := Finset.sum_congr rfl (fun f (_ : f ∈ (Finset.univ : Finset Φ)) => key f)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  linarith

theorem HtP_ge {Np : ℕ} (hNp : 0 < Np) (pt : Φ → Fin Np) :
    Fintype.card Φ * (Real.log C.m - Real.log ((Np : ℝ) / C.F)) ≤
      ∑ f, Real.log ((Finset.univ.filter (fun g => pt g = pt f)).card : ℝ) := by
  have h := C.IT_le hNp pt
  have hF : (0 : ℝ) < C.F := by exact_mod_cast C.hF
  have hm : (0 : ℝ) < C.m := by exact_mod_cast C.hm
  have hNe : (Fintype.card Φ : ℝ) = C.m * C.F := by rw [C.card_flags]; push_cast; ring
  have key : ∀ f, Real.log ((Fintype.card Φ : ℝ) /
      (C.F * (Finset.univ.filter (fun g => pt g = pt f)).card))
      = Real.log C.m - Real.log ((Finset.univ.filter (fun g => pt g = pt f)).card : ℝ) := by
    intro f
    have h2 : (0 : ℝ) < (Finset.univ.filter (fun g => pt g = pt f)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨f, by simp⟩
    rw [hNe, Real.log_div (by positivity) (by positivity), Real.log_mul hm.ne' hF.ne',
      Real.log_mul hF.ne' h2.ne']
    ring
  rw [Finset.sum_congr rfl (fun f _ => key f), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h
  nlinarith

end FlagConfig

end Halving.Forks
