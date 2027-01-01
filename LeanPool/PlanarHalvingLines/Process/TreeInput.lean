/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.SlopeTree
public import LeanPool.PlanarHalvingLines.Process.LocalMass

/-! # Tree inputs and parameters for the segment process -/

@[expose] public section

noncomputable section


namespace Halving
namespace TreeInput

open Finset Process SlopeTree Flags Forks Segments

open Classical in
/-- The seg par data used by `TreeInput`, carrying `lam0`, `α`, `γ`, `r0`, `K`. -/
structure SegPar where
  /-- The lam0 component of `SegPar`, of type `ℝ`. -/
  lam0 : ℝ
  /-- The `α` component of `SegPar`, of type `ℝ`. -/
  α : ℝ
  /-- The `γ` component of `SegPar`, of type `ℝ`. -/
  γ : ℝ
  /-- The r0 component of `SegPar`, of type `ℕ`. -/
  r0 : ℕ
  /-- The `K` component of `SegPar`, of type `ℕ`. -/
  K : ℕ
  /-- The `B` component of `SegPar`, of type `ℕ`. -/
  B : ℕ
  /-- The g1 component of `SegPar`, of type `ℝ`. -/
  g1 : ℝ
  /-- The lam component of `SegPar`, of type `ℝ`. -/
  Lam : ℝ
  /-- The `o` component of `SegPar`, of type `ℕ`. -/
  o : ℕ

open Classical in
/-- The b m given by `if l = 0 then 0 else o + 2 + (l - 1) * K`. -/
def bM (o K : ℕ) (l : ℕ) : ℕ := if l = 0 then 0 else o + 2 + (l - 1) * K

variable (M : TreeModel) (σ : SegPar)

open Classical in
/-- The pth given by `M.path σ.lam0 σ.α σ.γ σ.r0 g`. -/
abbrev pth (g : M.Φ) : PathData := M.path σ.lam0 σ.α σ.γ σ.r0 g

open Classical in
/-- The bpred given by `M.stop g ≤ i ∨ bM σ.o σ.K l ≤ (pth M σ g).mc (i + 1)`. -/
def bpred (l : ℕ) (g : M.Φ) (i : ℕ) : Prop :=
  M.stop g ≤ i ∨ bM σ.o σ.K l ≤ (pth M σ g).mc (i + 1)

open Classical in
/-- The dpt given by `Nat.find (show ∃ i, bpred M σ l g i from ⟨M.stop g, Or.inl le_rfl⟩)`. -/
def dpt (l : ℕ) (g : M.Φ) : ℕ :=
  Nat.find (show ∃ i, bpred M σ l g i from ⟨M.stop g, Or.inl le_rfl⟩)

open Classical in
/-- The c f given by `(dpt M σ l g, M.T.key (dpt M σ l g) g)`. -/
def cF (l : ℕ) (g : M.Φ) : ℕ × ℤ := (dpt M σ l g, M.T.key (dpt M σ l g) g)

open Classical in
theorem nearest_exists {α : Type} [MetricSpace α] (f : M.Φ → α) (s : α) :
    ∃ g : M.Φ, ∀ g', dist (f g) s ≤ dist (f g') s := by
  have hu : (univ : Finset M.Φ).Nonempty :=
    card_pos.mp (by rw [card_univ]; exact_mod_cast M.card_pos)
  obtain ⟨g, -, hg⟩ := univ.exists_min_image (fun g => dist (f g) s) hu
  exact ⟨g, fun g' => hg g' (mem_univ _)⟩

open Classical in
/-- The nearest given by `(nearest_exists M f s).choose`. -/
def nearest {α : Type} [MetricSpace α] (f : M.Φ → α) (s : α) : M.Φ :=
  (nearest_exists M f s).choose

open Classical in
private theorem nearest_eq {α : Type} [MetricSpace α] (f : M.Φ → α) (g : M.Φ) :
    f (nearest M f (f g)) = f g := by
  have h := (nearest_exists M f (f g)).choose_spec g
  rw [dist_self] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

open Classical in
/-- The cell a given by `cF M σ l (nearest M (fun g => M.F.flagSlope g.1) s)`. -/
def cellA (l : ℕ) (s : ℝ) : ℕ × ℤ :=
  cF M σ l (nearest M (fun g => M.F.flagSlope g.val) s)

open Classical in
/-- The parent a given by `cF M σ l (nearest M (M.T.key c.1) c.2)`. -/
def parentA (l : ℕ) (c : ℕ × ℤ) : ℕ × ℤ :=
  cF M σ l (nearest M (M.T.key c.1) c.2)

open Classical in
/-- The sc a given by `M.θ + 2 * (c.2 : ℝ) / 2 ^ c.1`. -/
def scA (c : ℕ × ℤ) : ℝ := M.θ + 2 * (c.2 : ℝ) / 2 ^ c.1

open Classical in
/-- The wc a given by `2 / 2 ^ c.1`. -/
def wcA (c : ℕ × ℤ) : ℝ := 2 / 2 ^ c.1

open Classical in
/-- The sel a data in the tree input construction. -/
def selA (k : ℕ) (p : Fin M.N) (c : ℕ × ℤ) : Bool :=
  decide (2 ≤ k ∧ ∃ g : M.Φ, M.pt g = p ∧ cF M σ k g = c ∧
    (pth M σ g).Sel σ.K σ.B σ.g1 (nuOf σ.α σ.g1) σ.Lam (dpt M σ k g))

open Classical in
/-- The oc hull given by `{s | ∃ a ∈ I, ∃ b ∈ I, a ≤ s ∧ s ≤ b}`. -/
def ocHull (I : Set ℝ) : Set ℝ := {s | ∃ a ∈ I, ∃ b ∈ I, a ≤ s ∧ s ≤ b}

open Classical in
theorem subset_ocHull (I : Set ℝ) : I ⊆ ocHull I := fun s hs => ⟨s, hs, s, hs, le_rfl, le_rfl⟩

open Classical in
theorem ordConnected_ocHull (I : Set ℝ) : (ocHull I).OrdConnected := by
  refine Set.ordConnected_iff.2 fun x hx y hy _ z hz => ?_
  obtain ⟨a, ha, -, -, hax, -⟩ := hx
  obtain ⟨-, -, b, hb, -, hyb⟩ := hy
  exact ⟨a, ha, b, hb, hax.trans hz.1, hz.2.trans hyb⟩

open Classical in
theorem ocHull_eq {I : Set ℝ} (hI : I.OrdConnected) : ocHull I = I := by
  refine Set.Subset.antisymm (fun s hs => ?_) (subset_ocHull I)
  obtain ⟨a, ha, b, hb, h1, h2⟩ := hs
  exact hI.out ha hb ⟨h1, h2⟩

open Classical in
theorem cidx_coarse_add (θ x y : ℝ) (d : ℕ) :
    ∀ k : ℕ, cidx θ (d + k) x = cidx θ (d + k) y → cidx θ d x = cidx θ d y
  | 0, h => h
  | k + 1, h => cidx_coarse_add θ x y d k (by
      rw [← cidx_succ θ (d + k) x, ← cidx_succ θ (d + k) y]
      exact congrArg (· / 2) h)

open Classical in
theorem cidx_coarse (θ x y : ℝ) {d d' : ℕ} (hdd : d ≤ d') (h : cidx θ d' x = cidx θ d' y) :
    cidx θ d x = cidx θ d y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdd
  exact cidx_coarse_add θ x y d k h

open Classical in
theorem bM_zero (o K : ℕ) : bM o K 0 = 0 := by simp [bM]

open Classical in
theorem bM_succ (o K l : ℕ) : bM o K (l + 1) = o + 2 + l * K := by simp [bM]

open Classical in
theorem bM_succ_succ (o K l : ℕ) : bM o K (l + 1 + 1) = bM o K (l + 1) + K := by
  rw [bM_succ, bM_succ]; ring

open Classical in
theorem bM_mono (o K l : ℕ) : bM o K l ≤ bM o K (l + 1) := by
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h; rw [bM_zero]; exact Nat.zero_le _
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rw [bM_succ, bM_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right K (Nat.le_succ m)) _
open Classical in
theorem bM_le_of_le (o K : ℕ) {l l' : ℕ} (h : l ≤ l') : bM o K l ≤ bM o K l' :=
  monotone_nat_of_le_succ (bM_mono o K) h

variable (M : TreeModel) (σ : SegPar)

open Classical in
theorem bpred_ex (l : ℕ) (g : M.Φ) : ∃ i, bpred M σ l g i := ⟨M.stop g, Or.inl le_rfl⟩

variable {M σ}

open Classical in
theorem dpt_spec (l : ℕ) (g : M.Φ) : bpred M σ l g (dpt M σ l g) := Nat.find_spec (bpred_ex M σ l g)

open Classical in
theorem dpt_min {l : ℕ} {g : M.Φ} {i : ℕ} (h : i < dpt M σ l g) : ¬ bpred M σ l g i :=
  Nat.find_min (bpred_ex M σ l g) h

open Classical in
theorem dpt_le {l : ℕ} {g : M.Φ} {i : ℕ} (h : bpred M σ l g i) : dpt M σ l g ≤ i :=
  Nat.find_min' (bpred_ex M σ l g) h

open Classical in
theorem dpt_le_stop (l : ℕ) (g : M.Φ) : dpt M σ l g ≤ M.stop g := dpt_le (Or.inl le_rfl)

open Classical in
theorem dpt_le_iff {l : ℕ} {g : M.Φ} {i : ℕ} (hi : i < M.stop g) :
    dpt M σ l g ≤ i ↔ bM σ.o σ.K l ≤ (pth M σ g).mc (i + 1) := by
  constructor
  · intro h
    rcases dpt_spec (σ := σ) l g with h1 | h1
    · omega
    · exact h1.trans ((pth M σ g).mc_mono (by omega))
  · intro h; exact dpt_le (Or.inr h)

open Classical in
theorem dpt_zero (g : M.Φ) : dpt M σ 0 g = 0 :=
  Nat.le_zero.1 (dpt_le (Or.inr (by rw [bM_zero]; exact Nat.zero_le _)))

open Classical in
theorem dpt_mono (l : ℕ) (g : M.Φ) : dpt M σ l g ≤ dpt M σ (l + 1) g := by
  apply dpt_le
  rcases dpt_spec (σ := σ) (l + 1) g with h | h
  · exact Or.inl h
  · exact Or.inr ((bM_mono _ _ l).trans h)

open Classical in
theorem dpt_mono' {l l' : ℕ} (h : l ≤ l') (g : M.Φ) : dpt M σ l g ≤ dpt M σ l' g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (dpt_mono (σ := σ) _ g)

open Classical in
theorem dpt_congr {l D : ℕ} {g g' : M.Φ} (h : M.flagTree.key D g' = M.flagTree.key D g)
    (hd : dpt M σ l g ≤ D) : dpt M σ l g' = dpt M σ l g := by
  have hk : ∀ i ≤ D, M.flagTree.key i g' = M.flagTree.key i g := fun i hi =>
      M.flagTree.key_eq_of_le hi h
  have hτ : ∀ i ≤ D, (i < M.stop g' ↔ i < M.stop g) := fun i hi => M.isStop i g g' (hk i hi)
  have hU : ∀ i ≤ D, (pth M σ g).mc (i + 1) = (pth M σ g').mc (i + 1) := fun i hi =>
    (M.flagTree.mc_congr M.stop σ.lam0 (M.good σ.lam0 σ.α σ.γ σ.r0) h (by omega)).symm
  apply le_antisymm
  · apply dpt_le
    rcases dpt_spec (σ := σ) l g with h1 | h1
    · left
      by_contra h2
      have h3 := (hτ _ hd).1 (not_le.1 h2)
      omega
    · right
      rw [← hU _ hd]; exact h1
  · by_contra hlt
    have hlt' : dpt M σ l g' < dpt M σ l g := not_le.1 hlt
    have hmin := dpt_min hlt'
    have hD : dpt M σ l g' ≤ D := hlt'.le.trans hd
    rcases dpt_spec (σ := σ) l g' with h1 | h1
    · apply hmin; left
      by_contra h2
      have h3 := (hτ _ hD).2 (not_le.1 h2)
      omega
    · apply hmin; right
      rw [hU _ hD]; exact h1

open Classical in
theorem dpt_eq_stop {l : ℕ} {g : M.Φ} (h : (pth M σ g).nM < bM σ.o σ.K l) :
    dpt M σ l g = M.stop g := by
  apply le_antisymm (dpt_le_stop l g)
  by_contra hlt'
  have hlt : dpt M σ l g < M.stop g := not_le.1 hlt'
  rcases dpt_spec (σ := σ) l g with h1 | h1
  · omega
  · have h2 := (pth M σ g).mc_mono (show dpt M σ l g + 1 ≤ M.stop g by omega)
    have e : (pth M σ g).nM = (pth M σ g).mc (M.stop g) := rfl
    omega

open Classical in
theorem dpt_eq_of_maj {l : ℕ} {g : M.Φ} {p : ℕ} (hp : p < M.stop g) (hmaj : (pth M σ g).maj p)
    (hmc : (pth M σ g).mc p + 1 = bM σ.o σ.K l) : dpt M σ l g = p := by
  apply le_antisymm (dpt_le (Or.inr (by rw [(pth M σ g).mc_succ_of_maj hmaj]; omega)))
  by_contra hlt'
  have hlt : dpt M σ l g < p := not_le.1 hlt'
  rcases dpt_spec (σ := σ) l g with h1 | h1
  · omega
  · have := (pth M σ g).mc_mono (show dpt M σ l g + 1 ≤ p by omega)
    omega

open Classical in
theorem dpt_maj {l : ℕ} {g : M.Φ} (hl : 1 ≤ bM σ.o σ.K l) (hlt : dpt M σ l g < M.stop g) :
    (pth M σ g).maj (dpt M σ l g) ∧ (pth M σ g).mc (dpt M σ l g) + 1 = bM σ.o σ.K l := by
  have h1 : bM σ.o σ.K l ≤ (pth M σ g).mc (dpt M σ l g + 1) := by
    rcases dpt_spec (σ := σ) l g with h | h
    · omega
    · exact h
  have h2 : (pth M σ g).mc (dpt M σ l g) < bM σ.o σ.K l := by
    rcases Nat.eq_zero_or_pos (dpt M σ l g) with h0 | h0
    · rw [h0, (pth M σ g).mc_zero]; omega
    · have hmin := dpt_min (σ := σ) (show dpt M σ l g - 1 < dpt M σ l g by omega)
      unfold bpred at hmin
      push Not at hmin
      rw [Nat.sub_add_cancel h0] at hmin
      exact hmin.2
  have h3 := (pth M σ g).mc_succ (dpt M σ l g)
  by_cases hm : (pth M σ g).maj (dpt M σ l g)
  · rw [ite_eq_left hm] at h3
    exact ⟨hm, by omega⟩
  · rw [ite_eq_right hm] at h3
    omega

variable (M σ)

open Classical in
theorem key_zero (g : M.Φ) : M.T.key 0 g = 0 := cidx_zero (M.C.rootS g).1 (M.C.rootS g).2

variable {M σ}

open Classical in
theorem cF_zero (g : M.Φ) : cF M σ 0 g = (0, 0) := by
  simp only [cF, dpt_zero, key_zero]

open Classical in
theorem cF_eq_iff_key (n : ℕ) (g f : M.Φ) :
    cF M σ n f = cF M σ n g ↔ M.flagTree.key (dpt M σ n g) f = M.flagTree.key (dpt M σ n g) g := by
  constructor
  · intro h
    have h1 : dpt M σ n f = dpt M σ n g := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [cF] at h2
    rw [h1] at h2
    exact h2
  · intro h
    have hd := dpt_congr h (le_refl (dpt M σ n g))
    unfold cF
    rw [hd]
    exact congrArg (Prod.mk (dpt M σ n g)) h

open Classical in
theorem cF_congr {l : ℕ} {g g' : M.Φ} (h : cF M σ (l + 1) g' = cF M σ (l + 1) g) :
    cF M σ l g' = cF M σ l g := by
  have h1 : dpt M σ (l + 1) g' = dpt M σ (l + 1) g := congrArg Prod.fst h
  have h2 : M.flagTree.key (dpt M σ (l + 1) g) g' = M.flagTree.key (dpt M σ (l + 1) g) g := by
    have := congrArg Prod.snd h
    dsimp only [cF] at this
    rw [h1] at this
    exact this
  have hd := dpt_congr h2 (dpt_mono (σ := σ) l g)
  simp only [cF]
  rw [hd]
  exact congrArg (Prod.mk (dpt M σ l g)) (M.flagTree.key_eq_of_le (dpt_mono (σ := σ) l g) h2)

variable (M σ)

open Classical in
/-- The ic a given by `Set.Ico (scA M c) (scA M c + wcA c)`. -/
def IcA (c : ℕ × ℤ) : Set ℝ := Set.Ico (scA M c) (scA M c + wcA c)

variable {M σ}

open Classical in
theorem cellA_flag (l : ℕ) (g : M.Φ) : cellA M σ l (M.F.flagSlope g.val) = cF M σ l g := by
  exact congrArg (cF M σ l) (flagSlope_inj M.F (nearest_eq M (fun g => M.F.flagSlope g.val) g))

open Classical in
theorem parentA_cF (l : ℕ) (g : M.Φ) : parentA M σ l (cF M σ (l + 1) g) = cF M σ l g := by
  let i := dpt M σ (l + 1) g
  let f := nearest M (M.T.key i) (M.T.key i g)
  have hk : M.flagTree.key i f = M.flagTree.key i g := nearest_eq M (M.T.key i) g
  exact cF_congr ((cF_eq_iff_key (σ := σ) (l + 1) g f).2 hk)

open Classical in
theorem cellA_zero (s : ℝ) : cellA M σ 0 s = (0, 0) :=
  cF_zero _

open Classical in
theorem cellA_parent (l : ℕ) (s : ℝ) : cellA M σ l s = parentA M σ l (cellA M σ (l + 1) s) :=
  (parentA_cF l _).symm

open Classical in
theorem wcA_pos (c : ℕ × ℤ) : 0 < wcA c := by unfold wcA; positivity
open Classical in
theorem mem_IcA_iff (c : ℕ × ℤ) (s : ℝ) : s ∈ IcA M c ↔ cidx M.θ c.1 s = c.2 := by
  have hw : (0 : ℝ) < cw c.1 := by unfold cw; positivity
  have e1 : scA M c = M.θ + (c.2 : ℝ) * cw c.1 := by unfold scA cw; ring
  have e2 : wcA c = cw c.1 := rfl
  rw [IcA, e1, e2, Set.mem_Ico, cidx, Int.floor_eq_iff, le_div_iff₀ hw, div_lt_iff₀ hw]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

open Classical in
theorem mem_IcA_cF (l : ℕ) (g : M.Φ) : M.F.flagSlope g.val ∈ IcA M (cF M σ l g) :=
  (mem_IcA_iff _ _).2 rfl

open Classical in
theorem cF_eq_of_mem {l : ℕ} {g g' : M.Φ} (hd : dpt M σ l g ≤ dpt M σ l g') {s : ℝ}
    (hs : s ∈ IcA M (cF M σ l g)) (hs' : s ∈ IcA M (cF M σ l g')) : cF M σ l g' = cF M σ l g := by
  rw [mem_IcA_iff] at hs hs'
  dsimp only [cF] at hs hs'
  have h1 : M.flagTree.key (dpt M σ l g) g' = M.flagTree.key (dpt M σ l g) g :=
    (cidx_coarse M.θ s (M.F.flagSlope g'.val) hd hs').symm.trans hs
  have h2 := dpt_congr h1 (le_refl (dpt M σ l g))
  simp only [cF]
  rw [h2]
  exact congrArg (Prod.mk (dpt M σ l g)) h1

open Classical in
theorem cell_disj_A (l : ℕ) (g g' : M.Φ)
    (h : cellA M σ l (M.F.flagSlope g.val) ≠ cellA M σ l (M.F.flagSlope g'.val)) :
    Disjoint (IcA M (cellA M σ l (M.F.flagSlope g.val)))
      (IcA M (cellA M σ l (M.F.flagSlope g'.val))) := by
  rw [cellA_flag, cellA_flag] at h ⊢
  rw [Set.disjoint_left]
  intro s hs hs'
  rcases le_total (dpt M σ l g) (dpt M σ l g') with hd | hd
  · exact h (cF_eq_of_mem hd hs hs').symm
  · exact h (cF_eq_of_mem hd hs' hs)

open Classical in
theorem cell_nest_A (l : ℕ) (g : M.Φ) :
    IcA M (cellA M σ (l + 1) (M.F.flagSlope g.val)) ⊆ IcA M (cellA M σ l
        (M.F.flagSlope g.val)) := by
  rw [cellA_flag, cellA_flag]
  intro s hs
  rw [mem_IcA_iff] at hs ⊢
  dsimp only [cF] at hs ⊢
  exact cidx_coarse M.θ s (M.F.flagSlope g.val) (dpt_mono (σ := σ) l g) hs

open Classical in
theorem selA_iff (l : ℕ) (g : M.Φ) :
    selA M σ (l + 1) (M.pt g) (cellA M σ (l + 1) (M.F.flagSlope g.val)) = true ↔
      1 ≤ l ∧ (pth M σ g).Sel σ.K σ.B σ.g1 (nuOf σ.α σ.g1) σ.Lam (dpt M σ (l + 1) g) := by
  rw [cellA_flag, selA, decide_eq_true_iff]
  constructor
  · rintro ⟨hl, g', hP, hc, hS⟩
    refine ⟨by omega, ?_⟩
    have hd : dpt M σ (l + 1) g' = dpt M σ (l + 1) g := congrArg Prod.fst hc
    have hk : M.flagTree.key (dpt M σ (l + 1) g') g = M.flagTree.key (dpt M σ (l + 1) g') g' := by
      have := congrArg Prod.snd hc
      dsimp only [cF] at this
      rw [hd] at this ⊢
      exact this.symm
    have hmem : g ∈ M.flagTree.cellP M.pt (dpt M σ (l + 1) g') g' :=
        (M.flagTree.mem_cellP M.pt).2 ⟨hP.symm, hk⟩
    have key := M.flagTree.sel_congr M.pt M.stop M.isStop σ.lam0 (M.good σ.lam0 σ.α σ.γ σ.r0)
      (fun i ω ω' h => M.flagTree.goodAt_congr M.pt σ.lam0 σ.α σ.γ σ.r0 h) hmem σ.K σ.B σ.g1
      (nuOf σ.α σ.g1) σ.Lam
    rw [← hd]
    exact key.2 hS
  · rintro ⟨hl, hS⟩
    exact ⟨by omega, g, rfl, rfl, hS⟩

variable (M σ)

open Classical in
/-- The numerical tree input used in the tree input estimate. -/
def treeInput : Input M.N M.Φ (ℕ × ℤ) where
  x := M.F.x
  y := M.F.y
  xy_inj := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact M.F.hx h.1
  μ := fun _ => 1 / (Fintype.card M.Φ : ℝ)
  μ_pos := fun _ => one_div_pos.2 M.card_pos
  μ_sum := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel M.card_pos.ne']
  P := M.pt
  S := fun g => M.F.flagSlope g.val
  cell := cellA M σ
  parent := parentA M σ
  cell_parent := cellA_parent
  cell_zero := fun s s' => by rw [cellA_zero, cellA_zero]
  sc := scA M
  wc := wcA
  sel := selA M σ
  r := fun I U => M.F.r (ocHull I) U

variable {M σ}

open Classical in
theorem treeInput_r_eq {I : Set ℝ} (hI : I.OrdConnected) (U : Finset (Fin M.N)) :
    (treeInput M σ).r I U = M.F.r I U := by
  change M.F.r (ocHull I) U = M.F.r I U
  rw [ocHull_eq hI]

section Proc

variable (π : Proc M.N M.Φ (ℕ × ℤ))

open Classical in
theorem hyp_A (hI : π.toInput = treeInput M σ) (hA : 1 ≤ π.A) : π.Hyp := by
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  exact
    { x_mem := fun p => ⟨(M.hx p).1.le, (M.hx p).2⟩
      A_ge := hA
      wc_pos := fun c => wcA_pos c
      mem_cell := fun l g => by
        change M.F.flagSlope g.val ∈ IcA M (cellA M σ l (M.F.flagSlope g.val))
        rw [cellA_flag]; exact mem_IcA_cF l g
      cell_disj := fun l g g' h => cell_disj_A l g g' h
      cell_nest := fun l g => cell_nest_A l g }

open Classical in
theorem fields_A (hI : π.toInput = treeInput M σ) :
    π.x = M.F.x ∧ π.y = M.F.y ∧ π.P = M.pt ∧ π.S = (fun f => M.F.flagSlope f.val) ∧
      π.μ = (fun _ => 1 / (Fintype.card M.Φ : ℝ)) ∧ π.sc = scA M ∧ π.wc = wcA := by
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open Classical in
theorem sel_iff_A (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ) :
    π.selected l g ↔
      1 ≤ l ∧ (pth M σ g).Sel σ.K σ.B σ.g1 (nuOf σ.α σ.g1) σ.Lam (dpt M σ (l + 1) g) := by
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  exact selA_iff l g

open Classical in
theorem cell_A (hI : π.toInput = treeInput M σ) (l : ℕ) (g : M.Φ) :
    π.cell l (π.S g) = cF M σ l g := by
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  exact cellA_flag l g

open Classical in
theorem R_eq5_2_A (hI : π.toInput = treeInput M σ) {d L E52 : ℝ}
    (h52 : ∀ (I : Set ℝ), I.OrdConnected → ∀ (U : Finset (Fin M.N)) (E : Finset (ℕ × Fin M.N)),
      (∀ f ∈ E, f ∈ M.F.flags → M.F.flagSlope f ∈ I ∧ f.2 ∈ U) → 0 < M.F.prob E →
      -Real.logb 2 (M.F.r I U) ≤ d * (-Real.logb 2 (M.F.prob E)) +
        (1 - d) * max (-Real.logb 2 (M.F.prob E) - L) 0 + E52) :
    π.R_eq5_2 d L E52 := by
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  intro I U E hE hpos
  set E' : Finset (ℕ × Fin M.N) := E.map (Function.Embedding.subtype _) with hE'
  have hprob : M.F.prob E' = ∑ g ∈ E, (1 / (Fintype.card M.Φ : ℝ)) := by
    have hsub : E' ∩ M.F.flags = E' := by
      apply Finset.inter_eq_left.2
      intro f hf
      obtain ⟨g, -, rfl⟩ := Finset.mem_map.1 hf
      exact g.property
    unfold FlagSetup.prob
    rw [hsub, Finset.card_map, sum_const, nsmul_eq_mul, M.card_Φ]
    push_cast
    ring
  have hE'' : ∀ f ∈ E', f ∈ M.F.flags → M.F.flagSlope f ∈ ocHull I ∧ f.2 ∈ U := by
    intro f hf _
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hf
    obtain ⟨h1, h2⟩ := hE g hg
    exact ⟨subset_ocHull I h1, h2⟩
  have hpos' : 0 < M.F.prob E' := by rw [hprob]; exact hpos
  have := h52 (ocHull I) (ordConnected_ocHull I) U E' hE'' hpos'
  rw [hprob] at this
  exact this

end Proc
open Classical in
theorem exists_rdata_A {p q : ℝ} (hp : 1 ≤ p) (h4 : Prop_eq2_1 p) (hq : p < q) :
    ∃ Cq Cv C8 : ℝ, 0 < Cq ∧ 0 < Cv ∧ 0 < C8 ∧
      ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ →
        π.Hyp → ∃ R : π.model.RData q Cq Cv C8, R.rr = π.rr := by
  obtain ⟨Cq, hCq, h10⟩ := flag_R_eq5_1 hp h4 hq
  obtain ⟨Cv, hCv, h13⟩ := flag_R_eq5_4
  obtain ⟨C8, hC8, h12⟩ := flag_R_eq5_3
  refine ⟨Cq, Cv, C8, hCq, hCv, hC8, fun M σ π hI hH => ?_⟩
  rcases π with ⟨I0, Pa, θ⟩
  obtain rfl : I0 = treeInput M σ := hI
  refine ⟨Proc.rdata _ hH ?_ ?_ ?_ ?_ ?_, rfl⟩
  · intro U I hI ι _ J hJ hJI hdisj
    have := h10 M.F U I hI ι J hJ hJI hdisj
    have e : ∀ i, ocHull (J i) = J i := fun i => ocHull_eq (hJ i)
    dsimp only [treeInput]
    simp only [e, ocHull_eq hI]
    exact this
  · intro I hI sI θ' hθ U x0 ρ hU A hA hθρ c0 K
    have := h13 M.F I hI sI θ' hθ U x0 ρ hU A hA hθρ c0 K
    dsimp only [treeInput]
    rw [ocHull_eq hI]
    exact this
  · intro I hI sI θ' hθ U X Y hX hY
    have := h12 M.F I hI sI θ' hθ U X Y hX hY
    dsimp only [treeInput]
    rw [ocHull_eq hI]
    exact this
  · intro g I U hS hP
    exact flag_r_pos M.F g.property (subset_ocHull I hS) hP
  · intro s
    exact flag_r_le_one M.F _

section Count

variable (π : Proc M.N M.Φ (ℕ × ℤ))

open Classical in
theorem sum_sel_ge (hI : π.toInput = treeInput M σ) (hK : 0 < σ.K) (n : ℕ) (g : M.Φ)
    (hn : (pth M σ g).nM < bM σ.o σ.K n) :
    M.nsel σ.lam0 σ.α σ.γ σ.r0 σ.K σ.B σ.g1 σ.Lam σ.o g ≤
      ∑ l ∈ range n, (if π.selected l g then (1 : ℝ) else 0) := by
  set D := pth M σ g with hD
  set A := (range D.n).filter fun p =>
    D.Sel σ.K σ.B σ.g1 (nuOf σ.α σ.g1) σ.Lam p ∧ (D.mc p - 1) % σ.K = σ.o with hA
  set Cs := (range n).filter fun l => π.selected l g with hCs
  have hnsel : M.nsel σ.lam0 σ.α σ.γ σ.r0 σ.K σ.B σ.g1 σ.Lam σ.o g = (A.card : ℝ) := rfl
  have hsum : ∑ l ∈ range n, (if π.selected l g then (1 : ℝ) else 0) = (Cs.card : ℝ) := by
    rw [hCs, Finset.sum_boole]
  have key : ∀ p ∈ A, D.maj p ∧ 1 ≤ (D.mc p - 1) / σ.K ∧
      bM σ.o σ.K ((D.mc p - 1) / σ.K + 1) = D.mc p + 1 := by
    intro p hp
    rw [hA, mem_filter] at hp
    obtain ⟨-, ⟨-, hgp, hmc, -⟩, hmod⟩ := hp
    have hdm := Nat.mod_add_div (D.mc p - 1) σ.K
    rw [hmod] at hdm
    refine ⟨hgp.1, ?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le hK).2 (by omega)
    · rw [bM_succ]
      have : (D.mc p - 1) / σ.K * σ.K = σ.K * ((D.mc p - 1) / σ.K) := mul_comm _ _
      omega
  have hAC : A.card ≤ Cs.card := by
    apply Finset.card_le_card_of_injOn (fun p => (D.mc p - 1) / σ.K)
    · intro p hp0
      have hp : p ∈ A := hp0
      obtain ⟨hmaj, hl, hb⟩ := key p hp
      rw [hA, mem_filter, mem_range] at hp
      obtain ⟨hpn, hS, -⟩ := hp
      have hdpt : dpt M σ ((D.mc p - 1) / σ.K + 1) g = p :=
        dpt_eq_of_maj hpn hmaj hb.symm
      change (D.mc p - 1) / σ.K ∈ Cs
      rw [hCs, mem_filter, mem_range]
      refine ⟨?_, (sel_iff_A π hI _ g).2 ⟨hl, by rw [hdpt]; exact hS⟩⟩
      by_contra hge
      have h1 := bM_le_of_le σ.o σ.K (show n ≤ (D.mc p - 1) / σ.K + 1 by omega)
      have h2 := D.mc_mono (show p + 1 ≤ D.n by exact hpn)
      rw [D.mc_succ_of_maj hmaj] at h2
      have e : D.nM = D.mc D.n := rfl
      omega
    · intro p hp0 p' hp0' he
      have hp : p ∈ A := hp0
      have hp' : p' ∈ A := hp0'
      obtain ⟨hmaj, -, hb⟩ := key p hp
      obtain ⟨hmaj', -, hb'⟩ := key p' hp'
      simp only at he
      rw [he] at hb
      exact D.eq_of_mc_eq hmaj hmaj' (by omega)
  rw [hnsel, hsum]
  exact_mod_cast hAC

open Classical in
theorem Nsel_ge (hI : π.toInput = treeInput M σ) (hK : 0 < σ.K) (n : ℕ)
    (hn : ∀ g, (pth M σ g).nM < bM σ.o σ.K n) :
    M.flagTree.E (M.nsel σ.lam0 σ.α σ.γ σ.r0 σ.K σ.B σ.g1 σ.Lam σ.o) ≤
      ∑ g, π.μ g * ∑ l ∈ range n, (if π.selected l g then (1 : ℝ) else 0) := by
  have hμ : ∀ g, π.μ g = M.flagTree.μ g := by
    intro g
    rw [show π.μ = (treeInput M σ).μ from congrArg Input.μ hI]
    rfl
  unfold FlagTree.E
  refine sum_le_sum fun g _ => ?_
  rw [hμ g]
  exact mul_le_mul_of_nonneg_left (sum_sel_ge π hI hK n g (hn g)) (M.flagTree.μ_pos g).le

end Count

section Ang

variable (π : Proc M.N M.Φ (ℕ × ℤ))

open Classical in
theorem mu_A (hI : π.toInput = treeInput M σ) (g : M.Φ) : π.μ g = M.flagTree.μ g := by
  rw [show π.μ = (treeInput M σ).μ from congrArg Input.μ hI]
  rfl

open Classical in
theorem stop_congr {g g' : M.Φ} (h : M.flagTree.key (M.stop g) g' = M.flagTree.key (M.stop g) g) :
    M.stop g' = M.stop g := by
  have hτ : ∀ i ≤ M.stop g, (i < M.stop g' ↔ i < M.stop g) :=
    fun i hi => M.isStop i g g' (M.flagTree.key_eq_of_le hi h)
  apply le_antisymm
  · by_contra h1
    exact lt_irrefl _ ((hτ _ le_rfl).1 (not_le.1 h1))
  · by_contra h1
    have h2 := not_le.1 h1
    exact lt_irrefl _ ((hτ _ h2.le).2 h2)

open Classical in
theorem cF_end {n : ℕ} {g : M.Φ} (hn : (pth M σ g).nM < bM σ.o σ.K n) :
    cF M σ n g = (M.stop g, M.flagTree.key (M.stop g) g) := by
  rw [cF, dpt_eq_stop hn]
  rfl

open Classical in
theorem cF_end_eq_iff {n : ℕ} (hn : ∀ g, (pth M σ g).nM < bM σ.o σ.K n) (g g' : M.Φ) :
    cF M σ n g' = cF M σ n g ↔ M.flagTree.key (M.stop g) g' = M.flagTree.key (M.stop g) g := by
  rw [cF_end (hn g), cF_end (hn g')]
  constructor
  · intro h
    have h1 : M.stop g' = M.stop g := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h2
    rw [h1] at h2
    exact h2
  · intro h
    rw [stop_congr h, h]

open Classical in
theorem aSum_A (hI : π.toInput = treeInput M σ) {n : ℕ} (hn : ∀ g, (pth M σ g).nM < bM σ.o σ.K n)
    (g : M.Φ) : π.model.aSum n g = ∑ i ∈ range (M.stop g), M.flagTree.J i g := by
  have hμ := mu_A π hI
  have hc := cell_A π hI
  have hpos : 0 < π.model.μ g := by rw [π.model_μ, hμ]; exact M.flagTree.μ_pos g
  rw [Rectangles.SegModel.aSum_eq _ n hpos]
  have ham : π.model.angF.am n g = M.flagTree.cm (M.stop g) g := by
    unfold Rectangles.Filt.am Rectangles.atomMass Rectangles.massOf
    unfold FlagTree.cm FlagTree.cmP FlagTree.mass FlagTree.cellP
    refine Finset.sum_congr ?_ (fun g' _ => hμ g')
    ext g'
    simp only [mem_filter, mem_univ, true_and, FlagTree.triv]
    change π.cell n (π.S g') = π.cell n (π.S g) ↔ M.flagTree.key (M.stop g) g' = M.flagTree.key
        (M.stop g) g
    rw [hc, hc]
    exact cF_end_eq_iff hn g g'
  rw [ham]
  have h1 := M.flagTree.sum_infoP FlagTree.triv (M.stop g) g
  rw [show M.flagTree.cmP FlagTree.triv 0 g = 1 from M.flagTree.cm_zero g, Real.logb_one,
      zero_sub] at h1
  exact h1.symm

open Classical in
theorem Theta_le_aSum_A (hI : π.toInput = treeInput M σ) {n : ℕ}
    (hn : ∀ g, (pth M σ g).nM < bM σ.o σ.K n) (g : M.Φ) : M.Θ ≤ π.model.aSum n g := by
  rw [aSum_A π hI hn g]
  have h1 := M.flagTree.sum_infoP FlagTree.triv (M.stop g) g
  rw [show M.flagTree.cmP FlagTree.triv 0 g = 1 from M.flagTree.cm_zero g, Real.logb_one,
      zero_sub] at h1
  have hcm : M.flagTree.cm (M.stop g) g ≤ (2 : ℝ) ^ (-M.Θ) := by
    rw [← M.thr_eq]
    have e : M.flagTree.cm (M.stop g) g =
        ((M.C.realTree.node (M.stop g) g).card : ℝ) / Fintype.card M.Φ :=
      cmP_triv_eq M.C (M.stop g) g
    rw [e, div_le_iff₀ M.card_pos, M.stop_eq]
    exact M.C.stopD_spec M.hτ g
  have hpos := M.flagTree.cmP_pos FlagTree.triv (M.stop g) g
  have h2 := Real.logb_le_logb_of_le one_lt_two hpos hcm
  rw [Real.logb_rpow two_pos (by norm_num)] at h2
  change M.Θ ≤ ∑ i ∈ range (M.stop g), M.flagTree.infoP FlagTree.triv i g
  rw [h1]
  linarith

open Classical in
theorem EaSum_A (hI : π.toInput = treeInput M σ) {n : ℕ} (hn : ∀ g, (pth M σ g).nM < bM σ.o σ.K n) :
    ∑ g, π.μ g * π.model.aSum n g = M.flagTree.E (fun f => ∑ i ∈ range (M.stop f),
        M.flagTree.J i f) := by
  unfold FlagTree.E
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [aSum_A π hI hn g, mu_A π hI g]

end Ang

end TreeInput
end Halving
