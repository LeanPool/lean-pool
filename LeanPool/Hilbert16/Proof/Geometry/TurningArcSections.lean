/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevBranchCore
public import LeanPool.Hilbert16.Paper.ChebyshevLevels
public import LeanPool.Hilbert16.Proof.Geometry.SamplingData
public import LeanPool.Hilbert16.Proof.Geometry.HeightControl

/-! Explicit extreme-band arcs and their horizontal sections.
Source: §2.1, lines 179–193, and §2.3, lines 219–220.
DAG node: `G04B_TurningArcSections`. These sets are algebraic arcs; identifying
them with whole connected-component edges is a separate geometric obligation. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

/-- Decreasing Chebyshev partition, source §2.1. -/
def turningPartition (s i : ℕ) : ℝ := Real.cos ((i : ℝ) * Real.pi / (2 * (s : ℝ)))

/-- B arc around an odd turn, above the final switching row. -/
def topTurningArc (s : ℕ) (hs : 2 ≤ s) (i : Fin s) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (turningPartition s (2*i.val+2)) (turningPartition s (2*i.val)) ∧
    B s p = 0 ∧ level s ⟨2*s-1, by omega⟩ < p.2}

/-- B arc around an even interior turn, below the first switching row. -/
def valleyTurningArc (s : ℕ) (hs : 2 ≤ s) (i : Fin (s - 1)) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (turningPartition s (2*i.val+3)) (turningPartition s (2*i.val+1)) ∧
    B s p = 0 ∧ bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩}

/-- The two exterior B arcs below the first switching row; index zero is right. -/
def outerTurningArc (s : ℕ) (hs : 2 ≤ s) (i : Fin 2) : Set (ℝ × ℝ) :=
  {p | (if i.val = 0 then turningPartition s 1 < p.1
        else p.1 < turningPartition s (2*s-1)) ∧
    B s p = 0 ∧ bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩}

/-- A regular level has two points in a window of two consecutive branches.
Proof: take the unique root on each open branch. The middle partition point has
value zero or one quarter, so contributes no third root. Source §2.3, line 220. -/
theorem turningWindow_fiber (s : ℕ) (hs : 2 ≤ s) (k : ℕ) (hk : k + 2 ≤ 2 * s)
    (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∃ a b : ℝ, a ≠ b ∧
      {x | x ∈ Ioo (turningPartition s (k+2)) (turningPartition s k) ∧ q s x = u}
        = {a,b} := by
  obtain ⟨_, _, _, hval, hbranch⟩ := chebyshev_branch_core s hs
  obtain ⟨a, ha, huniqA⟩ := ((hbranch k (by omega)).2.2.2.2 u hu).1
  obtain ⟨b, hb, huniqB⟩ := ((hbranch (k+1) (by omega)).2.2.2.2 u hu).1
  change a ∈ Ioo (turningPartition s (k+1)) (turningPartition s k) ∧ q s a = u at ha
  change b ∈ Ioo (turningPartition s (k+2)) (turningPartition s (k+1)) ∧ q s b = u at hb
  have hba : b < a := hb.1.2.trans ha.1.1
  have hmiddle : q s (turningPartition s (k+1)) ≠ u := by
    rcases Nat.even_or_odd (k+1) with he | ho
    · have h := (hval (k+1) (by omega)).1 he
      change q s (turningPartition s (k+1)) = 1/4 at h
      rw [h]; exact ne_of_gt hu.2
    · have h := (hval (k+1) (by omega)).2 ho
      change q s (turningPartition s (k+1)) = 0 at h
      rw [h]; exact ne_of_lt hu.1
  refine ⟨a, b, ne_of_gt hba, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxu⟩
    rcases lt_trichotomy x (turningPartition s (k+1)) with hlt | heq | hgt
    · have heq : x = b := huniqB x ⟨⟨hx.1, hlt⟩, hxu⟩
      simp [heq]
    · exact (hmiddle (heq ▸ hxu)).elim
    · have heq : x = a := huniqA x ⟨⟨hgt, hx.2⟩, hxu⟩
      simp [heq]
  · intro hx
    rcases (show x = a ∨ x = b from hx) with rfl | rfl
    · exact ⟨⟨hb.1.1.trans hba, ha.1.2⟩, ha.2⟩
    · exact ⟨⟨hb.1.1, hba.trans ha.1.2⟩, hb.2⟩

/-- Both prescribed extreme B rows are regular q levels. Source §2.1 height
bounds H(0.89)>3/4 and H(0.97)<1 and §2.3, line 220. -/
theorem turningRow_levels (s : ℕ) (hs : 2 ≤ s) :
    (1 - H s (e s ⟨s, by omega⟩)) ∈ Ioo (0 : ℝ) (1/4) ∧
    (1 - H s (e s ⟨0, by omega⟩)) ∈ Ioo (0 : ℝ) (1/4) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlo,
    hmid, hhi, _⟩ := heightControl s hs
  simp only [e, show s ≠ 0 by omega, ↓reduceDIte]
  constructor <;> constructor <;> linarith

/-- Project a horizontal B section to its abscissas; the inverse appends its
fixed height. Source §2.3, line 220. -/
theorem horizontalBSection_ncard (s : ℕ) (X : Set ℝ) (y : ℝ) :
    {p : ℝ × ℝ | p.1 ∈ X ∧ B s p = 0 ∧ p.2 = y}.ncard =
      {x | x ∈ X ∧ q s x = 1 - H s y}.ncard := by
  have heq : {p : ℝ × ℝ | p.1 ∈ X ∧ B s p = 0 ∧ p.2 = y} =
      (fun x : ℝ ↦ (x,y)) '' {x | x ∈ X ∧ q s x = 1-H s y} := by
    ext p
    constructor
    · rintro ⟨hx,hB,hy⟩
      refine ⟨p.1, ⟨hx, ?_⟩, Prod.ext rfl hy.symm⟩
      dsimp [B] at hB
      rw [hy] at hB
      linarith
    · rintro ⟨x, ⟨hx,hq⟩, rfl⟩
      exact ⟨hx, by dsimp [B]; linarith, rfl⟩
  rw [heq, ncard_image_of_injective]
  exact fun a b h ↦ congrArg Prod.fst h

/-- Each top algebraic arc has exactly two intersections with the top row.
Proof: restrict the B equation to the row and apply turningWindow_fiber. -/
theorem topTurningArc_section (s : ℕ) (hs : 2 ≤ s) (i : Fin s) :
    (topTurningArc s hs i ∩ {p | p.2 = e s ⟨s, by omega⟩}).ncard = 2 := by
  let y := e s ⟨s, by omega⟩
  have hy : level s ⟨2*s-1, by omega⟩ < y := by
    have h := (heightControl s hs).2.2.2.2.2.2.1 ⟨2*s-1, by omega⟩
    have he : y = 97/100 := by simp [y, e, show s ≠ 0 by omega]
    rw [he]; linarith [h.2]
  obtain ⟨a,b,hab,heq⟩ := turningWindow_fiber s hs (2*i.val) (by omega)
    (1-H s y) (turningRow_levels s hs).1
  have hset : topTurningArc s hs i ∩ {p | p.2 = y} =
      {p : ℝ × ℝ | p.1 ∈ Ioo (turningPartition s (2*i.val+2))
        (turningPartition s (2*i.val)) ∧ B s p = 0 ∧ p.2 = y} := by
    ext p
    simp only [topTurningArc, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx,hB,_⟩,hy⟩; exact ⟨hx,hB,hy⟩
    · rintro ⟨hx,hB,hpy⟩; exact ⟨⟨hx,hB,hpy.symm ▸ hy⟩,hpy⟩
  rw [hset, horizontalBSection_ncard, heq, ncard_pair hab]

/-- Each lower valley arc has two intersections with the bottom sampling row.
Source §2.3, line 220; the row lies strictly between c₀ and c₁. -/
theorem valleyTurningArc_section (s : ℕ) (hs : 2 ≤ s) (i : Fin (s - 1)) :
    (valleyTurningArc s hs i ∩ {p | p.2 = e s ⟨0, by omega⟩}).ncard = 2 := by
  let y := e s ⟨0, by omega⟩
  have hy : bottomLevel < y ∧ y < level s ⟨0, by omega⟩ := by
    have h := (heightControl s hs).2.2.2.2.2.2.1 ⟨0, by omega⟩
    have he : y = 89/100 := by simp [y, e]
    rw [he]; constructor
    · norm_num [bottomLevel]
    · linarith [h.1]
  obtain ⟨a,b,hab,heq⟩ := turningWindow_fiber s hs (2*i.val+1) (by omega)
    (1-H s y) (turningRow_levels s hs).2
  have hset : valleyTurningArc s hs i ∩ {p | p.2 = y} =
      {p : ℝ × ℝ | p.1 ∈ Ioo (turningPartition s (2*i.val+3))
        (turningPartition s (2*i.val+1)) ∧ B s p = 0 ∧ p.2 = y} := by
    ext p
    simp only [valleyTurningArc, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx,hB,_⟩,hy⟩; exact ⟨hx,hB,hy⟩
    · rintro ⟨hx,hB,hpy⟩; exact ⟨⟨hx,hB,hpy.symm ▸ hy⟩,hpy⟩
  rw [hset, horizontalBSection_ncard, heq, ncard_pair hab]

/-- Outside the two innermost odd partition points there is one root per side
at each regular q level. All such roots lie in (-1,1), so extending the two
exterior arcs past ±1 does not introduce a further crossing. Source §2.3, line 220. -/
theorem outerWindow_fiber (s : ℕ) (hs : 2 ≤ s) (u : ℝ)
    (hu : u ∈ Ioo (0 : ℝ) (1 / 4)) :
    (∃! x : ℝ, turningPartition s 1 < x ∧ q s x = u) ∧
    (∃! x : ℝ, x < turningPartition s (2*s-1) ∧ q s x = u) := by
  obtain ⟨ht0,htend,_,_,hbranch⟩ := chebyshev_branch_core s hs
  change turningPartition s 0 = 1 at ht0
  change turningPartition s (2*s) = -1 at htend
  have hglob (x : ℝ) (hx : q s x = u) : x ∈ Ioo (-1 : ℝ) 1 :=
    ((chebyshev_levels s (by omega)).2.2.1 u hu.1 hu.2).2.2 x hx |>.1
  constructor
  · obtain ⟨a,ha,huq⟩ := ((hbranch 0 (by omega)).2.2.2.2 u hu).1
    change a ∈ Ioo (turningPartition s 1) (turningPartition s 0) ∧ q s a = u at ha
    refine ⟨a, ⟨ha.1.1,ha.2⟩, ?_⟩
    intro x hx
    apply huq x
    refine ⟨⟨hx.1, ?_⟩, hx.2⟩
    change x < turningPartition s 0
    rw [ht0]; exact (hglob x hx.2).2
  · obtain ⟨a,ha,huq⟩ := ((hbranch (2*s-1) (by omega)).2.2.2.2 u hu).1
    have hn : 2*s-1+1 = 2*s := by omega
    change a ∈ Ioo (turningPartition s (2*s-1+1)) (turningPartition s (2*s-1)) ∧ q s a = u at ha
    refine ⟨a, ⟨ha.1.2,ha.2⟩, ?_⟩
    intro x hx
    apply huq x
    refine ⟨⟨?_,hx.1⟩,hx.2⟩
    change turningPartition s (2*s-1+1) < x
    rw [hn,htend]; exact (hglob x hx.2).1

/-- Each exterior algebraic arc has exactly one bottom-row crossing.
Source §2.3, line 220. -/
theorem outerTurningArc_section (s : ℕ) (hs : 2 ≤ s) (i : Fin 2) :
    (outerTurningArc s hs i ∩ {p | p.2 = e s ⟨0, by omega⟩}).ncard = 1 := by
  let y := e s ⟨0, by omega⟩
  let X : Set ℝ := {x | if i.val = 0 then turningPartition s 1 < x
    else x < turningPartition s (2*s-1)}
  have hy : bottomLevel < y ∧ y < level s ⟨0, by omega⟩ := by
    have h := (heightControl s hs).2.2.2.2.2.2.1 ⟨0, by omega⟩
    have he : y = 89/100 := by simp [y,e]
    rw [he]; constructor
    · norm_num [bottomLevel]
    · linarith [h.1]
  have hset : outerTurningArc s hs i ∩ {p | p.2 = y} =
      {p : ℝ × ℝ | p.1 ∈ X ∧ B s p = 0 ∧ p.2 = y} := by
    ext p
    simp only [outerTurningArc, mem_inter_iff, mem_ofPred_eq, X]
    constructor
    · rintro ⟨⟨hx,hB,_⟩,hy⟩; exact ⟨hx,hB,hy⟩
    · rintro ⟨hx,hB,hpy⟩; exact ⟨⟨hx,hB,hpy.symm ▸ hy⟩,hpy⟩
  have hfib : ∃! x, x ∈ X ∧ q s x = 1-H s y := by
    have h := outerWindow_fiber s hs (1-H s y) (turningRow_levels s hs).2
    by_cases hi : i.val = 0
    · simpa [X,hi] using h.1
    · simpa [X,hi] using h.2
  obtain ⟨a,ha,huq⟩ := hfib
  rw [hset, horizontalBSection_ncard]
  apply ncard_eq_one.mpr
  refine ⟨a, ?_⟩
  ext x
  exact ⟨fun hx ↦ huq x hx, fun hx ↦ (show x = a from hx) ▸ ha⟩

/-- Distinct top windows give distinct arcs. Each has a section point and the
open windows are disjoint, even when their closures share an even turn. -/
theorem topTurningArc_injective (s : ℕ) (hs : 2 ≤ s) :
    Function.Injective (topTurningArc s hs) := by
  have hord := (chebyshev_branch_core s hs).2.2.1
  change StrictAntiOn (turningPartition s) (Icc 0 (2*s)) at hord
  have hneq (i j : Fin s) (hij : i < j) : topTurningArc s hs i ≠ topTurningArc s hs j := by
    intro heq
    have hne : (topTurningArc s hs i ∩ {p | p.2 = e s ⟨s, by omega⟩}).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      rw [topTurningArc_section s hs i]; omega
    obtain ⟨p,hp,_⟩ := hne
    have hpj : p ∈ topTurningArc s hs j := heq ▸ hp
    have hle : turningPartition s (2*j.val) ≤ turningPartition s (2*i.val+2) :=
      hord.antitoneOn ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by simpa using (show 2*i.val+2
        ≤ 2*j.val by omega))
    exact (not_lt_of_ge hle) (hp.1.1.trans hpj.1.2)
  intro i j heq
  rcases lt_trichotomy i j with h | h | h
  · exact (hneq i j h heq).elim
  · exact h
  · exact (hneq j i h heq.symm).elim

/-- Distinct lower valley windows give distinct arcs by the same disjoint-window
argument, with the odd partition points as window endpoints. -/
theorem valleyTurningArc_injective (s : ℕ) (hs : 2 ≤ s) :
    Function.Injective (valleyTurningArc s hs) := by
  have hord := (chebyshev_branch_core s hs).2.2.1
  change StrictAntiOn (turningPartition s) (Icc 0 (2*s)) at hord
  have hneq (i j : Fin (s-1)) (hij : i < j) : valleyTurningArc s hs i ≠ valleyTurningArc s hs
    j := by
    intro heq
    have hne : (valleyTurningArc s hs i ∩ {p | p.2 = e s ⟨0, by omega⟩}).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      rw [valleyTurningArc_section s hs i]; omega
    obtain ⟨p,hp,_⟩ := hne
    have hpj : p ∈ valleyTurningArc s hs j := heq ▸ hp
    have hle : turningPartition s (2*j.val+1) ≤ turningPartition s (2*i.val+3) :=
      hord.antitoneOn ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)
    exact (not_lt_of_ge hle) (hp.1.1.trans hpj.1.2)
  intro i j heq
  rcases lt_trichotomy i j with h | h | h
  · exact (hneq i j h heq).elim
  · exact h
  · exact (hneq j i h heq.symm).elim

/-- The two exterior arcs are distinct: their abscissas lie on opposite sides
of the first and last odd partition points. -/
theorem outerTurningArc_injective (s : ℕ) (hs : 2 ≤ s) :
    Function.Injective (outerTurningArc s hs) := by
  have hord := (chebyshev_branch_core s hs).2.2.1
  change StrictAntiOn (turningPartition s) (Icc 0 (2*s)) at hord
  have hle : turningPartition s (2*s-1) ≤ turningPartition s 1 :=
    hord.antitoneOn ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)
  have hneq : outerTurningArc s hs 0 ≠ outerTurningArc s hs 1 := by
    intro heq
    have hne : (outerTurningArc s hs 0 ∩ {p | p.2 = e s ⟨0, by omega⟩}).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      rw [outerTurningArc_section s hs 0]; omega
    obtain ⟨p,hp,_⟩ := hne
    have hpj : p ∈ outerTurningArc s hs 1 := heq ▸ hp
    have h0 : turningPartition s 1 < p.1 := by simpa [outerTurningArc] using hp.1
    have h1 : p.1 < turningPartition s (2*s-1) := by simpa [outerTurningArc] using hpj.1
    exact (not_lt_of_ge hle) (h0.trans h1)
  intro i j heq
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hneq heq).elim
  · exact (hneq heq.symm).elim
  · rfl

end Hilbert16.SamplingData
