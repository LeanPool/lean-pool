/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevData
public import LeanPool.Hilbert16.Proof.Geometry.HeightControl
public import LeanPool.Hilbert16.Paper.ChebyshevLevels
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Algebraic corners of the source Chebyshev domain

Source: §2.1, Lemma `lem:geom` (3), lines 186–191.
DAG node: `G01I_ChebyshevIntersections`. These are the exact original factors.
Boundary charts and cyclic order are separate from the algebraic classification.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.ChebyshevGeometry
open Set ChebyshevData

/-- Algebraic intersection data for the original host, source §2.1 lines 186–191.
The width is characterized by the exact bottom level of B; the upper arrays enumerate
all intersections of A and B. No boundary parametrization is assumed. -/
structure AlgebraicCorners (s : ℕ) where
  /-- Positive abscissa of the right end of the host strip. -/
  halfWidth : ℝ
  halfWidth_gt_one : 1 < halfWidth
  width_level : q s halfWidth = 1 - H s bottomLevel
  sublevel : {x | q s x < 1 - H s bottomLevel} = Ioo (-halfWidth) halfWidth
  closed_sublevel : {x | q s x ≤ 1 - H s bottomLevel} = Icc (-halfWidth) halfWidth
  bottom_simple : deriv (q s) (-halfWidth) ≠ 0 ∧ deriv (q s) halfWidth ≠ 0
  /-- Largest abscissa in the designated compact region. -/
  upperX : Fin (2 * s) → Fin (2 * s) → ℝ
  upperX_injective : ∀ j, Function.Injective (upperX j)
  upperX_location : ∀ j k, upperX j k ∈ Ioo (-1) 1
  upperX_level : ∀ j k, q s (upperX j k) = 1 - level s j ^ 2
  upperX_simple : ∀ j k, deriv (q s) (upperX j k) ≠ 0
  upper_iff : ∀ p, (A s p = 0 ∧ B s p = 0) ↔
    ∃ j k, p = (upperX j k, level s j)
  upper_abscissas_distinct : Function.Injective
    (fun jk : Fin (2 * s) × Fin (2 * s) ↦ upperX jk.1 jk.2)
  bottom_iff : ∀ p, (B s p = 0 ∧ C p = 0) ↔
    p = (-halfWidth, bottomLevel) ∨ p = (halfWidth, bottomLevel)
  bottom_A_negative : ∀ p, B s p = 0 → C p = 0 → A s p < 0
  unused_bottom_pair : ∃ a : ℝ, halfWidth < a ∧ ∀ p,
    (A s p = 0 ∧ C p = 0) ↔ p = (-a, bottomLevel) ∨ p = (a, bottomLevel)
  unused_bottom_outside : ∀ p, A s p = 0 → C p = 0 →
    0 < B s p ∧ p ∉ boundary s

/-- All algebraic corners and the excluded bottom pair, source §2.1 lines 186–191.

Proof: Subtract A from B to obtain epsilon times R(y). Positivity of epsilon and
factorization of R identify y with exactly one source row. Each level 1-c_j² lies
in (0,1/4). Enumerate its finite fiber using `chebyshev_levels`; that theorem also
provides interior location and simplicity. Equality of two enumerated abscissas
forces equality of the positive row heights, then of their indices and fiber indices.
At y=c₀, B=0 has level 1-H(c₀)>3/4, hence exactly the exterior pair ±b. The higher
level 1-c₀² gives ±a with a>b by exterior strict monotonicity. At the first pair
A=c₀²-H(c₀)<0; at the second B=H(c₀)-c₀²>0. Continuity of B confines the closure
of the strict domain to B≤0 and excludes the second pair from its frontier. -/
theorem exists_algebraicCorners (s : ℕ) (hs : 2 ≤ s) : Nonempty (AlgebraicCorners s) := by
  classical
  obtain ⟨_, _, _, heps, _, _, hrow, hrowmono, _, _, _, _, _, _, _, _, _, _,
    hHlo, hHhi, _⟩ := heightControl s hs
  have hlevels := chebyshev_levels s (by omega)
  dsimp only at hlevels
  change Function.Even (q s) ∧ _ at hlevels
  have hqdef : (fun x ↦ (Polynomial.eval x (Polynomial.Chebyshev.T ℝ (s : ℤ)) / 2) ^ 2) =
      q s := rfl
  rw [hqdef] at hlevels
  have hfib := hlevels.2.2.1
  have hmono := hlevels.2.2.2.1
  have hext := hlevels.2.2.2.2.2.2.2
  have hR (y : ℝ) : (R s).eval y = 0 ↔ ∃ j, y = level s j := by
    simp [R, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have hulevel (j : Fin (2 * s)) : 0 < 1 - level s j ^ 2 ∧
      1 - level s j ^ 2 < 1 / 4 := by
    obtain ⟨hl, hu⟩ := hrow j
    constructor <;> nlinarith
  have henum (j : Fin (2 * s)) : ∃ x : Fin (2 * s) → ℝ,
      Function.Injective x ∧ (∀ k, q s (x k) = 1 - level s j ^ 2) ∧
      (∀ y, q s y = 1 - level s j ^ 2 → ∃ k, x k = y) := by
    obtain ⟨hfin, hcard, _⟩ := hfib _ (hulevel j).1 (hulevel j).2
    let E := {y : ℝ | q s y = 1 - level s j ^ 2}
    let : Fintype E := hfin.fintype
    have hc : Fintype.card E = 2 * s := by
      change E.ncard = 2 * s at hcard
      simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hcard
    let e : Fin (2 * s) ≃ E := (Fintype.equivFinOfCardEq hc).symm
    refine ⟨fun k ↦ (e k).val, ?_, fun k ↦ (e k).property, ?_⟩
    · intro k l h; exact e.injective (Subtype.ext h)
    · intro y hy
      exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  choose x hxinj hxlevel hxsurj using henum
  have hxloc (j k) := ((hfib _ (hulevel j).1 (hulevel j).2).2.2 _ (hxlevel j k)).1
  have hxsimple (j k) := ((hfib _ (hulevel j).1 (hulevel j).2).2.2 _
    (hxlevel j k)).2.1
  have hupper (p : ℝ × ℝ) : (A s p = 0 ∧ B s p = 0) ↔
      ∃ j k, p = (x j k, level s j) := by
    constructor
    · rintro ⟨ha, hb⟩
      have hz : (R s).eval p.2 = 0 := by
        have : epsilon s * (R s).eval p.2 = 0 := by
          dsimp [A, B, H] at ha hb; linarith
        exact (mul_eq_zero.mp this).resolve_left (ne_of_gt heps)
      obtain ⟨j, hj⟩ := (hR _).mp hz
      have hq : q s p.1 = 1 - level s j ^ 2 := by dsimp [A] at ha; rw [hj] at ha; linarith
      obtain ⟨k, hk⟩ := hxsurj j _ hq
      exact ⟨j, k, Prod.ext hk.symm hj⟩
    · rintro ⟨j, k, rfl⟩
      have hz := (hR (level s j)).mpr ⟨j, rfl⟩
      simp [A, B, H, hz, hxlevel]
  have habsc : Function.Injective (fun jk : Fin (2 * s) × Fin (2 * s) ↦ x jk.1 jk.2) := by
    rintro ⟨j, k⟩ ⟨l, m⟩ heq
    change x j k = x l m at heq
    have hv : level s j = level s l := by
      have hq := hxlevel j k
      rw [heq, hxlevel] at hq
      nlinarith [(hrow j).1, (hrow l).1]
    have hjl := hrowmono.injective hv
    subst l
    exact Prod.ext rfl (hxinj j heq)
  obtain ⟨b, hb, hqb, _, hbeq, hbsub, hbclosed, hbder⟩ :=
    hext (1 - H s bottomLevel) (by linarith)
  change q s b = 1 - H s bottomLevel at hqb
  change {x | q s x = 1 - H s bottomLevel} = {-b, b} at hbeq
  have hbottom (p : ℝ × ℝ) : (B s p = 0 ∧ C p = 0) ↔
      p = (-b, bottomLevel) ∨ p = (b, bottomLevel) := by
    have hx (z : ℝ) : q s z = 1 - H s bottomLevel ↔ z = -b ∨ z = b := by
      change z ∈ {x | q s x = 1 - H s bottomLevel} ↔ _
      rw [hbeq]; simp
    constructor
    · rintro ⟨hB, hC⟩
      have hy : p.2 = bottomLevel := by dsimp [C] at hC; linarith
      have hq : q s p.1 = 1 - H s bottomLevel := by dsimp [B] at hB; rw [hy] at hB; linarith
      exact (hx _).mp hq |>.imp (fun h ↦ Prod.ext h hy) (fun h ↦ Prod.ext h hy)
    · rintro (rfl | rfl) <;> simp only [B, C, sub_self, and_true]
      · have := (hx (-b)).mpr (Or.inl rfl); linarith
      · linarith
  have hneg (p : ℝ × ℝ) (hB : B s p = 0) (hC : C p = 0) : A s p < 0 := by
    have hy : p.2 = bottomLevel := by dsimp [C] at hC; linarith
    dsimp [A, B] at *
    rw [hy] at hB ⊢
    linarith
  obtain ⟨a, ha, hqa, _, haeq, _, _, _⟩ :=
    hext (1 - bottomLevel ^ 2) (by norm_num [bottomLevel])
  change q s a = 1 - bottomLevel ^ 2 at hqa
  change {x | q s x = 1 - bottomLevel ^ 2} = {-a, a} at haeq
  have hba : b < a := by
    by_contra! h
    have hle : q s a ≤ q s b := hmono.monotoneOn ha.le hb.le h
    linarith
  have hunused (p : ℝ × ℝ) : (A s p = 0 ∧ C p = 0) ↔
      p = (-a, bottomLevel) ∨ p = (a, bottomLevel) := by
    have hx (z : ℝ) : q s z = 1 - bottomLevel ^ 2 ↔ z = -a ∨ z = a := by
      change z ∈ {x | q s x = 1 - bottomLevel ^ 2} ↔ _
      rw [haeq]; simp
    constructor
    · rintro ⟨hA, hC⟩
      have hy : p.2 = bottomLevel := by dsimp [C] at hC; linarith
      have hq : q s p.1 = 1 - bottomLevel ^ 2 := by dsimp [A] at hA; rw [hy] at hA; linarith
      exact (hx _).mp hq |>.imp (fun h ↦ Prod.ext h hy) (fun h ↦ Prod.ext h hy)
    · rintro (rfl | rfl) <;> simp only [A, C, sub_self, and_true]
      · have := (hx (-a)).mpr (Or.inl rfl); linarith
      · linarith
  have hcont : Continuous (B s) := by
    unfold B H q f
    fun_prop
  have hclosure : closure (domain s) ⊆ {p | B s p ≤ 0} :=
    closure_minimal (fun p hp ↦ hp.2.1.le) (isClosed_le hcont continuous_const)
  have hout (p : ℝ × ℝ) (hA : A s p = 0) (hC : C p = 0) :
      0 < B s p ∧ p ∉ boundary s := by
    have hy : p.2 = bottomLevel := by dsimp [C] at hC; linarith
    have hB : 0 < B s p := by
      dsimp [A, B] at *; rw [hy] at hA ⊢; linarith
    exact ⟨hB, fun hp ↦ (not_le_of_gt hB) (hclosure (frontier_subset_closure hp))⟩
  exact ⟨⟨b, hb, hqb, hbsub, hbclosed, hbder, x, hxinj, hxloc, hxlevel, hxsimple,
    hupper, habsc, hbottom, hneg, ⟨a, hba, hunused⟩, hout⟩⟩

end Hilbert16.ChebyshevGeometry
