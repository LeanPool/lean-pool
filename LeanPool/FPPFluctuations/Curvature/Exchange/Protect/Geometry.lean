/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.One.Bounds
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii

/-! Geometry and arrangement locality for the four exchange intervals. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem protect_mark_exponent {h₀ : ℝ} (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    {k r : ℕ} (hk : 4 ≤ k) (hr : r ∈ markRadii h₀ k) :
    ∃ j : ℕ, r = 2 ^ (j + 1) * k ^ 19 ∧ (r : ℝ) ≤ (k : ℝ) ^ 20 := by
  obtain ⟨j, _, hrj, hlo, hhi⟩ := (mem_markRadii_iff h₀ k r).mp hr
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hbase : 1 ≤ (k : ℝ) ^ 20 := one_le_pow₀ (by linarith)
  have hrup : (r : ℝ) ≤ (k : ℝ) ^ 20 := hhi.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hbase (show 1 - h₀ / 8 ≤ 1 by linarith))
  cases j with
  | succ j => exact ⟨j, hrj, hrup⟩
  | zero =>
    have hh := Real.rpow_le_rpow_of_exponent_le hbase
      (show (39 / 40 : ℝ) ≤ 1 - h₀ / 4 by linarith)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hh
    norm_num at hh
    have hg : (1 : ℝ) < (k : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_lt_rpow (by linarith) (by norm_num)
    have hsplit : (k : ℝ) ^ (39 / 2 : ℝ) = (k : ℝ) ^ 19 * (k : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (k : ℝ) 19, ← Real.rpow_add (by positivity)]
      norm_num
    have hlt : (k : ℝ) ^ 19 < (k : ℝ) ^ (39 / 2 : ℝ) := by
      rw [hsplit]
      exact lt_mul_of_one_lt_right (by positivity) hg
    simp only [pow_zero, one_mul, hrj, Nat.cast_pow] at hlo
    exact (hlt.not_ge (hh.trans hlo)).elim

theorem protect_fourShells {L r j : ℕ} (hL : 0 < L)
    (hr : r = 2 ^ (j + 1) * L) {I : ℤ × ℤ} (hI : I ∈ fourShells L r) :
    I.1 < I.2 ∧ I ≠ (0, 1) ∧
      (((I.2 - I.1 : ℤ) : ℝ) * L ≤ r) ∧
      ((-(2 * (r : ℝ)) ≤ (I.1 : ℝ) * L ∧ (I.2 : ℝ) * L ≤ -((r : ℝ) / 2)) ∨
        ((r : ℝ) / 2 ≤ (I.1 : ℝ) * L ∧ (I.2 : ℝ) * L ≤ 2 * (r : ℝ))) := by
  have hdiv : r / L = 2 * 2 ^ j := by
    rw [hr, Nat.mul_div_cancel _ hL, pow_succ, mul_comm]
  have hdiv₂ : r / (2 * L) = 2 ^ j := by
    rw [hr, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
  have hdivZ : (r : ℤ) / (L : ℤ) = 2 * 2 ^ j := by exact_mod_cast hdiv
  have hrR : (r : ℝ) = 2 * ((2 : ℝ) ^ j * L) := by
    rw [hr]
    push_cast
    rw [pow_succ]
    ring
  have hp : (0 : ℤ) < 2 ^ j := by positivity
  have hq : (0 : ℝ) < (2 : ℝ) ^ j * L := by positivity
  simp only [fourShells, hdiv, hdiv₂, hdivZ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl | rfl <;>
    refine ⟨by dsimp only; omega, ?_, ?_, ?_⟩
  all_goals first
    | (intro h; have he := congrArg Prod.fst h; dsimp only at he; omega)
    | (simp only [Int.cast_sub, Int.cast_neg, Int.cast_mul,
        Int.cast_pow, Int.cast_ofNat, hrR]; nlinarith only [hq])
    | (simp only [Int.cast_neg, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, hrR]; first | left; constructor <;> nlinarith only [hq]
                                    | right; constructor <;> nlinarith only [hq])

private theorem protect_midpoint_shift (a : Vertex 1) (e : Edge 1) :
    (edgeMidpoint (edgeShift a e)).1 = (edgeMidpoint e).1 + (a.1 : ℝ) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    change ((↑(x.1 + a.1 + (y.1 + a.1) : ℤ) : ℝ) / 2) = (↑(x.1 + y.1 : ℤ) : ℝ) / 2 + a.1
    push_cast
    ring

private theorem protect_midpoint_bounds {L : ℕ} (hL : 1 ≤ L) (i : ℤ)
    (e : Edge 1) (he : InLayer L i e) :
    (i : ℝ) * L ≤ (edgeMidpoint e).1 ∧ (edgeMidpoint e).1 ≤ (i + 1 : ℝ) * L := by
  have hs := (inLayer_iff_mem_stripEdgeSet hL i e).mp he
  obtain ⟨e, hEdge⟩ := e
  induction e using Sym2.ind with
  | mk u v =>
    have hu := hs.1 u (Sym2.mem_mk_left _ _)
    have hv := hs.1 v (Sym2.mem_mk_right _ _)
    change _ ≤ (↑(u.1 + v.1 : ℤ) : ℝ) / 2 ∧ (↑(u.1 + v.1 : ℤ) : ℝ) / 2 ≤ _
    have hl := add_le_add hu.1 hv.1
    have hh := add_le_add hu.2 hv.2
    have hl' : (((i * L : ℤ) + i * L : ℤ) : ℝ) ≤ ((u.1 + v.1 : ℤ) : ℝ) := by exact_mod_cast hl
    have hh' : ((u.1 + v.1 : ℤ) : ℝ) ≤ ((((i + 1) * L : ℤ) + (i + 1) * L : ℤ) : ℝ) := by
      exact_mod_cast hh
    push_cast at hl' hh' ⊢
    exact ⟨by linarith only [hl'], by linarith only [hh']⟩

theorem protect_shellStat_eq (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (c₁ uStar ε Cε : ℝ) (o ō : Site) (I : ℤ × ℤ) (e : Bool)
    (hI : I ≠ (0, 1)) (z : PairSample) :
    shellStat μ t k c₁ uStar ε Cε o ō I e z =
      intervalZ μ t ((((pairSite o ō e).2 * respShift μ k t : ℤ) : ℝ) -
        t * (((pairSite o ō e).1 : ℝ) * (k ^ 19 : ℕ))) (k ^ 19)
        ((pairSite o ō e).1 + I.1) ((pairSite o ō e).1 + I.2) c₁ uStar ε Cε
        (primaryField (sampleOf e z)) := by
  simp [shellStat, hI]

private theorem protect_annulus_mem (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (o ō : Site) (r : ℕ) (e : Bool) (c : RCoord) :
    (e, c) ∈ annulusRegion μ t k o ō r ↔
      (r : ℝ) / 2 ≤ |(edgeMidpoint c.2).1 - ((pairSite o ō e).1 : ℝ) * (k ^ 19 : ℕ)| ∧
        |(edgeMidpoint c.2).1 - ((pairSite o ō e).1 : ℝ) * (k ^ 19 : ℕ)| ≤ 2 * r := by
  cases e with
  | false =>
    simp [annulusRegion, pairRegion, pairSite, siteVertex, cutSite, vtx, div_eq_mul_inv, mul_comm]
  | true =>
    obtain ⟨b, rfl⟩ := (coordShift (siteShift (k ^ 19) (respShift μ k t) o ō)).surjective c
    simp only [annulusRegion, pairRegion, Bool.true_eq_false, false_and, true_and,
      false_or, Equiv.symm_apply_apply, mem_ofPred_eq, pairSite, ite_true]
    have hvertex : (((siteVertex (k ^ 19) (respShift μ k t) o).1 : ℤ) : ℝ) =
        (o.1 : ℝ) * (k ^ 19 : ℕ) := by
      simp only [siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
        Nat.cast_pow]
    have hmid : (edgeMidpoint (coordShift (siteShift (k ^ 19) (respShift μ k t) o ō) b).2).1 =
        (edgeMidpoint b.2).1 + ((ō.1 : ℝ) - o.1) * (k ^ 19 : ℕ) := by
      change (edgeMidpoint (edgeShift (siteShift _ _ _ _) b.2)).1 = _
      rw [protect_midpoint_shift]
      simp only [siteShift, vtx, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
        Int.cast_pow, Nat.cast_pow]
    rw [hvertex, hmid]
    rw [show (edgeMidpoint b.2).1 + ((ō.1 : ℝ) - o.1) * (k ^ 19 : ℕ) -
      (ō.1 : ℝ) * (k ^ 19 : ℕ) = (edgeMidpoint b.2).1 - (o.1 : ℝ) * (k ^ 19 : ℕ) by ring]
    simp [div_eq_mul_inv, mul_comm]

theorem protect_shellStat_congr (μ : PtNorm 1) (t : ℝ) (k : ℕ) (hk : 0 < k)
    (c₁ uStar ε Cε : ℝ) (o ō : Site) (I : ℤ × ℤ) (r j : ℕ)
    (hr : r = 2 ^ (j + 1) * k ^ 19) (hI : I ∈ fourShells (k ^ 19) r)
    {x y : PairSample} (hxy : EqOn x y (annulusRegion μ t k o ō r)) (e : Bool) :
    shellStat μ t k c₁ uStar ε Cε o ō I e x = shellStat μ t k c₁ uStar ε Cε o ō I e y := by
  have hL : 0 < k ^ 19 := pow_pos hk _
  obtain ⟨_, hne, _, hends⟩ := protect_fourShells hL hr hI
  rw [protect_shellStat_eq μ t k c₁ uStar ε Cε o ō I e hne,
    protect_shellStat_eq μ t k c₁ uStar ε Cε o ō I e hne]
  apply one_intervalZ_congr
  rintro f ⟨i, hi, hj, hf⟩
  apply hxy
  apply (protect_annulus_mem μ t k o ō r e (.primary, f)).mpr
  have hmid := protect_midpoint_bounds hL i f hf
  have hlo : ((pairSite o ō e).1 : ℝ) + (I.1 : ℝ) ≤ i := by exact_mod_cast hi
  have hhi : (i : ℝ) + 1 ≤ ((pairSite o ō e).1 : ℝ) + (I.2 : ℝ) := by
    exact_mod_cast (show i + 1 ≤ (pairSite o ō e).1 + I.2 by omega)
  have hlo' := mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg (k ^ 19))
  have hhi' := mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg (k ^ 19))
  change (r : ℝ) / 2 ≤ |(edgeMidpoint f).1 - _| ∧ |(edgeMidpoint f).1 - _| ≤ _
  rcases hends with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · have hs : (edgeMidpoint f).1 - ((pairSite o ō e).1 : ℝ) * (k ^ 19 : ℕ) ≤ 0 := by
      nlinarith only [hmid.2, hhi', hh, Nat.cast_nonneg (α := ℝ) r]
    rw [abs_of_nonpos hs]
    constructor <;> nlinarith only [hmid.1, hmid.2, hlo', hhi', hl, hh]
  · have hs : 0 ≤ (edgeMidpoint f).1 - ((pairSite o ō e).1 : ℝ) * (k ^ 19 : ℕ) := by
      nlinarith only [hmid.1, hlo', hl, Nat.cast_nonneg (α := ℝ) r]
    rw [abs_of_nonneg hs]
    constructor <;> nlinarith only [hmid.1, hmid.2, hlo', hhi', hl, hh]

private theorem protect_regionSwapFun_mem {R S : Set RCoord} {a : Vertex 1}
    {c : Bool × RCoord} (hc : c ∈ pairRegion R a) :
    regionSwapFun S a c ∈ pairRegion R a := by
  unfold regionSwapFun
  split
  · rename_i hf
    rcases hc with ⟨_, hR⟩ | ⟨ht, _⟩
    · exact Or.inr ⟨rfl, by simpa only [Equiv.symm_apply_apply] using hR⟩
    · exact (Bool.false_ne_true (hf.1.symm.trans ht)).elim
  · split
    · rename_i ht
      rcases hc with ⟨hf, _⟩ | ⟨_, hR⟩
      · exact (Bool.false_ne_true (hf.symm.trans ht.1)).elim
      · exact Or.inl ⟨rfl, hR⟩
    · exact hc

theorem protect_guard_local (μ : PtNorm 1) (t : ℝ) (k : ℕ) (hk : 0 < k)
    (h₀ c₁ uStar ε Cε lam Z D : ℝ) (B : ℕ) (o ō : Site) (r j : ℕ)
    (hr : r = 2 ^ (j + 1) * k ^ 19) :
    IsDeterminedOutside (annulusRegion μ t k o ō r)ᶜ
      (guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r) := by
  intro x y hxy
  unfold guardTest
  refine forall_congr' fun s => imp_congr_right fun _ => imp_congr_right fun _ =>
    forall_congr' fun I => imp_congr_right fun hI => ?_
  unfold intervalTest arrangementTest
  refine forall_congr' fun A => imp_congr_right fun _ => forall_congr' fun e => ?_
  rw [protect_shellStat_congr μ t k hk c₁ uStar ε Cε o ō I r j hr hI
    (x := arrangement (swapRegion μ t k D o) (siteShift (k ^ 19) (respShift μ k t) o ō) A x)
    (y := arrangement (swapRegion μ t k D o) (siteShift (k ^ 19) (respShift μ k t) o ō) A y)
    (fun c hc => hxy _ (not_not_intro (protect_regionSwapFun_mem hc))) e]

theorem protect_change_subset (μ : PtNorm 1) (t D : ℝ) (k : ℕ) (o ō : Site) (r : ℕ) :
    pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
      (siteShift (k ^ 19) (respShift μ k t) o ō) ⊆ annulusRegion μ t k o ō r := by
  have hbase (c : RCoord) (hc : c ∈ changeRegion t r (scaleW μ r t) D
      (siteVertex (k ^ 19) (respShift μ k t) o)) :
      (1 : ℝ) / 2 * r ≤ |(edgeMidpoint c.2).1 -
        ((siteVertex (k ^ 19) (respShift μ k t) o).1 : ℝ)| ∧
      |(edgeMidpoint c.2).1 - ((siteVertex (k ^ 19) (respShift μ k t) o).1 : ℝ)| ≤ 2 * r := by
    simp only [changeRegion, mem_union, primarySlab, mem_ofPred_eq] at hc
    rcases hc with ((⟨_, hl, hh, _⟩ | ⟨_, hl, hh, _⟩) | ⟨_, hl, hh, _⟩) | ⟨_, hl, hh, _⟩
    all_goals
      refine ⟨le_abs.mpr ?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  rintro c (⟨he, hc⟩ | ⟨he, hc⟩)
  · exact Or.inl ⟨he, hbase _ hc⟩
  · exact Or.inr ⟨he, hbase _ hc⟩

private theorem protect_arrangement_filter {R : Set RCoord}
    (S : ℕ → Set RCoord) (a : Vertex 1) (w : ℕ)
    (hsmall : ∀ l < w, Disjoint R (S l)) (A : Finset ℕ) (z : PairSample) :
    EqOn (arrangement S a A z) (arrangement S a (A.filter (w ≤ ·)) z) (pairRegion R a) := by
  induction A using Finset.induction_on with
  | empty => simp only [Finset.filter_empty, eqOn_refl]
  | insert l A hl ih =>
    rw [arrangement_insert S a hl, Finset.filter_insert]
    by_cases hw : w ≤ l
    · rw [ite_eq_left hw, arrangement_insert S a (fun h => hl (Finset.mem_filter.mp h).1)]
      intro c hc
      exact ih (protect_regionSwapFun_mem hc)
    · rw [ite_eq_right hw]
      intro c hc
      rw [regionSwap_apply_of_notMem]
      · exact ih hc
      · intro hc'
        have hd := Set.disjoint_left.mp (hsmall l (lt_of_not_ge hw))
        rcases hc with ⟨hb, hR⟩ | ⟨hb, hR⟩ <;>
          rcases hc' with ⟨hb', hS⟩ | ⟨hb', hS⟩
        · exact hd hR hS
        · cases hb.symm.trans hb'
        · cases hb.symm.trans hb'
        · exact hd hR hS

theorem protect_effective_arrangements (μ : PtNorm 1) (t D : ℝ)
    (k : ℕ) (o ō : Site) (r j : ℕ)
    (hr : r = 2 ^ (j + 1) * k ^ 19) (A : Finset ℕ) (z : PairSample) :
    EqOn
      (arrangement (swapRegion μ t k D o) (siteShift (k ^ 19) (respShift μ k t) o ō) A z)
      (arrangement (swapRegion μ t k D o) (siteShift (k ^ 19) (respShift μ k t) o ō)
        (A.filter (2 ^ j * k ^ 19 ≤ ·)) z)
      (annulusRegion μ t k o ō r) := by
  apply protect_arrangement_filter
  intro l hl
  apply Set.disjoint_left.mpr
  intro c hc hs
  have hc' := hc.1
  have hs' := hs.1
  simp only [one_mul] at hs'
  have hw : (1 : ℝ) / 2 * r = ((2 ^ j * k ^ 19 : ℕ) : ℝ) := by
    rw [hr, pow_succ]
    push_cast
    ring
  exact (not_le_of_gt (by exact_mod_cast hl : (l : ℝ) < ((2 ^ j * k ^ 19 : ℕ) : ℝ)))
    ((hw ▸ hc').trans hs')

theorem protect_effective_card (h₀ : ℝ) {k : ℕ} (hk : 0 < k)
    (j d : ℕ) :
    ((markRadii h₀ k).filter (fun l => 2 ^ j * k ^ 19 ≤ l ∧
      l ≤ 2 ^ (j + 1 + d) * k ^ 19)).card ≤ d + 2 := by
  have hL : 0 < k ^ 19 := pow_pos hk _
  calc
    _ ≤ ((Finset.Icc j (j + 1 + d)).image (fun i => 2 ^ i * k ^ 19)).card := by
      apply Finset.card_le_card
      intro l hl
      obtain ⟨hm, hlo, hhi⟩ := Finset.mem_filter.mp hl
      obtain ⟨i, _, rfl, _, _⟩ := (mem_markRadii_iff h₀ k l).mp hm
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
          (Nat.le_of_mul_le_mul_right hlo hL)
      · exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
          (Nat.le_of_mul_le_mul_right hhi hL)
    _ ≤ (Finset.Icc j (j + 1 + d)).card := Finset.card_image_le
    _ = d + 2 := by rw [Nat.card_Icc]; omega

end FPPCurvature
