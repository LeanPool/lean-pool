/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The oriented loop around a continuous graph strip

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, Lemma `lem:geom` (3),
lines 186–191. DAG node: `G01T_GraphStripLoop`.
This expands the source's Jordan-boundary assertion using its bottom-then-roof orientation.
-/

@[expose] public section

namespace Hilbert16

open Set

/-- The explicit bottom-then-roof loop parametrizes the graph-strip boundary once.

Source: §2.1, Lemma `lem:geom` (3), lines 186–191 of the source manuscript.
DAG node: `G01T_GraphStripLoop`.

Proof: the affine bottom abscissa runs from a to b on [0,1/2], and the affine roof
abscissa runs from b to a on [1/2,1]. Both branches are continuous on these intervals:
the roof composition uses its argument only in [a,b]. At 1/2 they agree by r(b)=c,
so ContinuousOn.if glues them. The endpoint values are (a,c), using r(a)=c.
Within each branch the abscissa is injective because b-a>0. Across the branches,
the roof height at a parameter in (1/2,1) is strictly above c, preventing equality.
Thus the loop is injective on [0,1). Every image point belongs to the boundary.
A bottom point of abscissa x has preimage (x-a)/(2(b-a)); a roof point has preimage
1/2+(b-x)/(2(b-a)), with the join handled by r(b)=c. These parameters are in [0,1],
giving the reverse image inclusion. No global continuity or uniform gap is used.
-/
theorem graphStripLoop (a b c : ℝ) (r : ℝ → ℝ) (hab : a < b)
    (hr : ContinuousOn r (Icc a b)) (ha : r a = c) (hb : r b = c)
    (hpos : ∀ z ∈ Ioo a b, c < r z) :
    let γ : ℝ → ℝ × ℝ := fun t ↦
      if t ≤ 1 / 2 then (a + 2 * (b - a) * t, c)
      else (b - 2 * (b - a) * (t - 1 / 2), r (b - 2 * (b - a) * (t - 1 / 2)))
    ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧
      γ 0 = (a, c) ∧ γ (1 / 2) = (b, c) ∧
      InjOn γ (Ico 0 1) ∧
      γ '' Icc 0 1 = {p | p.1 ∈ Icc a b ∧ (p.2 = c ∨ p.2 = r p.1)} := by
  intro γ
  have hd : 0 < b - a := sub_pos.mpr hab
  have hden : 0 < 2 * (b - a) := by positivity
  have hleft (t : ℝ) (ht : t ≤ 1 / 2) : γ t = (a + 2 * (b - a) * t, c) := by
    simp only [γ, ite_eq_left ht]
  have hmid : a + 2 * (b - a) * (1 / 2) = b := by ring
  have hright (t : ℝ) (ht : 1 / 2 ≤ t) :
      γ t = (b - 2 * (b - a) * (t - 1 / 2), r (b - 2 * (b - a) * (t - 1 / 2))) := by
    by_cases h : t ≤ 1 / 2
    · have he : t = 1 / 2 := le_antisymm h ht
      subst t
      simp [γ, hb]
      ring
    · simp only [γ, ite_eq_right h]
  have hzero : γ 0 = (a, c) := by rw [hleft 0 (by norm_num)]; simp
  have hone : γ 1 = (a, c) := by
    rw [hright 1 (by norm_num)]
    have he : b - 2 * (b - a) * (1 - 1 / 2) = a := by ring
    rw [he, ha]
  have hjoin : γ (1 / 2) = (b, c) := by rw [hleft _ le_rfl, hmid]
  have hcont : ContinuousOn γ (Icc 0 1) := by
    apply ContinuousOn.if
    · intro t ht
      have he : t = 1 / 2 := by
        have ht' : t ∈ frontier (Iic (1 / 2 : ℝ)) := ht.2
        simpa only [frontier_Iic, mem_singleton_iff] using ht'
      subst t
      simp [hb]
      ring
    · exact (by fun_prop : Continuous (fun t : ℝ ↦ (a + 2 * (b - a) * t, c))).continuousOn
    · apply ContinuousOn.prodMk (by fun_prop)
      apply hr.comp (by fun_prop)
      intro t ht
      have htlo : (1 / 2 : ℝ) ≤ t := by
        have htc : t ∈ closure (Ioi (1 / 2 : ℝ)) := by
          simpa only [not_le, Set.Ioi] using ht.2
        simpa only [closure_Ioi, mem_Ici] using htc
      have hthi : t ≤ 1 := ht.1.2
      constructor <;> dsimp <;> nlinarith
  have hinj : InjOn γ (Ico 0 1) := by
    intro t ht u hu he
    by_cases ht' : t ≤ 1 / 2 <;> by_cases hu' : u ≤ 1 / 2
    · rw [hleft t ht', hleft u hu'] at he
      have hx := congrArg Prod.fst he
      dsimp at hx
      nlinarith
    · rw [hleft t ht', hright u (le_of_not_ge hu')] at he
      have hy := congrArg Prod.snd he
      have hp := hpos (b - 2 * (b - a) * (u - 1 / 2))
        (show b - 2 * (b - a) * (u - 1 / 2) ∈ Ioo a b by
          constructor <;> nlinarith [hu.2])
      dsimp at hy
      exact False.elim (ne_of_gt hp hy.symm)
    · rw [hright t (le_of_not_ge ht'), hleft u hu'] at he
      have hy := congrArg Prod.snd he
      have hp := hpos (b - 2 * (b - a) * (t - 1 / 2))
        (show b - 2 * (b - a) * (t - 1 / 2) ∈ Ioo a b by
          constructor <;> nlinarith [ht.2])
      dsimp at hy
      exact False.elim (ne_of_gt hp hy)
    · rw [hright t (le_of_not_ge ht'), hright u (le_of_not_ge hu')] at he
      have hx := congrArg Prod.fst he
      dsimp at hx
      nlinarith
  refine ⟨hcont, hzero.trans hone.symm, hzero, hjoin, hinj, ?_⟩
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases h : t ≤ 1 / 2
    · rw [hleft t h]
      exact ⟨⟨by dsimp; nlinarith [ht.1], by dsimp; nlinarith⟩, Or.inl rfl⟩
    · rw [hright t (le_of_not_ge h)]
      exact ⟨⟨by dsimp; nlinarith [ht.2], by dsimp; nlinarith⟩, Or.inr rfl⟩
  · rintro ⟨hx, hc | hrp⟩
    · let t := (p.1 - a) / (2 * (b - a))
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hden.le
      have ht1 : t ≤ 1 / 2 := by
        apply (div_le_iff₀ hden).2
        nlinarith [hx.2]
      refine ⟨t, ⟨ht0, by linarith⟩, ?_⟩
      rw [hleft t ht1]
      apply Prod.ext
      · dsimp [t]
        field_simp
        ring
      · exact hc.symm
    · let t := 1 / 2 + (b - p.1) / (2 * (b - a))
      have ht0 : 1 / 2 ≤ t := by
        dsimp [t]
        have := div_nonneg (sub_nonneg.mpr hx.2) hden.le
        linarith
      have ht1 : t ≤ 1 := by
        have he : (b - p.1) / (2 * (b - a)) ≤ 1 / 2 := by
          apply (div_le_iff₀ hden).2
          nlinarith [hx.1]
        dsimp [t]
        linarith
      have he : b - 2 * (b - a) * (t - 1 / 2) = p.1 := by
        dsimp [t]
        field_simp
        ring
      refine ⟨t, ⟨by linarith, ht1⟩, ?_⟩
      rw [hright t ht0, he]
      exact Prod.ext rfl hrp.symm

end Hilbert16
