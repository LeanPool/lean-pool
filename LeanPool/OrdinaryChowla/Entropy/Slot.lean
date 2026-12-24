/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Bin

/-! # A slot of disjoint bins

Both choices of letter weight, a single mark or its extra mark,
have mean one. Averaging over the bin prior gives excess second
moment at most eight divided by the slot mass.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Entropy

theorem Bin.coprime_of_disjoint {a b : Bin} (hd : Disjoint a.S b.S) : a.q.Coprime b.q := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
    (Nat.coprime_primes (a.hp p hp) (b.hp q hq)).mpr ?_
  intro he
  subst q
  exact disjoint_left.mp hd hp hq

namespace Slot
open Haar

variable (s : Slot)

instance : Nonempty s.Label := ⟨⟨0, s.pos⟩⟩

theorem V_pos : 0 < s.V :=
  sum_pos (fun i _ => (s.bin i).mass_pos) univ_nonempty

theorem prior_pos (i : s.Label) : 0 < s.prior i :=
  div_pos (s.bin i).mass_pos s.V_pos

theorem prior_nonneg (i : s.Label) : 0 ≤ s.prior i := (s.prior_pos i).le

theorem prior_sum : ∑ i, s.prior i = 1 := by
  unfold prior
  rw [← sum_div]
  exact div_self s.V_pos.ne'

theorem prior_cap (i : s.Label) : s.prior i * (s.bin i).cap = 8 / s.V := by
  rw [prior, div_mul_eq_mul_div, (s.bin i).mass_cap]

theorem coprime : Pairwise (fun i j => (s.bin i).q.Coprime (s.bin j).q) :=
  fun i j h => Bin.coprime_of_disjoint (s.disj i j h)

theorem bin_subset (i : s.Label) : (s.bin i).S ⊆ s.S :=
  fun _ hp => mem_biUnion.mpr ⟨i, mem_univ _, hp⟩

theorem coprime_of_disjoint {s t : Slot} (hd : Disjoint s.S t.S) : s.q.Coprime t.q := by
  refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun j _ =>
    Bin.coprime_of_disjoint (hd.mono (s.bin_subset i) (t.bin_subset j))

theorem dvd_q (i : s.Label) : (s.bin i).q ∣ s.q :=
  dvd_prod_of_mem (fun j => (s.bin j).q) (mem_univ i)

theorem q_pos : 0 < s.q := prod_pos fun i _ => (s.bin i).q_pos

/-- Mark averaged over the bin and its uniform letter. -/
def markMean : ℕ → ℝ := mixture s.prior fun i => (s.bin i).V

/-- Extra mark averaged over the same distribution. -/
def extraMean : ℕ → ℝ := mixture s.prior fun i => (s.bin i).A

variable {M : ℕ} [NeZero M] (hd : s.q ∣ M)
include hd

theorem markMean_density : Density M s.q s.markMean :=
  density_mixture hd s.dvd_q s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).V_density ((s.dvd_q i).trans hd))

theorem extraMean_density : Density M s.q s.extraMean :=
  density_mixture hd s.dvd_q s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).A_density ((s.dvd_q i).trans hd))

theorem second_markMean : second M s.markMean ≤ 1 + 8 / s.V := by
  refine second_mixture_le s.coprime s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).V_density ((s.dvd_q i).trans hd)) (fun i => ?_)
  rw [← s.prior_cap i]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
    ((s.bin i).second_V ((s.dvd_q i).trans hd))) (s.prior_nonneg i)

theorem second_extraMean : second M s.extraMean ≤ 1 + 8 / s.V := by
  refine second_mixture_le s.coprime s.prior_nonneg s.prior_sum
    (fun i => (s.bin i).A_density ((s.dvd_q i).trans hd)) (fun i => ?_)
  rw [← s.prior_cap i]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
    ((s.bin i).second_A ((s.dvd_q i).trans hd))) (s.prior_nonneg i)

end Slot
end Chowla.Entropy
