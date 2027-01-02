/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.CxReal
public import LeanPool.Gichev.Extension.CxHigher

/-!
# Real root counts with finite complex intersections
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open MvPolynomial Finset Filter Topology
open ForgetDB.Harmonics ForgetDB.Harmonics.Signed ForgetDB.Harmonics.Signed.Gichev
open Extremal.Cx (pair_directions extend_eval extend_real)

lemma finite_real_pair {p q : Form} (h : (complexPair p q).Finite) :
    Finite (SphereZero p q) := by
  let z (x : SphereZero p q) := fun i => (x.val.val i : ℂ)
  have hz (x : SphereZero p q) : z x ∈ complexPair p q := by
    have hi (a : Form) : eval₂Hom Complex.ofRealHom (z x) a = (value a x.val : ℂ) := by
      rw [←extend_eval]
      exact extend_real a (EuclideanSpace.equiv (Fin 3) ℝ x.val.val)
    refine ⟨?_, by rw [hi, x.property.1, Complex.ofReal_zero],
      by rw [hi, x.property.2, Complex.ofReal_zero]⟩
    simp only [z, ←Complex.ofReal_pow, ←Complex.ofReal_sum, Fin.sum_univ_three,
      Angular.Cartesian.unit_coordinates, Complex.ofReal_one]
  let _ := Set.finite_coe_iff.mpr h
  apply Finite.of_injective (fun x : SphereZero p q => (⟨z x, hz x⟩ : complexPair p q))
  intro x y he
  have he' : z x = z y := congrArg Subtype.val he
  apply Subtype.ext
  apply Subtype.ext
  ext i
  exact Complex.ofReal_injective (congrFun he' i)

/-- The perturbation preserves clean individual nodal sets and the exact
transverse count. The two forms may have different positive degrees. -/
theorem perturb_pair {d : Fin 2 → ℕ} {p : Fin 2 → Form} {f : Fin 2 → V}
    (hd : ∀ i, 0 < d i) (h : Basic d p f) :
    ∃ q : Fin 2 → Form, (∀ i, Harmonic (d i) (q i)) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        Basic d (blend p q t) (blend f (eval3 ∘ q) t) ∧
        LinearIndependent ℝ (blend p q t) ∧
        (complexPair (blend p q t 0) (blend p q t 1)).Finite := by
  obtain ⟨q, hq, hq'⟩ := pair_directions d hd
  refine ⟨q, hq, ?_⟩
  exact (shift h hq).and ((hq' p (fun i => (h.reps i).1.1)).filter_mono (nhdsNE_le_cofinite 0))

theorem sphere_table_complex (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (∃ p q, Harmonic n p ∧ Harmonic m q ∧ (complexPair p q).Finite ∧
      LinearIndependent ℝ ![p, q] ∧ GoodPair (minimum n m) p q) ∧
    ∀ p q, Harmonic n p → Harmonic m q → (complexPair p q).Finite →
      (∀ z : SphereZero p q, TransverseAt p q z.val) →
        minimum n m ≤ Nat.card (SphereZero p q) := by
  constructor
  · let d : Fin 2 → ℕ := ![n, m]
    obtain ⟨p, f, h⟩ := starting d
    have hd (i) : 0 < d i := by
      fin_cases i
      · exact hn
      · exact hm
    obtain ⟨q, _, hpert⟩ := perturb_pair hd h
    obtain ⟨t, ht, hi, hf⟩ := hpert.exists
    refine ⟨_, _, (ht.reps 0).1, (ht.reps 1).1, hf, ?_, good_pairs ht (i:=0) (j:=1) (by decide)⟩
    have he : ![blend p q t 0, blend p q t 1] = blend p q t := by funext i;fin_cases i <;> rfl
    rwa [he]
  intro p q hp hq hf ht
  let _ := finite_real_pair hf
  exact (sphere_table n m hn).2 p q hp hq ht

lemma finite_independent {n m : ℕ} {p q : Form} (hn : 0 < n) (hm : 0 < m)
    (hp : Harmonic n p) (hq : Harmonic m q) [Finite (SphereZero p q)] :
    LinearIndependent ℝ ![p, q] := by
  have h : {x | value p x = 0 ∧ value q x = 0}.Finite := Set.finite_coe_iff.mp inferInstance
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have he (z : Sphere) : a * value p z + b * value q z = 0 := by
    have hh := congrArg (eval (EuclideanSpace.equiv (Fin 3) ℝ z.val)) hab
    simp only [map_add, smul_eval, map_zero] at hh
    exact hh
  constructor
  · by_contra ha
    apply hq.infinite_zeros hm
    apply h.subset
    intro z hz
    have H := he z
    rw [show value q z = 0 from hz, mul_zero, add_zero] at H
    exact ⟨(mul_eq_zero.mp H).resolve_left ha, hz⟩
  by_contra hb
  apply hp.infinite_zeros hn
  apply h.subset
  intro z hz
  have H := he z
  rw [show value p z = 0 from hz, mul_zero, zero_add] at H
  exact ⟨hz, (mul_eq_zero.mp H).resolve_left hb⟩

theorem distinct_complex_independent (n : ℕ) (hn : 0 < n) :
    (∀ p q, Harmonic n p → Harmonic n q → (complexPair p q).Finite →
      2 ≤ Nat.card (SphereZero p q)) ∧
    ∃ p q, Harmonic n p ∧ Harmonic n q ∧ (complexPair p q).Finite ∧
      LinearIndependent ℝ ![p, q] ∧ Nat.card (SphereZero p q) = 2 ∧
      complexPair p q = {![0, 0, 1],![0, 0, -1]} := by
  constructor
  · intro p q hp hq hf
    let _ := finite_real_pair hf
    exact equal_points hn hp hq
  obtain ⟨p, q, hp, hq, hf, hc, he⟩ := (complex_two_distinct n hn).2
  let _ := finite_real_pair hf
  refine ⟨p, q, hp, hq, hf, finite_independent hn hn hp hq, ?_, he⟩
  rw [ENat.card_eq_coe_natCard] at hc
  exact_mod_cast hc

end SplitRoots.Joint
end
