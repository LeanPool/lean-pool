/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.CxStability

/-!
# Minimum real root counts under complex finiteness constraints
-/

@[expose] public section

noncomputable section
namespace Extremal.Cx
open MvPolynomial Finset Filter Topology
open ForgetDB.Harmonics.Signed.Gichev.Higher

variable {ι J : Type} [Fintype ι] [Fintype J] {d : J → ℕ} {p : J → Poly ι} {n : ℕ}

omit [Fintype J] in
/-- The real root count includes the empty case. All original degrees
are retained. The parameter varies on a full punctured interval. -/
theorem transverse_perturbation [Finite J] (e : Option J ≃ ι) (hd : ∀ j, 0 < d j)
    (hp : ∀ j, Solid (d j) (p j)) (hx : Exact n p) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      (∀ j, Solid (d j) (vary p e d t j)) ∧
      Exact n (vary p e d t) ∧
      LinearIndependent ℝ (fun j => restrict (vary p e d t j)) ∧
      (normal (e none) '' (common (vary p e d t) \ {0})).Finite ∧
      (∀ z ∈ common (vary p e d t), z ≠ 0 → z (e none) ≠ 0) ∧
      (quadric (vary p e d t)).Finite := by
  have H := generic_complex e hd (fun j => (hp j).1)
  have L := generic_independent p e hd
  have R := stability e (eqns_smooth e p d) (by rwa [vary_zero] : Exact n (vary p e d 0))
  filter_upwards [R, (L.and H).filter_mono (nhdsNE_le_cofinite 0)] with t hr ht
  exact ⟨vary_solid e hp t, hr, ht⟩

theorem transverse_exists (hcard : Fintype.card ι = Fintype.card J + 1) (hd : ∀ j, 0 < d j)
    (hp : ∀ j, Solid (d j) (p j)) (hx : Exact n p) :
    ∃ q : J → Poly ι, (∀ j, Solid (d j) (q j)) ∧ Exact n q ∧
      LinearIndependent ℝ (fun j => restrict (q j)) ∧ (quadric q).Finite := by
  let e : Option J ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_option, hcard])
  obtain ⟨t, hp, hx, hl, _, _, hf⟩ := (transverse_perturbation e hd hp hx).exists
  exact ⟨_, hp, hx, hl, hf⟩

variable {j : ℕ}

lemma higher_card (j : ℕ) : Fintype.card (Vars j) = Fintype.card (Rows j) + 1 := by
  simp [Vars, Rows];omega

lemma real_empty {p : Rows j → Poly (Vars j)} (h : ∀ x, ¬Roots p x) : Exact 0 p :=
  ⟨∅, rfl, fun x => by simp [h x], by simp⟩

lemma real_two {p : Rows j → Poly (Vars j)}
    (h : ∀ x, Roots p x ↔ x = axisPt j ∨ x = -axisPt j)
    (hr : ∀ x, Roots p x → Simple p x) : Exact 2 p := by
  classical
  have hn : axisPt j ≠ -axisPt j := by
    intro he
    have := congrFun he (.inl 3)
    norm_num [axisPt] at this
  have he (x) : x ∈ ({axisPt j, -axisPt j} : Finset (Space j)) ↔ Roots p x := by simp [h]
  exact ⟨_, by simp [hn], he, fun x hx => hr x ((he x).mp hx)⟩

/-- All higher-dimensional minima, even with complex finiteness
and independence on the real sphere. In the odd case the poles are
allowed to move to an arbitrary antipodal pair. -/
theorem sphere_min_complex (j n : ℕ) (hn : 0 < n) :
    (Even n → ∃ p, Harm j n p ∧ (quadric p).Finite ∧
      LinearIndependent ℝ (fun i => restrict (p i)) ∧ ∀ x, ¬Roots p x) ∧
    (Odd n → (∀ p, Harm j n p → ∃ x, x ≠ -x ∧ Roots p x ∧ Roots p (-x)) ∧
      ∃ p, Harm j n p ∧ (quadric p).Finite ∧
        LinearIndependent ℝ (fun i => restrict (p i)) ∧
        (∃ y, y ≠ -y ∧ ∀ x, Roots p x ↔ x = y ∨ x = -y) ∧
        ∀ x, Roots p x → Simple p x) := by
  classical
  obtain ⟨he, ho⟩ := sphere_min j n hn
  constructor
  · intro hn'
    obtain ⟨p, hp, h⟩ := he hn'
    obtain ⟨q, hq, ⟨S, hc, hmem, _⟩, hl, hf⟩ :=
      transverse_exists (higher_card j) (d := fun _ => n) (fun _ => hn) hp (real_empty h)
    refine ⟨q, hq, hf, hl, fun x hx => ?_⟩
    exact (card_pos.mpr ⟨x, (hmem x).mpr hx⟩).ne' hc
  intro hn'
  obtain ⟨lower, p, hp, h, hr⟩ := ho hn'
  refine ⟨lower, ?_⟩
  obtain ⟨q, hq, ⟨S, hc, hmem, hreg⟩, hl, hf⟩ :=
    transverse_exists (higher_card j) (d := fun _ => n) (fun _ => hn) hp (real_two h hr)
  obtain ⟨y, hy, hy1, hy2⟩ := lower q hq
  refine ⟨q, hq, hf, hl, ⟨y, hy, ?_⟩, fun x hx => hreg x ((hmem x).mpr hx)⟩
  have heq : ({y, -y} : Finset (Space j)) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact (hmem _).mpr hy1
      rw [Finset.mem_singleton.mp hx];exact (hmem _).mpr hy2
    simp [hc, hy]
  intro x
  rw [← hmem, ←heq, Finset.mem_insert, Finset.mem_singleton]

end Extremal.Cx
end
