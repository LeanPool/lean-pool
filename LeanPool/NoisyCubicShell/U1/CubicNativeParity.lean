/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicDyadicFactor
public import LeanPool.NoisyCubicShell.U1.CubicBasisDescent

/-! # Cubic Native Parity -/

@[expose] public section

namespace U1.Chi.Descent
open Finset Module
noncomputable section
/-- The subfield of the binary rational-function field given by the image of squaring. -/
abbrev Sq :=
  frobeniusSubfield (K := RF) 1

/-- Frobenius is an isomorphism onto its actual image (not an assumed perfectness of F₂(t)).
-/
def squareIso : RF ≃+* Sq := by
  let f := iterateFrobenius RF 2 1
  let g : RF →+* Sq := f.codRestrict Sq (fun x => RingHom.mem_fieldRange.mpr ⟨x, rfl⟩)
  refine RingEquiv.ofBijective g ⟨g.injective, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp y.property
  exact ⟨x, Subtype.ext hx⟩

/-- Low site label; coordinate signs and the origin are unchanged. -/
def lo (p : Site) :=
  siteM (siteResidue 1 p)
/-- High site label before Frobenius. -/
def hi (p : Site) :=
  siteM (siteQuotient 1 p)

theorem squareFactor (p : Site) : squareIso (hi p) • lo p = siteM p :=
  by
  change hi p ^ ((2 : ℕ) ^ 1) * lo p = siteM p
  simpa only [hi, lo, mul_comm] using (shell_label_dyadic_factor 1 p).symm

/-- A pair of native labels with distinct parity patterns separates at one of the
three actual prime valuations and is linearly independent over the square subfield. -/
theorem parity_pair_independent {p q : Site} (h : siteResidue 1 p ≠ siteResidue 1 q) :
    LinearIndepOn Sq id ({lo p, lo q} : Set RF) :=
  by
  have sep :
    ∃ a,
      valLog (shellValuation a) (lo p) % (2 : ℤ) ≠
        valLog (shellValuation a) (lo q) % (2 : ℤ) :=
    by
    by_contra! hn
    apply h
    have X := hn .x
    have Y := hn .y
    have Z := hn .z
    simp only [lo, shell_label_log_valuation, siteResidue, resolution, pow_one,
      Nat.cast_ofNat] at X Y Z ⊢
    apply Prod.ext <;> dsimp
    · omega
    · apply Prod.ext <;> dsimp <;> omega
  obtain ⟨a, ha⟩ := sep
  apply dyadic_residues_linearIndependent (shellValuation a) 1
  · intro i
    obtain hx | hx := i.property
    · rw [show id i.val = lo p from hx]
      exact siteM_nonzero _
    · rw [show id i.val = lo q from hx]
      exact siteM_nonzero _
  · intro i j hij he
    obtain hi | hi := i.property
    · obtain hj | hj := j.property
      · exact hij (Subtype.ext (hi.trans hj.symm))
      · apply ha
        simpa only [id_eq, hi, show j.val = lo q from hj, pow_one, Nat.cast_ofNat] using he
    · obtain hj | hj := j.property
      · apply ha
        simpa only [id_eq, show i.val = lo q from hi, hj, pow_one, Nat.cast_ofNat] using
          he.symm
      · exact
          hij
            (Subtype.ext ((show i.val = lo q from hi).trans (show j.val = lo q from hj).symm))

/-- Equal parity has no combinatorial branching: factoring out the common
nonzero residue and undoing Frobenius preserves exactly every vanishing subblock. -/
theorem same_parity_sum {ι : Type*} (p : ι → Site) (s : Finset ι) {v : Site}
    (hv : ∀ i ∈ s, siteResidue 1 (p i) = v) :
    (∑ i ∈ s, siteM (p i)) = 0 ↔ (∑ i ∈ s, hi (p i)) = 0 :=
  by
  let f := iterateFrobenius RF 2 1
  have e : (∑ i ∈ s, siteM (p i)) = siteM v * f (∑ i ∈ s, hi (p i)) :=
    by
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i his
    change siteM (p i) = siteM v * (hi (p i)) ^ ((2 : ℕ) ^ 1)
    simpa only [hi, hv i his] using shell_label_dyadic_factor 1 (p i)
  rw [e, mul_eq_zero]
  simp only [siteM_nonzero, false_or, map_eq_zero]

theorem same_parity_minimal {ι : Type*} (p : ι → Site) (s : Finset ι) {v : Site}
    (hv : ∀ i ∈ s, siteResidue 1 (p i) = v) :
    MinimalBlock (fun i => siteM (p i)) s ↔ MinimalBlock (fun i => hi (p i)) s :=
  by
  unfold MinimalBlock
  rw [same_parity_sum p s hv]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor <;> intro h t ht htn <;>
    obtain e := same_parity_sum p t (fun i hi => hv i (ht.le hi))
  · exact fun hz => h t ht htn (e.mpr hz)
  · exact fun hz => h t ht htn (e.mp hz)

/-- Native, primitive (mixed-parity) descent at every proper cut, with no
log-slope or linear-independence premise handed in by the caller. -/
theorem primitive_site_cut {ι : Type*} (p : ι → Site) {s t : Finset ι}
    (hm : MinimalBlock (fun i => siteM (p i)) s) (ht : t ⊂ s) (htn : t.Nonempty) {i₀ i₁ : ι}
    (h₀ : i₀ ∈ s) (h₁ : i₁ ∈ s) (hne : siteResidue 1 (p i₀) ≠ siteResidue 1 (p i₁)) :
    let B := Basis.extend (parity_pair_independent hne)
    ∃ j,
      ∃ u ⊂ s,
        MinimalBlock (fun i => hi (p i) * squareIso.symm (B.coord j (lo (p i)))) u ∧
          (∃ i ∈ u, i ∈ t) ∧ (∃ i ∈ u, i ∉ t) :=
  by
  have hx : lo (p i₀) ≠ lo (p i₁) := fun e => hne (siteM_injective e)
  have hms : MinimalBlock (fun i => squareIso (hi (p i)) • lo (p i)) s := by
    simpa only [squareFactor] using hm
  have H :=
    independent_pair_descent (lo := fun i => lo (p i)) (hi := fun i => squareIso (hi (p i)))
      squareIso.symm.toRingHom hms ht htn hx (parity_pair_independent hne) ⟨i₀, h₀, rfl⟩
      ⟨i₁, h₁, rfl⟩
  obtain ⟨j, u, hus, hmu, hin, hout⟩ := H
  refine ⟨j, u, hus, ?_, hin, hout⟩
  let B := Basis.extend (parity_pair_independent hne)
  have R :
    rootRow B squareIso.symm.toRingHom (fun i => squareIso (hi (p i)) • lo (p i)) j = fun i =>
      hi (p i) * squareIso.symm (B.coord j (lo (p i))) :=
    by
    funext i
    rw [rootRow_factor]
    exact
      congrArg (fun x : RF => x * squareIso.symm (B.coord j (lo (p i))))
        (squareIso.symm_apply_apply _)
  rwa [← R]

end
end U1.Chi.Descent
