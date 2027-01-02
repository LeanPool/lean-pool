/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Number

/-!
# Counting real roots and conjugate pairs
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open scoped ComplexConjugate

theorem conj_twice (z : CPoint) : conjugate (conjugate z) = z := by simp [conjugate]
theorem conj_real (z : Point) : conjugate (realPoint z) = realPoint z := by
  simp [conjugate, realPoint]

theorem fixed_real {z : CPoint} (h : z = conjugate z) :
    realPoint (z.1.re, z.2.re) = z := by
  have ha := congrArg (fun w : CPoint => w.1.im) h
  have hb := congrArg (fun w : CPoint => w.2.im) h
  simp only [conjugate, Complex.conj_im] at ha hb
  apply Prod.ext <;> apply Complex.ext <;> simp [realPoint] <;> linarith

theorem conj_inj : Function.Injective conjugate := Function.LeftInverse.injective conj_twice

theorem repr_inj {a b : ℕ} (u : Fin a → CPoint) (v : Fin b → CPoint)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hf : ∀ i, u i = conjugate (u i)) (hp : ∀ i, WellOrderingRel (v i) (conjugate (v i))) :
    Function.Injective (Sum.elim u (fun z : Fin b × Bool =>
      if z.2 then v z.1 else conjugate (v z.1)) : RootIndex a b → CPoint) := by
  have hx (i j) : v i ≠ conjugate (v j) := by
    intro he
    have hh := hp i
    rw [he, conj_twice] at hh
    exact asymm hh (hp j)
  have he (i j) : u i ≠ v j := by
    intro h
    exact hx j j (by rw [← h, hf i, conj_twice]; exact (hf i).symm)
  have he' (i j) : u i ≠ conjugate (v j) := by
    intro h
    exact he i j (by rw [hf i, h, conj_twice])
  rintro (i|⟨i, _|_⟩) (j|⟨j, _|_⟩) h <;> simp only [Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true,↓reduceIte] at h <;>
      first | exact (he _ _ h).elim | exact (he _ _ h.symm).elim |
        exact (he' _ _ h).elim | exact (he' _ _ h.symm).elim |
        exact (hx _ _ h).elim | exact (hx _ _ h.symm).elim |
        rw [hu h] | rw [hv h] | rw [hv (conj_inj h)]

variable {n : ℕ} {f g : Form}

theorem card_split (i j : ℕ) : Nat.card (RootIndex i j) = i + 2 * j := by
  simp [RootIndex, Nat.card_eq_fintype_card, mul_comm 2]

theorem split_roots (r : Fin (n * n) → CPoint) (hi : Function.Injective r)
    (h : ∀ z, (atC z f = 0 ∧ atC z g = 0) ↔ ∃ i, r i = z)
    (hs : ∀ z, atC z f = 0 → atC z g = 0 → jacC f g z ≠ 0) :
    ∃ S : Simple n f g, ∀ x, onChart f x = 0 → onChart g x = 0 → ∃ i, S.real i = x := by
  classical
  let Z := Set.range r
  let R := {z ∈ Z | z = conjugate z}
  let P := {z ∈ Z | WellOrderingRel z (conjugate z)}
  have hz (z : CPoint) : z ∈ Z ↔ atC z f = 0 ∧ atC z g = 0 := (h z).symm
  have hc {z : CPoint} (h0 : z ∈ Z) : conjugate z ∈ Z := by
    rw [hz] at *
    simp [atC_conj, h0]
  have hZ := Set.finite_range r
  let : Fintype R := (hZ.subset (show R ⊆ Z from fun _ h => h.1)).fintype
  let : Fintype P := (hZ.subset (show P ⊆ Z from fun _ h => h.1)).fintype
  let I := Fintype.card R
  let J := Fintype.card P
  let a := (Fintype.equivFin R).symm
  let b := (Fintype.equivFin P).symm
  let u : Fin I → Point := fun i => ((a i).val.1.re, (a i).val.2.re)
  let v : Fin J → CPoint := fun j => (b j).val
  have hu (i : Fin I) : realPoint (u i) = (a i).val := fixed_real (a i).property.2
  have inj : Function.Injective (rootAt u v) := by
    have he : (realPoint ∘ u) = (Subtype.val ∘ a) := funext hu
    unfold rootAt
    change Function.Injective (Sum.elim (realPoint ∘ u) _)
    rw [he]
    exact repr_inj _ _ (Subtype.val_injective.comp a.injective)
      (Subtype.val_injective.comp b.injective) (fun i => (a i).property.2) (fun j =>
        (b j).property.2)
  have hm (i : RootIndex I J) : rootAt u v i ∈ Z := by
    rcases i with i|⟨j, _|_⟩
    · simpa only [rootAt, Sum.elim_inl, hu] using (a i).property.1
    · exact hc (b j).property.1
    · exact (b j).property.1
  have allR (z : CPoint) (h0 : z ∈ Z) (he : z = conjugate z) :
      ∃ i, realPoint (u i) = z := by
    obtain ⟨i, hi⟩ := a.surjective ⟨z, h0, he⟩
    exact ⟨i, (hu i).trans (congrArg Subtype.val hi)⟩
  have hr : Set.range (rootAt u v) = Z := by
    apply Set.Subset.antisymm (Set.range_subset_iff.mpr hm)
    intro z h0
    rcases trichotomous_of WellOrderingRel z (conjugate z) with he|he|he
    · obtain ⟨j, hj⟩ := b.surjective ⟨z, h0, he⟩
      exact ⟨.inr (j, true), congrArg Subtype.val hj⟩
    · obtain ⟨i, hi⟩ := allR z h0 he
      exact ⟨.inl i, hi⟩
    · obtain ⟨j, hj⟩ := b.surjective ⟨conjugate z, hc h0, by rwa [conj_twice]⟩
      exact ⟨.inr (j, false), (congrArg conjugate (congrArg Subtype.val hj)).trans (conj_twice z)⟩
  have size : n * n = I + 2 * J := by
    have he := Nat.card_congr (Equiv.ofInjective r hi)
    have he' := Nat.card_congr (Equiv.ofInjective (rootAt u v) inj)
    rw [hr] at he'
    exact (Nat.card_fin (n * n)).symm.trans ((he.trans he'.symm).trans (card_split I J))
  have hh (i : RootIndex I J) : SimpleAt f g (rootAt u v i) := by
    have ha := (hz _).mp (hm i)
    exact ⟨ha.1, ha.2, hs _ ha.1 ha.2⟩
  refine ⟨⟨I, J, size, u, v, inj, hh⟩, fun x hx hy => ?_⟩
  obtain ⟨i, hi⟩ := allR (realPoint x) ((hz _).mpr (by simp [atC_real, hx, hy])) (conj_real x).symm
  exact ⟨i, by simpa [realPoint, Prod.ext_iff] using hi⟩

end ForgetDB.Harmonics.Signed.Gichev
