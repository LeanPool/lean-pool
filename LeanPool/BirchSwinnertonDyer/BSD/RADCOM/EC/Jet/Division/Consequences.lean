/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Natural
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Division
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.DivisionProof

/-! # Consequences of `JetDivision` -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG

variable {A : Type} [CommRing A]

namespace Curve

open IsLocalRing

variable [IsLocalRing A] {E : Curve} [E.Smooth A]
  {P Q : E.Proj A} {r : ℕ} {L : Line (E.X A)} {s : (E.X A).Fn}

theorem monic_zAt (P : E.Proj A) : (E.X A).Monic (E.zAt P) := JetDivision.monic P

theorem Van.divide (h : E.Van P r s) (hs : s ∈ L.sects) :
    ∃ t ∈ (L - r • E.thetaAt P).sects, s = E.zAt P ^ r * t := by
  induction r generalizing s L with
  | zero => exact ⟨s, by simpa, by simp⟩
  | succ r ih =>
    obtain ⟨u,hu,rfl⟩ := JetDivision.divide P hs ((van_one_iff_eval P hs).mp (h.mono (by omega)))
    have hv : E.Van P r u := by
      apply (van_zAt_pow_mul_iff (r := 1)).mp
      simpa [add_comm 1] using h
    obtain ⟨t,ht,rfl⟩ := ih hv hu
    rw [sub_sub, add_comm] at ht
    exact ⟨t, by rwa [succ_nsmul], by rw [pow_succ',mul_assoc]⟩

theorem van_iff_dvd (hs : s ∈ L.sects) :
    E.Van P r s ↔ E.zAt P ^ r ∣ s :=
  ⟨fun h => let ⟨t,_,e⟩ := h.divide hs; ⟨t,e⟩,
   by rintro ⟨t,rfl⟩; exact van_zAt_pow.mul_right t⟩

theorem divide_many {ι : Type*} (P : ι → E.Proj A)
    (hinj : Function.Injective fun i => (P i).map (residue A))
    (r : ι → ℕ) (S : Finset ι) (hs : s ∈ L.sects)
    (h : ∀ i ∈ S, E.Van (P i) (r i) s) :
    ∃ t ∈ (L - ∑ i ∈ S, r i • E.thetaAt (P i)).sects,
      s = (∏ i ∈ S, E.zAt (P i) ^ r i) * t := by
  classical
  induction S using Finset.induction_on generalizing L s with
  | empty => exact ⟨s, by simpa, by simp⟩
  | @insert i S hi ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨u, hu, rfl⟩ := h.1.divide hs
    have hv (j) (hj : j ∈ S) : E.Van (P j) (r j) u :=
      (van_mul_of_isUnit_left (isUnit_jet_zAt_pow (hinj.ne (ne_of_mem_of_not_mem hj hi)) _)).mp
        (h.2 j hj)
    obtain ⟨t, ht, rfl⟩ := ih hu hv
    rw [sub_sub] at ht
    exact ⟨t, by rwa [Finset.sum_insert hi], by rw [Finset.prod_insert hi,mul_assoc]⟩

theorem divide_many_field {F : Type} [Field F] [E.Smooth F] {L : Line (E.X F)}
    {s : (E.X F).Fn} {ι : Type*} (P : ι → E.Proj F) (hinj : Function.Injective P)
    (r : ι → ℕ) (S : Finset ι) (hs : s ∈ L.sects)
    (h : ∀ i ∈ S, E.Van (P i) (r i) s) :
    ∃ t ∈ (L - ∑ i ∈ S, r i • E.thetaAt (P i)).sects,
      s = (∏ i ∈ S, E.zAt (P i) ^ r i) * t :=
  divide_many P ((Proj.map_injective (residue F).injective).comp hinj) r S hs h

end Curve
end OAI.NumberTheory.BSD.RADCOM
