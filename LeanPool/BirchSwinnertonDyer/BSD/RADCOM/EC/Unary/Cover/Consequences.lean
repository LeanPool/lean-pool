/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Cover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofCover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofStable
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofCover.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofStable.Consequences

/-! # Consequences of `UnaryCover`, `UnaryStable` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG AG.Space Function

variable {E : Curve} {F : Type} [Field F] [IsAlgClosed F] [E.Smooth F]

namespace Curve
variable (E F)

lemma zsmul_surjective_algClosed {n : ℤ} (hn : n ≠ 0) :
    Surjective ((n • ·) : E.Point F → E.Point F) :=
  UnaryCover.surjective E F hn

lemma nsmul_surjective_algClosed {n : ℕ} (hn : n ≠ 0) :
    Surjective ((n • ·) : E.Point F → E.Point F) := by
  simpa using E.zsmul_surjective_algClosed F (n := n) (by exact_mod_cast hn)

lemma card_nsmul_fiber {n : ℕ} (hn : (n : F) ≠ 0) (a : E.Point F) :
    Nat.card {x : E.Point F // n • x = a} = n^2 := by
  have h := UnaryCover.card E F (n := n) (by simpa) a
  simp only [natCast_zsmul] at h
  exact_mod_cast h

end Curve

lemma AG.Line.HasDiv.stable_eval {L : Line (E.X F)} {d : ℤ} {a : E.Point F}
    (h : L.HasDiv d a) (hd : 0 < d) (K : AddSubgroup (E.Point F)) (hdv : (Nat.card K : ℤ) ∣ d) :
    ∃ S : Finset (E.Point F),
      (S.card : ℤ) = d ∧
      (∀ x ∈ S, ∀ y ∈ K, x + y ∈ S) ∧
      Bijective (fun s : L.sects => fun x : S => s.val (R := .of F F) x.val.toProj) := by
  classical
  obtain ⟨m, e⟩ := hdv
  have hm : 0 < m := pos_of_mul_pos_right (by rwa [← e]) (Int.natCast_nonneg (Nat.card K))
  have : Finite K := Nat.finite_of_card_ne_zero (by intro eq; rw [eq] at e; simp at e; omega)
  let := Fintype.ofFinite K
  let ι := Fin m.toNat
  have c : (Nat.card ι : ℤ) * Nat.card K = d := by
    rw [Nat.card_fin, Int.toNat_of_nonneg hm.le, mul_comm, ← e]
  obtain ⟨x, hi, hb⟩ := UnaryStable.stable h hd K ι c
  let f : ι × K ↪ E.Point F := ⟨_, hi⟩
  let S := Finset.univ.map f
  refine ⟨S, ?_, ?_, ?_⟩
  · simpa [S, Nat.card_eq_fintype_card] using c
  · rintro _ hs y hy
    obtain ⟨⟨i,a⟩, _, rfl⟩ := Finset.mem_map.mp hs
    exact Finset.mem_map.mpr ⟨(i,a+⟨y,hy⟩), Finset.mem_univ _, (add_assoc ..).symm⟩
  · let g : ι × K → S := fun i => ⟨f i, Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    have hg : Bijective g := by
      refine ⟨fun _ _ heq => f.injective (congrArg Subtype.val heq), ?_⟩
      rintro ⟨_,hs⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hs
      exact ⟨i,rfl⟩
    have hg' : Bijective (fun v : S → F => v ∘ g) := hg.comp_right
    exact (hg'.of_comp_iff' _).mp hb

end OAI.NumberTheory.BSD.RADCOM
