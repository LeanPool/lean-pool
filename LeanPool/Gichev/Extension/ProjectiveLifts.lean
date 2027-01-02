/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.ProjectiveLines

/-!
# Counting unit lifts of real projective points
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Projective
open Filter Topology
open scoped ContDiff
variable {n : ℕ} {f g : Form}

/-- Choose a sphere point above a projective common zero. -/
def representative (p : Zeros f g) : SphereZero f g :=
  Classical.choose p.property

@[simp] lemma rep_point (p : Zeros f g) : point (representative p).val = p.val :=
  Classical.choose_spec p.property

/-- Lift a projective zero to its chosen representative or its antipode using a Boolean. -/
def lifted (hf : Harmonic n f) (hg : Harmonic n g) (hn : Even n)
    (b : Zeros f g × Bool) : SphereZero f g :=
  let z := representative b.1
  if b.2 then z else
    ⟨anti z.val, (descends hf hn z.val).trans z.property.1,
      (descends hg hn z.val).trans z.property.2⟩

lemma projected (hf : Harmonic n f) (hg : Harmonic n g) (hn : Even n)
    (b : Zeros f g × Bool) :
    point (lifted hf hg hn b).val = b.1.val := by
  rcases b with ⟨p, _|_⟩ <;> simp [lifted]

/-- For even degree, a projective zero and a sign specify a unique spherical zero. -/
def twoLifts (hf : Harmonic n f) (hg : Harmonic n g) (hn : Even n) :
    (Zeros f g × Bool) ≃ SphereZero f g :=
  Equiv.ofBijective (lifted hf hg hn) (by
    constructor
    · rintro ⟨p, i⟩ ⟨q, j⟩ e
      have eq : p = q := by
        apply Subtype.ext
        exact (projected hf hg hn (p, i)).symm.trans
          ((congrArg (fun z : SphereZero f g => point z.val) e).trans (projected hf hg hn (q, j)))
      subst q
      have l := congrArg Subtype.val e
      cases i <;> cases j
      · rfl
      · exact (free _ l).elim
      · exact (free _ l.symm).elim
      · rfl
    intro z
    let p : Zeros f g := ⟨point z.val, z, rfl⟩
    have e : z.val ∈ point (representative p).val := by
      rw [rep_point]; exact Or.inl rfl
    rcases e with h|h
    · exact ⟨(p, true), Subtype.ext h.symm⟩
    · exact ⟨(p, false), Subtype.ext h.symm⟩)

lemma twice (hf : Harmonic n f) (hg : Harmonic n g) (hn : Even n) :
    Nat.card (SphereZero f g) = 2 * Nat.card (Zeros f g) := by
  rw [← Nat.card_congr (twoLifts hf hg hn), Nat.card_prod]
  simp [mul_comm]

end ForgetDB.Harmonics.Signed.Gichev.Projective
end
