/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C180ProjectedJet.C180ReviewModel.ProjectedJet
public import LeanPool.C180ProjectedJet.C180Generic.Saturation

/-! One ambient finite Fourier multiplier, physically projected by a real
reciprocal plane or line. Finset labels are representatives of signed
pairs, and both frequencies in each tone are kept or removed together. -/

@[expose] public section

noncomputable section
open Finset AddMonoidAlgebra Submodule Complex
open scoped ComplexConjugate
namespace C180.Generic
open C180.Anchor
open C180.Bank hiding Lattice physical

open Classical in
/-- Subtype labels in the payload whose vectors lie on the specified line. -/
def onRay {d : ℕ} {S : Finset (Lattice d)} (h : Lattice d) : Finset S :=
  Finset.univ.filter (fun k => physical k.val ∈ ray h)

open Classical in
/-- The Fourier polynomial restricted to the target line. -/
def payloadLine {d : ℕ} {S : Finset (Lattice d)} (h : Lattice d) (z : S → ℂ) :
    FourierPoly (Lattice d) :=
  ∑ k ∈ onRay h, tone k.val (z k)

open Classical in
/-- The conjugate-paired Fourier tone of one reference. -/
def referenceTone {d : ℕ} {R : Finset (Lattice d)} (r : R) (c : R → ℂ) :
    FourierPoly (Lattice d) := tone r.val (c r)

open Classical in
theorem mask_payload_line {d : ℕ} {S R : Finset (Lattice d)} {rows : Finset (Row d)}
    (bank : ValidBank S R rows) (h : S) (z : S → ℂ) (c : R → ℂ) :
    mask S R z c (ray h.val) = payloadLine h.val z := by
  classical
  have er : (Finset.univ.filter (fun k : R => physical k.val ∈ ray h.val))=∅ := by
    ext r
    simp [bank.offPayload r.val r.property h.val h.property]
  unfold mask payloadLine onRay
  rw [er, sum_empty, add_zero]

open Classical in
theorem mask_reference_line {d : ℕ} {S R : Finset (Lattice d)} {rows : Finset (Row d)}
    (s : signedLabels S) (bank : ValidBank S R rows) (r : R) (z : S → ℂ) (c : R → ℂ) :
    mask S R z c (ray r.val) = referenceTone r c := by
  classical
  have es : (Finset.univ.filter (fun k : S => physical k.val ∈ ray r.val))=∅ := by
    ext k
    have kn : k.val ≠ 0 := fun e => s.1 (e ▸ k.property)
    have e : physical k.val ∉ ray r.val := fun hr =>
      bank.offPayload r.val r.property k.val k.property (reverse_ray kn hr)
    simp [e]
  have er : (Finset.univ.filter (fun k : R => physical k.val ∈ ray r.val))={r} := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hk
      by_contra ne
      exact bank.distinctRays r.val r.property k.val k.property (fun e => ne (Subtype.ext e)) hk
    · rintro rfl
      apply physical_on_ray
  unfold mask referenceTone
  rw [es, er, sum_empty, sum_singleton, zero_add]

open Classical in
theorem mask_selected_plane {d : ℕ} {S R : Finset (Lattice d)} {rows : Finset (Row d)}
    (s : signedLabels S) (bank : ValidBank S R rows) (h : S) (a : Lattice d)
    (j : (h.val, a) ∈ rows) (z : S → ℂ) (c : R → ℂ) :
    let g := bank.actual _ j
    mask S R z c (selectedPlane h.val a)=
      payloadLine h.val z + referenceTone ⟨a, g.2.1⟩ c +
        referenceTone ⟨a + h.val, g.2.2.1⟩ c := by
  classical
  intro g
  let r : R := ⟨a, g.2.1⟩
  let b : R := ⟨a + h.val, g.2.2.1⟩
  have sep : r ≠ b := by
    intro eq
    apply s.1
    have e : a = a + h.val := congrArg Subtype.val eq
    have e' : h.val = 0 := add_left_cancel (by simpa using e.symm : a + h.val = a + 0)
    exact e' ▸ h.property
  have er : (Finset.univ.filter (fun k : R => physical k.val ∈ selectedPlane h.val a))={r, b} := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact (g.2.2.2.2.1 k.val k.property).trans (by simp [r, b, Subtype.ext_iff])
  have es : (Finset.univ.filter (fun k : S => physical k.val ∈ selectedPlane h.val a)) = onRay
    h.val := by
    ext k
    simp only [onRay, mem_filter, mem_univ, true_and]
    exact g.2.2.2.2.2 k.val k.property
  unfold mask payloadLine
  rw [es, er, sum_insert (by simp [sep]), sum_singleton]
  simp only [referenceTone]
  abel

open Classical in
/-- The payload line represented in the primitive lattice coordinate. -/
def rayCoordinates {d : ℕ} {S : Finset (Lattice d)} (h : Lattice d)
    (m : integerLine h → ℤ) (z : S → ℂ) : PlanePoly :=
  ∑ k ∈ onRay h, if hk : physical k.val ∈ ray h then tone (m ⟨k.val, hk⟩, 0) (z k) else 0

open Classical in
theorem rayCoordinates_degree {d : ℕ} {S : Finset (Lattice d)} (h : Lattice d)
    (m : integerLine h → ℤ) (z : S → ℂ) : degree 0 (rayCoordinates h m z) := by
  classical
  unfold rayCoordinates
  have term (k : S) : degree 0 (if hk : physical k.val ∈ ray h then
      tone (m ⟨k.val, hk⟩, 0) (z k) else 0) := by
    split
    · change degree 0 (single (_, 0) _ + single (_, 0) _)
      exact degree_add (degree_single (_, 0) _) (degree_single (_, 0) _)
    · simp [degree]
  generalize onRay h = T
  induction T using Finset.induction_on with
  | empty => simp [degree]
  | @insert k T hT ih => rw [sum_insert hT]; exact degree_add (term k) ih

open Classical in
theorem rayCoordinates_coeff {d : ℕ} {S : Finset (Lattice d)} (h : Lattice d)
    (m : integerLine h → ℤ) (z : S → ℂ) (j : ℤ) :
    (rayCoordinates h m z).coeff (j, 0)=
      ∑ k ∈ onRay h, if hk : physical k.val ∈ ray h then
        (if m ⟨k.val, hk⟩=j then z k else 0) + (if -m ⟨k.val, hk⟩=j then conj (z k) else 0)
        else 0 := by
  classical
  unfold rayCoordinates
  rw [coeff_sum, Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro k hk
  rw [dite_eq_left ((mem_filter.mp hk).2), dite_eq_left ((mem_filter.mp hk).2)]
  simp [tone, coeff_single, Finsupp.single_apply, Prod.ext_iff]

open Classical in
theorem rayCoordinates_target {d : ℕ} {S : Finset (Lattice d)} (s : signedLabels S)
    (h : S) (p : Lattice d) (m : integerLine h.val → ℤ) (z : S → ℂ)
    (e : ∀ k, m k • p = k.val) :
    let n := m ⟨h.val, physical_on_ray h.val⟩
    (rayCoordinates h.val m z).coeff 0 = 0 ∧
      (rayCoordinates h.val m z).coeff (n, 0) = z h ∧
      (rayCoordinates h.val m z).coeff (-n, 0) = conj (z h) := by
  classical
  intro n
  have he : n • p = h.val := e ⟨h.val, physical_on_ray h.val⟩
  have hn (k : S) : k.val ≠ 0 := fun eq => s.1 (eq ▸ k.property)
  have nn (k : S) (hk : physical k.val ∈ ray h.val) : m ⟨k.val, hk⟩ ≠ 0 := by
    intro eq
    exact hn k (by simpa [eq] using (e ⟨k.val, hk⟩).symm)
  have pos (k : S) (hk : physical k.val ∈ ray h.val) (eq : m ⟨k.val, hk⟩=n) : k = h :=
    Subtype.ext ((e ⟨k.val, hk⟩).symm.trans (eq ▸ he))
  have neg (k : S) (hk : physical k.val ∈ ray h.val) : -m ⟨k.val, hk⟩ ≠ n := by
    intro eq
    apply s.2 k.val k.property
    have hh := congrArg (fun y : ℤ => y • p) eq
    rw [neg_zsmul, e, he] at hh
    exact hh.symm ▸ h.property
  have inT : h ∈ onRay (S := S) h.val := by simp [onRay, physical_on_ray]
  refine ⟨?_, ?_, ?_⟩
  · change (rayCoordinates h.val m z).coeff (0, 0) = 0
    rw [rayCoordinates_coeff]
    apply sum_eq_zero
    intro k hk
    have kr := (mem_filter.mp hk).2
    rw [dite_eq_left kr]
    simp [nn k kr]
  · rw [rayCoordinates_coeff, sum_eq_single h]
    · simp [n, physical_on_ray, neg h (physical_on_ray _)]
    · intro k hk neq
      have kr := (mem_filter.mp hk).2
      rw [dite_eq_left kr]
      have ep : m ⟨k.val, kr⟩ ≠ n := fun eh => neq (pos k kr eh)
      simp [ep, neg k kr]
    · exact fun bad => (bad inT).elim
  · rw [rayCoordinates_coeff, sum_eq_single h]
    · rw [dite_eq_left (physical_on_ray _)]
      have ne : n ≠ -n := fun hq => neg h (physical_on_ray _) (by simpa [n] using hq.symm)
      change (if n = -n then z h else 0) + (if -n = -n then conj (z h) else 0) = _
      simp [ne]
    · intro k hk neq
      have kr := (mem_filter.mp hk).2
      rw [dite_eq_left kr]
      have ep : m ⟨k.val, kr⟩ ≠ -n := fun he => neg k kr (by omega)
      have em : -m ⟨k.val, kr⟩ ≠ -n := fun he => neq (pos k kr (by omega))
      simp [ep, em]
    · exact fun bad => (bad inT).elim

open Classical in
theorem physical_tone_map {d : ℕ} {G : Type*} [AddGroup G] (L : G →+ Lattice d)
    (k : G) (v : ℂ) : C180.Bank.physical L (tone k v) = torusMultiplier (tone (L k) v) := by
  simp [torusMultiplier, tone, physical_single]

open Classical in
theorem rayCoordinates_physical {d : ℕ} {S : Finset (Lattice d)} (h p a : Lattice d)
    (m : integerLine h → ℤ) (z : S → ℂ) (e : ∀ k, m k • p = k.val) :
    C180.Bank.physical (planeLattice p a) (rayCoordinates h m z)=
      torusMultiplier (payloadLine h z) := by
  classical
  simp only [rayCoordinates, payloadLine, map_sum]
  apply sum_congr rfl
  intro k hk
  have kr := (mem_filter.mp hk).2
  rw [dite_eq_left kr, physical_tone_map]
  congr
  change m ⟨k.val, kr⟩ • p + (0 : ℤ) • a = k.val
  simpa using e ⟨k.val, kr⟩

end C180.Generic
