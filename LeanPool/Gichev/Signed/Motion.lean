/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Move

/-! # Quotient maps along an arbitrary line of pairs of forms

The reduction at each sufficiently small parameter has precisely the
homogeneous multiples of the deformed pair as kernel. The space in
which the resulting moment functionals act stays fixed. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Filter Topology Module Finset Division

/-- The one-parameter family of forms `f + t F`. -/
def deformation (f F : Form) (t : ℝ) : Form := f + C t * F

@[simp] theorem deformation_zero (f F : Form) : deformation f F 0 = f := by simp [deformation]

variable {n m : ℕ} {f g F G : Form}

theorem deformation_degree (hf : f.IsHomogeneous n) (hF : F.IsHomogeneous n) (t : ℝ) :
    (deformation f F t).IsHomogeneous n := hf.add (hF.C_mul _)

/-- The linear projection onto the homogeneous component of degree `m`. -/
def project (m : ℕ) : Form →ₗ[ℝ] slice m :=
  (homogeneousComponent m).codRestrict _ (homogeneousComponent_isHomogeneous m)

theorem project_eq {p : Form} (hp : p.IsHomogeneous m) : (project m p).val = p :=
  (homogeneousComponent_of_mem hp).trans (ite_eq_left rfl)

/-- A continuous family of quotient maps with kernel in degree `m` given near zero by the
deformed relations. -/
structure Motion (n m : ℕ) (f g F G : Form) where
  /-- The linear map taking a form to its quotient coordinates at deformation parameter `t`. -/
  reduce : ℝ → Form →ₗ[ℝ] QuotientSpace n
  continuous : ∀ p, Continuous (fun t => reduce t p)
  covers : ∀ z, ∃ p, p.IsHomogeneous m ∧ reduce 0 p = z
  exact_kernel : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p : Form, p.IsHomogeneous m →
    (reduce t p = 0 ↔ ∃ a b : Slice.low n m,
      p = a.val * deformation f F t + b.val * deformation g G t)

theorem motion_nonempty (hn : 0 < n) (hm : m = n - 1 + (n - 1) ∨ m = n - 1 + n)
    (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n)
    (hf' : f ≠ 0) (hg' : g ≠ 0) (hfg : IsRelPrime f g) : Nonempty (Motion n m f g F G) := by
  let U := Slice.mult m hf hg
  let V := Slice.mult m hF hG
  have hd : finrank ℝ ((slice m) ⧸ U.range) = finrank ℝ (QuotientSpace n) := by
    rw [finrank_pi, Fintype.card_fin]
    exact Slice.quotient_dimension hn hm hf hg hf' hg' hfg
  obtain ⟨R, hc, hs, hk⟩ := moving_quotient U V
    (Slice.mult_injective (by omega) hf hg hf' hg' hfg) hd
  refine ⟨⟨fun t => (R t).comp (project m), fun p => hc _, ?_, ?_⟩⟩
  · intro z
    obtain ⟨p, hp⟩ := hs z
    have he : project m p.val = p := Subtype.ext (project_eq p.property)
    exact ⟨p.val, p.property, by rw [LinearMap.comp_apply, he, hp]⟩
  filter_upwards [hk] with t ht
  intro p hp
  have he (a b : Slice.low n m) :
      ((U + t • V) (a, b)).val = a.val * deformation f F t + b.val * deformation g G t := by
    change a.val * f + b.val * g + t • (a.val * F + b.val * G) = _
    rw [smul_eq_C_mul, deformation, deformation]
    ring
  rw [LinearMap.comp_apply, ht]
  constructor
  · rintro ⟨⟨a, b⟩, hab⟩
    exact ⟨a, b, by rw [← he, hab, project_eq hp]⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨(a, b), Subtype.ext (by rw [he, ← hab, project_eq hp])⟩

namespace Motion

variable (R : Motion n m f g F G)

theorem kernel : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p : Form, p.IsHomogeneous m → R.reduce t p = 0 →
    p ∈ Ideal.span ({deformation f F t, deformation g G t} : Set Form) := by
  filter_upwards [R.exact_kernel] with t ht
  intro p hp h
  obtain ⟨a, b, hab⟩ := (ht p hp).mp h
  exact Ideal.mem_span_pair.mpr ⟨a.val, b.val, hab.symm⟩

theorem kernel_zero (p : Form) (hp : p.IsHomogeneous m) (h : R.reduce 0 p = 0) :
    p ∈ Ideal.span ({f, g} : Set Form) := by
  simpa only [deformation_zero] using R.kernel.self_of_nhds p hp h

theorem continuous_family {T : Type} [TopologicalSpace T] {a : T → Form}
    (ha : Family a) {p : T → ℝ} (hp : Continuous p) :
    Continuous (fun x => R.reduce (p x) (a x)) := by
  induction ha with
  | fixed q => exact (R.continuous _).comp hp
  | add _ _ u v => simp only [map_add]; exact u.add v
  | scale c hc _ u => simp only [← smul_eq_C_mul, map_smul]; exact hc.smul u

end Motion

theorem linear_family {ι : Type} [Finite ι] (L : (ι → ℝ) →ₗ[ℝ] Form) : Family L := by
  let := Fintype.ofFinite ι
  classical
  have he : ⇑L = fun x => ∑ i, C (x i) * L (Pi.single i 1) := by
    funext x
    conv_lhs => rw [← univ_sum_single x, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← smul_eq_C_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [he]
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .fixed _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact ((Family.fixed _).scale (fun x => x i) (continuous_apply i)).add ih

end ForgetDB.Harmonics.Signed
