/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Orthogonality
public import LeanPool.Gichev.Signed.Lifts
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # The real polynomials have no common nonunit factor

Use stereographic projection away from two selected points. The
complement of a finite set in the plane is connected. A factor whose
zeros are finite therefore has constant weak sign on the sphere. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open MvPolynomial MeasureTheory Module
open Angular.Cartesian

local instance : Fact (finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩

theorem sphere_infinite : Infinite Sphere := by
  let u : Sphere := ⟨EuclideanSpace.single (2 : Fin 3) 1, by simp⟩
  let e := stereographic' 2 u
  apply Infinite.of_injective e.symm
  intro x y he
  have ht : e.target = Set.univ := stereographic'_target _
  exact e.symm.injOn (by rw [e.symm_source, ht]; trivial) (by rw [e.symm_source, ht]; trivial) he

theorem fixed_sign {h : Sphere → ℝ} (hc : Continuous h) (hf : {z | h z = 0}.Finite) :
    (∀ z, 0 ≤ h z) ∨ ∀ z, h z ≤ 0 := by
  classical
  by_contra! h
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  let : Infinite Sphere := sphere_infinite
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset ({u, v} : Finset Sphere)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  let e := stereographic' 2 w
  have ht : e.target = Set.univ := stereographic'_target _
  have hs : e.source = {w}ᶜ := stereographic'_source _
  have heu : e.symm (e u) = u := e.left_inv (by simpa [hs] using Ne.symm hw.1)
  have hev : e.symm (e v) = v := e.left_inv (by simpa [hs] using Ne.symm hw.2)
  have he : Continuous e.symm := continuousOn_univ.mp (ht ▸ e.continuousOn_symm)
  let s := e.symm ⁻¹' {z | h z = 0}
  have hfin : s.Finite :=
    hf.preimage (e.symm.injOn.mono (by rw [e.symm_source, ht]; exact Set.subset_univ _))
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← finrank_eq_rank]
    norm_num
  have hconn := hfin.countable.isConnected_compl_of_one_lt_rank hr
  have hu' : e u ∈ sᶜ := by simpa [s, heu] using hu.ne
  have hv' : e v ∈ sᶜ := by simpa [s, hev] using hv.ne'
  obtain ⟨x, hx, hx'⟩ := hconn.isPreconnected.intermediate_value hu' hv'
    (hc.comp he).continuousOn (show 0 ∈ Set.Icc ((h ∘ e.symm) (e u)) ((h ∘ e.symm) (e v)) by
      simpa [heu, hev] using And.intro hu.le hv.le)
  exact hx hx'

theorem average_pos_of_nonneg {p : Form} (hp : ∀ z, 0 ≤ value p z)
    (hu : ∃ z, value p z ≠ 0) : 0 < average p := by
  let : IsFiniteMeasure area := by unfold area; infer_instance
  let : area.IsOpenPosMeasure := by unfold area; infer_instance
  let : NeZero area := ⟨Measure.toSphere_ne_zero _⟩
  obtain ⟨u, hu⟩ := hu
  apply mul_pos (inv_pos.mpr measureReal_univ_pos)
  exact (value_continuous p).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) hp hu

variable {n : ℕ} {f g p a : Form}

theorem finite_sign_moment (he : f = p * a) (hs : {z | value p z = 0}.Finite)
    (hne : ∃ z, value f z ≠ 0) : average (f * a) ≠ 0 := by
  have ht (z) : value (f * a) z = value p z * (value a z) ^ 2 := by
    simp only [value, he, map_mul, sq, mul_assoc]
  obtain ⟨u, hu⟩ := hne
  have hn : value (f * a) u ≠ 0 := by
    have ha : value a u ≠ 0 := fun h => hu (by simp [value, he, show eval _ a = 0 from h])
    simpa only [value, map_mul] using mul_ne_zero hu ha
  rcases fixed_sign (value_continuous p) hs with h | h
  · exact (average_pos_of_nonneg (fun z => by rw [ht]; exact mul_nonneg (h z) (sq_nonneg _))
      ⟨u, hn⟩).ne'
  · have hm : 0 < average (0 - f * a) := by
      apply average_pos_of_nonneg
      · intro z
        change 0 ≤ eval _ (0 - f * a)
        rw [map_sub, map_zero, sub_nonneg]
        change value (f * a) z ≤ 0
        rw [ht]
        exact mul_nonpos_of_nonpos_of_nonneg (h z) (sq_nonneg _)
      · exact ⟨u, by simpa [value] using hn⟩
    rw [mean_sub, Angular.Cartesian.mean_zero] at hm
    exact (sub_pos.mp hm).ne

theorem Harmonic.factor_unit (hf : Harmonic n f) (hn : f ≠ 0)
    (hd : p ∣ f) (hs : {z | value p z = 0}.Finite) : IsUnit p := by
  obtain ⟨a, ha⟩ := hd
  have hp : p ≠ 0 := fun h => hn (by rw [ha, h, zero_mul])
  have ha' : a ≠ 0 := fun h => hn (by rw [ha, h, mul_zero])
  have hdeg := hf.1.totalDegree hn
  rw [ha, totalDegree_mul_of_isDomain hp ha'] at hdeg
  have hl : p.totalDegree = 0 := by
    by_contra hc
    exact finite_sign_moment ha hs (on_sphere_ne_zero hf.1 hn) (hf.orthogonal (by omega))
  have he := totalDegree_eq_zero_iff_eq_C.mp hl
  have hc : p.coeff 0 ≠ 0 := fun h => hp (by rw [he, h, map_zero])
  exact he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map (C : ℝ →+* Form)

theorem Harmonic.infinite_zeros (hf : Harmonic n f) (hn : 0 < n) :
    {z | value f z = 0}.Infinite := by
  intro hs
  have hne : f ≠ 0 := by
    intro he
    have h : (Set.univ : Set Sphere).Finite := by simpa [he, value] using hs
    exact (Set.infinite_univ (α := Sphere) (h := sphere_infinite)) h
  have he := finite_sign_moment (show f = f * 1 from (mul_one _).symm) hs
    (on_sphere_ne_zero hf.1 hne)
  exact he (by rw [mul_one, hf.mean_zero hn])

theorem harmonic_coprime [Finite (SphereZero f g)] (hf : Harmonic n f) (hg : Harmonic n g)
    (hn : 0 < n) : f ≠ 0 ∧ g ≠ 0 ∧ IsRelPrime f g := by
  have hs : {z | value f z = 0 ∧ value g z = 0}.Finite := Set.finite_coe_iff.mp inferInstance
  have hf' : f ≠ 0 := fun he => hg.infinite_zeros hn (by simpa [he, value] using hs)
  have hg' : g ≠ 0 := fun he => hf.infinite_zeros hn (by simpa [he, value] using hs)
  refine ⟨hf', hg', ?_⟩
  intro p h₁ h₂
  apply hf.factor_unit hf' h₁
  refine hs.subset ?_
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  intro z hz
  change value p z = 0 at hz
  simp only [Set.mem_ofPred_eq, ha, hb, value, map_mul, show eval _ p = 0 from hz, zero_mul,
    and_self]

end ForgetDB.Harmonics.Signed
