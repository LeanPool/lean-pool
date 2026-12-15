/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.TangentHalfSpaceFloor

/-! In coordinates (z,r) on frequency space, a pocket is visible on a normal
line when it contains at least one (z,r). Zero extension in momentum space
forces the inverse normal Fourier integral to vanish on every invisible fiber.
The physical waves below are explicitly synthesized by this inverse integral
and the transverse unitary inverse Fourier transform, in that order. -/

@[expose] public section


noncomputable section
open scoped BigOperators
open MeasureTheory FourierTransform
namespace U22V

variable {ι κ Z : Type*} [Fintype ι] [Fintype κ]

/-- Pockets meeting the entire normal line at transverse frequency z. -/
def normalLinePockets (Ω : ι → Set (Z × ℝ)) (z : Z) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ r, (z, r) ∈ Ω i

theorem normalLinePockets_mem (Ω : ι → Set (Z × ℝ)) (z : Z) (i : ι) :
    i ∈ normalLinePockets Ω z ↔ ∃ r, (z, r) ∈ Ω i := by
  classical
  simp [normalLinePockets]

variable
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z]

/-- The normal inverse Fourier integral is zero, for all normal spatial
coordinates, off the projection of a pocket. Product support only holds a.e. -/
theorem inverse_normal_vanishes_off_pocket (Ω : Set (Z × ℝ)) (q : Z → ℝ → ℂ)
    (hs : ∀ᵐ p ∂(volume : Measure Z).prod (volume : Measure ℝ),
      p ∉ Ω → q p.1 p.2 = 0) :
    ∀ᵐ z ∂(volume : Measure Z), (¬∃ r, (z,r) ∈ Ω) →
      ∀ t, (𝓕⁻ (q z) : ℝ → ℂ) t = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with z hz
  intro hline t
  have hzero : q z =ᵐ[volume] (0 : ℝ → ℂ) := by
    filter_upwards [hz] with r hr
    exact hr (fun h ↦ hline ⟨r,h⟩)
  rw [Real.fourierInv_congr_ae hzero t, Real.fourierInv_eq]
  simp

/-- The normal inverse integral as a function of transverse frequency. -/
def pocketNormalSlice (q : Z → Lp (α := ℝ) ℂ 1) (t : ℝ) : Z → ℂ :=
  fun z ↦ Real.Lp.fourierTransformInv (q z) t

/-- The physical transverse slice synthesized from the zero-extended density. -/
def pocketTransverseSlice (q : Z → Lp (α := ℝ) ℂ 1) (t : ℝ)
    (hn : MemLp (pocketNormalSlice q t) 2 (volume : Measure Z)) : Lp (α := Z) ℂ 2 :=
  𝓕⁻ (hn.toLp _)

/-- The normal slices and their unitary transverse inverses lie in the stated
Hilbert spaces. The physical wave is constructed from these data. -/
structure PocketHalfSpaceInput (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] (a : ℝ) where
  /-- Momentum density as a normal-coordinate L¹ function at each transverse frequency. -/
  density : Z → Lp (α := ℝ) ℂ 1
  normal_mem (t : ℝ) : MemLp (pocketNormalSlice density t) 2 (volume : Measure Z)
  physical_mem : MemLp (fun t : ℝ ↦ pocketTransverseSlice density t (normal_mem t))
    2 (volume.restrict (Set.Ioi a))

/-- Physical wave in L² over the normal half-space, with transverse L² values. -/
def PocketHalfSpaceInput.wave {a : ℝ} (q : PocketHalfSpaceInput Z a) :
    Lp (Lp (α := Z) ℂ 2) 2 (volume.restrict (Set.Ioi a)) :=
  q.physical_mem.toLp _

/-- One constant for the fixed tags, before the pockets, offset, or densities
are chosen. Actual line incidence and product-a.e. support suffice for the
explicitly synthesized physical fields. The two MemLp assumptions put the
displayed iterated transforms in their L² spaces. -/
theorem inverse_pocket_halfSpace_floor (u : ι → EuclideanSpace ℂ κ) :
    ∃ m : ℝ, 0 < m ∧ ∀ (Ω : ι → Set (Z × ℝ))
      (_ : ∀ z : Z, LinearIndependent ℂ (fun i : normalLinePockets Ω z ↦ u i))
      (a : ℝ) (q : ι → PocketHalfSpaceInput Z a)
      (_ : ∀ i, ∀ᵐ p ∂(volume : Measure Z).prod (volume : Measure ℝ),
        p ∉ Ω i → (q i).density p.1 p.2 = 0),
      m * (∑ i, ‖(q i).wave‖ ^ 2) ≤ ∑ j, ‖∑ i, u i j • (q i).wave‖ ^ 2 := by
  classical
  let sets : Finset (Finset ι) := Finset.univ.filter fun s : Finset ι ↦
    LinearIndependent ℂ (fun i : s ↦ u i)
  have hisets : ∀ s ∈ sets, LinearIndependent ℂ (fun i : s ↦ u i) := by
    intro s hs
    exact (Finset.mem_filter.mp hs).2
  obtain ⟨m, hm, hfloor⟩ := tangent_halfSpace_partial_fourier_floor (Z := Z) u sets hisets
  refine ⟨m, hm, ?_⟩
  intro Ω hi a q hs
  let f := fun i ↦ (q i).wave
  apply hfloor a (normalLinePockets Ω) f
  have hvanish := fun i ↦ inverse_normal_vanishes_off_pocket (Ω i) (fun z r ↦ ((q i).density z)
      r) (hs i)
  have hout : ∀ i, ∀ᵐ t ∂volume.restrict (Set.Ioi a), f i t = pocketTransverseSlice (q
      i).density t ((q i).normal_mem t) :=
    fun i ↦ (q i).physical_mem.coeFn_toLp
  filter_upwards [ae_all_iff.mpr hout] with t ht
  have hin : ∀ i, ∀ᵐ z ∂(volume : Measure Z),
      (𝓕 (f i t) : Lp ℂ 2 (volume : Measure Z)) z = Real.Lp.fourierTransformInv ((q i).density
          z) t := by
    intro i
    rw [ht i, pocketTransverseSlice, fourier_fourierInv_eq]
    exact ((q i).normal_mem t).coeFn_toLp
  filter_upwards [ae_all_iff.mpr hin, ae_all_iff.mpr hvanish] with z hz hzero
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi z⟩, ?_⟩
  intro i houtside
  rw [hz i]
  simpa only [Real.Lp.fourierTransformInv_apply] using
    hzero i (fun h ↦ houtside ((normalLinePockets_mem Ω z i).mpr h)) t

end U22V
