/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LocalLinear

/-! # The bilinear density by polarization on the common local domain -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


variable {f g : X → ℝ} {U : Set X}

omit [CompleteSpace F] [μ.Regular] [SecondCountableTopology X] [BorelSpace X]
    [SigmaFinite μ] in
include h in
theorem region_iff : D.LocalDomain U f ↔ U ⊆ region D f := by
  constructor
  · intro l x hx
    obtain ⟨V,o,m,u,e⟩ := l x hx
    have p : (V,u) ∈ patches D f := ⟨o,0,by simpa⟩
    exact mem_iUnion.mpr ⟨⟨_,p⟩,m⟩
  intro i x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (i hx)
  obtain ⟨o,c,p⟩ := j.property
  have t : D.LocalDomain j.val.1 (fun y => f y + c) :=
    fun _ hy => ⟨_,o,hy,j.val.2,p⟩
  have a : D.LocalDomain j.val.1 f := by
    simpa using t.linear (h.local_const j.val.1 (-c)) 1 1
  exact a x hj

theorem localGamma_quad (hf : D.LocalDomain U f) (hg : D.LocalDomain U g) (r : ℝ) :
    ∀ᵐ x ∂μ.restrict U,
      h.localGamma d (fun y => f y + r*g y) x = (1-r) * h.localGamma d f x +
        r * h.localGamma d (fun y => f y + g y) x + (r^2-r) * h.localGamma d g x := by
  apply patch_ae
  intro x hx
  obtain ⟨V,o,m,u,e⟩ := hf x hx
  obtain ⟨W,p,n,v,a⟩ := hg x hx
  have b : ∀ᵐ y ∂μ, y ∈ V ∩ W → D.j (u+v) y = f y + g y := by
    filter_upwards [e,a,rep_add (D := D) (a := u) (b := v) EventuallyEq.rfl EventuallyEq.rfl]
      with y he ha hb hi
    rw [hb,he hi.1,ha hi.2]
  have c : ∀ᵐ y ∂μ, y ∈ V ∩ W → D.j (u+r • v) y = f y + r*g y := by
    filter_upwards [e,a,rep_add (D := D) (a := u) EventuallyEq.rfl
      (rep_smul (D := D) (a := v) EventuallyEq.rfl r)] with y he ha hb hi
    rw [hb,he hi.1,ha hi.2]
  refine ⟨V ∩ W,o.inter p,⟨m,n⟩,?_⟩
  filter_upwards [h.localGamma_rep d (o.inter p) b,h.localGamma_rep d (o.inter p) c,
    ae_restrict_of_ae_restrict_of_subset inter_subset_left (h.localGamma_rep d o e),
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (h.localGamma_rep d p a),
    ae_restrict_of_ae (h.formGamma_quad d u v r)] with y h1 h2 h3 h4 h5
  rwa [h1,h2,h3,h4]

/-- Polarize the local energy densities on the common form domain. -/
def localBilin (f g : X → ℝ) : X → ℝ :=
  (region D f ∩ region D g).indicator (fun x =>
    (h.localGamma d (fun y => f y + g y) x - h.localGamma d f x - h.localGamma d g x) / 2)

theorem localBilin_measurable (f g : X → ℝ) : Measurable (h.localBilin d f g) := by
  have o (u : X → ℝ) : IsOpen (region D u) := isOpen_iUnion fun i => i.property.1
  exact ((((h.localGamma_measurable d _).sub (h.localGamma_measurable d _)).sub
    (h.localGamma_measurable d _)).div_const _).indicator ((o f).inter (o g)).measurableSet

theorem localBilin_eq (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g) (x : X) :
    h.localBilin d f g x = (h.localGamma d (fun y => f y + g y) x -
      h.localGamma d f x - h.localGamma d g x) / 2 := by
  exact indicator_of_mem (show x ∈ region D f ∩ region D g from
    ⟨h.region_iff.mp hf (mem_univ x),h.region_iff.mp hg (mem_univ x)⟩) _

theorem localBilin_symm (f g : X → ℝ) : h.localBilin d f g = h.localBilin d g f := by
  unfold localBilin
  rw [inter_comm,show (fun y => f y + g y) = (fun y => g y + f y) by ext; apply add_comm]
  congr 1
  ext
  ring

theorem localBilin_cs (f g : X → ℝ) :
    ∀ᵐ x ∂μ, |h.localBilin d f g x| ≤
      Real.sqrt (h.localGamma d f x) * Real.sqrt (h.localGamma d g x) := by
  let V := region D f ∩ region D g
  have op : IsOpen V := (isOpen_iUnion fun i : patches D f => i.property.1).inter
    (isOpen_iUnion fun i : patches D g => i.property.1)
  have a : D.LocalDomain V f := h.region_iff.mpr inter_subset_left
  have b : D.LocalDomain V g := h.region_iff.mpr inter_subset_right
  let s := TopologicalSpace.denseSeq ℝ
  filter_upwards [(ae_restrict_iff' op.measurableSet).mp
    (ae_all_iff.mpr fun n => h.localGamma_quad d a b (s n))] with x hx
  by_cases i : x ∈ V
  · rw [localBilin,indicator_of_mem i]
    let A := h.localGamma d f x
    let B := h.localGamma d g x
    let C := h.localGamma d (fun y => f y + g y) x
    have q (t : ℝ) : 0 ≤ B*(t*t) + (C-A-B)*t + A := by
      have j : IsClosed {z : ℝ | 0 ≤ B*(z*z) + (C-A-B)*z + A} :=
        isClosed_le continuous_const (by fun_prop)
      refine closure_minimal ?_ j (TopologicalSpace.denseRange_denseSeq ℝ t)
      rintro _ ⟨n,rfl⟩
      have e := (h.localGamma_nonneg d _ _).trans (hx i n).le
      change 0 ≤ B*(s n*s n) + (C-A-B)*s n + A
      unfold A B C
      linarith
    have k := discrim_le_zero q
    unfold discrim A B C at k
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (h.localGamma_nonneg d _ _),
      Real.sq_sqrt (h.localGamma_nonneg d _ _)]
    nlinarith
  rw [localBilin,indicator_of_notMem i,abs_zero]
  positivity

end
end LiYau.FormData.IsDirichlet
