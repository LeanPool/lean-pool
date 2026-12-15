/-
Copyright (c) 2026 Pedro Tradacete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro Tradacete
-/
module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Order
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.Algebra.Order.Group.PosPart

/-! Scalar fields, cyclic vectors, and the Lebesgue lattice of §1. -/

@[expose] public section

noncomputable section
open MeasureTheory Polynomial Filter
open scoped ComplexOrder Topology

namespace PositiveInvariantSubspace

/-- §1. Lebesgue measure on the closed unit interval. -/
abbrev lebesgue := (volume : Measure unitInterval)

/-- §1. The complex and real spaces use the same interval and measure. -/
abbrev H := Lp ℂ 2 lebesgue
/-- The real Lebesgue space on the same measure space as the complex construction. -/
abbrev HR := Lp ℝ 2 lebesgue

/-- §1. Bounded operators with their operator norm. -/
abbrev Op (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :=
  E →L[𝕜] E

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- §1. All polynomial images of one vector, including the constant polynomials. -/
def orbit (T : Op 𝕜 E) (x : E) : Set E :=
  Set.range fun p : 𝕜[X] => (aeval T p) x

/-- §1. A vector is cyclic when its polynomial images are dense. -/
def Cyclic (T : Op 𝕜 E) (x : E) : Prop := Dense (orbit T x)

/-- §1. Closed invariant subspaces, over the given scalar field. -/
def ClosedInvariant (T : Op 𝕜 E) (M : Submodule 𝕜 E) : Prop :=
  IsClosed (M : Set E) ∧ M ∈ Module.End.invtSubmodule T.toLinearMap

private def orbitSubmodule (T : Op 𝕜 E) (x : E) : Submodule 𝕜 E where
  carrier := orbit T x
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, by simp⟩
  smul_mem' := by
    rintro c _ ⟨p, rfl⟩
    exact ⟨c • p, by simp⟩

private theorem orbit_subset {T : Op 𝕜 E} {x : E} {N : Submodule 𝕜 E}
    (hN : N ∈ Module.End.invtSubmodule T.toLinearMap) (hx : x ∈ N) :
    orbit T x ⊆ N := by
  rintro _ ⟨p, rfl⟩
  induction p using Polynomial.induction_on with
  | C c => simpa using N.smul_mem c hx
  | add p q hp hq => simpa using N.add_mem hp hq
  | monomial n c ih =>
    rw [show C c * X ^ (n + 1) = X * (C c * X ^ n) by ring]
    simpa using (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hN _ ih

/-- §1. The closure of the polynomial orbit is the least closed invariant subspace through x. -/
theorem closure_orbit_least (T : Op 𝕜 E) (x : E) :
    ∃ M : Submodule 𝕜 E, (M : Set E) = closure (orbit T x) ∧
      IsLeast {N : Submodule 𝕜 E | ClosedInvariant T N ∧ x ∈ N} M := by
  let S := orbitSubmodule T x
  have hinv : Set.MapsTo T (orbit T x) (orbit T x) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨X * p, by simp⟩
  refine ⟨S.topologicalClosure, rfl, ⟨⟨S.isClosed_topologicalClosure, ?_⟩, ?_⟩, ?_⟩
  · exact (Module.End.mem_invtSubmodule_iff_mapsTo _).2 (hinv.closure T.continuous)
  · exact S.le_topologicalClosure (show x ∈ S from ⟨1, by simp⟩)
  · intro N hN
    exact S.topologicalClosure_minimal (orbit_subset hN.1.2 hN.2) hN.1.1

/-- §1. The equivalent invariant-subspace formulation of cyclicity of all nonzero vectors. -/
theorem cyclic_iff_trivial_invariants (T : Op 𝕜 E) :
    (∀ x ≠ 0, Cyclic T x) ↔
      ∀ M : Submodule 𝕜 E, ClosedInvariant T M → M = ⊥ ∨ M = ⊤ := by
  constructor
  · intro h M hM
    by_cases hz : M = ⊥
    · exact Or.inl hz
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
      exact Or.inr (SetLike.ext' (hM.1.closure_eq.symm.trans ((h x hx0).mono (orbit_subset hM.2
        hx)).closure_eq))
  · intro h x hx
    obtain ⟨M, hcl, hM, -⟩ := closure_orbit_least T x
    rcases h M hM.1 with h0 | htop
    · exact False.elim (hx (by simpa [h0] using hM.2))
    · exact dense_iff_closure_eq.mpr (by rw [← hcl, htop]; rfl)

/-- §1. A complex function belongs to the usual positive cone almost everywhere. -/
def Nonnegative (f : H) : Prop := ∀ᵐ x ∂lebesgue, 0 ≤ f x

/-- §1. Positivity on the complex Lebesgue lattice means preserving its positive cone. -/
def LatticePositive (T : Op ℂ H) : Prop := ∀ f, Nonnegative f → Nonnegative (T f)

/-- §1. Pointwise complexification of real-valued functions. -/
def realInclusion : HR →L[ℝ] H := Complex.ofRealCLM.compLpL 2 lebesgue

/-- §1. Pointwise real part on L². -/
def realPart : H →L[ℝ] HR := Complex.reCLM.compLpL 2 lebesgue

private theorem coe_realInclusion (g : HR) :
    (⇑(realInclusion g)) =ᵐ[lebesgue] fun x => (g x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL g

private theorem coe_realPart (f : H) :
    (⇑(realPart f)) =ᵐ[lebesgue] fun x => (f x).re :=
  Complex.reCLM.coeFn_compLpL f

theorem realPart_inclusion (g : HR) : realPart (realInclusion g) = g := by
  apply Lp.ext
  filter_upwards [coe_realPart (realInclusion g), coe_realInclusion g] with x h₁ h₂
  simp [h₁, h₂]

/-- §§1, 3. The positive cone is the image of the real positive cone. -/
theorem nonnegative_iff_real (f : H) :
    Nonnegative f ↔ ∃ g : HR, 0 ≤ g ∧ f = realInclusion g := by
  constructor
  · intro hf
    refine ⟨realPart f, (Lp.coeFn_nonneg _).mp ?_, Lp.ext ?_⟩
    · filter_upwards [hf, coe_realPart f] with x hx h'
      exact h'.symm ▸ (Complex.nonneg_iff.mp hx).1
    · filter_upwards [hf, coe_realPart f, coe_realInclusion (realPart f)] with x hx h₁ h₂
      rw [h₂, h₁]
      exact Complex.ext rfl (Complex.nonneg_iff.mp hx).2.symm
  · rintro ⟨g, hg, rfl⟩
    filter_upwards [(Lp.coeFn_nonneg _).mpr hg, coe_realInclusion g] with x hx h
    simpa [h, Complex.nonneg_iff] using hx

/-- §3. The vector cone and the cone of operators preserving it are norm closed. -/
theorem positive_cones_closed :
    IsClosed {f : H | Nonnegative f} ∧ IsClosed {T : Op ℂ H | LatticePositive T} := by
  have hc : IsClosed {f : H | Nonnegative f} := by
    have he (f : H) : Nonnegative f ↔ 0 ≤ f := Lp.coeFn_nonneg f
    simp_rw [he]
    exact isClosed_Ici
  refine ⟨hc, ?_⟩
  change IsClosed {T : Op ℂ H | ∀ f, Nonnegative f → Nonnegative (T f)}
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    hc.preimage (show Continuous (fun T : Op ℂ H => T f) by fun_prop)

/-- §1. Compression to the real part, giving the restriction for a positive operator. -/
def realRestriction (T : Op ℂ H) : Op ℝ HR :=
  realPart.comp ((T.restrictScalars ℝ).comp realInclusion)

/-- A real operator is positive if it sends nonnegative functions to nonnegative functions. -/
def RealLatticePositive (T : Op ℝ HR) : Prop := ∀ f, 0 ≤ f → 0 ≤ T f

/-- §1. A positive complex operator restricts to a positive real operator. -/
theorem realRestriction_spec {T : Op ℂ H} (hT : LatticePositive T) :
    (∀ f, T (realInclusion f) = realInclusion (realRestriction T f)) ∧
      RealLatticePositive (realRestriction T) := by
  have hp (f : HR) (hf : 0 ≤ f) :
      T (realInclusion f) = realInclusion (realRestriction T f) ∧ 0 ≤ realRestriction T f := by
    obtain ⟨g, hg, he⟩ := (nonnegative_iff_real _).mp
      (hT _ ((nonnegative_iff_real _).mpr ⟨_, hf, rfl⟩))
    have hr : realRestriction T f = g := by
      change realPart (T (realInclusion f)) = g
      rw [he, realPart_inclusion]
    exact ⟨hr.symm ▸ he, hr.symm ▸ hg⟩
  refine ⟨fun f => ?_, fun f hf => (hp f hf).2⟩
  rw [← posPart_sub_negPart f]
  simp only [map_sub, (hp _ (posPart_nonneg f)).1, (hp _ (negPart_nonneg f)).1]

/-- Pointwise imaginary part as a bounded real-linear map on Lebesgue spaces. -/
def imagPart : H →L[ℝ] HR := Complex.imCLM.compLpL 2 lebesgue

private theorem coe_imagPart (f : H) :
    (⇑(imagPart f)) =ᵐ[lebesgue] fun x => (f x).im :=
  Complex.imCLM.coeFn_compLpL f

theorem parts_sum (a b : HR) :
    let f := realInclusion a + Complex.I • realInclusion b
    realPart f = a ∧ imagPart f = b := by
  let f := realInclusion a + Complex.I • realInclusion b
  have he : ⇑f =ᵐ[lebesgue] fun x => (a x : ℂ) + Complex.I * (b x : ℂ) := by
    filter_upwards [Lp.coeFn_add (realInclusion a) (Complex.I • realInclusion b),
      Lp.coeFn_smul Complex.I (realInclusion b), coe_realInclusion a, coe_realInclusion b]
      with x h₁ h₂ h₃ h₄
    simpa [f, h₁, h₂, h₃, h₄, smul_eq_mul] using h₁
  constructor
  · apply Lp.ext
    filter_upwards [coe_realPart f, he] with x hx h'
    change (realPart f) x = a x
    rw [hx, h']
    simp
  · apply Lp.ext
    filter_upwards [coe_imagPart f, he] with x hx h'
    change (imagPart f) x = b x
    rw [hx, h']
    simp

theorem parts_decomposition (f : H) :
    f = realInclusion (realPart f) + Complex.I • realInclusion (imagPart f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (realInclusion (realPart f))
    (Complex.I • realInclusion (imagPart f)),
    Lp.coeFn_smul Complex.I (realInclusion (imagPart f)),
    coe_realInclusion (realPart f), coe_realInclusion (imagPart f), coe_realPart f, coe_imagPart f]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁]
  change f x = realInclusion (realPart f) x + (Complex.I • realInclusion (imagPart f) : H) x
  rw [h₂]
  change f x = realInclusion (realPart f) x + Complex.I * realInclusion (imagPart f) x
  rw [h₃, h₄, h₅, h₆, mul_comm Complex.I]
  exact (Complex.re_add_im (f x)).symm

/-- §1. The elements of the complexification M + iM. -/
def complexified (M : Submodule ℝ HR) : Submodule ℂ H where
  carrier := {f | ∃ a ∈ M, ∃ b ∈ M, f = realInclusion a + Complex.I • realInclusion b}
  zero_mem' := ⟨0, M.zero_mem, 0, M.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, M.add_mem ha hc, b + d, M.add_mem hb hd, by simp [smul_add]; abel⟩
  smul_mem' := by
    rintro z _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨z.re • a - z.im • b, M.sub_mem (M.smul_mem _ ha) (M.smul_mem _ hb),
      z.im • a + z.re • b, M.add_mem (M.smul_mem _ ha) (M.smul_mem _ hb), ?_⟩
    simp only [map_sub, map_smul, map_add, smul_add]
    change z • realInclusion a + z • (Complex.I • realInclusion b) =
      ((z.re : ℂ) • realInclusion a - (z.im : ℂ) • realInclusion b) +
      (Complex.I • ((z.im : ℂ) • realInclusion a) + Complex.I • ((z.re : ℂ) • realInclusion b))
    simp only [smul_smul]
    conv_lhs => rw [← Complex.re_add_im z]
    simp only [add_smul, add_mul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_smul]
    module

/-- §1. A proper, nonzero closed invariant real subspace would complexify to one on H. -/
theorem complexified_invariant {T : Op ℂ H} (hT : LatticePositive T)
    {M : Submodule ℝ HR} (hM : ClosedInvariant (realRestriction T) M)
    (h₀ : M ≠ ⊥) (h₁ : M ≠ ⊤) :
    ClosedInvariant T (complexified M) ∧ complexified M ≠ ⊥ ∧ complexified M ≠ ⊤ := by
  have hmem (f : H) : f ∈ complexified M ↔ realPart f ∈ M ∧ imagPart f ∈ M := by
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨(parts_sum a b).1.symm ▸ ha, (parts_sum a b).2.symm ▸ hb⟩
    · exact fun ⟨hr, hi⟩ => ⟨_, hr, _, hi, parts_decomposition f⟩
  have hincl (a : HR) (ha : a ∈ M) : realInclusion a ∈ complexified M :=
    ⟨a, ha, 0, M.zero_mem, by simp⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change IsClosed {f | f ∈ complexified M}
    simp_rw [hmem]
    exact (hM.1.preimage realPart.continuous).inter (hM.1.preimage imagPart.continuous)
  · apply (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mpr
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, hM.2 ha, _, hM.2 hb, by simp [(realRestriction_spec hT).1]⟩
  · intro hb
    apply h₀
    apply le_antisymm _ bot_le
    intro a ha
    have hz : realInclusion a = 0 := by simpa [hb] using hincl a ha
    exact (realPart_inclusion a).symm.trans (by rw [hz, map_zero])
  · intro ht
    apply h₁
    apply top_unique
    intro a _
    have ha := (hmem (realInclusion a)).mp (by simp [ht])
    simpa [realPart_inclusion] using ha.1

end PositiveInvariantSubspace
