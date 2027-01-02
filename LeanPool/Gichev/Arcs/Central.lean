/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import LeanPool.Gichev.Arcs.ProductForm
public import Mathlib.LinearAlgebra.QuadraticForm.Real

/-!
# Frobenius pairings and positive test spaces on the central fibre
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.ELK
open MvPolynomial Finset Module Filter Topology Division
variable {n k m : ℕ} {f g h p : Form} {a b : ℝ}

variable {F G : Form} {B : Lift n m f g} (K : ProductData B h F G)
/-- The bilinear pairing obtained by applying `L` to the reduced product at parameter zero. -/
def form (L : Dual ℝ (SpaceA n)) : LinearMap.BilinForm ℝ (SpaceA n) :=
  LinearMap.mk₂ ℝ (fun x y => L (K.reduce 0 (B.give x * B.give y)))
    (by intros;simp [add_mul]) (by intros;simp)
    (by intros;simp [mul_add]) (by intros;simp)

theorem form_symm (L : Dual ℝ (SpaceA n)) : LinearMap.IsSymm (form K L) := by
  constructor
  intro x y
  change L (K.reduce 0 (B.give x * B.give y)) = L (K.reduce 0 (B.give y * B.give x))
  rw [mul_comm (B.give x)]

theorem frobenius (d : SectionData n f g a b) (hm : m = n - 1 + (n - 1))
    (Q : ProductData B (Plane a b) F G) :
    ∃ L : Dual ℝ (SpaceA n), Function.Injective (form Q L) := by
  obtain ⟨L, hL⟩ := codim d hm B.red B.exact_eq
  refine ⟨L, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro x hx
  by_contra hn
  have hex : B.give x ∉ relations f g := by
    intro he
    exact hn ((B.section_eq x).symm.trans ((B.exact_eq _ (B.degree x)).mpr he))
  obtain ⟨q, w, hq, hw, hl, he⟩ := partner d hm le_rfl (B.degree x) hex
  have hu : Q.reduce 0 (B.give x * B.give (B.red q)) = B.red w := by
    apply Q.unique d.reg ((B.degree x).mul (B.degree _)) hw
    rw [map_mul, B.represent hq, ← map_mul, he]
  have h0 := LinearMap.congr_fun hx (B.red q)
  change L (Q.reduce 0 (B.give x * B.give (B.red q))) = 0 at h0
  rw [hu] at h0
  exact hl ((hL _ hw).mp h0)

theorem generic_map {A : Type} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    (U V : A →ₗ[ℝ] Dual ℝ A) (hd : Function.Injective V) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), Function.Injective (U + s • V : A →ₗ[ℝ] Dual ℝ A) := by
  have he : finrank ℝ A = finrank ℝ (Dual ℝ A) := Subspace.dual_finrank_eq.symm
  let e := LinearEquiv.ofBijective V ⟨hd,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := V) he).mp hd⟩
  let M : Module.End ℝ A := -(e.symm.toLinearMap.comp U)
  have hg : ∀ᶠ s in cofinite, ¬M.HasEigenvalue s :=
    eventually_cofinite.mpr (by simpa using M.finite_hasEigenvalue)
  filter_upwards [hg.filter_mono (nhdsNE_le_cofinite 0)] with s hs
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  by_contra hne
  apply hs
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := z)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hne⟩
  apply e.injective
  change e (-(e.symm (U z))) = e (s • z)
  rw [map_neg, e.apply_symm_apply, map_smul]
  exact neg_eq_of_add_eq_zero_right hz

theorem generic_form (L D : Dual ℝ (SpaceA n)) (hd : Function.Injective (form K D)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), Function.Injective (form K (L + s • D)) := by
  filter_upwards [generic_map (form K L) (form K D) hd] with s hs
  have he : form K (L + s • D) = form K L + s • form K D := by ext; rfl
  rw [he];exact hs

/-- Embedding the positive test space in the central pairing. -/
def tests (B : Lift n m f g) (h : Form) (hn : 0 < n) :
    Test n →ₗ[ℝ] SpaceA n :=
  B.red.comp ((LinearMap.mulLeft ℝ (h ^ (n - 1))).comp (testMap hn))

theorem test_square (hr : Regular f g h) (hh : h.IsHomogeneous 1)
    (hn : 0 < n) (hm : m = n - 1 + (n - 1)) (L : Dual ℝ (SpaceA n)) (x : Test n) :
    form K L (tests B h hn x) (tests B h hn x) = L (B.red ((testMap hn x) ^ 2)) := by
  let v := testMap hn x
  have hv : v.IsHomogeneous (n - 1) := testMap_degree hn x
  have hv' : (h ^ (n - 1) * v).IsHomogeneous m := hm.symm ▸ ((powers hh (n - 1)).mul hv)
  have he : rho f g (B.give (tests B h hn x)) = rho f g (h ^ (n - 1) * v) := B.represent hv'
  change L (K.reduce 0 (B.give (tests B h hn x) * B.give (tests B h hn x))) = _
  congr 1
  apply K.unique hr ((B.degree _).mul (B.degree _))
  · change IsHomogeneous (v ^ 2) m
    rw [sq, hm]
    exact hv.mul hv
  · rw [map_mul, he, ← map_mul, ← sq, mul_pow, ← pow_mul,
      show (n - 1) * 2 = m by omega]

end ForgetDB.Harmonics.Signed.Gichev.ELK
