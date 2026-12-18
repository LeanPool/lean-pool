/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Affine
public import LeanPool.OrdinaryChowla.Transport.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A homogeneous Lie quotient as an exact transport layer -/

@[expose] public section
noncomputable section

/-! ## Transport through one graded quotient

The test budget, global denominator and list size are independent of
the prime, the residue and the local factors. All affine and section
bounds are local to this single quotient.
-/

section

open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law Chowla.Sieve

variable {G ι : Type*} [Group G] [Fintype ι]
  {L : Action G} {B U V : Subgroup G} {loc loc' out : Bound G}
  {P T W J D l : ℕ} {H E Q K : ℝ} {d : ι → ℕ}

theorem Layer.step (A : Layer U V ι) (hb : B ≤ V)
    (hd : ∀ i, d i ≤ J) (hl : 0 < l) (hk : 0 ≤ K) (he : 0 ≤ E)
    (hrec : ∀ j : ℕ, 0 < j → j ≤ J → Recurs j P T W)
    (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hw : W < P) (hs : ((2 : ℝ) ^ J + 1) * W * Q < H)
    (hq : (↑(D * l ^ (J + 1) : ℕ) : ℝ) * expanded J (Fintype.card ι) K E ≤ Q)
    (hU : ∀ p ∈ primes P, ∀ b : Fin p, ∀ g ∈ U, L p b g ∈ U)
    (hact : ∀ p ∈ primes P, ∀ b : Fin p, ∃ f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
      Triangle d p l K f ∧ ∀ g ∈ U, A.proj (L p b g) = f (A.proj g))
    (hproj : ∀ a ∈ U, ∀ r ∈ U, loc a r → Smooth d H E (A.proj a) ∧
      ∃ q : ℕ, 0 < q ∧ q ≤ D ∧ OnGrid q (A.proj r))
    (hlift : ∀ x y : ι → ℝ, Smooth d (P * H) (expanded J (Fintype.card ι) K E) x →
      ∀ q : ℕ, 0 < q → q ≤ D * l ^ (J + 1) → OnGrid q y → out (A.lift x) (A.lift y))
    (hres : ∀ p ∈ primes P, ∀ b : Fin p, ∀ a r x y : G, loc a r → out x y →
      loc' ((L p b x)⁻¹ * a) (r * (L p b y)⁻¹)) :
    Step L B U V loc loc' out P T (Fintype.card ι * (D * l ^ (J + 1)))
      (choicesCost (Fintype.card ι) (D * l ^ (J + 1)) (expanded J (Fintype.card ι) K E)) := by
  classical
  intro g hg
  let M := D * l ^ (J + 1)
  let E' := expanded J (Fintype.card ι) K E
  have hsmall : W * Q ≤ H := by
    have hwq := mul_nonneg (Nat.cast_nonneg (α := ℝ) W) hQ
    linarith only [hs, mul_nonneg (show 0 ≤ (2 : ℝ) ^ J by positivity) hwq]
  obtain ⟨F, hF, hfc, htests⟩ := tests_outside (M := M) (A.proj g) hd hrec hH hQ hsmall
  let S := ((choices M E' (A.proj g)).image (A.candidates g)).filter fun z => out z.1 z.2
  refine ⟨F, hF, hfc, S, (card_filter_le _ _).trans (card_image_le.trans
    (card_choices M E' (A.proj g))), ?_, ?_⟩
  · intro z hz
    obtain ⟨hz, hout⟩ := mem_filter.mp hz
    obtain ⟨r, _, rfl⟩ := mem_image.mp hz
    exact ⟨hout, A.candidate_mem hg r⟩
  intro p hp hgood b a ha r hr hloc hrem
  obtain ⟨f, hf, hf'⟩ := hact p hp b
  have hxy : f (A.proj g) = A.proj a + A.proj r :=
    (hf' g hg).symm.trans ((A.rem_iff ha (hU p hp b g hg) hr).mp (hb hrem))
  obtain ⟨has, q, hpos, hqd, hgrid⟩ := hproj a ha r hr hloc
  obtain ⟨y, hy, hx, hfx, hfy⟩ := hf.pullback hd hl hk he hpos hqd hp hH hw hs hq
    (htests p hp hgood) hxy has hgrid
  have hpos' := Nat.mul_pos hpos (pow_pos hl (J + 1))
  have hbound : q * l ^ (J + 1) ≤ M := Nat.mul_le_mul_right _ hqd
  have hout := hlift _ _ hx _ hpos' hbound hy
  have hPH : (1 : ℝ) ≤ P * H := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ P by omega)) hH
  have hmem : y ∈ choices M E' (A.proj g) := mem_choices hpos' hbound hy (hx.abs hPH)
  have hb' := A.residue (hU p hp b) hf' ha hr hfx hfy
  exact ⟨A.candidates g y, mem_filter.mpr ⟨mem_image_of_mem _ hmem, hout⟩,
    hb'.1, hb'.2, hres p hp b a r _ _ hloc hout⟩

end Chowla.Transport

end

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s t k : ℕ}
  {F : NilpotentLieFiltration L s} {A : Target F}

/-- Linear coordinates on one flag quotient together with a section. -/
structure QuotientChart (A : Target F) (t k : ℕ) (ι : Type*) where
  /-- Read quotient coordinates with kernel equal to the smaller flag component. -/
  read : L →ₗ[ℚ] (ι → ℝ)
  /-- Select a representative in the larger component for each coordinate tuple. -/
  write : (ι → ℝ) →ₗ[ℚ] L
  ker : ∀ x ∈ A.cut t (k + 1) k, read x = 0 ↔ x ∈ A.cut t k k
  mem : ∀ x, write x ∈ A.cut t (k + 1) k
  split : ∀ x, read (write x) = x

namespace QuotientChart

variable (C : QuotientChart A t k ι)

/-- Read the quotient coordinates of the logarithmic coefficient at degree `k`. -/
def project (g : Orbit F) : ι → ℝ := C.read (coefficients g.log (monoIndex k))

/-- Lift quotient coordinates as an orbit with a monomial logarithm. -/
def embed (x : ι → ℝ) : Orbit F :=
  NilpotentLieFiltration.polynomialOrbitOfLog
    (monomial (R := ℚ) (monoIndex k) (C.write x))
    ((F.mem_adaptedSubmodule _ _).mp (F.monomial_mem_adaptedSubmodule _ _
      (by
        rw [show Finsupp.weight (fun _ : Unit => (1 : ℕ)) (monoIndex k) = k from deg_monoIndex k]
        exact A.ambient _ _ _ (C.mem x))))

lemma log_embed (x : ι → ℝ) :
    (C.embed x).log = monomial (R := ℚ) (monoIndex k) (C.write x) := rfl

lemma embed_mem (x : ι → ℝ) : C.embed x ∈ A.flag t (k + 1) := by
  change (C.embed x).log ∈ polySpace (A.cut t (k + 1))
  rw [C.log_embed]
  exact mono_mem _ (by rw [deg_monoIndex]; exact C.mem _)

lemma split_orbit (x : ι → ℝ) : C.project (C.embed x) = x := by
  rw [project, C.log_embed, coefficients_monomial, Finsupp.single_eq_same, C.split]

lemma vanish {x : L} (hx : x ∈ A.cut t k k) : C.read x = 0 :=
  (C.ker x (A.down _ _ _ hx)).mpr hx

lemma mul {g h : Orbit F} (hs : 1 ≤ s) (hg : g ∈ A.flag t (k + 1))
    (hh : h ∈ A.flag t (k + 1)) :
    C.project (g * h) = C.project g + C.project h := by
  have hz := A.flag_bch hs hg hh (monoIndex k)
  rw [deg_monoIndex] at hz
  have he := C.vanish hz
  simp only [map_sub, Finsupp.sub_apply, map_add, Finsupp.add_apply, sub_eq_zero] at he
  exact he

lemma kernel {g : Orbit F} (hg : g ∈ A.flag t (k + 1)) :
    C.project g = 0 ↔ g ∈ A.flag t k := by
  rw [project, A.flag_kernel hg]
  exact C.ker _ (by simpa only [deg_monoIndex] using A.mem_flag.mp hg (monoIndex k))

/-- Additive quotient layer between the successive orbit subgroups. -/
def layer (hs : 1 ≤ s) : Layer (A.flag t (k + 1)) (A.flag t k) ι where
  proj := C.project
  lift := C.embed
  mul _ hg _ hh := C.mul hs hg hh
  kernel _ hg := C.kernel hg
  mem := C.embed_mem
  split := C.split_orbit

lemma affine {g : Orbit F} (hg : g ∈ A.flag t (k + 1)) (p : ℕ) (b : Fin p) :
    C.project (progression F p b g) = (p : ℝ) ^ k • C.project g := by
  have hz := C.vanish (A.homogeneous t k p b g hg)
  rw [map_sub, map_smul, sub_eq_zero] at hz
  unfold project
  rw [hz]
  ext i
  simp only [Pi.smul_apply, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, smul_eq_mul]

variable [Fintype ι]

theorem grade_action (hs : 1 ≤ s) (p : ℕ) (b : Fin p) :
    ∃ f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), Triangle (fun _ => k) p 1 0 f ∧
      ∀ g ∈ A.flag t (k + 1), (C.layer hs).proj (progression F p b g) =
        f ((C.layer hs).proj g) := by
  refine ⟨(p : ℝ) ^ k • (LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)), ⟨fun i => ?_⟩, ?_⟩
  swap
  · intro g hg
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    exact C.affine hg p b
  refine ⟨fun _ => 0, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i
    rw [mul_zero]
    exact Whole.zero
  · intro i
    simp
  · intro x
    simp

end QuotientChart
end Chowla.Transport
