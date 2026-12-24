/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Allowed
public import LeanPool.OrdinaryChowla.LocalLift.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Direct products of polynomial orbit groups and their tests

The witness is the uniform mean of one observable on each factor. A sup
distance on the finite product keeps its Lipschitz constant independent of
the number of factors. Taking one extra factor contains the local orbit.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Wave LocalLift

/-- A group of trajectories, a quotient in which they are read, and the
affine restriction maps of the trajectory group. -/
structure Track where
  /-- Group of orbit parameters for the track. -/
  G : Type
  [group : Group G]
  /-- Space in which an orbit is observed. -/
  X : Type
  /-- Point of the orbit at the given time. -/
  read : G → ℕ → X
  /-- Distance controlling the observables on the track. -/
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  /-- Action on orbit parameters induced by passing to progressions. -/
  L : Transport.Action G
  sample : ∀ (p : ℕ) (b : Fin p) (g : G) (n : ℕ),
    read (L p b g) n = read g (b.val + p * n)

attribute [instance] Track.group

namespace Track

variable {m N : ℕ} {K L : ℝ}

/-- Orbit on the product of two tracks with projection to the first group. -/
def product (A B : Track) : Orbit A.G (A.G × B.G) (A.X × B.X) where
  π := MonoidHom.fst _ _
  read u n := (A.read u.1 n, B.read u.2 n)
  d x y := max (A.d x.1 y.1) (B.d x.2 y.2)
  nonneg _ _ := le_max_of_le_left (A.nonneg _ _)

/-- Track whose parameters and values are tuples from a finite family of tracks. -/
def bundle (T : Fin m → Track) : Track where
  G := ∀ i, (T i).G
  X := ∀ i, (T i).X
  read g n i := (T i).read (g i) n
  d x y := ⨆ i, (T i).d (x i) (y i)
  nonneg x y := Real.iSup_nonneg fun i => (T i).nonneg (x i) (y i)
  L p b := MonoidHom.pi fun i => ((T i).L p b).comp (Pi.evalMonoidHom (fun i => (T i).G) i)
  sample p b g n := funext fun i => (T i).sample p b (g i) n

theorem coord_le (T : Fin m → Track) (x y : ∀ i, (T i).X) (i : Fin m) :
    (T i).d (x i) (y i) ≤ (bundle T).d x y :=
  le_ciSup (f := fun i => (T i).d (x i) (y i)) (Set.finite_range _).bddAbove i

/-- Evaluation on the base product is a normalized finite sum. -/
def mean (T : Fin m → Track) (φ : ∀ i, (T i).X → ℂ) :
    (∀ i, (T i).X) → ℂ := fun x => cav (uniformLaw _) (fun i => φ i (x i))

theorem regular_mean {T : Fin m → Track} {φ : ∀ i, (T i).X → ℂ}
    (hm : 0 < m) (hK : 0 ≤ K) (hφ : ∀ i, Regular (T i).d K (φ i)) :
    Regular (bundle T).d K (mean T φ) := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  constructor
  · intro x
    exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) fun i => (hφ i).bound _
  intro x y
  change (∀ i, (T i).X) at x y
  rw [mean, mean, ← cav_sub]
  exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) fun i =>
    ((hφ i).lip (x i) (y i)).trans (mul_le_mul_of_nonneg_left (coord_le T x y i) hK)

theorem regular_phase {A : Track} {φ : A.X → ℂ} (h : Regular A.d K φ)
    {z : ℂ} (hz : ‖z‖ = 1) : Regular A.d K (fun x => z * φ x) := by
  constructor
  · intro x
    rw [norm_mul, hz, one_mul]
    exact h.bound x
  · intro x y
    rw [← mul_sub, norm_mul, hz, one_mul]
    exact h.lip x y

theorem regular_fst {A : Track} (B : Track) {φ : A.X → ℂ} (hK : 0 ≤ K)
    (h : Regular A.d K φ) : Regular (A.product B).d K (fun x => φ x.1) :=
  ⟨fun _ => h.bound _, fun _ _ =>
    (h.lip _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK)⟩

theorem regular_snd (A : Track) {B : Track} {ψ : B.X → ℂ} (hL : 0 ≤ L)
    (h : Regular B.d L ψ) : Regular (A.product B).d L (fun x => ψ x.2) :=
  ⟨fun _ => h.bound _, fun _ _ =>
    (h.lip _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)⟩

/-- Realization of a finite word along a trajectory. -/
def Realizes (B : Track) (K : ℝ) (x : Block N) : Prop :=
  ∃ g : B.G, ∃ φ : B.X → ℂ, Regular B.d K φ ∧
    ∀ n < N, φ (B.read g n) = pad x n

theorem realizes_mean {T : Fin m → Track} {f : Fin m → Block N} (hm : 0 < m)
    (hK : 0 ≤ K) (h : ∀ i, (T i).Realizes K (f i)) :
    (bundle T).Realizes K (blend f) := by
  choose g φ hφ he using h
  refine ⟨g, mean T φ, regular_mean hm hK hφ, ?_⟩
  intro n hn
  rw [pad, dite_eq_left hn]
  change cav (uniformLaw _) (fun i => φ i ((T i).read (g i) n)) =
    cav (uniformLaw _) (fun i => f i ⟨n, hn⟩)
  exact cav_congr fun i => by rw [he i n hn, pad, dite_eq_left hn]

/-- Pointwise realization of a witness class, with the choice of space
made separately for each witness. -/
def Tests (allow : Track → Prop) (K : ℝ) (Good : (ℤ → ℂ) → Prop) : Prop :=
  ∀ u, Good u → ∃ B : Track, allow B ∧
    ∃ g : B.G, ∃ φ : B.X → ℂ, Regular B.d K φ ∧ ∀ n, φ (B.read g n) = u n

theorem Tests.rotated {allow : Track → Prop} {Good : (ℤ → ℂ) → Prop}
    (h : Tests allow K Good) {x : Block N}
    (hx : x ∈ rotations {f | ∃ u, Good u ∧ f = fun i : Fin N => u i.val}) :
    ∃ B : Track, allow B ∧ B.Realizes K x := by
  obtain ⟨_, ⟨u, hu, rfl⟩, z, hz, rfl⟩ := hx
  obtain ⟨B, hB, g, φ, hφ, he⟩ := h u hu
  refine ⟨B, hB, g, _, regular_phase hφ hz, ?_⟩
  intro n hn
  rw [he, pad, dite_eq_left hn]
  rfl

/-- One source family on a fixed model. Varying the polynomial orbit
does not leave the original family of allowed tests. -/
def SourceModel (B : Track) (A : Source) (L : ℝ) (U : Set (ℤ → ℂ)) : Prop :=
  ∀ u ∈ U, ∃ ψ : B.X → ℂ, Regular B.d L ψ ∧
    (∃ t : B.G, ∀ n, ψ (B.read t n) = u n) ∧
    ∀ t : B.G, ∃ y ∈ A.tests, ∀ n, ψ (B.read t n) = y n

/-- The quantitative comparison required of each genuine product
projection. It is independent of all observable choices. -/
def Comparison (A B : Track) (S : Finset ℕ) (N : ℕ) (K L ε δ : ℝ) : Prop :=
  ∀ g : A.G, ∃ Q : ℕ, 3 ≤ Q ∧ K + L ≤ Q ∧
    ((A.product B).problem A.L g N Q).Holds S N ε δ

variable {A : Source} {B R : Track} {S : Finset ℕ} {U : Set (ℤ → ℂ)} {ε δ : ℝ}

theorem joint_of_comparison {g : Block N}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (h : R.Realizes K g)
    (hB : B.SourceModel A L U) (hc : R.Comparison B S N K L ε δ) :
    ∃ D : Problem.{0}, Joint D A S U g ∧ D.Holds S N ε δ := by
  obtain ⟨r, φ, hφ, he⟩ := h
  obtain ⟨Q, hQ, hKL, hcomp⟩ := hc r
  refine ⟨(R.product B).problem R.L r N Q, ?_, hcomp⟩
  refine ⟨fun x => φ x.1, ?_⟩
  intro u hu
  obtain ⟨ψ, hψ, ⟨t, ht⟩, hy⟩ := hB u hu
  refine ⟨fun x => ψ x.2, ?_, ?_, ?_⟩
  · intro z hz I hI
    exact joint_allowed (R.product B).nonneg (regular_fst B hK hφ)
      (regular_snd R hL hψ) hQ hKL hz hI
  · intro p b
    let l := (R.L p b r, t)
    refine ⟨_, ⟨l, rfl, rfl⟩, ?_⟩
    intro i hi
    refine ⟨?_, ht i⟩
    change φ (R.read (R.L p b r) i) = _
    rw [R.sample, he _ (lt_length.mp hi)]
  · rintro _ ⟨⟨r', t'⟩, hr, rfl⟩
    change r' = r at hr
    subst r'
    obtain ⟨y, hy', hy''⟩ := hy t'
    exact ⟨y, hy', fun n hn => ⟨he n hn, hy'' n⟩⟩

end Track
end Chowla.Minimax
