/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Track
public import LeanPool.OrdinaryChowla.Minimax.Small
public import LeanPool.OrdinaryChowla.Minimax.Large

/-! # A finite list of source geometries

One product projection per source geometry suffices for the entire
cost-one hull. The zero orbit needs no geometric comparison.
-/

@[expose] public section
noncomputable section
open Finset Filter Real

namespace Chowla.Minimax
open Levels Wave LocalLift

variable {A : Source} {S : Finset ℕ} {N m : ℕ} {T : Set (Block N)} {ε δ : ℝ}

/-- A roster can have no nonzero tests at all. -/
theorem lift_nonzero {ι : Type*} [Fintype ι] (U : ι → Set (ℤ → ℂ))
    (hcover : ∀ u ∈ A.tests, u ≠ 0 → ∃ i, u ∈ U i)
    (hε : 0 ≤ ε) {d : ι → ℝ} (hd : ∑ i, d i ≤ δ)
    (h : ∀ i, AtomicLift A.system (pieces (U i)) S N T m ε (d i)) :
    LiftPairing A.system S N T m ε δ := by
  classical
  intro f hf
  choose E hE he using fun i => h i f hf
  refine ⟨union E, ((fraction_union _ E).trans (sum_le_sum fun i _ => hE i)).trans hd, ?_⟩
  rintro p b hb a ha _ ⟨v, ⟨u, hu, z, hz, I, hI, hv⟩, rfl⟩
  by_cases hzero : u = 0
  · have hz' : 0 ≤ a := by
      simpa only [front, Pi.zero_apply, Entropy.Row.pair, zero_mul, Entropy.Row.cav,
        mul_zero, sum_const_zero, Complex.zero_re] using ha 0 A.system.zero
    have hv' : v = 0 := by funext n; simp [hv, hzero]
    simpa [line, hv'] using add_nonneg hz' hε
  obtain ⟨i, hi⟩ := hcover u hu hzero
  exact he i p b (fun hh => hb (mem_biUnion.mpr ⟨i, mem_univ i, hh⟩)) a ha _
    ⟨u, hi, z, hz, I, hI, fun n => hv n⟩

/-- Finite list of geometries and the source words carried by each one. -/
structure Catalogue (A : Source) where
  /-- Index type for the catalogue. -/
  ι : Type 1
  [finiteIndex : Fintype ι]
  /-- Track at each catalogue index. -/
  space : ι → Track
  /-- Source words assigned to each track. -/
  words : ι → Set (ℤ → ℂ)
  /-- Common Lipschitz bound for the catalogue observables. -/
  lip : ℝ
  nonneg : 0 ≤ lip
  cover : ∀ u ∈ A.tests, u ≠ 0 → ∃ i, u ∈ words i
  represents : ∀ i, (space i).SourceModel A lip (words i)

attribute [instance] Catalogue.finiteIndex

namespace Catalogue

variable (C : Catalogue A)

/-- Split a single exceptional budget among all the original source
spaces. Also meaningful for an empty list. -/
def share (δ : ℝ) : ℝ := δ / (Fintype.card C.ι + 1 : ℝ)

theorem share_pos (hδ : 0 < δ) : 0 < C.share δ := by unfold share; positivity

theorem share_total (hδ : 0 ≤ δ) : ∑ _ : C.ι, C.share δ ≤ δ := by
  rw [sum_const, card_univ, nsmul_eq_mul, share, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  linarith only [hδ]

/-- Comparison of every admissible product track with each catalogue track. -/
def ProductEstimates (allow : Track → Prop) (m N : ℕ) (S : Finset ℕ)
    (K ε δ : ℝ) : Prop :=
  ∀ T : Fin m → Track, (∀ i, allow (T i)) → ∀ j,
    (Track.bundle T).Comparison (C.space j) S N K C.lip ε (C.share δ)

theorem lift {allow : Track → Prop} {Good : (ℤ → ℂ) → Prop} {K : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (ht : Track.Tests allow K Good) (he : C.ProductEstimates allow m N S K ε δ) :
    LiftPairing A.system S N (tests N Good) m ε δ := by
  refine lift_nonzero C.words C.cover hε (C.share_total hδ) ?_
  intro i
  refine joint_atomic.{0} ?_
  intro f hf
  choose T hT hR using fun j => ht.rotated (hf j)
  exact Track.joint_of_comparison hK C.nonneg (Track.realizes_mean hm hK hR)
    (C.represents i) (he T hT i)

end Catalogue

/-- Allowed geometries of one witness factor. Only the sizes s and q
are used, before the prime band and the particular orbit are specified. -/
abbrev Geometries := ℕ → ℝ → Track → Prop

/-- All tests have representations on allowed tracks with the prescribed Lipschitz bound. -/
def Modeled (G : TestFamily) (allow : Geometries) : Prop :=
  ∀ s q, Track.Tests (allow s q) (exp q) (G s q)

namespace Catalogue

open Law
open Ladder (triple)
variable (C : Catalogue A) {G : TestFamily} {allow : Geometries}

theorem sparse_pos {τ : ℝ} (hτ : 0 < τ) : 0 < sparseSize τ := by
  have h := sparseSize_lower hτ
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, zero_mul] at h
  norm_num at h

/-- Product comparison at the sparsity, complexity and accuracy required by the approximation. -/
def Budget (allow : Geometries) (s N : ℕ) (S : Finset ℕ) (q κ : ℝ) : Prop :=
  C.ProductEstimates (allow s q) (sparseSize (exp (-q))) N S
    (exp q) (exp (-q) / 20) (exp (-q) / (40 * κ))

theorem lift_of_budget {q κ : ℝ} {s : ℕ} (hκ : 0 < κ) (h : Modeled G allow)
    (he : C.Budget allow s N S q κ) :
    LiftPairing A.system S N (tests N (G s q)) (sparseSize (exp (-q)))
      (exp (-q) / 20) (exp (-q) / (40 * κ)) :=
  C.lift (sparse_pos (exp_pos _)) (exp_pos _).le (by positivity)
    (by positivity) (h s q) he

/-- Comparison estimates in the range of smaller prime scales. -/
def SmallGeometry (allow : Geometries) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ q : ℝ, 2 ≤ q → ∀ κ : ℝ, 0 < κ →
    ∃ L : ℕ, ∀ᶠ H : ℕ in atTop, ∀ D : ℕ, log H ^ L ≤ (D : ℝ) →
      (↑(2 * D) : ℝ) ≤ root H → C.Budget allow s (D * H) (primes D) q κ

/-- Comparison estimates through the iterated large prime scales. -/
def LargeGeometry (allow : Geometries) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ a : ℝ, 0 < a ∧
    ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, 0 < B →
      (H : ℝ) ^ (1 / 20 : ℝ) ≤ log B → log B ≤ (H : ℝ) ^ (1 / 10 : ℝ) →
      ∀ j : ℕ, (j : ℝ) + 4 ≤ Raise.scale H →
      ∀ q : ℝ, 2 ≤ q → q ≤ triple H ^ a →
        C.Budget allow s (B * (H * B ^ j)) (primes B) q (exp (2 * q))

theorem small_lift (h : Modeled G allow) (hc : C.SmallGeometry allow) :
    SmallLift A.system G := by
  intro s hs q hq κ hκ
  obtain ⟨L, hL⟩ := hc s hs q hq κ hκ
  refine ⟨L, ?_⟩
  filter_upwards [hL] with H hh
  exact fun D hd hr => C.lift_of_budget hκ h (hh D hd hr)

theorem large_lift (h : Modeled G allow) (hc : C.LargeGeometry allow) :
    LargeLift A.system G := by
  intro s hs
  obtain ⟨a, ha, hL⟩ := hc s hs
  refine ⟨a, ha, ?_⟩
  filter_upwards [hL] with H hh
  exact fun B hb hl hu j hj q hq hq' =>
    C.lift_of_budget (exp_pos _) h (hh B hb hl hu j hj q hq hq')

end Catalogue
end Chowla.Minimax
