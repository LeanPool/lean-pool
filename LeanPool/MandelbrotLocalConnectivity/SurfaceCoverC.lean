/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverB
public import LeanPool.MandelbrotLocalConnectivity.UzC

/-! ## 6. Boundary circles, and the accepted fact on homotopic disjoint arcs -/

@[expose] public section

open Set Filter Topology Function
open scoped Finset

noncomputable section
namespace MLC.SCov
open Walks (vis met hit Trace)

/--
A circle in a surface with a two-sided collar: `E (s, r)`, `s` modulo 1, `|r| < 1`. The circle is
`s ↦ E (s, 0)`; its forbidden point is `E (0, 0)`.
-/
structure Ring (X : Type) [TopologicalSpace X] where
  /-- The collar parametrization by a periodic coordinate and a transverse coordinate. -/
  E : ℝ × ℝ → X
  cont : ContinuousOn E (univ ×ˢ Ioo (-1) 1)
  opn : ∀ O ⊆ univ ×ˢ Ioo (-1) 1, IsOpen O → IsOpen (E '' O)
  per : ∀ s, ∀ r ∈ Ioo (-1 : ℝ) 1, E (s + 1, r) = E (s, r)
  inj :
    ∀ s s',
      ∀ r ∈ Ioo (-1 : ℝ) 1,
        ∀ r' ∈ Ioo (-1 : ℝ) 1, E (s, r) = E (s', r') → r = r' ∧ ∃ m : ℤ, s' = s + m

/-- the circle -/
def Ring.c {X : Type} [TopologicalSpace X] (C : Ring X) (s : ℝ) : X := C.E (s, 0)

/-- the circle without its forbidden point -/
def Ring.o {X : Type} [TopologicalSpace X] (C : Ring X) : Set X := C.c '' Ioo 0 1

variable {X : Type} [TopologicalSpace X]

/--
`C` is a boundary circle of `S`: the upper half of the collar is in `S`, the lower half is not
-/
def Side (S : Set X) (C : Ring X) : Prop :=
  ∀ s, ∀ r ∈ Ioo (-1 : ℝ) 1, C.E (s, r) ∈ S ↔ 0 ≤ r

/-- `S` is a surface whose boundary consists of circles -/
def Surf (S : Set X) : Prop := ∀ x ∈ S, S ∈ 𝓝 x ∨ ∃ C : Ring X, Side S C ∧ ∃ s, x = C.c s

/-- `a` is an embedded arc in `S` that meets the circles `C`, `C'` at most at its ends -/
structure Arc (S : Set X) (C C' : Ring X) (a : unitInterval → X) : Prop where
  cont : Continuous a
  inj : Injective a
  sub : ∀ y, a y ∈ S
  int : ∀ y ∈ Ioo (0 : unitInterval) 1, a y ∉ range C.c ∧ a y ∉ range C'.c

/-- **Disjoint homotopic arcs bound a rectangle.** Let `S` be a surface with boundary circles, `C
≠ C'` two of them, each with one forbidden point, and `a`, `b` disjoint embedded arcs in `S`
from `C` to `C'`, homotopic in `S` with end points sliding on the circles minus the forbidden
points. Then `a` and `b` are the vertical sides of an embedded rectangle in `S`, whose base and
roof are the arcs of `C` and `C'` between their end points that miss the forbidden points.

PROVED (`RectF.rectFact`): [KL09b, Lemma 2.1(ii)]; Epstein, Curves on 2-manifolds and isotopies
(1966); for the choice of base and roof [Jas26a, 3.6]. No dynamics.

[KL09b, Lemma 2.1] excludes the annulus, where disjoint arcs from one circle to the other bound
two rectangles. With forbidden points no exception is needed. The argument, not formalized: lift
the homotopy to the universal covering of `S`. During the homotopy the ends stay in `C` and `C'`
minus the forbidden points, so the lifts of `a` and `b` start in one lift of `C` minus its
forbidden point, and end in one lift of `C'` minus its forbidden point; both are intervals that
map injectively to `S`. The two lifted arcs and the segments of these intervals between their ends
form a simple closed curve, which bounds a disk, and this curve maps injectively to `S`, since `a`
and `b` are disjoint. The disk maps injectively too: for a deck transformation `g ≠ 1` the
curve and its image under `g` are disjoint, so if the disk meets its image, one of them lies in
the interior of the other; but both have boundary points of the covering surface on their
boundary, and such points are not interior points of a disk. The base of the image is the arc of
`C` over `(u, v)`, the arc without the forbidden point. -/
def RectFact : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X],
    Uz.PlaneCov X →
  ∀ S : Set X, Surf S → ∀ C C' : Ring X, Side S C → Side S C' → Disjoint (range C.c) (range C'.c)
      → ∀ a b, Arc S C C' a → Arc S C C' b → Disjoint (range a) (range b) →
  Hom S C.o C'.o a b → ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ u' ∈ Ioo (0 : ℝ) 1,
      ∀ v' ∈ Ioo (0 : ℝ) 1, a 0 = C.c u → b 0 = C.c v → a 1 = C'.c u' → b 1 = C'.c v' → u < v →
  ∃ Φ, Rct S (C.c '' Ioo u v) (C'.c '' uIoo u' v') a b Φ

lemma Ring.c_inj (C : Ring X) {s s' : ℝ} (h : C.c s = C.c s') : ∃ m : ℤ, s' = s + m :=
  (C.inj s s' 0 (by norm_num) 0 (by norm_num) h).2

lemma Ring.c_injOn (C : Ring X) {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) (h : C.c s = C.c s') : s = s' :=
  by
  obtain ⟨m, hm⟩ := C.c_inj h
  have h1 : (-1 : ℝ) < m := by linarith [hs.2, hs'.1]
  have h2 : (m : ℝ) < 1 := by linarith [hs.1, hs'.2]
  have h3 : m = 0 := by
    have : (-1 : ℤ) < m := by exact_mod_cast h1
    have : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hm, h3]; simp

/-! ## 7. Subpaths -/

/-- the subpath over `[p, q]` -/
def cut (γ : ℝ → X) (p q : ℝ) (s : unitInterval) : X := γ (p + s * (q - p))

section cut
variable {γ : ℝ → X} {p q : ℝ}

omit [TopologicalSpace X] in
@[simp] lemma cut_zero : cut γ p q 0 = γ p := by simp [cut]
omit [TopologicalSpace X] in
@[simp] lemma cut_one : cut γ p q 1 = γ q := by simp [cut]

lemma cut_mem (h : p ≤ q) (s : unitInterval) : p + s * (q - p) ∈ Icc p q := by
  have h1 := s.property.1; have h2 := s.property.2
  constructor <;> nlinarith

lemma cut_mem' (h : p < q) {s : unitInterval} (hs : s ∈ Ioo (0 : unitInterval) 1) :
    p + s * (q - p) ∈ Ioo p q :=
  by
  have h1 : (0 : ℝ) < s := hs.1; have h2 : (s : ℝ) < 1 := hs.2
  constructor <;> nlinarith

omit [TopologicalSpace X] in
lemma cut_range (h : p ≤ q) : range (cut γ p q) ⊆ γ '' Icc p q := by
  rintro _ ⟨s, rfl⟩; exact ⟨_, cut_mem h s, rfl⟩

omit [TopologicalSpace X] in
lemma range_cut (h : p < q) : range (cut γ p q) = γ '' Icc p q :=
  by
  refine (cut_range h.le).antisymm ?_
  rintro _ ⟨y, hy, rfl⟩
  have h1 : 0 < q - p := by linarith
  have hmem : (y - p) / (q - p) ∈ Icc (0 : ℝ) 1 := by
    rw [mem_Icc, le_div_iff₀ h1, div_le_one h1]
    constructor <;> linarith [hy.1, hy.2]
  refine ⟨⟨_, hmem⟩, ?_⟩
  simp only [cut]; congr 1; field_simp; ring

lemma cut_cont (h : p ≤ q) (hγ : ContinuousOn γ (Icc p q)) : Continuous (cut γ p q) :=
  hγ.comp_continuous (by fun_prop) (cut_mem h)

omit [TopologicalSpace X] in
lemma cut_inj (h : p < q) (hγ : InjOn γ (Icc p q)) : Injective (cut γ p q) := fun s s' hs => by
  have h1 := hγ (cut_mem h.le s) (cut_mem h.le s') hs
  have h2 : (s : ℝ) * (q - p) = s' * (q - p) := by linarith
  exact Subtype.ext (mul_right_cancel₀ (by linarith) h2)

end cut

/-! ## 8. Systems of disjoint paths -/

variable {Isl : Type}

/-- The boundary circles of the islands. -/
structure Rim (A : Arch X Isl) where
  opn : IsOpen A.W
  /-- The index type of the boundary circles of each island. -/
  Cir : Isl → Type
  /-- The collar data for each boundary circle. -/
  ring : ∀ I, Cir I → Ring X
  side : ∀ I κ T, I ∉ T → Side (A.S T) (ring I κ)
  sub : ∀ I κ s, (ring I κ).c s ∈ A.isle I
  cover : ∀ I x, x ∈ A.isle I → x ∈ A.S ∅ → ∃ κ, ∃ s ∈ Ico (0 : ℝ) 1, x = (ring I κ).c s
  uniq : ∀ I κ κ' s s', (ring I κ).c s = (ring I κ').c s' → κ = κ'

lemma Rim.surf {A : Arch X Isl} (B : Rim A) (T : Set Isl) : Surf (A.S T) := by
  classical
  intro x hx
  by_cases h : ∃ I ∉ T, x ∈ A.isle I
  · obtain ⟨I, hI, hxI⟩ := h
    obtain ⟨κ, s, -, h1⟩ := B.cover I x hxI (A.mem_S.2 ⟨(A.mem_S.1 hx).1, fun J _ hJ => by
      obtain rfl := A.disj _ _ _ hxI (A.sub J hJ); exact (A.mem_S.1 hx).2 _ hI hJ⟩)
    exact .inr ⟨_, B.side I κ T hI, s, h1⟩
  · left
    push Not at h
    have := A.fin
    have h2 : ∀ᶠ y in 𝓝 x, ∀ I ∉ T, y ∉ A.isle I := by
      refine eventually_all.2 fun I => ?_
      by_cases hI : I ∈ T
      · exact .of_forall fun _ h => absurd hI h
      · filter_upwards [(A.closed I).isOpen_compl.mem_nhds (h I hI)] with y hy _ using hy
    filter_upwards [B.opn.mem_nhds (A.mem_S.1 hx).1, h2] with y h3 h4
    exact A.mem_S.2 ⟨h3, fun I hI h5 => h4 I hI (A.sub I h5)⟩

/--
A system of disjoint embedded paths through the islands. `v ℓ` is the sequence of vertices of the
path `ℓ`, `len ℓ` its number of segments.
-/
structure Sys (A : Arch X Isl) (Λ : Type) where
  /-- The sequence of islands visited by each path. -/
  v : Λ → ℕ → Option Isl
  /-- The number of segments of each path. -/
  len : Λ → ℕ
  /-- The parametrization of each path in the surface. -/
  γ : Λ → ℝ → X
  /-- The initial parameter of each segment. -/
  c : Λ → ℕ → ℝ
  /-- The terminal parameter of each segment. -/
  d : Λ → ℕ → ℝ
  /-- The parameter domain on which the path is embedded. -/
  dom : Λ → Set ℝ
  wk :
    ∀ ℓ j,
      1 ≤ j →
        (∃ n ≤ len ℓ, j + 1 ≤ #(met (v ℓ) n)) → Wk A (v ℓ) (hit (v ℓ) j) (γ ℓ) (c ℓ) (d ℓ)
  sub :
    ∀ ℓ j,
      1 ≤ j →
        (∃ n ≤ len ℓ, j + 1 ≤ #(met (v ℓ) n)) → Icc (c ℓ 0) (d ℓ (hit (v ℓ) j - 1)) ⊆ dom ℓ
  inj : InjOn (fun z : Λ × ℝ => γ z.1 z.2) {z | z.2 ∈ dom z.1}

namespace Sys
variable {A : Arch X Isl} {Λ : Type} (Z : Sys A Λ) (B : Rim A)

/-- the path has a `j`-th hit -/
def Hits (ℓ : Λ) (j : ℕ) : Prop := ∃ n ≤ Z.len ℓ, j + 1 ≤ #(met (Z.v ℓ) n)

/-- number of segments up to the `j`-th hit -/
def M (ℓ : Λ) (j : ℕ) : ℕ := hit (Z.v ℓ) j

/-- the prefix `C_j` -/
def pre (ℓ : Λ) (j : ℕ) : unitInterval → X := cut (Z.γ ℓ) (Z.c ℓ 0) (Z.d ℓ (Z.M ℓ j - 1))

/-- the `j`-th terminal segment -/
def term (ℓ : Λ) (j : ℕ) : unitInterval → X :=
  cut (Z.γ ℓ) (Z.c ℓ (Z.M ℓ j - 1)) (Z.d ℓ (Z.M ℓ j - 1))

/-- the islands hit before the `j`-th hit -/
def bef (ℓ : Λ) (j : ℕ) : Set Isl := {J | ∃ i, 1 ≤ i ∧ i < j ∧ Z.v ℓ (Z.M ℓ i) = some J}

/--
**Same class of prefixes** relative to the forbidden points, in the surface where only `I_1, …,
I_{j-1}` are filled
-/
def PRel (j : ℕ) (ℓ ℓ' : Λ) : Prop :=
  Z.Hits ℓ j ∧
    Z.Hits ℓ' j ∧
      Z.bef ℓ j = Z.bef ℓ' j ∧
        ∃ R I,
          ∃ κ : B.Cir R,
            ∃ κ' : B.Cir I,
              Hom (A.S (Z.bef ℓ j)) (B.ring R κ).o (B.ring I κ').o (Z.pre ℓ j) (Z.pre ℓ' j)

/-- **Same class of terminal segments** relative to the forbidden points, in `Σ°` -/
def LRel (j : ℕ) (ℓ ℓ' : Λ) : Prop :=
  Z.Hits ℓ j ∧
    Z.Hits ℓ' j ∧
      ∃ R I,
        ∃ κ : B.Cir R,
          ∃ κ' : B.Cir I,
            Hom (A.S ∅) (B.ring R κ).o (B.ring I κ').o (Z.term ℓ j) (Z.term ℓ' j)

lemma ring_eq {I I' : Isl} {κ : B.Cir I} {κ' : B.Cir I'} {x : X} (h : x ∈ (B.ring I κ).o)
    (h' : x ∈ (B.ring I' κ').o) : ∃ e : I = I', e ▸ κ = κ' :=
  by
  obtain ⟨s, -, rfl⟩ := h
  obtain ⟨s', -, h1⟩ := h'
  obtain rfl : I = I' := A.disj _ _ _ (B.sub I κ s) (h1 ▸ B.sub I' κ' s')
  exact ⟨rfl, B.uniq _ _ _ _ _ h1.symm⟩

lemma Hom.ends {S C C' : Set X} {a b : unitInterval → X} (h : Hom S C C' a b) :
    (a 0 ∈ C ∧ a 1 ∈ C') ∧ b 0 ∈ C ∧ b 1 ∈ C' :=
  by
  obtain ⟨H, -, -, h3, h4, h5, h6⟩ := h.exists_map
  exact ⟨⟨h5 0 ▸ h3 0, h5 1 ▸ h4 0⟩, h6 0 ▸ h3 1, h6 1 ▸ h4 1⟩

lemma glue {S : Set X} {R I R' I' : Isl} {κ : B.Cir R} {κ' : B.Cir I} {κ₁ : B.Cir R'}
    {κ₁' : B.Cir I'} {a b e : unitInterval → X}
    (h : Hom S (B.ring R κ).o (B.ring I κ').o a b)
    (h' : Hom S (B.ring R' κ₁).o (B.ring I' κ₁').o b e) :
    Hom S (B.ring R κ).o (B.ring I κ').o a e :=
  by
  obtain ⟨rfl, h1⟩ := ring_eq B (Hom.ends h).2.1 (Hom.ends h').1.1
  obtain ⟨rfl, h2⟩ := ring_eq B (Hom.ends h).2.2 (Hom.ends h').1.2
  subst h1 h2
  exact h.trans h'

variable {Z B}
lemma PRel.symm {j : ℕ} {ℓ ℓ' : Λ} : Z.PRel B j ℓ ℓ' → Z.PRel B j ℓ' ℓ :=
  fun ⟨h1, h2, h3, R, I, κ, κ', h⟩ => ⟨h2, h1, h3.symm, R, I, κ, κ', h3 ▸ h.symm⟩
lemma PRel.trans {j : ℕ} {ℓ ℓ' ℓ'' : Λ} :
    Z.PRel B j ℓ ℓ' → Z.PRel B j ℓ' ℓ'' → Z.PRel B j ℓ ℓ'' :=
  fun ⟨h1, _, h3, R, I, κ, κ', h⟩ ⟨_, h2', h3', _, _, _, _, h'⟩ =>
  ⟨h1, h2', h3.trans h3', R, I, κ, κ', glue B h (h3 ▸ h')⟩
lemma LRel.symm {j : ℕ} {ℓ ℓ' : Λ} : Z.LRel B j ℓ ℓ' → Z.LRel B j ℓ' ℓ :=
  fun ⟨h1, h2, R, I, κ, κ', h⟩ => ⟨h2, h1, R, I, κ, κ', h.symm⟩
lemma LRel.trans {j : ℕ} {ℓ ℓ' ℓ'' : Λ} : Z.LRel B j ℓ ℓ' → Z.LRel B j ℓ' ℓ'' → Z.LRel B j ℓ ℓ'' :=
  fun ⟨h1, _, R, I, κ, κ', h⟩ ⟨_, h2', _, _, _, _, h'⟩ => ⟨h1, h2', R, I, κ, κ', glue B h h'⟩
variable (Z B)

/-- the class of the prefix; paths through a forbidden point have a class of their own -/
def pcls (j : ℕ) (ℓ : Λ) : Set Λ := {ℓ' | ℓ' = ℓ ∨ Z.PRel B j ℓ ℓ'}
/-- the class of the terminal segment -/
def lcls (j : ℕ) (ℓ : Λ) : Set Λ := {ℓ' | ℓ' = ℓ ∨ Z.LRel B j ℓ ℓ'}

lemma pcls_eq {j : ℕ} {ℓ ℓ' : Λ} : Z.pcls B j ℓ = Z.pcls B j ℓ' ↔ ℓ = ℓ' ∨ Z.PRel B j ℓ ℓ' := by
  constructor
  · intro h
    have : ℓ' ∈ Z.pcls B j ℓ := h ▸ .inl rfl
    exact this.imp Eq.symm id
  · rintro (rfl | h)
    · rfl
    · ext ℓ''; constructor
      · rintro (rfl | h'); exacts [.inr h.symm, .inr (h.symm.trans h')]
      · rintro (rfl | h'); exacts [.inr h, .inr (h.trans h')]

lemma lcls_eq {j : ℕ} {ℓ ℓ' : Λ} : Z.lcls B j ℓ = Z.lcls B j ℓ' ↔ ℓ = ℓ' ∨ Z.LRel B j ℓ ℓ' := by
  constructor
  · intro h
    have : ℓ' ∈ Z.lcls B j ℓ := h ▸ .inl rfl
    exact this.imp Eq.symm id
  · rintro (rfl | h)
    · rfl
    · ext ℓ''; constructor
      · rintro (rfl | h'); exacts [.inr h.symm, .inr (h.symm.trans h')]
      · rintro (rfl | h'); exacts [.inr h, .inr (h.trans h')]

open scoped Classical in
/-- the position of the starting point on its circle -/
def coord (ℓ : Λ) : ℝ :=
  if h : ∃ s ∈ Ico (0 : ℝ) 1, ∃ I, ∃ κ : B.Cir I, Z.γ ℓ (Z.c ℓ 0) = (B.ring I κ).c s then
    h.choose
  else 0

lemma coord_eq {ℓ : Λ} {I : Isl} {κ : B.Cir I} {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (h : Z.γ ℓ (Z.c ℓ 0) = (B.ring I κ).c s) : Z.coord B ℓ = s :=
  by
  classical
  have h1 : ∃ s ∈ Ico (0 : ℝ) 1, ∃ I, ∃ κ : B.Cir I, Z.γ ℓ (Z.c ℓ 0) = (B.ring I κ).c s :=
    ⟨s, hs, I, κ, h⟩
  rw [coord, dite_eq_left h1]
  obtain ⟨h2, I', κ', h3⟩ := h1.choose_spec
  set s' := h1.choose
  rw [h] at h3
  obtain rfl : I = I' := A.disj _ _ _ (B.sub I κ s) (h3 ▸ B.sub I' κ' s')
  obtain rfl := B.uniq _ _ _ _ _ h3
  obtain ⟨m, hm⟩ := (B.ring I κ).c_inj h3
  have h4 : (-1 : ℝ) < m := by linarith [hs.2, h2.1]
  have h5 : (m : ℝ) < 1 := by linarith [hs.1, h2.2]
  have h6 : m = 0 := by
    have : (-1 : ℤ) < m := by exact_mod_cast h4
    have : m < (1 : ℤ) := by exact_mod_cast h5
    omega
  rw [hm, h6]; simp

end Sys

end MLC.SCov
