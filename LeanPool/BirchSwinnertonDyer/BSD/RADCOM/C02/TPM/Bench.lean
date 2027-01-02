/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Almanac
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Geometry

/-! # Benches: shuffling and pricing on pages -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Raw Obj)

section Shuffle

variable {X I B : Type}

/-- A point obtained by gluing along the layout the values of `x` permuted differently on each ray.
-/
def shuffle (L : Layout (Ray × I) X) (p : Ray → Equiv.Perm B)
    (x : B → X) (b : B) : X :=
  (L.glue (x b) (fun s => x (p s.1 b))).choose

lemma shuffle_rel (L : Layout (Ray × I) X) (p : Ray → Equiv.Perm B)
    (x : B → X) (b : B) (s : Ray × I) :
    L.rel s (shuffle L p x b) (x (p s.1 b)) :=
  (L.glue (x b) (fun i => x (p i.1 b))).choose_spec s

end Shuffle

variable {K S : Type} [Field K] [MetricSpace S] [Zero S] [SMul ℝ S]

/-- Folding geometry with exact arithmetic cold price. -/
structure Parent (S K : Type) [MetricSpace S] [Zero S] [SMul ℝ S] [Field K] where
  /-- The target space of the folding. -/
  Y : Type
  [metric : MetricSpace Y]
  [smul : SMul ℝ Y]
  [zero : Zero Y]
  /-- The finite nonempty index type of the folds. -/
  J : Type
  [fintype : Fintype J]
  [nonempty : Nonempty J]
  /-- The base map from `S` into `Y`. -/
  base : S → Y
  /-- The fold at each index, agreeing with `base` on the first factor. -/
  fold : J → Duet S ℝ → Y
  cone (j) : ConeMap (fold j)
  common (j x) : fold j (WithLp.toLp _ (x,0)) = base x
  /-- The frost structure on `Y` over `K`. -/
  H : Frost Y K
  lists : Lists (dist 0) H.ice

attribute [instance] Parent.metric Parent.smul Parent.zero Parent.fintype Parent.nonempty

/-- The image of the second coordinate of the page point under the fold map `j`. -/
def Parent.site (P : Parent S K) (j : P.J) (x : Pages S) : P.Y :=
  P.fold j x.2

/-- Finite data over a parent: items with fibres, labels, a map to the parent's indices and
permutations per ray. -/
structure Bench (P : Parent S K) where
  /-- The index type of the items. -/
  D : Type
  /-- The fibre of each item. -/
  B : D → Type
  /-- The set of permutation labels. -/
  A : Type
  [fD : Fintype D]
  [fB : ∀ d, Fintype (B d)]
  [nB : ∀ d, Nonempty (B d)]
  [fA : Fintype A]
  [nA : Nonempty A]
  /-- The parent index of each item. -/
  j : D → P.J
  /-- The permutation of the fibre for each label, item and ray. -/
  perm : ∀ (_ : A) (d : D), Ray → Equiv.Perm (B d)

attribute [instance] Bench.fD Bench.fB Bench.nB Bench.fA Bench.nA

/-- The logarithm of the cardinality of `X`. -/
def logsize (X : Type) := Real.log (Nat.card X)

/-- The quantity `1 + log (n + 1)`. -/
def overhead (n : ℕ) := 1 + Real.log (n+1)

namespace Bench

variable {P : Parent S K} (t : Bench P) {X : t.D → Type}

/-- A choice of value in `X d` for every item and fibre element. -/
abbrev Zone (X : t.D → Type) := ∀ d, t.B d → X d

/-- The layout on labels and zones: an atom at `0` times the product of the placed item layouts. -/
abbrev lay (L : ∀ d, Layout (Pages S) (X d)) : Layout P.Y (t.A × t.Zone X) :=
  (Layout.atom 0 _).prod (.pi fun d => .pi fun _ => (L d).map (P.site (t.j d)))

/-- The product over items and fibre elements of the tensors evaluated at the shuffled values. -/
def twist {I : Type} (L : ∀ d, Layout (Ray × I) (X d)) (T : ∀ d, X d → K) :
    t.A × t.Zone X → K :=
  fun x => ∏ d, ∏ b, T d (shuffle (L d) (t.perm x.1 d) (x.2 d) b)

/-- Price in the parent. -/
def play [∀ d, Finite (X d)] (L : ∀ d, Layout (Pages S) (X d)) (T : ∀ d, X d → K) :=
  P.H.ice.real (t.lay L) (t.twist L T)

/-- The bench's `play` value on representatives of the objects `x d`. -/
def ω (x : t.D → Obj K (Pages S)) : ℝ :=
  let r (d) := (x d).exists_rep.choose
  t.play (fun d => (r d).lay) (fun d => (r d).val)

/-- The sum of `f d` over all fibre elements of all items. -/
def sum (f : t.D → ℝ) : ℝ := ∑ d, ∑ _ : t.B d, f d

/-- The total of `l d` counted over all fibre elements. -/
def copies (l : t.D → ℕ) : ℝ := t.sum (fun d => l d)

/-- The fee `logsize A` plus the number of parent indices times the summed overheads. -/
def fee (l : t.D → ℕ) :=
  logsize t.A + Nat.card P.J * t.sum (fun d => overhead (l d))

end Bench

/-- A certificate for a rate upper bound. -/
def Cert (x : Obj K (Pages S)) (b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃P : Parent S K⦄ (t : Bench P) (l : t.D → ℕ),
    t.ω (fun d => x ^ l d) ≤ t.copies l * b + C * t.fee l

/-- The infimum of the certified bounds for `x`. -/
def rate (x : Obj K (Pages S)) : ℝ := sInf {b | Cert x b}

/-- The interpage contact construction. -/
def Bonus : Prop :=
  ∀ (K S : Type) [Field K] [NumberField K] [MetricSpace S] [Zero S] [SMul ℝ S],
    Charts S → Rich S K →
    ∀ b, Cert (target K S) b → Nat.card Edge * (2 * Real.log 2) ≤ b

end OAI.NumberTheory.BSD.RADCOM.TPM
