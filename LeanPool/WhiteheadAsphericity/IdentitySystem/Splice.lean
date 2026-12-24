/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.MarkedOps

/-!
# Multiplication of marked diagrams

The permutation facts about joining two circles are separated from the
colored disk atlas. The second potential is translated on the right so
that the potentials of the two markers agree.
-/

@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams
open Monoid Equiv

variable {G : Type*} [Group G] {m : ℕ} {D E V W : Type} {rows : Fin m → Row G m}

theorem Ribbon.transport_append (r : Ribbon G m D) (u : D → G) (l k : List D) :
    r.transport u (l ++ k) = r.transport u l * r.transport u k := by
  simp only [transport,List.map_append,List.prod_append]

theorem Ribbon.transport_gauge (r : Ribbon G m D) (q : Ribbon G m E)
    (u : D → G) (v : E → G) (f : D → E) (g : G)
    (hb : ∀ d, q.θ (f d) = f (r.θ d))
    (hc : ∀ d, q.color (f d) = r.color d)
    (hs : ∀ d, q.sign (f d) = r.sign d)
    (hg : ∀ d, v (f d) = u d * g) (l : List D) :
    q.transport v (l.map f) = (Coprod.inl g)⁻¹ * r.transport u l * Coprod.inl g := by
  induction l with
  | nil => simp [transport]
  | cons d l ih =>
    simp only [transport,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    simp only [hb,hc,hs,hg,map_mul,mul_inv_rev,mul_assoc,mul_inv_cancel_left]

namespace MarkedDiagram
variable (M : MarkedDiagram rows D V) (N : MarkedDiagram rows E W)

/-- The change of coefficient potential between the two marked darts. -/
def spliceOffset : G := (N.potential N.marker)⁻¹ * M.potential M.marker

/-- The joint potential after translating the second diagram's potential. -/
def splicePotential : D ⊕ E → G :=
  Sum.elim M.potential (fun d => N.potential d * M.spliceOffset N)

/-- Combine two ribbons with the specified cyclic permutation on their joint darts. -/
def spliceRibbon (σ : Perm (D ⊕ E)) : Ribbon G m (D ⊕ E) where
  σ := σ
  θ := M.ribbon.θ.sumCongr N.ribbon.θ
  color := Sum.elim M.ribbon.color N.ribbon.color
  sign := Sum.elim M.ribbon.sign N.ribbon.sign
  coeff := fun d =>
    M.splicePotential N ((M.ribbon.θ.sumCongr N.ribbon.θ) d) * (M.splicePotential N (σ d))⁻¹
  involutive := by
    rintro (d | d)
    · exact congrArg Sum.inl (M.ribbon.involutive d)
    · exact congrArg Sum.inr (N.ribbon.involutive d)
  sameColor := by
    rintro (d | d)
    · exact M.ribbon.sameColor d
    · exact N.ribbon.sameColor d
  opposite := by
    rintro (d | d)
    · exact M.ribbon.opposite d
    · exact N.ribbon.opposite d

/-- Concatenate the two outer boundary lists in the joined dart type. -/
def spliceList : List (D ⊕ E) := M.outer.map Sum.inl ++ N.outer.map Sum.inr

/-- Only facts about the uncolored permutations and the two outside cycles. -/
structure SpliceData where
  /-- The cyclic order permutation after joining the outer faces. -/
  σ : Perm (D ⊕ E)
  left : ∀ d, M.ribbon.σ d ≠ M.marker → σ (.inl d) = .inl (M.ribbon.σ d)
  right : ∀ d, d ≠ N.marker → N.ribbon.σ d ≠ N.marker → σ (.inr d) = .inr (N.ribbon.σ d)
  deleted : σ (.inr N.marker) = .inr N.marker
  circle : (Sum.inl M.marker :: (M.spliceList N ++ [.inl M.marker])).IsChain
    (fun d e => σ d = e)
  planar : (M.spliceRibbon N σ).Planar

/-- Look up the equation row on the source side of each joined disk. -/
def spliceRow : V ⊕ W → Fin m := Sum.elim M.atlas.row N.atlas.row

/-- Map each disk position into its original side of the joined dart type. -/
def spliceDisk : (Σ v, (rows (M.spliceRow N v)).Pos) → D ⊕ E
  | ⟨.inl v,i⟩ => .inl (M.atlas.disk ⟨v,i⟩)
  | ⟨.inr w,i⟩ => .inr (N.atlas.disk ⟨w,i⟩)

theorem spliceDisk_inj : Function.Injective (M.spliceDisk N) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ he
  cases v with
  | inl v =>
    cases w with
    | inl w =>
      have h := M.atlas.disk.injective (Sum.inl.inj he)
      exact congrArg (fun z : Σ v, (rows (M.atlas.row v)).Pos =>
        (⟨Sum.inl z.1,z.2⟩ : Σ v, (rows (M.spliceRow N v)).Pos)) h
    | inr w => exact False.elim (Sum.inl_ne_inr he)
  | inr v =>
    cases w with
    | inl w => exact False.elim (Sum.inr_ne_inl he)
    | inr w =>
      have h := N.atlas.disk.injective (Sum.inr.inj he)
      exact congrArg (fun z : Σ w, (rows (N.atlas.row w)).Pos =>
        (⟨Sum.inr z.1,z.2⟩ : Σ v, (rows (M.spliceRow N v)).Pos)) h

lemma disk_ne_marker (a : Σ v, (rows (M.atlas.row v)).Pos) :
    M.atlas.disk a ≠ M.marker :=
  fun h => M.disjoint a (List.mem_cons.mpr (Or.inl h))

lemma next_ne_marker (v : V) (i : (rows (M.atlas.row v)).Pos) :
    M.ribbon.σ (M.atlas.disk ⟨v,i⟩) ≠ M.marker := by
  rw [M.atlas.next]
  exact M.disk_ne_marker _

/-- Join the disk atlases using the splice placement. -/
def spliceAtlas (p : M.SpliceData N) :
    DiskAtlas rows (V ⊕ W) (M.spliceRibbon N p.σ) where
  row := M.spliceRow N
  orient := Sum.elim M.atlas.orient N.atlas.orient
  polarity := by
    rintro (v|w)
    · exact M.atlas.polarity v
    · exact N.atlas.polarity w
  disk := ⟨M.spliceDisk N,M.spliceDisk_inj N⟩
  next := by
    rintro (v | w) i
    · exact (p.left _ (M.next_ne_marker v i)).trans (congrArg Sum.inl (M.atlas.next v i))
    · exact (p.right _ (N.disk_ne_marker _) (N.next_ne_marker w i)).trans
        (congrArg Sum.inr (N.atlas.next w i))
  color := by
    rintro (v|w) i
    · exact M.atlas.color v i
    · exact N.atlas.color w i
  sign := by
    rintro (v|w) i
    · exact M.atlas.sign v i
    · exact N.atlas.sign w i
  corner := by
    rintro (v|w) i
    · refine Eq.trans ?_ (M.atlas.corner v i)
      rw [M.corners]
      change M.potential (M.ribbon.θ _) *
        (M.splicePotential N (p.σ (.inl (M.atlas.disk ⟨v,i⟩))))⁻¹ = _
      rw [p.left _ (M.next_ne_marker v i)]
      rfl
    · refine Eq.trans ?_ (N.atlas.corner w i)
      rw [N.corners]
      change N.potential (N.ribbon.θ _) * M.spliceOffset N *
        (M.splicePotential N (p.σ (.inr (N.atlas.disk ⟨w,i⟩))))⁻¹ = _
      rw [p.right _ (N.disk_ne_marker _) (N.next_ne_marker w i)]
      simp only [splicePotential, Sum.elim_inr, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- Join the two marked diagrams along their chosen outer darts. -/
def splice (p : M.SpliceData N) : MarkedDiagram rows (D ⊕ E) (V ⊕ W) where
  ribbon := M.spliceRibbon N p.σ
  atlas := M.spliceAtlas N p
  marker := .inl M.marker
  outer := M.spliceList N
  fixed := congrArg Sum.inl M.fixed
  circle := p.circle
  planar := p.planar
  potential := M.splicePotential N
  corners := fun _ => rfl
  nodup := by
    change ((M.marker :: M.outer).map Sum.inl ++ N.outer.map Sum.inr : List (D ⊕ E)).Nodup
    refine List.nodup_append.mpr ⟨M.nodup.map Sum.inl_injective,
      N.nodup.of_cons.map Sum.inr_injective,?_⟩
    intro x hx y hy he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
    exact Sum.inl_ne_inr he
  unit := by
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · obtain ⟨d,hin,rfl⟩ := List.mem_map.mp h
      exact M.unit d hin
    · obtain ⟨d,hin,rfl⟩ := List.mem_map.mp h
      exact N.unit d hin
  disjoint := by
    rintro ⟨v|w,i⟩ he
    · change Sum.inl (M.atlas.disk ⟨v,i⟩) ∈ (Sum.inl M.marker :: M.spliceList N) at he
      exact M.disjoint ⟨v,i⟩ (by simpa [spliceList,List.mem_map] using he)
    · change Sum.inr (N.atlas.disk ⟨w,i⟩) ∈ (Sum.inl M.marker :: M.spliceList N) at he
      have hh : N.atlas.disk ⟨w,i⟩ ∈ N.outer := by simpa [spliceList,List.mem_map] using he
      exact N.disjoint ⟨w,i⟩ (List.mem_cons_of_mem _ hh)
  cover := by
    rintro (d | d)
    · rcases M.cover d with ⟨⟨v,i⟩,hi⟩ | hi | ⟨hd,hθ⟩
      · exact Or.inl ⟨⟨.inl v,i⟩,congrArg Sum.inl hi⟩
      · exact Or.inr (Or.inl (by simp [spliceList,List.mem_map]; simpa using hi))
      · by_cases he : d = M.marker
        · exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl (congrArg Sum.inl he))))
        exact Or.inr (Or.inr ⟨(p.left d (by rw [hd]; exact he)).trans (congrArg Sum.inl hd),
          congrArg Sum.inl hθ⟩)
    · rcases N.cover d with ⟨⟨w,i⟩,hi⟩ | hi | ⟨hd,hθ⟩
      · exact Or.inl ⟨⟨.inr w,i⟩,congrArg Sum.inr hi⟩
      · rcases List.mem_cons.mp hi with he | he
        · subst d
          exact Or.inr (Or.inr ⟨p.deleted,congrArg Sum.inr N.fixed⟩)
        · exact Or.inr (Or.inl (by simp [spliceList,List.mem_map,he]))
      · by_cases he : d = N.marker
        · subst d
          exact Or.inr (Or.inr ⟨p.deleted,congrArg Sum.inr N.fixed⟩)
        exact Or.inr (Or.inr ⟨(p.right d he (by rw [hd]; exact he)).trans (congrArg Sum.inr hd),
          congrArg Sum.inr hθ⟩)

theorem splice_value (p : M.SpliceData N) :
    (M.splice N p).value = M.value * N.value := by
  rw [value_transport,value_transport,value_transport]
  change Coprod.inl (M.potential M.marker) *
    (M.spliceRibbon N p.σ).transport (M.splicePotential N)
      (M.outer.map Sum.inl ++ N.outer.map Sum.inr) *
    (Coprod.inl (M.potential M.marker))⁻¹ = _
  rw [Ribbon.transport_append,
    M.ribbon.transport_gauge _ M.potential _ Sum.inl 1 (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun d => (mul_one _).symm),
    N.ribbon.transport_gauge _ N.potential _ Sum.inr (M.spliceOffset N)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
  simp only [spliceOffset,map_mul,map_inv,map_one,inv_one,one_mul,mul_one,
    mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel]

theorem splice_outer (p : M.SpliceData N) (hn : M.outer ≠ []) :
    (M.splice N p).outer ≠ [] := by
  change M.outer.map (Sum.inl : D → D ⊕ E) ++ N.outer.map Sum.inr ≠ []
  intro he
  exact hn (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1)

end MarkedDiagram

theorem Realized.mul_of_splice
    (join : ∀ (D E V W : Type) [Fintype D] [Fintype E]
        (M : MarkedDiagram rows D V) (N : MarkedDiagram rows E W),
        Nonempty (M.SpliceData N))
    {x y : Word G m} (hx : Realized rows x) (hy : Realized rows y) :
    Realized rows (x * y) := by
  obtain ⟨D,V,fD,fV,M,hm,rfl⟩ := hx
  obtain ⟨E,W,fE,fW,N,_,rfl⟩ := hy
  obtain ⟨p⟩ := join D E V W M N
  exact ⟨D ⊕ E,V ⊕ W,inferInstance,inferInstance,M.splice N p,
    M.splice_outer N p hm,M.splice_value N p⟩

end IdentitySystem.Diagrams
