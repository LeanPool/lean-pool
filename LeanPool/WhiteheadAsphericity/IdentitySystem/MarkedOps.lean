/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Marked
public import LeanPool.WhiteheadAsphericity.IdentitySystem.CapValue

/-! Transport on the outer circle, conjugation by coefficients and the
interface between a geometric cap and its algebraic cancellation. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams
open Monoid

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

/-- Potential factors at the two ends of a band. -/
def Ribbon.transport (r : Ribbon G m D) (u : D → G) (l : List D) : Word G m :=
  (l.map fun d => (Coprod.inl (u d))⁻¹ *
    (Coprod.inr (FreeGroup.of (r.color d)) : Word G m) ^ r.sign d *
    Coprod.inl (u (r.θ d))).prod

theorem Ribbon.transport_path (r : Ribbon G m D) (u : D → G)
    (hu : ∀ d, r.coeff d = u (r.θ d) * (u (r.σ d))⁻¹) (o a : D) (l : List D)
    (hc : (a :: (l ++ [o])).IsChain (fun d e => r.σ d = e)) :
    (Coprod.inl (u (r.σ a)))⁻¹ * readList r.color r.sign r.coeff l =
      r.transport u l * (Coprod.inl (u o))⁻¹ := by
  induction l generalizing a with
  | nil =>
    have h : r.σ a = o := by simpa using hc
    simp [readList, transport, h]
  | cons d l ih =>
    obtain ⟨ha, ht⟩ := List.isChain_cons_cons.mp hc
    have h := ih d ht
    unfold readList transport at h ⊢
    simp only [List.map_cons, List.prod_cons, ha, hu d, map_mul, map_inv, mul_assoc]
    rw [h]
    simp only [mul_assoc]

theorem MarkedDiagram.value_transport (M : MarkedDiagram rows D V) :
    M.value = Coprod.inl (M.potential M.marker) * M.ribbon.transport M.potential M.outer *
      (Coprod.inl (M.potential M.marker))⁻¹ := by
  have h := M.ribbon.transport_path M.potential M.corners M.marker M.marker M.outer M.circle
  rw [value, M.corners, M.fixed, map_mul, map_inv, mul_assoc, h, mul_assoc]

/-- Change the ribbon's coefficient labels while keeping its permutations and variable labels. -/
def Ribbon.relabel (r : Ribbon G m D) (u : D → G) : Ribbon G m D :=
  { r with coeff := fun d => u (r.θ d) * (u (r.σ d))⁻¹ }

theorem MarkedDiagram.partner_ne (M : MarkedDiagram rows D V) {d : D}
    (hd : d ≠ M.marker) : M.ribbon.θ d ≠ M.marker :=
  fun h => hd (M.ribbon.θ.injective (h.trans M.fixed.symm))

/-- Change only the potential at the marker. In particular no disk sees
either endpoint of the changed potential in one of its corners. -/
def MarkedDiagram.conjCoefficient (M : MarkedDiagram rows D V) (a : G) :
    MarkedDiagram rows D V := by
  classical
  let u := Function.update M.potential M.marker (a * M.potential M.marker)
  let r := M.ribbon.relabel u
  have hd (p) : M.atlas.disk p ≠ M.marker :=
    fun h => M.disjoint p (List.mem_cons.mpr (Or.inl h))
  let A : DiskAtlas rows V r :=
    { M.atlas with
      corner := by
        intro v i
        have hσ : M.ribbon.σ (M.atlas.disk ⟨v,i⟩) ≠ M.marker := by
          rw [M.atlas.next]
          exact hd _
        rw [← M.atlas.corner]
        change u (M.ribbon.θ _) * (u (M.ribbon.σ _))⁻¹ = M.ribbon.coeff _
        rw [M.corners]
        simp only [u, Function.update_of_ne (M.partner_ne (hd _)), Function.update_of_ne hσ] }
  exact { M with ribbon := r, atlas := A, potential := u, corners := fun _ => rfl }

theorem MarkedDiagram.value_conjCoefficient (M : MarkedDiagram rows D V) (a : G) :
    (M.conjCoefficient a).value = Coprod.inl a * M.value * (Coprod.inl a)⁻¹ := by
  classical
  let u := Function.update M.potential M.marker (a * M.potential M.marker)
  have ht : M.ribbon.transport u M.outer = M.ribbon.transport M.potential M.outer := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro d hd
    have hn : d ≠ M.marker := fun h => (List.nodup_cons.mp M.nodup).1 (h ▸ hd)
    simp only [u, Function.update_of_ne hn, Function.update_of_ne (M.partner_ne hn)]
  rw [value_transport, value_transport]
  change Coprod.inl (u M.marker) * M.ribbon.transport u M.outer * (Coprod.inl (u M.marker))⁻¹ = _
  rw [ht]
  simp only [u, Function.update_self, map_mul, mul_inv_rev, mul_assoc]

theorem Realized.conjCoefficient {x : Word G m} (h : Realized rows x) (g : G) :
    Realized rows (Coprod.inl g * x * (Coprod.inl g)⁻¹) := by
  obtain ⟨D, V, fD, fV, M, hl, rfl⟩ := h
  exact ⟨D, V, fD, fV, M.conjCoefficient g, hl, M.value_conjCoefficient g⟩

/-- Required local changes at a cap. No word equation is postulated. -/
def CapGeometry (rows : Fin m → Row G m) : Prop :=
  ∀ (D V : Type) [Fintype D] [Fintype V] [DecidableEq D] (M : MarkedDiagram rows D V)
    (pre post : List D) (x y : D), M.outer = pre ++ x :: y :: post →
      M.ribbon.σ x = y → M.ribbon.color x = M.ribbon.color y →
      M.ribbon.coeff x = 1 → M.ribbon.sign y = -M.ribbon.sign x →
      ∃ N : MarkedDiagram rows D V, N.marker = M.marker ∧ N.outer = pre ++ post ∧
        N.ribbon.color = M.ribbon.color ∧
        (∀ z ∈ M.marker :: (pre ++ post), N.ribbon.sign z = M.ribbon.sign z) ∧
        (∀ z ∈ M.marker :: (pre ++ post), N.ribbon.coeff z =
          if M.ribbon.σ z = x then M.ribbon.coeff z * M.ribbon.coeff y else M.ribbon.coeff z)

theorem CapGeometry.cap (h : CapGeometry rows) : Cap rows := by
  classical
  intro D V _ _ M pre post x y hl hσ hc hx hy
  obtain ⟨N, ho, hl', hcolor, hs, hcoeff⟩ := h D V M pre post x y hl hσ hc hx hy
  refine ⟨N, hl', ?_⟩
  have hop := M.ribbon.opposite M.marker
  rw [M.fixed] at hop
  have hz : M.ribbon.sign M.marker = 0 := by omega
  have hn := M.nodup
  have hchain := M.circle
  rw [hl] at hn hchain
  unfold MarkedDiagram.value
  rw [ho, hl', hl, hcolor]
  exact Pinch.cap_value M.ribbon.σ M.ribbon.color M.ribbon.sign N.ribbon.sign
    M.ribbon.coeff N.ribbon.coeff M.marker pre post x y hn hchain hz hc hx hy hs hcoeff

/-- The geometric operations needed to realize a marked diagram for a conjugate product. -/
structure RemainingConstructions (rows : Fin m → Row G m) : Prop where
  pos : ∀ i, Realized rows (rows i).word
  neg : ∀ i, Realized rows (rows i).word⁻¹
  mul : ∀ {x y}, Realized rows x → Realized rows y → Realized rows (x * y)
  conjGenerator : ∀ (j : Fin m) {x}, Realized rows x →
    Realized rows (Coprod.inr (FreeGroup.of j) * x * (Coprod.inr (FreeGroup.of j))⁻¹)
  conjInverse : ∀ (j : Fin m) {x}, Realized rows x →
    Realized rows ((Coprod.inr (FreeGroup.of j))⁻¹ * x * Coprod.inr (FreeGroup.of j))

theorem RemainingConstructions.complete (h : RemainingConstructions rows) :
    Constructions rows where
  pos := h.pos
  neg := h.neg
  mul := h.mul
  conjCoefficient := fun g _ hx => hx.conjCoefficient g
  conjGenerator := h.conjGenerator
  conjInverse := h.conjInverse

theorem target_of_geometry (rows : Fin m → Row G m) (ops : RemainingConstructions rows)
    (surgery : OneCorner rows → CapGeometry rows)
    (boundary : (∀ i j, exponent (rows i).word j = if i = j then 1 else 0) →
      Boundary rows) :
    target (fun i => (rows i).word) :=
  target_of_boundary rows ops.complete (fun h => (surgery h).cap) boundary

end IdentitySystem.Diagrams
