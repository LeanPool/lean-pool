/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TrA
public import LeanPool.MandelbrotLocalConnectivity.TnCC

/-! # From `d` to `τ(d)`, II: points outside the copy

Paper proof: `notes-review/Trans-proof.md`, section 2. **`cut_out`**: a parameter `c` of a copy is
cut from each `y ∈ M` outside the copy, if `c` has an infinite critical orbit.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tr
open MLC.StarRot MLC.FinOrb MLC.Fib MLC.MilS MLC.Tn
open MLC.ParamFacts (WP)
open MLC.Tun (Po Co)
open MLC.Thurston (z)
open MLC.Crossing (rayG cut isClosed_cut)
open MLC.Btt (Phi Rb)

variable {c y r : ℂ} {n : ℕ} {t t' : ℝ}

/-- the critical orbit is infinite -/
def Inf (c : ℂ) : Prop := ∀ a b, a < b → z c b ≠ z c a

theorem cut_out (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) (hci : Inf c)
    (hy : y ∈ M) (hyr : y ≠ r) (hyT : y ∉ Co n t t' r) : Cutp M c y :=
  by
  have hcM : c ∈ M := hc.1
  have hn : 0 < n := by have := P.two_le; omega
  obtain ⟨hcW, hcz⟩ := (co_iff P hcM hr).1 hc
  have hl := line_cut itf.ext P.root_mem P.lands P.lands'
  have hoff : ∀ {x}, x ∈ M → x ≠ r → x ∉ cut Phi t t' r := fun hx hxr h =>
    hxr
      (by
        have : _ ∈ M ∩ cut Phi t t' r := ⟨hx, h⟩
        rwa [hl.2] at this)
  by_cases hyW : y ∈ WP Phi t t' r
  · obtain ⟨k, hk⟩ : ∃ k, z y (k * n + 1) ∉ closure (S4 n t t' y) := by
      by_contra! h; exact hyT ((co_iff P hy hyr).2 ⟨hyW, h⟩)
    have hlt : (k + 1) * n + 1 < (k + 2) * n + 1 := by nlinarith
    let A : Set ℂ := {x | x ∈ M → z x (k * n + 1) ∈ S4 n t t' x}
    let B : Set ℂ := {x | x ∈ M → z x (k * n + 1) ∉ closure (S4 n t t' x)}
    have hpair :
      ∀ x : ℂ, Tendsto (fun x : ℂ => (x, z x (k * n + 1))) (𝓝 x) (𝓝 (x, z x (k * n + 1))) :=
      fun x => (continuous_id.prodMk (z_cont _)).tendsto x
    have hA : ∀ x ∈ M, x ∈ WP Phi t t' r → z x (k * n + 1) ∈ S4 n t t' x → x ∈ interior A :=
      fun x hx hw h => mem_interior_iff_mem_nhds.2 ((hpair x).eventually (inn P hx hw h))
    have hB :
      ∀ x ∈ M,
        x ∈ WP Phi t t' r → z x (k * n + 1) ∉ closure (S4 n t t' x) → x ∈ interior B :=
      fun x hx hw h =>
      mem_interior_iff_mem_nhds.2 ((hpair x).eventually (far P hx hw (z_fill hx _) h))
    have hWo : IsOpen (WP Phi t t' r) :=
      (isClosed_cut itf.ext P.lands P.lands').isOpen_compl.connectedComponentIn
    refine
      ⟨{ r } ∪ {x | z x ((k + 2) * n + 1) = z x ((k + 1) * n + 1)},
        (finite_singleton r).union (pre_finite hlt), interior A ∩ WP Phi t t' r,
        (isOpen_interior.inter hWo).mem_nhds
          ⟨hA c hcM hcW (s4_of_clos P hcM hcW (hci _ _ hlt) (hcz k)), hcW⟩,
        interior B, isOpen_interior.mem_nhds (hB y hy hyW hk), fun N hN hNc h1 h2 => ?_⟩
    obtain ⟨p, hp, hpA, hpW⟩ := h1
    have hNW : N ⊆ WP Phi t t' r :=
      by
      have h0 : N ⊆ (cut Phi t t' r)ᶜ := fun x hx =>
        hoff (hN hx).1 fun e => (hN hx).2 (Or.inl e)
      have h3 := hNc.subset_connectedComponentIn hp h0
      rwa [← connectedComponentIn_eq hpW] at h3
    obtain ⟨x, hx, hxA, hxB⟩ :=
      hNc _ _ isOpen_interior isOpen_interior
        (fun x hx => by
          by_cases h : z x (k * n + 1) ∈ closure (S4 n t t' x)
          · exact
              Or.inl
                (hA x (hN hx).1 (hNW hx)
                  (s4_of_clos P (hN hx).1 (hNW hx) (fun e => (hN hx).2 (Or.inr e)) h))
          · exact Or.inr (hB x (hN hx).1 (hNW hx) h))
        ⟨p, hp, hpA⟩ h2
    exact interior_subset hxB (hN hx).1 (subset_closure (interior_subset hxA (hN hx).1))
  · exact
      cut_pair P.root_mem P.lands P.lands' (hoff hcM hr) (hoff hy hyr) fun h =>
        hyW (by rwa [← connectedComponentIn_eq hcW] at h)

end MLC.Tr
