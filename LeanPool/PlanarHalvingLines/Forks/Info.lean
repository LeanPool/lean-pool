/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Entropy on fibers of the fork tree -/

@[expose] public section

namespace Halving.Forks

open Finset Real

theorem gibbs_fiber {φ β : Type*} [DecidableEq β] (Ψ : Finset φ) (Y : φ → β) (q : β → ℝ)
    (hq : ∀ f ∈ Ψ, 0 < q (Y f)) (hsum : ∑ b ∈ Ψ.image Y, q b ≤ 1) :
    ∑ f ∈ Ψ, Real.log ((Ψ.card : ℝ) / (Ψ.filter (fun g => Y g = Y f)).card)
      ≤ ∑ f ∈ Ψ, Real.log (1 / q (Y f)) := by
  classical
  set c : φ → ℝ := fun f => ((Ψ.filter (fun g => Y g = Y f)).card : ℝ) with hc_def
  have hcpos : ∀ f ∈ Ψ, 0 < c f := by
    intro f hf
    simp only [hc_def]
    exact_mod_cast Finset.card_pos.mpr ⟨f, by simp [hf]⟩
  have hΨpos : ∀ f ∈ Ψ, (0 : ℝ) < Ψ.card := fun f hf => by
    exact_mod_cast Finset.card_pos.mpr ⟨f, hf⟩
  have key : ∀ f ∈ Ψ, Real.log ((Ψ.card : ℝ) / c f) - Real.log (1 / q (Y f))
      ≤ Ψ.card * q (Y f) / c f - 1 := by
    intro f hf
    have h1 := hcpos f hf
    have h2 := hq f hf
    have h3 := hΨpos f hf
    rw [← Real.log_div (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (x := Ψ.card * q (Y f) / c f) (by positivity)
    convert this using 2
    field_simp
  have hfib : ∑ f ∈ Ψ, q (Y f) / c f = ∑ b ∈ Ψ.image Y, q b := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := Ψ.image Y)
      (fun f hf => Finset.mem_image_of_mem Y hf)]
    apply Finset.sum_congr rfl
    intro b hb
    obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.mp hb
    have hcard : (0 : ℝ) < ((Ψ.filter (fun g => Y g = Y f0)).card : ℝ) := hcpos f0 hf0
    have : ∀ f ∈ Ψ.filter (fun g => Y g = Y f0),
        q (Y f) / c f = q (Y f0) / ((Ψ.filter (fun g => Y g = Y f0)).card : ℝ) := by
      intro f hf
      rw [Finset.mem_filter] at hf
      simp only [hc_def, hf.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hsum' : ∑ f ∈ Ψ, (Real.log ((Ψ.card : ℝ) / c f) - Real.log (1 / q (Y f))) ≤ 0 := by
    calc ∑ f ∈ Ψ, (Real.log ((Ψ.card : ℝ) / c f) - Real.log (1 / q (Y f)))
        ≤ ∑ f ∈ Ψ, ((Ψ.card : ℝ) * q (Y f) / c f - 1) := Finset.sum_le_sum key
      _ = (Ψ.card : ℝ) * ∑ f ∈ Ψ, q (Y f) / c f - Ψ.card := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
          simp [mul_div_assoc]
      _ = (Ψ.card : ℝ) * ∑ b ∈ Ψ.image Y, q b - Ψ.card := by rw [hfib]
      _ ≤ (Ψ.card : ℝ) * 1 - Ψ.card := by
          gcongr
      _ = 0 := by ring
  rw [Finset.sum_sub_distrib] at hsum'
  linarith

theorem gibbs_cond {φ α β : Type*} [DecidableEq α] [DecidableEq β] (Φ : Finset φ)
    (X : φ → α) (Y : φ → β) (q : α → β → ℝ)
    (hq : ∀ f ∈ Φ, 0 < q (X f) (Y f))
    (hsum : ∀ f ∈ Φ, ∑ b ∈ (Φ.filter (fun g => X g = X f)).image Y, q (X f) b ≤ 1) :
    ∑ f ∈ Φ, Real.log (((Φ.filter (fun g => X g = X f)).card : ℝ) /
        (Φ.filter (fun g => X g = X f ∧ Y g = Y f)).card)
      ≤ ∑ f ∈ Φ, Real.log (1 / q (X f) (Y f)) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := X) (t := Φ.image X)
      (fun f hf => Finset.mem_image_of_mem X hf),
    ← Finset.sum_fiberwise_of_maps_to (g := X) (t := Φ.image X)
      (fun f hf => Finset.mem_image_of_mem X hf)]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.mp ha
  set Ψ := Φ.filter (fun g => X g = X f0) with hΨ
  have e1 : ∀ f ∈ Ψ, Φ.filter (fun g => X g = X f) = Ψ := by
    intro f hf
    rw [Finset.mem_filter] at hf
    simp only [hΨ, hf.2]
  have e2 : ∀ f ∈ Ψ, Φ.filter (fun g => X g = X f ∧ Y g = Y f) = Ψ.filter (fun g => Y g = Y f) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    ext g
    simp only [hΨ, Finset.mem_filter, hf.2]
    tauto
  have e3 : ∀ f ∈ Ψ, q (X f) = q (X f0) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [hf.2]
  have lhs : ∑ f ∈ Ψ, Real.log (((Φ.filter (fun g => X g = X f)).card : ℝ) /
        (Φ.filter (fun g => X g = X f ∧ Y g = Y f)).card)
      = ∑ f ∈ Ψ, Real.log ((Ψ.card : ℝ) / (Ψ.filter (fun g => Y g = Y f)).card) :=
    Finset.sum_congr rfl (fun f hf => by rw [e1 f hf, e2 f hf])
  have rhs : ∑ f ∈ Ψ, Real.log (1 / q (X f) (Y f)) = ∑ f ∈ Ψ, Real.log (1 / q (X f0) (Y f)) :=
    Finset.sum_congr rfl (fun f hf => by rw [e3 f hf])
  rw [lhs, rhs]
  apply gibbs_fiber Ψ Y (q (X f0))
  · intro f hf
    rw [← e3 f hf]
    exact hq f (Finset.mem_filter.mp hf).1
  · have := hsum f0 hf0
    simpa [hΨ] using this

theorem ent_le_log_card {φ β : Type*} [DecidableEq β] (Ψ : Finset φ) (Y : φ → β) :
    ∑ f ∈ Ψ, Real.log ((Ψ.card : ℝ) / (Ψ.filter (fun g => Y g = Y f)).card)
      ≤ Ψ.card * Real.log ((Ψ.image Y).card) := by
  classical
  rcases Ψ.eq_empty_or_nonempty with h | h
  · simp [h]
  have hpos : (0 : ℝ) < (Ψ.image Y).card := by exact_mod_cast (h.image Y).card_pos
  have := gibbs_fiber Ψ Y (fun _ => 1 / ((Ψ.image Y).card : ℝ)) (fun f _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp; rfl)
  simpa [Finset.sum_const, nsmul_eq_mul] using this

end Halving.Forks
