/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Number
public import LeanPool.VertexGuards.Plane.Room
public import LeanPool.VertexGuards.Plane.Sight

/-! # From complexes to polygons

The proof of Theorem 1.2 at the end of Section 3. `main_of_K`: if
Theorem 2.8 holds for all complexes, then every region that is bounded by `h + 1`
polygons with `n` corners is seen by at most `(n + h) / 3` of these corners. The region need not be
connected; Theorem 2.8 is applied to each of its components. -/

@[expose] public section

open Real

namespace VertexGuards

namespace Room

variable {V : Type} [Fintype V] [DecidableEq V] {O : Loops V} {I : Finset V}

omit [Fintype V] in
/-- The triangles of a part are placed at their original angles and fill `T.fill B`. -/
theorem placed_piece {T : Tiling O.p (O.W I)} {B : Finset (V × V)} (hB : T.Part B) :
    Placed O.p (T.reg B) (T.fill B) :=
  ⟨fun x hx => T.pos x (hB.sub hx), fun _ _ => rfl, rfl⟩

/-- the part of Theorem 2.8 that is needed: for the rule `trueRule`, without demands,
and for one root in each complex -/
def Need : Prop := ∀ (D V : Type) [DecidableEq D] (pt : V → Pt) (S : Reg D V), S.OK →
  (∀ x, S.dm x = 0) → (∀ x, S.am x = 0) → ∃ d ∈ S.A, S.Kf (trueRule pt) d

/-- **One piece**: if it has `n` corners and `L` polygons, then there are at most `(n + L - 1) / 3`
corners of the region such that every point of the piece is seen from one of them inside the
piece. -/
theorem piece_seen (hK : Need) (hI : ∀ v, O.σ v ∈ I ↔ v ∈ I) (hr : Rim O.p (O.W I))
    (T : Tiling O.p (O.W I)) (ln : V → ℕ) (hf : ∀ v, ln (O.σ v) = ln v)
    (hf' : O.Same fun u v => ln u = ln v) {B : Finset (V × V)} (h : B ∈ T.pieces) :
    ∃ G : Finset V, 3 * G.card + 1 ≤ (Tiling.crn B).card + ((Tiling.crn B).image ln).card ∧
      ∀ z ∈ T.fill B, ∃ g ∈ G, segment ℝ (O.p g) z ⊆ T.fill B := by
  have hB := Tiling.piece_part h
  obtain ⟨o, hP⟩ := Tiling.piece_ok hI hr ln hf hf' h
  obtain ⟨d, _, hd⟩ := hK (V × V) V O.p (T.reg B) ⟨ln, o, hP⟩ (fun _ => rfl) fun _ => rfl
  have hv := Tiling.reg_val6 hI hr ln hf hf' h
  obtain ⟨T', hR, G, hG, hgood⟩ := hd (((Tiling.crn B).card + ((Tiling.crn B).image ln).card - 1)
    / 3) (by omega)
  obtain ⟨h1, h2, h3⟩ := reach_placed (placed_piece hB) hP.toGlued hP.lt2 hR
  obtain ⟨d0, hd0⟩ := Tiling.piece_ne h
  have hn : 0 < (Tiling.crn B).card := Finset.card_pos.2 ⟨d0.1, Tiling.mem_crn.2 ⟨d0, hd0, rfl⟩⟩
  exact ⟨G, by omega, fun z hz => h1.sees h2 h3 hgood hz⟩

/-- **The final theorem follows from `Need`.** -/
theorem main_of_need (hK : Need) : MainStatement := by
  classical
  intro h C P hR
  obtain ⟨O, hp, h1, h2, _, _, hw, hrim, ⟨T⟩⟩ := hR.exists_tiling
  have hI : ∀ v, O.σ v ∈ (Finset.univ : Finset (Cor C)) ↔ v ∈ (Finset.univ : Finset (Cor C)) := by
    simp
  let ln : Cor C → ℕ := fun v => v.1.val
  have hf : ∀ v, ln (O.σ v) = ln v := fun v => congrArg Fin.val (h1 v)
  have hf' : O.Same fun u v => ln u = ln v := fun g hg u v e => h2 g hg u v (Fin.ext e)
  choose! G hG hsee using fun B (hB : B ∈ T.pieces) => piece_seen hK hI hrim T ln hf hf' hB
  have hcov : ⋃ d ∈ T.D, T.cl d = P := T.cover hR.regular hw
  refine ⟨(T.pieces.biUnion G).image O.p, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨v.1, v.2, by rw [hp]; rfl⟩
  · have s1 := T.sum_corners hI hrim
    have s2 := T.sum_polygons hI hrim ln hf'
    have s3 : (Finset.univ.image ln).card = h + 1 := by
      have : (Finset.univ.image ln) = Finset.univ.image (Fin.val : Fin (h + 1) → ℕ) := by
        ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨v, e⟩ => ⟨v.1, e⟩, fun ⟨j, e⟩ => ⟨⟨j, 0⟩, e⟩⟩
      rw [this, Finset.card_image_of_injective _ Fin.val_injective, Finset.card_univ,
        Fintype.card_fin]
    have s4 : Fintype.card (Cor C) = ∑ i, (C i).N := by
      rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl fun i _ => ZMod.card _
    rw [Finset.card_univ, s4] at s1
    rw [s3] at s2
    have s5 : 0 < T.pieces.card := by
      refine Finset.card_pos.2 ?_
      obtain ⟨B, hB, _⟩ := Tiling.exists_piece (T := T) hrim (Finset.mem_univ (⟨0, 0⟩ : Cor C))
      exact ⟨B, hB⟩
    have s6 := Finset.sum_le_sum hG
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← s1, ← s2, ← Finset.mul_sum,
      Finset.sum_const,
      smul_eq_mul, mul_one] at s6
    have s7 : ((T.pieces.biUnion G).image O.p).card ≤ ∑ B ∈ T.pieces, (G B).card :=
      Finset.card_image_le.trans Finset.card_biUnion_le
    omega
  · intro x hx
    rw [← hcov] at hx
    obtain ⟨d, hd, hx⟩ := Set.mem_iUnion₂.1 hx
    have hB : T.comp d ∈ T.pieces := Tiling.mem_pieces.2 ⟨d, hd, rfl⟩
    obtain ⟨g, hg, hs⟩ := hsee _ hB x (Set.mem_iUnion₂.2 ⟨d, Tiling.self_comp hd, hx⟩)
    refine ⟨O.p g, Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨_, hB, hg⟩), hs.trans ?_⟩
    rw [← hcov]
    refine Set.iUnion₂_subset fun e he => ?_
    exact Set.subset_iUnion₂ (s := fun d _ => T.cl d) e ((Tiling.piece_part hB).sub he)

end Room

/-- **Theorem 1.2 follows from Theorem 2.8.** -/
theorem main_of_K (hK : ∀ (D V : Type) [DecidableEq D] (r : Rule V) (S : Reg D V), S.OK →
    ∀ d ∈ S.A, S.Kf r d) : MainStatement :=
  Room.main_of_need fun D V _ pt S hS _ _ => by
    obtain ⟨d, hd⟩ : S.A.Nonempty := by obtain ⟨_, _, hP⟩ := hS; exact hP.conn.1
    exact ⟨d, hd, hK D V (Room.trueRule pt) S hS d hd⟩

end VertexGuards
