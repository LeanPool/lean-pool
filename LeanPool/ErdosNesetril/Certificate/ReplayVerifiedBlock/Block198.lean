/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock198.B0000
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block198Matrix

/-! Check gluing witnesses and assemble the verified table for block 198. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block198.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block198



open EN.Certificate.ReplayGluingRows.Block198 VerifiedFlagAction

/-- The checked flag-pair orbit representatives in routing order. -/
def representatives : Array (Representative block root flagsPresent) := #[
    Representatives0000.representative0, Representatives0000.representative1,
    Representatives0000.representative2, Representatives0000.representative3,
    Representatives0000.representative4, Representatives0000.representative5,
    Representatives0000.representative6, Representatives0000.representative7,
    Representatives0000.representative8, Representatives0000.representative9,
    Representatives0000.representative10, Representatives0000.representative11,
    Representatives0000.representative12, Representatives0000.representative13,
    Representatives0000.representative14, Representatives0000.representative15,
    Representatives0000.representative16, Representatives0000.representative17,
    Representatives0000.representative18, Representatives0000.representative19,
    Representatives0000.representative20, Representatives0000.representative21,
    Representatives0000.representative22, Representatives0000.representative23,
    Representatives0000.representative24, Representatives0000.representative25,
    Representatives0000.representative26, Representatives0000.representative27,
    Representatives0000.representative28, Representatives0000.representative29,
    Representatives0000.representative30, Representatives0000.representative31,
    Representatives0032.representative32, Representatives0032.representative33]

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block198
end
end

/- EN.Certificate.ReplayFlagActions.Block198.Routes000 -/
section
section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block198


open EN.Certificate.ReplayGluingRows.Block198 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 1) := singleRoutes% "0:;1:;2:;3:;4:;5:;6:;7:;8:;9:"

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 10) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
    (blockIndex 0, indexAfter (n := 10) 0 j) = true

theorem RouteRow000Section0 : ∀ j : Fin (indexSliceWidth 10 (0 : Fin ((10 + 15) / 16))),
    RouteRow000Check (indexFromSlice (0 : Fin ((10 + 15) / 16)) j) := by decide +kernel

theorem RouteRow000OK : ∀ j : Fin 10, RouteRow000Check j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact RouteRow000Section0

theorem RouteRow000Valid (j : Fin 10) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
      (blockIndex 0, j) = true := by
  have hj : j.val - 0 < 10 := @Nat.sub_lt_sub_right j.val 10 0 h j.isLt
  let k : Fin 10 := ⟨j.val - 0, hj⟩
  have he : indexAfter (n := 10) 0 k = j := Fin.ext (by simp only [indexAfter, k]; omega)
  have hk := RouteRow000OK k
  unfold RouteRow000Check at hk
  dsimp only at hk
  rw [he] at hk
  exact hk

/-- The flag-action routes for row index 001. -/
def RouteRow001 : Array (Route 1) := singleRoutes% "10:;11:;12:;13:;14:;15:;16:;17:;18:"

/-- The route validity condition for a column of row 001. -/
abbrev RouteRow001Check (j : Fin 9) : Prop :=
  let route := (RouteRow001[j.val]?).getD default
  routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
    (blockIndex 1, indexAfter (n := 10) 1 j) = true

theorem RouteRow001Section0 : ∀ j : Fin (indexSliceWidth 9 (0 : Fin ((9 + 15) / 16))),
    RouteRow001Check (indexFromSlice (0 : Fin ((9 + 15) / 16)) j) := by decide +kernel

theorem RouteRow001OK : ∀ j : Fin 9, RouteRow001Check j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact RouteRow001Section0

theorem RouteRow001Valid (j : Fin 10) (h : 1 ≤ j.val) :
    let route := (RouteRow001[j.val - 1]?).getD default
    routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
      (blockIndex 1, j) = true := by
  have hj : j.val - 1 < 9 := @Nat.sub_lt_sub_right j.val 10 1 h j.isLt
  let k : Fin 9 := ⟨j.val - 1, hj⟩
  have he : indexAfter (n := 10) 1 k = j := Fin.ext (by simp only [indexAfter, k]; omega)
  have hk := RouteRow001OK k
  unfold RouteRow001Check at hk
  dsimp only at hk
  rw [he] at hk
  exact hk

/-- The flag-action routes for row index 002. -/
def RouteRow002 : Array (Route 1) := singleRoutes% "19:;20:;21:;22:;23:;24:;25:;26:"

/-- The route validity condition for a column of row 002. -/
abbrev RouteRow002Check (j : Fin 8) : Prop :=
  let route := (RouteRow002[j.val]?).getD default
  routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
    (blockIndex 2, indexAfter (n := 10) 2 j) = true

theorem RouteRow002Section0 : ∀ j : Fin (indexSliceWidth 8 (0 : Fin ((8 + 15) / 16))),
    RouteRow002Check (indexFromSlice (0 : Fin ((8 + 15) / 16)) j) := by decide +kernel

theorem RouteRow002OK : ∀ j : Fin 8, RouteRow002Check j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact RouteRow002Section0

theorem RouteRow002Valid (j : Fin 10) (h : 2 ≤ j.val) :
    let route := (RouteRow002[j.val - 2]?).getD default
    routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
      (blockIndex 2, j) = true := by
  have hj : j.val - 2 < 8 := @Nat.sub_lt_sub_right j.val 10 2 h j.isLt
  let k : Fin 8 := ⟨j.val - 2, hj⟩
  have he : indexAfter (n := 10) 2 k = j := Fin.ext (by simp only [indexAfter, k]; omega)
  have hk := RouteRow002OK k
  unfold RouteRow002Check at hk
  dsimp only at hk
  rw [he] at hk
  exact hk

/-- The flag-action routes for row index 003. -/
def RouteRow003 : Array (Route 1) := singleRoutes% "0:0;1:0;2:0;6:0;7:0;9:0;8:0"

/-- The route validity condition for a column of row 003. -/
abbrev RouteRow003Check (j : Fin 7) : Prop :=
  let route := (RouteRow003[j.val]?).getD default
  routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
    (blockIndex 3, indexAfter (n := 10) 3 j) = true

theorem RouteRow003Section0 : ∀ j : Fin (indexSliceWidth 7 (0 : Fin ((7 + 15) / 16))),
    RouteRow003Check (indexFromSlice (0 : Fin ((7 + 15) / 16)) j) := by decide +kernel

theorem RouteRow003OK : ∀ j : Fin 7, RouteRow003Check j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact RouteRow003Section0

theorem RouteRow003Valid (j : Fin 10) (h : 3 ≤ j.val) :
    let route := (RouteRow003[j.val - 3]?).getD default
    routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
      (blockIndex 3, j) = true := by
  have hj : j.val - 3 < 7 := @Nat.sub_lt_sub_right j.val 10 3 h j.isLt
  let k : Fin 7 := ⟨j.val - 3, hj⟩
  have he : indexAfter (n := 10) 3 k = j := Fin.ext (by simp only [indexAfter, k]; omega)
  have hk := RouteRow003OK k
  unfold RouteRow003Check at hk
  dsimp only at hk
  rw [he] at hk
  exact hk

end EN.Certificate.ReplayFlagActions.Block198
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block198


open EN.Certificate.ReplayGluingRows.Block198 VerifiedFlagAction

/-- The flag-action routes for row index 004. -/
def RouteRow004 : Array (Route 1) := singleRoutes% "10:0;11:0;15:0;16:0;18:0;17:0"

/-- The route validity condition for a column of row 004. -/
abbrev RouteRow004Check (j : Fin 6) : Prop :=
  let route := (RouteRow004[j.val]?).getD default
  routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
    (blockIndex 4, indexAfter (n := 10) 4 j) = true

theorem RouteRow004Section0 : ∀ j : Fin (indexSliceWidth 6 (0 : Fin ((6 + 15) / 16))),
    RouteRow004Check (indexFromSlice (0 : Fin ((6 + 15) / 16)) j) := by decide +kernel

theorem RouteRow004OK : ∀ j : Fin 6, RouteRow004Check j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact RouteRow004Section0

theorem RouteRow004Valid (j : Fin 10) (h : 4 ≤ j.val) :
    let route := (RouteRow004[j.val - 4]?).getD default
    routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
      (blockIndex 4, j) = true := by
  have hj : j.val - 4 < 6 := @Nat.sub_lt_sub_right j.val 10 4 h j.isLt
  let k : Fin 6 := ⟨j.val - 4, hj⟩
  have he : indexAfter (n := 10) 4 k = j := Fin.ext (by simp only [indexAfter, k]; omega)
  have hk := RouteRow004OK k
  unfold RouteRow004Check at hk
  dsimp only at hk
  rw [he] at hk
  exact hk

/-- The flag-action routes for row index 005. -/
def RouteRow005 : Array (Route 1) := singleRoutes% "19:0;23:0;24:0;26:0;25:0"

/-- The route validity condition for a column of row 005. -/
abbrev RouteRow005Check (j : Fin 5) : Prop :=
  let route := (RouteRow005[j.val]?).getD default
  routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
    (blockIndex 5, indexAfter (n := 10) 5 j) = true

theorem RouteRow005Section0 : ∀ j : Fin (indexSliceWidth 5 (0 : Fin ((5 + 15) / 16))),
    RouteRow005Check (indexFromSlice (0 : Fin ((5 + 15) / 16)) j) := by decide +kernel

theorem RouteRow005OK : ∀ j : Fin 5, RouteRow005Check j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact RouteRow005Section0

theorem RouteRow005Valid (j : Fin 10) (h : 5 ≤ j.val) :
    let route := (RouteRow005[j.val - 5]?).getD default
    routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
      (blockIndex 5, j) = true := by
  have hj : j.val - 5 < 5 := @Nat.sub_lt_sub_right j.val 10 5 h j.isLt
  let k : Fin 5 := ⟨j.val - 5, hj⟩
  have he : indexAfter (n := 10) 5 k = j := Fin.ext (by simp only [indexAfter, k]; omega)
  have hk := RouteRow005OK k
  unfold RouteRow005Check at hk
  dsimp only at hk
  rw [he] at hk
  exact hk

/-- The flag-action routes for row index 006. -/
def RouteRow006 : Array (Route 1) := singleRoutes% "27:;28:;29:;29:0"

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 4) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
    (blockIndex 6, indexAfter (n := 10) 6 j) = true

theorem RouteRow006Section0 : ∀ j : Fin (indexSliceWidth 4 (0 : Fin ((4 + 15) / 16))),
    RouteRow006Check (indexFromSlice (0 : Fin ((4 + 15) / 16)) j) := by decide +kernel

theorem RouteRow006OK : ∀ j : Fin 4, RouteRow006Check j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact RouteRow006Section0

theorem RouteRow006Valid (j : Fin 10) (h : 6 ≤ j.val) :
    let route := (RouteRow006[j.val - 6]?).getD default
    routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
      (blockIndex 6, j) = true := by
  have hj : j.val - 6 < 4 := @Nat.sub_lt_sub_right j.val 10 6 h j.isLt
  let k : Fin 4 := ⟨j.val - 6, hj⟩
  have he : indexAfter (n := 10) 6 k = j := Fin.ext (by simp only [indexAfter, k]; omega)
  have hk := RouteRow006OK k
  unfold RouteRow006Check at hk
  dsimp only at hk
  rw [he] at hk
  exact hk

/-- The flag-action routes for row index 007. -/
def RouteRow007 : Array (Route 1) := singleRoutes% "30:;31:;31:0"

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 3) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
    (blockIndex 7, indexAfter (n := 10) 7 j) = true

theorem RouteRow007Section0 : ∀ j : Fin (indexSliceWidth 3 (0 : Fin ((3 + 15) / 16))),
    RouteRow007Check (indexFromSlice (0 : Fin ((3 + 15) / 16)) j) := by decide +kernel

theorem RouteRow007OK : ∀ j : Fin 3, RouteRow007Check j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact RouteRow007Section0

theorem RouteRow007Valid (j : Fin 10) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
      (blockIndex 7, j) = true := by
  have hj : j.val - 7 < 3 := @Nat.sub_lt_sub_right j.val 10 7 h j.isLt
  let k : Fin 3 := ⟨j.val - 7, hj⟩
  have he : indexAfter (n := 10) 7 k = j := Fin.ext (by simp only [indexAfter, k]; omega)
  have hk := RouteRow007OK k
  unfold RouteRow007Check at hk
  dsimp only at hk
  rw [he] at hk
  exact hk

end EN.Certificate.ReplayFlagActions.Block198
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block198


open EN.Certificate.ReplayGluingRows.Block198 VerifiedFlagAction

/-- The flag-action routes for row index 008. -/
def RouteRow008 : Array (Route 1) := singleRoutes% "32:;33:"

/-- The route validity condition for a column of row 008. -/
abbrev RouteRow008Check (j : Fin 2) : Prop :=
  let route := (RouteRow008[j.val]?).getD default
  routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
    (blockIndex 8, indexAfter (n := 10) 8 j) = true

theorem RouteRow008Section0 : ∀ j : Fin (indexSliceWidth 2 (0 : Fin ((2 + 15) / 16))),
    RouteRow008Check (indexFromSlice (0 : Fin ((2 + 15) / 16)) j) := by decide +kernel

theorem RouteRow008OK : ∀ j : Fin 2, RouteRow008Check j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact RouteRow008Section0

theorem RouteRow008Valid (j : Fin 10) (h : 8 ≤ j.val) :
    let route := (RouteRow008[j.val - 8]?).getD default
    routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
      (blockIndex 8, j) = true := by
  have hj : j.val - 8 < 2 := @Nat.sub_lt_sub_right j.val 10 8 h j.isLt
  let k : Fin 2 := ⟨j.val - 8, hj⟩
  have he : indexAfter (n := 10) 8 k = j := Fin.ext (by simp only [indexAfter, k]; omega)
  have hk := RouteRow008OK k
  unfold RouteRow008Check at hk
  dsimp only at hk
  rw [he] at hk
  exact hk

/-- The flag-action routes for row index 009. -/
def RouteRow009 : Array (Route 1) := singleRoutes% "32:0"

/-- The route validity condition for a column of row 009. -/
abbrev RouteRow009Check (j : Fin 1) : Prop :=
  let route := (RouteRow009[j.val]?).getD default
  routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
    (blockIndex 9, indexAfter (n := 10) 9 j) = true

theorem RouteRow009Section0 : ∀ j : Fin (indexSliceWidth 1 (0 : Fin ((1 + 15) / 16))),
    RouteRow009Check (indexFromSlice (0 : Fin ((1 + 15) / 16)) j) := by decide +kernel

theorem RouteRow009OK : ∀ j : Fin 1, RouteRow009Check j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact RouteRow009Section0

theorem RouteRow009Valid (j : Fin 10) (h : 9 ≤ j.val) :
    let route := (RouteRow009[j.val - 9]?).getD default
    routeOK actions (routeRepresentative representatives fallbackRepresentative route) route.moves
      (blockIndex 9, j) = true := by
  have hj : j.val - 9 < 1 := @Nat.sub_lt_sub_right j.val 10 9 h j.isLt
  let k : Fin 1 := ⟨j.val - 9, hj⟩
  have he : indexAfter (n := 10) 9 k = j := Fin.ext (by simp only [indexAfter, k]; omega)
  have hk := RouteRow009OK k
  unfold RouteRow009Check at hk
  dsimp only at hk
  rw [he] at hk
  exact hk

end EN.Certificate.ReplayFlagActions.Block198
end
end
end
end

/- EN.Certificate.ReplayFlagActions.Block198.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block198



open EN.Certificate.ReplayGluingRows.Block198 VerifiedFlagAction

/-- The full route arrays indexed by flag-pair row. -/
def routesByRow : Array (Array (Route 1)) := #[RouteRow000, RouteRow001, RouteRow002,
    RouteRow003, RouteRow004, RouteRow005, RouteRow006, RouteRow007, RouteRow008, RouteRow009]

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 10) : Route 1 :=
  ((routesByRow[i.val]?.getD #[])[j.val - i.val]?) |>.getD default

/-- The representative computed by following the selected flag-pair route. -/
def representativeAt (i j : Fin 10) : Representative block root flagsPresent :=
  routeRepresentative representatives fallbackRepresentative (routeAt i j)

/-- The representative validity condition for an upper-triangular cell. -/
abbrev upperRouteOK (i j : Fin 10) : Prop :=
  routeOK actions (representativeAt i j) (routeAt i j).moves (i, j) = true

theorem rowsPart0 (i : Fin (indexSliceWidth 10 (0 : Fin ((10 + 15) / 16))))
    (j : Fin 10) (h : (indexFromSlice (0 : Fin ((10 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (0 : Fin ((10 + 15) / 16)) i) j := by
  fin_cases i
  · exact RouteRow000Valid j h
  · exact RouteRow001Valid j h
  · exact RouteRow002Valid j h
  · exact RouteRow003Valid j h
  · exact RouteRow004Valid j h
  · exact RouteRow005Valid j h
  · exact RouteRow006Valid j h
  · exact RouteRow007Valid j h
  · exact RouteRow008Valid j h
  · exact RouteRow009Valid j h

theorem routesOK : ∀ i j : Fin 10, i ≤ j → upperRouteOK i j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact fun i j h => rowsPart0 i j h

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 10) : List PatternKey := (representativeAt i j).keys

theorem keys_eq (i j : Fin 10) (h : i ≤ j) :
    VerifiedFlagAction.gluing (present := flagsPresent) (i, j) = some (keys i j) :=
  route_sound actions (representativeAt i j) (routeAt i j).moves (i, j) (routesOK i j h)

end EN.Certificate.ReplayFlagActions.Block198
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block198 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block198



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block198.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block198.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
    EN.Certificate.ReplayFlagActions.Block198.keys i j

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block198.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) :=
  EN.Certificate.ReplayFlagActions.Block198.keys_eq i j h


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block198.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block198.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block198.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block198.matrixQ (reflectUpperKeys keys)
    start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block198
end
end
