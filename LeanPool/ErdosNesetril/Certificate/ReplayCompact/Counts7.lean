/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part000

public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019







public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010







public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018






public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025






public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032






public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039






public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046






public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053






public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060






public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067







public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075


public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part078



























public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part106























public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part130

/-! Check compact canonical-key counts using verified stabilizers. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts7

/-- The checked catalogue of active masks of this size. -/
def catalogue : ReplayCatalogue 5 :=
  ⟨ReplayGraph.Masks7.masks.toList, ReplayGraph.Masks7.cover, ReplayMin.Minimum7.minimum⟩

/-- The successive parts of the canonical active mask enumeration. -/
def maskParts : List (List (ActiveMask 5)) := [maskPart0, maskPart1, maskPart2, maskPart3,
    maskPart4, maskPart5, maskPart6, maskPart7, maskPart8, maskPart9, maskPart10, maskPart11,
    maskPart12, maskPart13, maskPart14, maskPart15, maskPart16, maskPart17, maskPart18,
    maskPart19, maskPart20, maskPart21, maskPart22, maskPart23, maskPart24, maskPart25,
    maskPart26, maskPart27, maskPart28, maskPart29, maskPart30, maskPart31, maskPart32,
    maskPart33, maskPart34, maskPart35, maskPart36, maskPart37, maskPart38, maskPart39,
    maskPart40, maskPart41, maskPart42, maskPart43, maskPart44, maskPart45, maskPart46,
    maskPart47, maskPart48, maskPart49, maskPart50, maskPart51, maskPart52, maskPart53,
    maskPart54, maskPart55, maskPart56, maskPart57, maskPart58, maskPart59, maskPart60,
    maskPart61, maskPart62, maskPart63, maskPart64, maskPart65, maskPart66, maskPart67,
    maskPart68, maskPart69, maskPart70, maskPart71, maskPart72, maskPart73, maskPart74,
    maskPart75, maskPart76, maskPart77, maskPart78, maskPart79, maskPart80, maskPart81,
    maskPart82, maskPart83, maskPart84, maskPart85, maskPart86, maskPart87, maskPart88,
    maskPart89, maskPart90, maskPart91, maskPart92, maskPart93, maskPart94, maskPart95,
    maskPart96, maskPart97, maskPart98, maskPart99, maskPart100, maskPart101, maskPart102,
    maskPart103, maskPart104, maskPart105, maskPart106, maskPart107, maskPart108, maskPart109,
    maskPart110, maskPart111, maskPart112, maskPart113, maskPart114, maskPart115, maskPart116,
    maskPart117, maskPart118, maskPart119, maskPart120, maskPart121, maskPart122, maskPart123,
    maskPart124, maskPart125, maskPart126, maskPart127, maskPart128, maskPart129, maskPart130]
/-- The mask-order chunks of canonical pattern counts. -/
def countParts : List (List Nat) := [countPart0, countPart1, countPart2, countPart3, countPart4,
    countPart5, countPart6, countPart7, countPart8, countPart9, countPart10, countPart11,
    countPart12, countPart13, countPart14, countPart15, countPart16, countPart17, countPart18,
    countPart19, countPart20, countPart21, countPart22, countPart23, countPart24, countPart25,
    countPart26, countPart27, countPart28, countPart29, countPart30, countPart31, countPart32,
    countPart33, countPart34, countPart35, countPart36, countPart37, countPart38, countPart39,
    countPart40, countPart41, countPart42, countPart43, countPart44, countPart45, countPart46,
    countPart47, countPart48, countPart49, countPart50, countPart51, countPart52, countPart53,
    countPart54, countPart55, countPart56, countPart57, countPart58, countPart59, countPart60,
    countPart61, countPart62, countPart63, countPart64, countPart65, countPart66, countPart67,
    countPart68, countPart69, countPart70, countPart71, countPart72, countPart73, countPart74,
    countPart75, countPart76, countPart77, countPart78, countPart79, countPart80, countPart81,
    countPart82, countPart83, countPart84, countPart85, countPart86, countPart87, countPart88,
    countPart89, countPart90, countPart91, countPart92, countPart93, countPart94, countPart95,
    countPart96, countPart97, countPart98, countPart99, countPart100, countPart101,
    countPart102, countPart103, countPart104, countPart105, countPart106, countPart107,
    countPart108, countPart109, countPart110, countPart111, countPart112, countPart113,
    countPart114, countPart115, countPart116, countPart117, countPart118, countPart119,
    countPart120, countPart121, countPart122, countPart123, countPart124, countPart125,
    countPart126, countPart127, countPart128, countPart129, countPart130]

theorem masksMatch : maskParts.flatten = catalogue.masks := by
  decide +kernel

/-- The canonical pattern catalogue for the replay masks of this size. -/
def keys : List PatternKey := compactCatalogue catalogue.masks

theorem complete (T : LabelledPattern 7) (ht : T.valid) :
    serialize (⟨⟨(5 : Fin 6), T⟩, ht⟩ : Pattern) ∈ keys :=
  mem_compactCatalogue catalogue T ht

theorem countsMatch : catalogue.masks.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countParts.flatten := by
  rw [← masksMatch]
  simp only [maskParts, countParts, List.flatten_cons, List.flatten_nil, List.map_append,
    List.map_nil, partCheck0, partCheck1, partCheck2, partCheck3, partCheck4, partCheck5,
      partCheck6, partCheck7, partCheck8, partCheck9, partCheck10, partCheck11, partCheck12,
      partCheck13, partCheck14, partCheck15, partCheck16, partCheck17, partCheck18, partCheck19,
      partCheck20, partCheck21, partCheck22, partCheck23, partCheck24, partCheck25, partCheck26,
      partCheck27, partCheck28, partCheck29, partCheck30, partCheck31, partCheck32, partCheck33,
      partCheck34, partCheck35, partCheck36, partCheck37, partCheck38, partCheck39, partCheck40,
      partCheck41, partCheck42, partCheck43, partCheck44, partCheck45, partCheck46, partCheck47,
      partCheck48, partCheck49, partCheck50, partCheck51, partCheck52, partCheck53, partCheck54,
      partCheck55, partCheck56, partCheck57, partCheck58, partCheck59, partCheck60, partCheck61,
      partCheck62, partCheck63, partCheck64, partCheck65, partCheck66, partCheck67, partCheck68,
      partCheck69, partCheck70, partCheck71, partCheck72, partCheck73, partCheck74, partCheck75,
      partCheck76, partCheck77, partCheck78, partCheck79, partCheck80, partCheck81, partCheck82,
      partCheck83, partCheck84, partCheck85, partCheck86, partCheck87, partCheck88, partCheck89,
      partCheck90, partCheck91, partCheck92, partCheck93, partCheck94, partCheck95, partCheck96,
      partCheck97, partCheck98, partCheck99, partCheck100, partCheck101, partCheck102,
      partCheck103, partCheck104, partCheck105, partCheck106, partCheck107, partCheck108,
      partCheck109, partCheck110, partCheck111, partCheck112, partCheck113, partCheck114,
      partCheck115, partCheck116, partCheck117, partCheck118, partCheck119, partCheck120,
      partCheck121, partCheck122, partCheck123, partCheck124, partCheck125, partCheck126,
      partCheck127, partCheck128, partCheck129, partCheck130]

theorem count : keys.length = 31964 := by
  rw [keys, length_compactCatalogue, countsMatch]
  decide +kernel

end EN.Certificate.ReplayCompact.Counts7
