/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Enumerate

/-! # Counts -/

@[expose] public section

namespace Sun273568.Projective
open Mark OddGrid



theorem size3true : (options 3 true).length = 6 := by decide +kernel
theorem size5true : (options 5 true).length = 15 := by decide +kernel
theorem size3false : (options 3 false).length = 11 := by decide +kernel
theorem size5false : (options 5 false).length = 22 := by decide +kernel
theorem size17true : (options 17 true).length = 153 := by decide +kernel
theorem size19true : (options 19 true).length = 190 := by decide +kernel
theorem size23true : (options 23 true).length = 276 := by decide +kernel
theorem size29true : (options 29 true).length = 435 := by decide +kernel

/-- The counts data for the counts construction. -/
def counts := allFamilies.map fun F => (vectors (spec F)).length

theorem sizes : counts = [13770, 7034940, 10219176, 16106310, 17100, 12690480, 20001300, 24840,
  29054520, 39150] := by
  simp only [counts,allFamilies,List.map_cons,List.map_nil,length_vectors]
  have h0 : spec set0 = [(3,true),(5,true),(17,true)] := rfl
  have h1 : spec set1 = [(17,true),(3,false),(5,false),(19,true)] := rfl
  have h2 : spec set2 = [(17,true),(3,false),(5,false),(23,true)] := rfl
  have h3 : spec set3 = [(17,true),(3,false),(5,false),(29,true)] := rfl
  have h4 : spec set4 = [(3,true),(5,true),(19,true)] := rfl
  have h5 : spec set5 = [(19,true),(3,false),(5,false),(23,true)] := rfl
  have h6 : spec set6 = [(19,true),(3,false),(5,false),(29,true)] := rfl
  have h7 : spec set7 = [(3,true),(5,true),(23,true)] := rfl
  have h8 : spec set8 = [(23,true),(3,false),(5,false),(29,true)] := rfl
  have h9 : spec set9 = [(3,true),(5,true),(29,true)] := rfl
  simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,List.map_cons,List.map_nil,
    List.prod_cons, List.prod_nil, size3true, size5true, size3false, size5false, size17true,
      size19true, size23true, size29true]
  rfl

theorem total : counts.sum = 95201586 := by rw [sizes]; rfl

end Sun273568.Projective
