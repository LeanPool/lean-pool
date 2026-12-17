/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Inputs

/-! # Choosing a shape interval by order and height -/

public section

namespace Lieb.Tableau.Machine

/-- Chooses the small or medium tableau input by order and height. -/
@[expose] def select (n h : ℕ) : ℕ :=
  if n ≤ 144 then
    0
  else
  if n ≤ 145 then
    1
  else
  if n ≤ 146 then
    2
  else
  if n ≤ 147 then
    3
  else
  if n ≤ 151 then
    4
  else
  if n ≤ 155 then
    5
  else
  if n ≤ 163 then
    6
  else
  if n ≤ 171 then
    if h = 12 then 7 else
    8
  else
  if n ≤ 179 then
    if h = 12 then 9 else
    10
  else
  if n ≤ 187 then
    if h = 12 then 11 else
    12
  else
  if n ≤ 195 then
    if h = 12 then 13 else
    14
  else
  if n ≤ 203 then
    if h = 12 then 15 else
    if h = 13 then 16 else
    17
  else
  if n ≤ 211 then
    if h = 12 then 18 else
    if h = 13 then 19 else
    20
  else
  if n ≤ 219 then
    if h = 12 then 21 else
    if h = 13 then 22 else
    23
  else
  if n ≤ 229 then
    if 2500*h*h ≤ 1681*n then 24 else
    if 2500*h*h ≤ 1849*n then 25 else
    if 100*h*h ≤ 81*n then 26 else
    if 2500*h*h ≤ 2209*n then 27 else
    if 2500*h*h ≤ 2401*n then 28 else
    29
  else
  if n ≤ 242 then
    if 2500*h*h ≤ 1521*n then 30 else
    if 2500*h*h ≤ 1681*n then 31 else
    if 2500*h*h ≤ 1849*n then 32 else
    if 100*h*h ≤ 81*n then 33 else
    if 2500*h*h ≤ 2209*n then 34 else
    if 2500*h*h ≤ 2401*n then 35 else
    36
  else
  if n ≤ 255 then
    if 2500*h*h ≤ 1681*n then 37 else
    if 2500*h*h ≤ 1849*n then 38 else
    if 100*h*h ≤ 81*n then 39 else
    if 2500*h*h ≤ 2209*n then 40 else
    41
  else
  if n ≤ 271 then
    if 2500*h*h ≤ 1681*n then 42 else
    if 2500*h*h ≤ 1849*n then 43 else
    if 100*h*h ≤ 81*n then 44 else
    if 2500*h*h ≤ 2209*n then 45 else
    if 2500*h*h ≤ 2401*n then 46 else
    47
  else
  if n ≤ 288 then
    if 2500*h*h ≤ 1521*n then 48 else
    if 2500*h*h ≤ 1681*n then 49 else
    if 2500*h*h ≤ 1849*n then 50 else
    if 100*h*h ≤ 81*n then 51 else
    if 2500*h*h ≤ 2209*n then 52 else
    53
  else
  if n ≤ 323 then
    if 2500*h*h ≤ 1521*n then 54 else
    if 2500*h*h ≤ 1681*n then 55 else
    if 2500*h*h ≤ 1849*n then 56 else
    if 100*h*h ≤ 81*n then 57 else
    if 2500*h*h ≤ 2209*n then 58 else
    if 2500*h*h ≤ 2401*n then 59 else
    60
  else
  if n ≤ 360 then
    if 2500*h*h ≤ 1369*n then 61 else
    if 2500*h*h ≤ 1521*n then 62 else
    if 2500*h*h ≤ 1681*n then 63 else
    if 2500*h*h ≤ 1849*n then 64 else
    if 100*h*h ≤ 81*n then 65 else
    if 2500*h*h ≤ 2209*n then 66 else
    if 2500*h*h ≤ 2401*n then 67 else
    68
  else
  if n ≤ 400 then
    if 2500*h*h ≤ 1369*n then 69 else
    if 2500*h*h ≤ 1521*n then 70 else
    if 2500*h*h ≤ 1681*n then 71 else
    if 2500*h*h ≤ 1849*n then 72 else
    if 100*h*h ≤ 81*n then 73 else
    if 2500*h*h ≤ 2209*n then 74 else
    if 2500*h*h ≤ 2401*n then 75 else
    76
  else
  if n ≤ 440 then
    if 2500*h*h ≤ 1369*n then 77 else
    if 2500*h*h ≤ 1521*n then 78 else
    if 2500*h*h ≤ 1681*n then 79 else
    if 2500*h*h ≤ 1849*n then 80 else
    if 100*h*h ≤ 81*n then 81 else
    if 2500*h*h ≤ 2209*n then 82 else
    if 2500*h*h ≤ 2401*n then 83 else
    84
  else
  if n ≤ 484 then
    if 2500*h*h ≤ 1369*n then 85 else
    if 2500*h*h ≤ 1521*n then 86 else
    if 2500*h*h ≤ 1681*n then 87 else
    if 2500*h*h ≤ 1849*n then 88 else
    if 100*h*h ≤ 81*n then 89 else
    if 2500*h*h ≤ 2209*n then 90 else
    if 2500*h*h ≤ 2401*n then 91 else
    92
  else
    if 2500*h*h ≤ 1369*n then 93 else
    if 2500*h*h ≤ 1521*n then 94 else
    if 2500*h*h ≤ 1681*n then 95 else
    if 2500*h*h ≤ 1849*n then 96 else
    if 100*h*h ≤ 81*n then 97 else
    if 2500*h*h ≤ 2209*n then 98 else
    if 2500*h*h ≤ 2401*n then 99 else
    100

/-- Looks up the rational bounds for the selected finite tableau input. -/
@[expose] def data (i : ℕ) : Data :=
  if i ≤ 49 then
    if i ≤ 24 then
      if i ≤ 11 then
        if i ≤ 5 then
          if i ≤ 2 then
            if i = 0 then input0 else if i = 1 then input1 else input2
          else
            if i = 3 then input3 else if i = 4 then input4 else input5
        else
          if i ≤ 8 then
            if i = 6 then input6 else if i = 7 then input7 else input8
          else
            if i = 9 then input9 else if i = 10 then input10 else input11
      else
        if i ≤ 17 then
          if i ≤ 14 then
            if i = 12 then input12 else if i = 13 then input13 else input14
          else
            if i = 15 then input15 else if i = 16 then input16 else input17
        else
          if i ≤ 20 then
            if i = 18 then input18 else if i = 19 then input19 else input20
          else
            if i = 21 then input21 else if i = 22 then input22 else if i =
              23 then input23 else input24
    else
      if i ≤ 36 then
        if i ≤ 30 then
          if i ≤ 27 then
            if i = 25 then input25 else if i = 26 then input26 else input27
          else
            if i = 28 then input28 else if i = 29 then input29 else input30
        else
          if i ≤ 33 then
            if i = 31 then input31 else if i = 32 then input32 else input33
          else
            if i = 34 then input34 else if i = 35 then input35 else input36
      else
        if i ≤ 42 then
          if i ≤ 39 then
            if i = 37 then input37 else if i = 38 then input38 else input39
          else
            if i = 40 then input40 else if i = 41 then input41 else input42
        else
          if i ≤ 45 then
            if i = 43 then input43 else if i = 44 then input44 else input45
          else
            if i = 46 then input46 else if i = 47 then input47 else if i =
              48 then input48 else input49
  else
    if i ≤ 74 then
      if i ≤ 61 then
        if i ≤ 55 then
          if i ≤ 52 then
            if i = 50 then input50 else if i = 51 then input51 else input52
          else
            if i = 53 then input53 else if i = 54 then input54 else input55
        else
          if i ≤ 58 then
            if i = 56 then input56 else if i = 57 then input57 else input58
          else
            if i = 59 then input59 else if i = 60 then input60 else input61
      else
        if i ≤ 67 then
          if i ≤ 64 then
            if i = 62 then input62 else if i = 63 then input63 else input64
          else
            if i = 65 then input65 else if i = 66 then input66 else input67
        else
          if i ≤ 70 then
            if i = 68 then input68 else if i = 69 then input69 else input70
          else
            if i = 71 then input71 else if i = 72 then input72 else if i =
              73 then input73 else input74
    else
      if i ≤ 87 then
        if i ≤ 80 then
          if i ≤ 77 then
            if i = 75 then input75 else if i = 76 then input76 else input77
          else
            if i = 78 then input78 else if i = 79 then input79 else input80
        else
          if i ≤ 83 then
            if i = 81 then input81 else if i = 82 then input82 else input83
          else
            if i = 84 then input84 else if i = 85 then input85 else if i =
              86 then input86 else input87
      else
        if i ≤ 93 then
          if i ≤ 90 then
            if i = 88 then input88 else if i = 89 then input89 else input90
          else
            if i = 91 then input91 else if i = 92 then input92 else input93
        else
          if i ≤ 96 then
            if i = 94 then input94 else if i = 95 then input95 else input96
          else
            if i = 97 then input97 else if i = 98 then input98 else if i =
              99 then input99 else input100

end Lieb.Tableau.Machine
