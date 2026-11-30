/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.FiniteReplay
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row000
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row001
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row002
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row003
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row004
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row005
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row006
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row007
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row008
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row009
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row010
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row011
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row012
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row013
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row014
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row015
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row016
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row017
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row018
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row019
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row020
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row021
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row022
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row023
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row024
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row025
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row026
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row027
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row028
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row029
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row030
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row031
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row032
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row033
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row034
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row035
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row036
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row037
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row038
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row039
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row040
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row041
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row042
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row043
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row044
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row045
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row046
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row047
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row048
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row049
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row050
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row051
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row052
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row053
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row054
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row055
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row056
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row057
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row058
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row059
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row060
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row061
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row062
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row063
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row064
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row065
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row066
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row067
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row068
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row069
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row070
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row071
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row072
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row073
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row074
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row075
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row076
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row077
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row078
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row079
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row080
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row081
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row082
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row083
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row084
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row085
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row086
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row087
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row088
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row089
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row090
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row091
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row092
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row093
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row094
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row095
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row096
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row097
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row098
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row099
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row100
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row101
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row102
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row103
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row104
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row105
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row106
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row107
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row108
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row109
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row110
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row111
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row112
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row113
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row114
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row115
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row116
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row117
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row118
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row119
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row120
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row121
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row122
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row123
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row124
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row125
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row126
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row127
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row128
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row129
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row130
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row131
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row132
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row133
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row134
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row135
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row136
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row137
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row138
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row139
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row140
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row141
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row142
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row143
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row144
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row145
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row146
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row147
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row148
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row149
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row150
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row151
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row152
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row153
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row154
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row155
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row156
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row157
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row158
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row159
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row160
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row161
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row162
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row163
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row164
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row165
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row166
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row167
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row168
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row169
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row170
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row171
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row172
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row173
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row174
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row175
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row176
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row177
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row178
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row179
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row180
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row181
public import LeanPool.Hilbert16.Proof.Certificate.Replay.Brackets.Row182

/-!
# Signs of the template on the fixed brackets

The independently checked data are the two endpoint signs and the derivative
sign over the entire outward hull. The same sign witnesses the derivative and
right endpoint, and its negative witnesses the left endpoint.
-/

public section

namespace Hilbert16.Certificate
open TemplateProgram

private theorem checked_signs_000 : CheckedSpan Replay.BracketSigns 0 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket000
  · exact Replay.bracket001
  · exact Replay.bracket002
  · exact Replay.bracket003
  · exact Replay.bracket004
  · exact Replay.bracket005
  · exact Replay.bracket006
  · exact Replay.bracket007

private theorem checked_signs_008 : CheckedSpan Replay.BracketSigns 8 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket008
  · exact Replay.bracket009
  · exact Replay.bracket010
  · exact Replay.bracket011
  · exact Replay.bracket012
  · exact Replay.bracket013
  · exact Replay.bracket014
  · exact Replay.bracket015

private theorem checked_signs_016 : CheckedSpan Replay.BracketSigns 16 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket016
  · exact Replay.bracket017
  · exact Replay.bracket018
  · exact Replay.bracket019
  · exact Replay.bracket020
  · exact Replay.bracket021
  · exact Replay.bracket022
  · exact Replay.bracket023

private theorem checked_signs_024 : CheckedSpan Replay.BracketSigns 24 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket024
  · exact Replay.bracket025
  · exact Replay.bracket026
  · exact Replay.bracket027
  · exact Replay.bracket028
  · exact Replay.bracket029
  · exact Replay.bracket030
  · exact Replay.bracket031

private theorem checked_signs_032 : CheckedSpan Replay.BracketSigns 32 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket032
  · exact Replay.bracket033
  · exact Replay.bracket034
  · exact Replay.bracket035
  · exact Replay.bracket036
  · exact Replay.bracket037
  · exact Replay.bracket038
  · exact Replay.bracket039

private theorem checked_signs_040 : CheckedSpan Replay.BracketSigns 40 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket040
  · exact Replay.bracket041
  · exact Replay.bracket042
  · exact Replay.bracket043
  · exact Replay.bracket044
  · exact Replay.bracket045
  · exact Replay.bracket046
  · exact Replay.bracket047

private theorem checked_signs_048 : CheckedSpan Replay.BracketSigns 48 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket048
  · exact Replay.bracket049
  · exact Replay.bracket050
  · exact Replay.bracket051
  · exact Replay.bracket052
  · exact Replay.bracket053
  · exact Replay.bracket054
  · exact Replay.bracket055

private theorem checked_signs_056 : CheckedSpan Replay.BracketSigns 56 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket056
  · exact Replay.bracket057
  · exact Replay.bracket058
  · exact Replay.bracket059
  · exact Replay.bracket060
  · exact Replay.bracket061
  · exact Replay.bracket062
  · exact Replay.bracket063

private theorem checked_signs_064 : CheckedSpan Replay.BracketSigns 64 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket064
  · exact Replay.bracket065
  · exact Replay.bracket066
  · exact Replay.bracket067
  · exact Replay.bracket068
  · exact Replay.bracket069
  · exact Replay.bracket070
  · exact Replay.bracket071

private theorem checked_signs_072 : CheckedSpan Replay.BracketSigns 72 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket072
  · exact Replay.bracket073
  · exact Replay.bracket074
  · exact Replay.bracket075
  · exact Replay.bracket076
  · exact Replay.bracket077
  · exact Replay.bracket078
  · exact Replay.bracket079

private theorem checked_signs_080 : CheckedSpan Replay.BracketSigns 80 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket080
  · exact Replay.bracket081
  · exact Replay.bracket082
  · exact Replay.bracket083
  · exact Replay.bracket084
  · exact Replay.bracket085
  · exact Replay.bracket086
  · exact Replay.bracket087

private theorem checked_signs_088 : CheckedSpan Replay.BracketSigns 88 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket088
  · exact Replay.bracket089
  · exact Replay.bracket090
  · exact Replay.bracket091
  · exact Replay.bracket092
  · exact Replay.bracket093
  · exact Replay.bracket094
  · exact Replay.bracket095

private theorem checked_signs_096 : CheckedSpan Replay.BracketSigns 96 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket096
  · exact Replay.bracket097
  · exact Replay.bracket098
  · exact Replay.bracket099
  · exact Replay.bracket100
  · exact Replay.bracket101
  · exact Replay.bracket102
  · exact Replay.bracket103

private theorem checked_signs_104 : CheckedSpan Replay.BracketSigns 104 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket104
  · exact Replay.bracket105
  · exact Replay.bracket106
  · exact Replay.bracket107
  · exact Replay.bracket108
  · exact Replay.bracket109
  · exact Replay.bracket110
  · exact Replay.bracket111

private theorem checked_signs_112 : CheckedSpan Replay.BracketSigns 112 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket112
  · exact Replay.bracket113
  · exact Replay.bracket114
  · exact Replay.bracket115
  · exact Replay.bracket116
  · exact Replay.bracket117
  · exact Replay.bracket118
  · exact Replay.bracket119

private theorem checked_signs_120 : CheckedSpan Replay.BracketSigns 120 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket120
  · exact Replay.bracket121
  · exact Replay.bracket122
  · exact Replay.bracket123
  · exact Replay.bracket124
  · exact Replay.bracket125
  · exact Replay.bracket126
  · exact Replay.bracket127

private theorem checked_signs_128 : CheckedSpan Replay.BracketSigns 128 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket128
  · exact Replay.bracket129
  · exact Replay.bracket130
  · exact Replay.bracket131
  · exact Replay.bracket132
  · exact Replay.bracket133
  · exact Replay.bracket134
  · exact Replay.bracket135

private theorem checked_signs_136 : CheckedSpan Replay.BracketSigns 136 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket136
  · exact Replay.bracket137
  · exact Replay.bracket138
  · exact Replay.bracket139
  · exact Replay.bracket140
  · exact Replay.bracket141
  · exact Replay.bracket142
  · exact Replay.bracket143

private theorem checked_signs_144 : CheckedSpan Replay.BracketSigns 144 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket144
  · exact Replay.bracket145
  · exact Replay.bracket146
  · exact Replay.bracket147
  · exact Replay.bracket148
  · exact Replay.bracket149
  · exact Replay.bracket150
  · exact Replay.bracket151

private theorem checked_signs_152 : CheckedSpan Replay.BracketSigns 152 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket152
  · exact Replay.bracket153
  · exact Replay.bracket154
  · exact Replay.bracket155
  · exact Replay.bracket156
  · exact Replay.bracket157
  · exact Replay.bracket158
  · exact Replay.bracket159

private theorem checked_signs_160 : CheckedSpan Replay.BracketSigns 160 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket160
  · exact Replay.bracket161
  · exact Replay.bracket162
  · exact Replay.bracket163
  · exact Replay.bracket164
  · exact Replay.bracket165
  · exact Replay.bracket166
  · exact Replay.bracket167

private theorem checked_signs_168 : CheckedSpan Replay.BracketSigns 168 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket168
  · exact Replay.bracket169
  · exact Replay.bracket170
  · exact Replay.bracket171
  · exact Replay.bracket172
  · exact Replay.bracket173
  · exact Replay.bracket174
  · exact Replay.bracket175

private theorem checked_signs_176 : CheckedSpan Replay.BracketSigns 176 7 := by
  unfold CheckedSpan
  intro index
  fin_cases index
  · exact Replay.bracket176
  · exact Replay.bracket177
  · exact Replay.bracket178
  · exact Replay.bracket179
  · exact Replay.bracket180
  · exact Replay.bracket181
  · exact Replay.bracket182

private theorem checked_signs : ∀ index, Replay.BracketSigns index := by
  exact CheckedSpan.complete (checked_signs_000
    |>.append checked_signs_008
    |>.append checked_signs_016
    |>.append checked_signs_024
    |>.append checked_signs_032
    |>.append checked_signs_040
    |>.append checked_signs_048
    |>.append checked_signs_056
    |>.append checked_signs_064
    |>.append checked_signs_072
    |>.append checked_signs_080
    |>.append checked_signs_088
    |>.append checked_signs_096
    |>.append checked_signs_104
    |>.append checked_signs_112
    |>.append checked_signs_120
    |>.append checked_signs_128
    |>.append checked_signs_136
    |>.append checked_signs_144
    |>.append checked_signs_152
    |>.append checked_signs_160
    |>.append checked_signs_168
    |>.append checked_signs_176)

/-- The exact value and derivative signs are compatible on every bracket. -/
theorem bracket_signs_acceptance :
    ∀ k : Fin 183, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      IntervalProgram.strictSign (witnessH (leftInterval k) false) = some (-s) ∧
      IntervalProgram.strictSign (witnessH (rightInterval k) false) = some s ∧
      IntervalProgram.strictSign
        (witnessH ((leftInterval k).1, (rightInterval k).2) true) = some s :=
  checked_signs

end Hilbert16.Certificate
