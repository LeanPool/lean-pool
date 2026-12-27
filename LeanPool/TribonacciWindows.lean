/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.FirstCounts
public import LeanPool.TribonacciWindows.Shift33
public import LeanPool.TribonacciWindows.Shift34
public import LeanPool.TribonacciWindows.Shift43
public import LeanPool.TribonacciWindows.Shift44
public import LeanPool.TribonacciWindows.Shift45
public import LeanPool.TribonacciWindows.Shift80
public import LeanPool.TribonacciWindows.Shift81
public import LeanPool.TribonacciWindows.Shift82

/-!
# Window certificates for 41 shifts of the Tribonacci word

Source: url:https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/5bd53a7a0236dd1152188a89e456fd9d1bf91b8f
Authors: Ranbaixin
Status: verified
Main declarations: `Tribonacci.numeral_weights`, `Tribonacci.exact_first_33`,
  `Tribonacci.strict_drop`, `Tribonacci.Shift33.exact_count`, `Tribonacci.Shift34.exact_count`,
  `Tribonacci.Shift43.exact_count`, `Tribonacci.Shift45.exact_count`,
  `Tribonacci.Shift80.exact_count`, `Tribonacci.Shift82.exact_count`,
  `Tribonacci.Shift44.exact_count`, `Tribonacci.Shift81.exact_count`
Tags: automata, automatic-sequences, tribonacci, state-complexity
MSC: 68Q45, 68R15
-/

/-
Every shift uses the same theorem for substitution windows and the same lower bound
from reachable states and separating suffixes. The 41 generated certificates supply
the finite data. Their source references are given in the card and formalization metadata.
At the place values 44 and 81 the live counts are 44 and 65. The three counts
starting at shift 43 are 55, 44, 55. Those starting at 80 are 78, 65, 60.
The counts can also be evaluated from Zixuan He’s general quotient theorem.

To regenerate the 41 data files with Python 3.10 or later, use generate.py from
Ranbaixin/tribonacci-shift-complexity at commit
1c81874731edf902a26eaaace619e2756c6a7608. The formalization metadata links to the script.
Set tool to the script path. From the Lean Pool root use
`python3 "$tool" --mode 41 --check LeanPool/TribonacciWindows` to verify the files or
`python3 "$tool" --mode 41 --output replay41` to write a fresh directory.
Lean checks the certificates without running the generator.
-/

/-
MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
