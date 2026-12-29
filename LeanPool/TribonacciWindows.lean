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
public import LeanPool.TribonacciWindows.TotalShift
public import LeanPool.TribonacciWindows.Weight149
public import LeanPool.TribonacciWindows.Weight274
public import LeanPool.TribonacciWindows.Weight504
public import LeanPool.TribonacciWindows.Weight927

/-!
# Window certificates for 45 shifts of the Tribonacci word

Source: url:https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/5bd53a7a0236dd1152188a89e456fd9d1bf91b8f
Authors: Ranbaixin
Status: verified
Main declarations: `Tribonacci.numeral_weights`, `Tribonacci.exact_first_33`,
  `Tribonacci.strict_drop`, `Tribonacci.Shift33.exact_count`, `Tribonacci.Shift34.exact_count`,
  `Tribonacci.Shift43.exact_count`, `Tribonacci.Shift45.exact_count`,
  `Tribonacci.Shift80.exact_count`, `Tribonacci.Shift82.exact_count`,
  `Tribonacci.Shift44.exact_count`, `Tribonacci.Shift81.exact_count`,
  `Tribonacci.Shift149.exact_count`, `Tribonacci.Shift274.exact_count`,
  `Tribonacci.Shift504.exact_count`, `Tribonacci.Shift927.exact_count`, `Tribonacci.Exact.complete`,
  `Tribonacci.six_total`
Tags: automata, automatic-sequences, tribonacci, state-complexity
MSC: 68Q45, 68R15
-/

/-
Every shift uses the same theorem for substitution windows and the same lower bound
from reachable states and separating suffixes. The 45 generated certificates supply
the finite data. Their source references are given in the card and formalization metadata.
At the place values 44 and 81 the live counts are 44 and 65. The three counts
starting at shift 43 are 55, 44, 55. Those starting at 80 are 78, 65, 60.
The next four place values 149, 274, 504 and 927 require 90, 106, 150 and 200 live states.
The counts can also be evaluated from Zixuan He’s general quotient theorem.

When illegal inputs must produce a fourth output, add one state to the live minimum.
The forward construction adds a rejecting sink. For the converse, keep every state
whose output is a letter. A rejected prefix has no extension with a letter output,
so this restriction gives a correct partial machine. It omits at least the state
reached by 111. No reachability assumption is needed. TotalShift proves this for
any shift with a certified live minimum and applies it to six of the same shifts.
See Section 2 of Zixuan He's WRS-P006010-v1 for the counting convention.

To regenerate the original 41 data files with Python 3.10 or later, use generate.py from
Ranbaixin/tribonacci-shift-complexity at commit
1c81874731edf902a26eaaace619e2756c6a7608. The formalization metadata links to the script.
Set tool to the script path. From the Lean Pool root use
`python3 "$tool" --mode 41 --check LeanPool/TribonacciWindows` to verify the files or
`python3 "$tool" --mode 41 --output replay41` to write a fresh directory.
To regenerate the four larger certificates use generate_weights.py and generate.py
from the same repository at c6775483e5bb3b098081a65359f508db0311cdec.
In a fresh directory containing those two files, create the Instances directory and run
python3 generate_weights.py 149 274 504 927. Set SRC to that directory.
From the Lean Pool root the following check compares the generated declarations.
It skips imports, the original resource overrides and the added single-line documentation.
Factor nodes report their word lengths. Table nodes show inclusive row ranges.
The 927 factor definitions occupy a separate module in this port.

python3 -I - "$SRC" <<'PY'
from pathlib import Path
import re, sys
source, port = Path(sys.argv[1]), Path("LeanPool/TribonacciWindows")
def body(file):
    text = file.read_text().split("open Letter\n", 1)[1]
    text = text.rsplit("end Tribonacci.Shift", 1)[0]
    text = re.sub(r"^set_option (maxRecDepth 32768|maxHeartbeats 8000000)$", "", text, flags=re.M)
    return re.sub(r"^/-- [^/\n]*? -/ ?", "", text, flags=re.M).split()
total = 0
for k in (149, 274, 504, 927):
    for original in sorted((source / "Extra").glob(f"Weight{k}*.lean")):
        prefix = body(port / "Weight927Factors.lean") if original.stem == "Weight927Data" else []
        assert body(original) == prefix + body(port / original.name), original
        total += 1
    assert body(source / f"Instances/Shift{k}.lean") == body(port / f"Weight{k}.lean")
    total += 1
assert total == 57
print("Verified all 57 generated declaration sequences.")
PY

The Lean proofs do not run either generator. WindowRows combines intervals of checked
rows. Each row group certifies at most 96 windows or live states by kernel reduction.
The finite data are shared through balanced table lookups and repeated word factors.
The machine and the lower bound still use the same specification and checker.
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
