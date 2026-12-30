"""Compile one minimal Lean file and judge what the compiler said about it.

The bytes of this module are part of the key of every saved result
(:mod:`lean_pool.exposition.minimal_results`): a change to how a file is
compiled or judged makes the results saved before it unusable. Keep code that
has no part in either out of it.
"""

from __future__ import annotations

import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

COMPILE_TIMEOUT_SECONDS = 600
DETAIL_LINES = 6
DETAIL_CHARACTERS = 500
# Stands for the file's own path in a saved message. The path holds the target's
# position in the run, which moves whenever a project is added.
PATH_PLACEHOLDER = "\0"
# Lean ends with 1 for a file that does not elaborate, but also when an import
# cannot be loaded or memory runs out, which the file's text does not decide.
ENVIRONMENT_ERROR = re.compile(
    r"object file .* does not exist|unknown module prefix|failed to (?:read|open)|"
    r"no such file or directory|out of memory|excessive memory|INTERNAL PANIC",
    re.IGNORECASE,
)


@dataclass(frozen=True)
class Compilation:
    """What compiling one file showed.

    ``reusable`` says that the file's text and its imports alone decided the
    outcome, so that compiling the same file again would only repeat it.
    """

    stage: str  # "pass" | "compile" | "timeout"
    message: str = ""
    reusable: bool = False


def judge(path: Path, returncode: int, output: str) -> Compilation:
    """Pass a file that Lean accepts with nothing but ``sorry`` warnings."""
    real_lines = [
        line
        for line in output.splitlines()
        if line.strip()
        and "declaration uses `sorry`" not in line
        and "declaration uses 'sorry'" not in line
    ]
    if returncode == 0 and not real_lines:
        return Compilation("pass", reusable=True)
    message = "\n".join(real_lines[:DETAIL_LINES])
    reusable = (
        returncode in (0, 1)
        and f"{path}:" in output
        and ENVIRONMENT_ERROR.search(output) is None
    )
    return Compilation(
        "compile",
        message.replace(str(path), PATH_PLACEHOLDER)[:DETAIL_CHARACTERS],
        reusable,
    )


def describe(message: str, path: str) -> str:
    """Restore a saved message for a file that is now at ``path``."""
    return message.replace(PATH_PLACEHOLDER, path)[:DETAIL_CHARACTERS]


def compile_file(lean_command: str, path: Path) -> Compilation:
    """Compile one assembled file with the project's own ``lean``."""
    try:
        result = subprocess.run(
            [lean_command, str(path)],
            capture_output=True,
            text=True,
            timeout=COMPILE_TIMEOUT_SECONDS,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return Compilation("timeout")
    return judge(path, result.returncode, (result.stdout + result.stderr).strip())
