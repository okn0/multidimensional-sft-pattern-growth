"""Rebuild the stated Lean lemmas and run the finite diagnostic programs.

From this directory run:
  python -B verify.py --lean /path/to/lean --output /path/to/new-work-directory
Use Lean 4.32.0, Python 3.11+ and the sibling phase directories listed below.
The operation only creates temporary output in the supplied new directory.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PHASES = HERE.parent

MODULES = (
    ("cycling-grid-verification", "CyclingGrid"),
    ("hierarchical-readout-lean", "HierarchicalReadout PersistentVotes"),
    ("profile-arithmetic-lean", "CumulativeRecords TreeProfile FiniteEnvelope"),
    ("circuit-extension-lean", "CircuitExtension RadixBoard"),
    ("growth-manuscript", "ThresholdTree ExactPlacement AxisDigits SwitchIntervals"),
    ("general-growth-classification", "SparseBoard SparseTrace"),
    ("all-dimensional-gluing", "CyclicDeformation RoutedReports CommonSlope ScaledPlacement CyclicPlacement"),
    ("sparse-language", "OpenBoard LimitSites RepeatingFrame"),
    ("jump-spectrum", "ExpansionStages PositiveTranscripts InterleavedCuts"),
    ("growth-degree-order", "SeparatedScales"),
)
PROGRAMS = (
    ("octal-counterexample", "octal"),
    ("full-branching", "full_branching"),
    ("language-transfer", "language"),
    ("complete-growth-profiles", "profiles"),
    ("general-growth-classification", "sparse"),
    ("all-dimensional-gluing", "cyclic"),
    ("sparse-language", "sparse_language"),
    ("jump-spectrum", "jump"),
    ("growth-degree-order", "scales"),
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, out, env):
    flags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
    p = subprocess.run([str(x) for x in cmd], cwd=out, env=env,
                       stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True, encoding="utf-8",
                       errors="replace", creationflags=flags, check=False)
    if p.returncode:
        print(p.stdout, flush=True)
        raise RuntimeError(f"{Path(cmd[0]).name} exited with {p.returncode}")
    return p.stdout.strip()


def inspect_result(source, value):
    outputs = re.findall(
        r"(?m)^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        value)
    requested = re.findall(r"(?m)^#print axioms\s+([^\s]+)", source)
    if (not requested or len(outputs) != len(requested)
            or "sorryAx" in value or "warning:" in value or "error:" in value):
        raise ValueError(f"Expected {len(requested)} clean axiom checks\n{value}")
    deps = set()
    for name, (_, axioms) in zip(requested, outputs):
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        if not used <= ALLOWED:
            raise ValueError(f"{name} depends on {used - ALLOWED}")
        deps.update(used)
    return len(outputs), deps


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--lean", required=True, type=Path)
    args.add_argument("--output", required=True, type=Path)
    options = args.parse_args()
    lean = options.lean.resolve(strict=True)
    out = options.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    env = {**os.environ, "LEAN_PATH": str(out),
           "PYTHONDONTWRITEBYTECODE": "1", "PYTHONUTF8": "1",
           "TEMP": str(out), "TMP": str(out), "TMPDIR": str(out)}
    env.pop("PYTHONOPTIMIZE", None)
    version = run([lean, "--version"], out, env)
    print(version, flush=True)
    if "4.32.0" not in version:
        raise RuntimeError("The reported checks use Lean 4.32.0.")
    completed = set()
    count = 0
    ax = set()
    for phase, modules in MODULES:
        folder = PHASES/("20261214-"+phase)
        for m in modules.split():
            src = folder/(m+".lean")
            data = src.read_text(encoding="utf-8-sig")
            imports = set(re.findall(r"(?m)^import\s+([^\s]+)", data))
            if not imports <= (completed | {"Std"}) or m in completed:
                raise ValueError(f"Check module order at {m}.")
            value = run([lean, "-j", "4", "-t", "0", "-R", folder,
                         "-o", out/(m+".olean"), src], out, env)
            n, used = inspect_result(data, value)
            ax.update(used)
            count += n
            completed.add(m)
            print(f"Lean {len(completed):2d} {m} ({n})", flush=True)
    print(f"Lean modules {len(completed)}, checks {count}, axioms {sorted(ax)}", flush=True)
    for phase, key in PROGRAMS:
        path = PHASES/("20261214-"+phase)/("check_"+key+".py")
        print(path.name, flush=True)
        print(run([sys.executable, "-I", "-B", "-X", "utf8", path], out, env),
              flush=True)
    print("PASS", len(completed), count, len(PROGRAMS), flush=True)


if __name__ == "__main__":
    main()
