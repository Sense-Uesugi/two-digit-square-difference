"""Rebuild the note and independently recheck the theorems in Audit.lean."""

from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent
EXPORT = Path(".lake/digit-squares.ndjson")


def lake(*args, **options):
    print("+ lake", *args, flush=True)
    subprocess.run(["lake", *args], cwd=ROOT, check=True, **options)


def main():
    audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (DigitSquares\.[\w.]+)$", audit, re.M)
    statements = re.findall(r"^#check (DigitSquares\.[\w.]+)$", audit, re.M)
    if not names or names != statements or len(set(names)) != len(names):
        raise ValueError("Mismatched theorem lists in Audit.lean")

    lake("build")
    lake("env", "lean", "-DwarningAsError=true", "Audit.lean")
    lake("env", "leanchecker", "-v", "DigitSquares")

    # Export the selected theorems with their complete dependency closure.
    # Binary output avoids shell-specific text encodings on Windows.
    with (ROOT / EXPORT).open("wb") as stream:
        lake("env", "leanexport", "DigitSquares", "--", *names, stdout=stream)
    lake("env", "leanchecker", "--from-export", EXPORT.as_posix())
    lake("env", "nanoda_bin", "nanoda.json")
    print(f"All {len(names)} public statements passed both kernel checks.")


if __name__ == "__main__":
    main()
