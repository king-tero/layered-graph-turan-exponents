"""Replay the supplementary finite checks using the Python standard library."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CHECKS = ("transition", "layers", "degrees")


def main():
    command = [sys.executable, "-B" if __debug__ else "-BO"]
    for name in CHECKS:
        script = ROOT / "checks" / (name + ".py")
        result = subprocess.run([*command, str(script)], cwd=ROOT, check=True,
                                stdout=subprocess.PIPE, text=True, encoding="utf-8")
        expected = script.with_suffix(".json").read_text(encoding="utf-8")
        if result.stdout != expected:
            raise SystemExit(f"{name} produced a different result from {name}.json")
        print(f"{name} OK")


if __name__ == "__main__":
    main()
