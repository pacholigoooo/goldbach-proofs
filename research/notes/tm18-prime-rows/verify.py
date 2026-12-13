"""Replay the nine proof files. Run from the pinned Lean project with 'lake env'."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
PIN = "9ddc78d8aa5c1731544c98ea38adc471d1617391"
URL = ("https://raw.githubusercontent.com/Marscarponetomako/goldbach-proofs/"
       + PIN + "/research/notes/goldbach-tm18/Controllers.lean")
SOURCE = "adbfa3fcc7ab85947ae534fe581f1a502e4e05f02bcdc28db02049b2084c8a07"
LITE = "c8e991ad78f9e22ccc2b9b293974a45ba696cf24fb2872ca101238bbeafb3f59"
HEADER = b"""import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
"""
FIRST = ("PrimeRows", "PrimeRowsWheel", "LiftSixStandalone", "LiftSixCut")
SECOND = ("ControllersLite", "AfterRestore", "PatchModel", "PatchTests",
          "PatchInputs", "PatchBook")


def prepare(data):
    data = data.replace(b"\r\n", b"\n")
    if hashlib.sha256(data).hexdigest() != SOURCE:
        raise ValueError("Unexpected source for Controllers.lean")
    result = data.replace(b"import Mathlib", HEADER, 1)
    if hashlib.sha256(result).hexdigest() != LITE:
        raise ValueError("Header change did not reproduce ControllersLite.lean")
    return result


def run(args):
    external = None
    if args.controllers:
        external = prepare(args.controllers.read_bytes())
    if args.fetch:
        with urllib.request.urlopen(URL, timeout=60) as response:
            external = prepare(response.read())
    stages = FIRST + (SECOND if external is not None else ())
    version = subprocess.check_output(["lean", "--version"], encoding="utf-8")
    if "version 4.36.0," not in version:
        raise RuntimeError("Expected Lean 4.36.0, found " + version)
    print(version.strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="tm18-check-") as temp:
        root = Path(temp).resolve()
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(root), env.get("LEAN_PATH")]))
        for name in stages:
            src = root / (name + ".lean")
            data = (external if name == "ControllersLite" else
                    (HERE / src.name).read_bytes().replace(b"\r\n", b"\n"))
            src.write_bytes(data)
            print(name, hashlib.sha256(data).hexdigest(), flush=True)
            cmd = ["lean", "-j1", "--tstack=32768", "-DElab.async=false",
                   "-DwarningAsError=true", "--root=" + str(root)]
            if name != "ControllersLite":
                cmd.append("-DautoImplicit=false")
            subprocess.run(cmd + ["-o", str(src.with_suffix(".olean")), str(src)],
                           env=env, check=True)
    print("Checked", len(stages), "modules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--controllers", type=Path, help="use the pinned upstream file")
    group.add_argument("--fetch", action="store_true", help="download the pinned file")
    run(parser.parse_args())
