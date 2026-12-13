"""Two rejection tests for the export produced by verify-export.sh."""
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

if len(sys.argv) != 3:
    sys.exit("usage: python3 negative-controls.py nanoda_bin receipt-directory")

checker = Path(sys.argv[1]).resolve(strict=True)
folder = Path(sys.argv[2]).resolve(strict=True)
original = folder / "export34.ndjson"
digest = hashlib.sha256()
with original.open("rb") as records:
    for block in iter(lambda: records.read(1024 * 1024), b""):
        digest.update(block)
if digest.hexdigest() != "f1cfdee51d2e5baeb2a5114c37a46f4a32a7c00d24ec31e00fcd42b74e881554":
    sys.exit("Expected the verified 34-root export")

config = json.loads((folder / "nanoda34.json").read_text())
config.pop("pp_output_path")
config.update(pp_declars=[], export_file_path=str(original))
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def rejected(directory, settings, diagnostic):
    file = directory / "control.json"
    file.write_text(json.dumps(settings))
    run = subprocess.run([checker, file], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         cwd=directory, text=True)
    if not run.returncode or diagnostic not in run.stdout:
        sys.exit("Unexpected checker result\n" + run.stdout)
    print("Rejected as expected:", diagnostic)


def change_proof(destination):
    """Copy the export, changing one theorem value and leaving its type in place."""
    target = "PolygonDissection.Research.TriangleSquare.Simple.normalized"
    donor = "PolygonDissection.Research.RowGraph.Regular.bound"
    names = {0: ""}
    count, replacement = 0, None
    with original.open("rb") as src, destination.open("xb") as dst:
        for line in src:
            if line.startswith(b'{"str":'):
                e = json.loads(line)
                prefix = names.get(e["str"]["pre"])
                if prefix is not None:
                    name = (prefix + "." if prefix else "") + e["str"]["str"]
                    if target.startswith(name) or donor.startswith(name):
                        names[e["in"]] = name
            elif line.startswith(b'{"thm":'):
                e = json.loads(line)
                thm = e["thm"]
                name = names.get(thm["name"])
                if name == donor:
                    replacement = thm["value"]
                if name == target:
                    if replacement is None or thm["value"] == replacement:
                        sys.exit("Expected two different closed proof values")
                    count += 1
                    thm["value"] = replacement
                    line = (json.dumps(e, separators=(",", ":")) + "\n").encode()
            dst.write(line)
    if count != 1:
        sys.exit("Expected to replace exactly one proof")


with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    rejected(work, dict(config, permitted_axioms=["propext", "Quot.sound"]),
             'unpermitted axiom "Classical.choice"')
    bad = work / "invalid.ndjson"
    change_proof(bad)
    rejected(work, dict(config, export_file_path=str(bad)), "self.def_eq(u, v)")
