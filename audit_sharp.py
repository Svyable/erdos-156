import re, sys
from pathlib import Path
expected = {"radial_disk_sharp_large", "radial_disk_sharp_large_eq",
  "cubic_disk_polynomial_eq_iff", "third_harmonic_tangent_sharp",
  "phase_scalar_gap_sharp", "signed_grid_tv_sharp",
  "maximalStrongSidon_sharp_gap", "sharp_gap_cubic_branch",
  "sharp_effective_coefficient", "sharp_eventual_lower_constant"}
s = Path(sys.argv[1]).read_text()
rows = re.findall(r"'Erdos156MomentDeficit\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", s)
if len(rows) != len(expected) or {k for k, _ in rows} != expected:
    raise SystemExit("missing or duplicate declaration audit")
for k, axes in rows:
    if not set(filter(None, axes.split(", "))) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"forbidden axiom in {k}: {axes}")
print(f"PASS {len(rows)} sharp transitive audits")
