import re,sys
from pathlib import Path
expected=set(["radialCube_neg","radialCube_factor","cubic_disk_polynomial","radial_disk_inequality","radial_real_lower","unit_re_cube","real_cExpect","third_harmonic_tangent","phase_scalar_gap","centeredPhase_norm","phase_triple","centeredPhase_triple","centered_character_mul","signed_centered_factor","centered_grid_sine","centered_grid_first","centered_grid_third","signed_grid_tv_phase","maximalStrongSidon_phase_gap","phase_gap_cubic_branch","phase_effective_coefficient","phase_eventual_lower_constant"])
s=Path(sys.argv[1]).read_text()
rows=re.findall(r"'Erdos156MomentDeficit\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
if len(rows)!=len(expected) or {k for k,_ in rows}!=expected:
    raise SystemExit("missing or duplicate declaration audit")
for k,axes in rows:
    if not set(filter(None,axes.split(", "))) <= {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit(f"forbidden axiom in {k}: {axes}")
print(f"PASS {len(rows)} new named transitive audits")
