"""Recheck the self-contained proof certificates. No third-party packages."""
from pathlib import Path
import subprocess
import sys
from time import perf_counter


def check():
    if not __debug__:
        raise SystemExit("Do not disable assertions")
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later")
    if sys.argv[1:] not in ([], ["--cross-check"], ["--both"], ["--stability"], ["--review"], ["--audit"], ["--all"]):
        raise SystemExit("Usage: python -B run_all.py [--cross-check | --both | --stability | --review | --audit | --all]")
    core=("verify_analytic.py","verify_finite.py","verify_model.py","verify_rigidity.py")
    other=("crosscheck_geometry.py","crosscheck_radial.py",
           "crosscheck_finite.py","crosscheck_rigidity.py")
    extra=("verify_margin.py","verify_stability.py")
    review=("review_angles.py","review_phase.py","review_fourier.py",
            "review_groups.py","review_model.py","review_deformation.py")
    audit=("audit_geometry.py","audit_switch.py","audit_bridge.py",
           "audit_lifts.py","audit_unreduced.py","audit_compare.py",
           "audit_dyadic.py","audit_exterior.py","audit_rings.py",
           "audit_intrusion.py")
    names = {None:core, "--cross-check":other, "--stability":extra,
             "--review":review,"--both":core+other+extra,
             "--audit":audit,"--all":core+other+extra+review+audit}.get(
        sys.argv[1] if len(sys.argv)>1 else None)
    print("Python", sys.version.split()[0], "suites", len(names), flush=True)
    start = perf_counter()
    here = Path(__file__).resolve().parent
    for name in names:
        print("\nChecking", name, flush=True)
        t = perf_counter()
        subprocess.run([sys.executable, "-I", "-B", "-u", str(here/name)],
                       cwd=here, check=True)
        print(name, "completed in", round(perf_counter()-t, 2), "s", flush=True)
    print("\nAll", len(names), "selected suites passed in", round(perf_counter()-start, 2), "s")


if __name__ == "__main__":
    check()
