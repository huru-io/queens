"""Compare the number of helper theorems named in the guide with the axiom audit."""

from pathlib import Path
import re


# The headline results, the four-queen example and the count certificate.
# Every other theorem in the audit is a helper.
NAMED = {
    "Queens.Audit168.below_ninth",
    "Queens.Counts.certificate",
    "Queens.Headline.bounds",
    "Queens.Headline.lower",
    "Queens.Headline.upper",
    "Queens.Join168.above_ninth",
    "Queens.Joint206.board",
    "Queens.Joint206.lower_limit",
    "Queens.Joint206.ordinary",
    "Queens.Joint206.permutation",
    "Queens.fourQueens",
}
WORDS = (
    "zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen "
    "fifteen sixteen seventeen eighteen nineteen twenty"
).split()


def problem(audit, guide):
    """Say what is wrong, or return None."""
    printed = re.findall(r"^#print axioms (\S+)$", audit, re.M)
    checked = re.findall(r"collectAxioms ``(\S+?)\)", audit)
    if len(set(printed)) != len(printed):
        return "The audit prints a theorem twice"
    if sorted(printed) != sorted(name for name in checked if name != "indirect"):
        return "The audit does not check exactly the theorems it prints"
    if NAMED - set(printed):
        return "A headline result, the example or the certificate is missing from the audit"
    count = len(set(printed) - NAMED)
    found = re.findall(r"(\S+) helper theorems", guide)
    if count >= len(WORDS):
        return "Extend the list of number words"
    if found != [WORDS[count]]:
        return f"The audit has {WORDS[count]} helper theorems, the guide says {found}"
    return None


if __name__ == "__main__":
    audit = Path("Tests/Axioms.lean").read_text(encoding="utf-8")
    guide = Path("docs/guide.md").read_text(encoding="utf-8")
    reason = problem(audit, guide)
    if reason:
        raise SystemExit(reason)
    # The check must notice a wrong number and a theorem that was only added to the audit.
    more = audit + "\n  let extra := unexpected (← collectAxioms ``Queens.extra)\n#print axioms Queens.extra\n"
    if not problem(audit, guide.replace(" helper theorems", "x helper theorems")) or not problem(more, guide):
        raise SystemExit("The comparison does not notice a wrong number")
    print("The guide names the right number of helper theorems")
