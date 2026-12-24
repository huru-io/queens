"""Check tracked paths and UTF-8 content before building the public package."""

from hashlib import sha256
from pathlib import Path
import re
import subprocess


# Keep known internal identifiers out of the repository, including this test.
# Each entry fingerprints a lowercase alphanumeric token or a commit prefix.
BLOCKED = {
    "1f5b2f17cc08c27f0cb8a3e7c38f070dc93ae96172f0364d049cc6c53ce26d83",
    "fcfde91da55d4bc5fce8234f5ec39719c5df6654dab98d81955c8174f774fa31",
    "ff9aa1b6c729b5208812a3a9e713238777d48895f34a3927d7bd52acd7666d5e",
    "d6e0048f0d77b76445ee2d324ed4a54e475d9cdc36772e7c275293f1568e000e",
    "6dcc0ee7c25b65d2913f62a24c232306deda69d8589bfcbdf53c4b430673fdfe",
}
LOCAL = re.compile(r"/(?:home|users)/|private\s+repo", re.I)
# Allow common encoding, license and Lean projection expressions.
TICKET = re.compile(r"\b(?!(?:utf-8|apache-2|license-2|tonat-1)\b)[a-z]{2,}-[0-9]+", re.I)
# One cited repository name looks like a ticket. It may stand once, in the paper's bibliography.
PAPER = "papers/bounds/bounds.tex"
CITED = r"\texttt{formal-papers" + "-2026}"
# The leak gate files hold deny patterns by design; the gate itself checks them.
GATE = {".leak-denylist", ".github/leak_gate.py", ".github/workflows/leak-gate.yml"}
REPOSITORY = re.compile(r"github\.com[/:]([\w.-]+/[\w.-]+)", re.I)


def checked(name, text):
    if name == PAPER:
        body, mark, entries = text.partition(r"\begin{thebibliography}")
        text = body + mark + entries.replace(CITED, "", 1)
    return text


def unsafe(text):
    if LOCAL.search(text) or TICKET.search(text):
        return True
    for repo in REPOSITORY.findall(text.lower()):
        if repo.removesuffix(".git") != "huru-io/queens" and not repo.startswith(
            ("leanprover/", "leanprover-community/")
        ):
            return True
    for token in set(re.findall(r"[a-z0-9]+", text.lower())):
        if re.fullmatch(r"[0-9a-f]{7,40}", token):
            token = token[:7]
        if sha256(token.encode()).hexdigest() in BLOCKED:
            return True
    return False


if __name__ == "__main__":
    paths = subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0")
    for name in filter(lambda n: n and n not in GATE, paths):
        path = Path(name)
        if name == "papers/bounds/bounds.pdf" and not path.is_symlink():
            expected = "2eb1a9e904b352659ba446a70d4e213bc7555ba41ff85c194f3deb5804c9e9b9"
            if sha256(path.read_bytes()).hexdigest() != expected:
                raise SystemExit("Unexpected paper digest")
            continue
        if path.is_symlink() or unsafe(name) or unsafe(checked(name, path.read_text(encoding="utf-8"))):
            raise SystemExit("Unexpected reference or symlink in tracked files")
    print(f"Checked {len(paths)-1} tracked files")
