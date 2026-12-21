"""Check local links and contribution coverage, not external URLs or proofs."""
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "README.md"
LINK = re.compile(r"(?<!!)\[[^]\n]+\]\(([^)\n]+)\)")
errors = []
checked = set()


def local_links(path):
    text = path.read_text(encoding="utf-8")
    # These documents use inline Markdown links. Do not interpret code blocks.
    text = re.sub(r"(?ms)^\s*```.*?^\s*```\s*$", "", text)
    for match in LINK.finditer(text):
        value = match.group(1).strip().split(" ", 1)[0].strip("<>")
        if value.startswith(("#", "//")):
            continue
        parsed = urlsplit(value)
        if parsed.scheme or not parsed.path:
            continue
        target = (path.parent / unquote(parsed.path)).resolve()
        if not target.is_relative_to(ROOT):
            errors.append(f"{path.relative_to(ROOT)}: link leaves repository: {value}")
        else:
            checked.add((path, target))
            if not target.exists():
                errors.append(f"{path.relative_to(ROOT)}: missing local link {value}")
            yield target


catalog = set(local_links(INDEX))
required = {p / "README.md" for p in ROOT.iterdir()
            if p.is_dir() and not p.name.startswith(".") and (p / "README.md").is_file()}
required.add(ROOT / "sum-intersection/structural-anchors/README.md")
for p in sorted(required - catalog):
    errors.append(f"README.md: missing contribution link {p.relative_to(ROOT)}")
indexed = {p for p in catalog if p.name == "README.md" and p != INDEX}
for p in [ROOT / "REPRODUCING.md", ROOT / "CONTRIBUTING.md", *sorted(required | indexed)]:
    if p.is_file():
        list(local_links(p))
    else:
        errors.append(f"missing document {p.relative_to(ROOT)}")
if errors:
    raise SystemExit("\n".join(errors))
print(f"Catalog OK: {len(indexed)} indexed contribution links; {len(checked)} local file links checked.")
