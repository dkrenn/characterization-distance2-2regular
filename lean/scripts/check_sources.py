#!/usr/bin/env python3
"""Check the Palomar source requirements for all `.lean` files of this project.

* every `.lean` file (except `lakefile.lean`) starts with a `module` header
  (ordinary comments and blank lines may precede it);
* at most 10,000 physical lines per file;
* `Challenge.lean`: at most 1,000 lines and 100 KiB (warning above 300 lines / 32 KiB);
* no `.lean` symbolic links.

Run from the Lean project directory (`lean/`).
"""
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parent.parent
errors, warnings = [], []


def physical_lines(text: str) -> int:
    if not text:
        return 0
    n = len(re.findall(r"\r\n|\n|\r", text))
    return n if re.search(r"(\r\n|\n|\r)$", text) else n + 1


def strip_leading_comments(text: str) -> str:
    i = 0
    while True:
        rest = text[i:]
        stripped = rest.lstrip()
        i += len(rest) - len(stripped)
        if stripped.startswith("--"):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j + 1
        elif stripped.startswith("/-") and not stripped.startswith("/-!") \
                and not stripped.startswith("/--"):
            depth, k = 0, i
            while k < len(text):
                if text.startswith("/-", k):
                    depth += 1
                    k += 2
                elif text.startswith("-/", k):
                    depth -= 1
                    k += 2
                    if depth == 0:
                        break
                else:
                    k += 1
            i = k
        else:
            return text[i:]


for path in sorted(root.rglob("*.lean")):
    rel = path.relative_to(root)
    if ".lake" in rel.parts or ".git" in rel.parts:
        continue
    if path.is_symlink():
        errors.append(f"{rel}: symbolic link")
        continue
    text = path.read_text(encoding="utf-8")
    lines = physical_lines(text)
    if lines > 10_000:
        errors.append(f"{rel}: {lines} lines (> 10,000)")
    if rel.name != "lakefile.lean" and not re.match(r"module\b", strip_leading_comments(text)):
        errors.append(f"{rel}: does not begin with a `module` header")
    if rel.as_posix() == "Challenge.lean":
        size = len(text.encode("utf-8"))
        if lines > 1000 or size > 100 * 1024:
            errors.append(f"{rel}: {lines} lines / {size} bytes (limit 1,000 lines, 100 KiB)")
        elif lines > 300 or size > 32 * 1024:
            warnings.append(f"{rel}: {lines} lines / {size} bytes (recommended ≤ 300 lines, 32 KiB)")

for w in warnings:
    print("warning:", w)
for e in errors:
    print("error:", e)
print("ok" if not errors else f"{len(errors)} error(s)")
sys.exit(1 if errors else 0)
