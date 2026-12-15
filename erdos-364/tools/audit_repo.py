#!/usr/bin/env python3
"""Comprehensive, read-only repository audit for GX-Math.

Audits:
  1. Forbidden Lean terms in new/modified pure/conditional Lean files
     (after stripping Lean comments), plus an advisory scan of new/modified
     Markdown (after stripping fenced/inline code and HTML comments).
  2. Relative Markdown links: target existence, `#Lnn` / `#Lnn-Lmm` anchors
     (range + declaration plausibility), and heading anchors (GitHub slugs).
     All Markdown files in the repository are audited; changed/new ones are
     marked.
  3. GFM table rows: unescaped ASCII `|` inside `$...$` math spans, plus
     escaped `\\|` inside math as a convention warning and unbalanced `$`
     as a warning.
  4. Mermaid blocks: HTML tags and raw newlines inside quoted/bracketed
     labels (use `\\n` escapes instead).
  5. Lean build check: every new/modified `.lean` file is compiled with the
     standalone `lean` binary; exit code, warnings, `#print axioms` reports
     and any axiom outside [propext, Classical.choice, Quot.sound] are
     recorded.  The historical read-only files PellIndex.lean and
     PellDescent.lean must have empty git diffs.
  6. `git diff --check` (worktree, index, and base..worktree) and a
     working-tree-clean check (reported, not an error for in-progress work).

The script never edits Lean files, Markdown, or notes.  It only writes
reports under `work/audit/` (by default `E:\\GDBH\\work\\audit`) and Lean
compile logs under `work/audit/logs/`.

Typical usage:
    python erdos-364/tools/audit_repo.py
    python erdos-364/tools/audit_repo.py --base origin/main
    python erdos-364/tools/audit_repo.py --no-compile
    python erdos-364/tools/audit_repo.py --self-test

Exit code: 0 if no audit errors, 1 if audit errors were found, 2 on internal
or usage failure.
"""

from __future__ import annotations

import argparse
import bisect
import datetime as _dt
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
import urllib.parse
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable, Iterator

SCHEMA_VERSION = 1
SCRIPT_REL = "erdos-364/tools/audit_repo.py"
DEFAULT_LEAN = Path(r"E:\GDBH\lean-4.36.0-windows\bin\lean.exe")
ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
LEGACY_READONLY = (
    "erdos-364/lean/pell-index-divisibility/PellIndex.lean",
    "erdos-364/lean/pell-descent/PellDescent.lean",
)

# Lead-approved exception (2026-12-15): P364FromAlpogeMordellAndFields.lean
# deliberately uses `opaque` for the uninterpreted hypothesis markers
# `IsIntegerPlanePoly` / `HasLargeHeightQ`.  Lean's `opaque` is not in the
# #print axioms footprint, and the lead asked that these two interface markers
# be reported as informational rather than as errors, for this file only.
# Everywhere else `opaque` remains a forbidden-term error.  Run with
# --strict-opaque to audit this file with the original strict rule.
OPAQUE_ALLOWLIST = frozenset({"erdos-364/if/P364FromAlpogeMordellAndFields.lean"})

# Case-sensitive regexes, as required by the repository audit contract.
FORBIDDEN_TERMS: list[tuple[str, re.Pattern[str]]] = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("Postulate", re.compile(r"\b[Pp]ostulate\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("opaque", re.compile(r"\bopaque\b")),
    ("import Mathlib", re.compile(r"\bimport\s+Mathlib\b")),
    ("Real", re.compile(r"\bReal\b")),
]

ANSI_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
FENCE_OPEN_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
ATX_HEADING_RE = re.compile(r"^ {0,3}(#{1,6})[ \t]+(.*?)[ \t]*#*[ \t]*$")
SETEXT_UNDERLINE_RE = re.compile(r"^ {0,3}(?:=+|-+)[ \t]*$")

# Lean declaration-ish starts (used only for the advisory anchor-plausibility
# check; a line inside a proof or a blank line far from declarations is
# reported as a warning, never as an error).
LEAN_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|partial|scoped|local|unsafe|"
    r"mutual)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|example|"
    r"opaque|axiom|namespace|section|end|#print\s+axioms|#eval|#check|#guard|"
    r"attribute|set_option|open|variable|universe|macro|syntax|elab|notation|"
    r"infix|prefix|postfix)\b"
)
LEAN_COMMENT_RE = re.compile(r"^\s*(?:--|/-)")
LEAN_PRINT_AXIOMS_RE = re.compile(r"^[ \t]*#print[ \t]+axioms[ \t]+(\S+)")

# Common HTML tag names; used in Mermaid only, to avoid treating `<y >` math
# fragments as HTML tags.
HTML_TAG_NAMES = {
    "a", "abbr", "b", "big", "blockquote", "br", "center", "cite", "code",
    "dd", "del", "div", "dl", "dt", "em", "font", "h1", "h2", "h3", "h4",
    "h5", "h6", "hr", "i", "img", "ins", "kbd", "li", "mark", "ol", "p",
    "pre", "q", "s", "samp", "small", "span", "strong", "sub", "sup",
    "table", "tbody", "td", "tfoot", "th", "thead", "tr", "tt", "u", "ul",
    "var", "wbr",
}
HTML_TAG_RE = re.compile(r"</?([A-Za-z][A-Za-z0-9-]*)(?:\s[^<>]*)?/?>")


# ---------------------------------------------------------------------------
# Small utilities
# ---------------------------------------------------------------------------


def now_iso() -> str:
    return _dt.datetime.now().astimezone().isoformat(timespec="seconds")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def read_text(path: Path) -> str | None:
    try:
        return path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None


def rel_posix(repo: Path, path: Path) -> str:
    try:
        return path.resolve().relative_to(repo.resolve()).as_posix()
    except (ValueError, OSError):
        return path.resolve().as_posix()


def offset_to_line_col(text: str, offset: int, starts: list[int] | None = None) -> tuple[int, int]:
    if starts is None:
        starts = line_starts(text)
    idx = bisect.bisect_right(starts, offset) - 1
    return idx + 1, offset - starts[idx] + 1


def line_starts(text: str) -> list[int]:
    starts = [0]
    for i, ch in enumerate(text):
        if ch == "\n":
            starts.append(i + 1)
    return starts


def is_escaped(s: str, idx: int) -> bool:
    """True if s[idx] is preceded by an odd number of backslashes."""
    n = 0
    k = idx - 1
    while k >= 0 and s[k] == "\\":
        n += 1
        k -= 1
    return n % 2 == 1


def backslash_run_before(s: str, idx: int) -> int:
    n = 0
    k = idx - 1
    while k >= 0 and s[k] == "\\":
        n += 1
        k -= 1
    return n


def finding(
    category: str,
    severity: str,
    message: str,
    *,
    file: str | None = None,
    line: int | None = None,
    **extra: Any,
) -> dict[str, Any]:
    d: dict[str, Any] = {"category": category, "severity": severity, "message": message}
    if file is not None:
        d["file"] = file
    if line is not None:
        d["line"] = line
    for key, value in extra.items():
        if value is not None:
            d[key] = value
    return d


def short_snippet(line: str, limit: int = 220) -> str:
    s = line.strip()
    return s if len(s) <= limit else s[: limit - 1] + "…"


# ---------------------------------------------------------------------------
# Git helpers
# ---------------------------------------------------------------------------


def run_cmd(cmd: list[str], cwd: Path | None = None, timeout: float = 120.0) -> tuple[int | None, bytes, bytes]:
    try:
        proc = subprocess.run(cmd, cwd=str(cwd) if cwd else None, capture_output=True, timeout=timeout)
        return proc.returncode, proc.stdout or b"", proc.stderr or b""
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout or b""
        err = exc.stderr or b""
        if isinstance(out, str):
            out = out.encode("utf-8", "replace")
        if isinstance(err, str):
            err = err.encode("utf-8", "replace")
        return None, out, err + b"\n[timeout]"
    except OSError as exc:
        return None, b"", str(exc).encode("utf-8", "replace")


def git(repo: Path, *args: str, timeout: float = 120.0, binary: bool = False) -> tuple[int | None, Any, Any]:
    rc, out, err = run_cmd(
        ["git", "-C", str(repo), "-c", "core.quotepath=false", *args],
        timeout=timeout,
    )
    if binary:
        return rc, out, err
    return rc, out.decode("utf-8", "replace"), err.decode("utf-8", "replace")


def rev_parse(repo: Path, ref: str) -> str | None:
    rc, out, _ = git(repo, "rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}")
    if rc == 0 and out.strip():
        return out.strip()
    return None


def git_status_entries(repo: Path) -> list[dict[str, Any]]:
    rc, out, _ = git(repo, "status", "--porcelain=v1", "-z", "-uall", binary=True)
    if rc != 0:
        return []
    tokens = out.split(b"\0")
    entries: list[dict[str, Any]] = []
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        i += 1
        if not tok or len(tok) < 4:
            continue
        xy = tok[:2].decode("utf-8", "replace")
        path = tok[3:].decode("utf-8", "replace")
        entry: dict[str, Any] = {"status": xy, "path": path}
        if ("R" in xy or "C" in xy) and i < len(tokens):
            entry["old_path"] = tokens[i].decode("utf-8", "replace")
            i += 1
        entries.append(entry)
    return entries


def git_untracked(repo: Path) -> list[str]:
    rc, out, _ = git(repo, "ls-files", "--others", "--exclude-standard", "-z", binary=True)
    if rc != 0:
        return []
    return [t.decode("utf-8", "replace") for t in out.split(b"\0") if t]


def git_diff_name_status(repo: Path, base: str) -> list[dict[str, Any]] | None:
    rc, out, _ = git(repo, "diff", "--name-status", "-z", base, binary=True)
    if rc != 0:
        return None
    tokens = out.split(b"\0")
    entries: list[dict[str, Any]] = []
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        i += 1
        if not tok:
            continue
        status = tok.decode("utf-8", "replace")
        if status.startswith(("R", "C")):
            old = tokens[i].decode("utf-8", "replace") if i < len(tokens) else ""
            new = tokens[i + 1].decode("utf-8", "replace") if i + 1 < len(tokens) else ""
            i += 2
            entries.append({"status": status, "paths": [old, new]})
        else:
            path = tokens[i].decode("utf-8", "replace") if i < len(tokens) else ""
            i += 1
            entries.append({"status": status, "paths": [path]})
    return entries


def diff_changes(repo: Path, base: str) -> dict[str, Any] | None:
    entries = git_diff_name_status(repo, base)
    if entries is None:
        return None
    untracked = git_untracked(repo)
    untracked_set = set(untracked)
    changed: set[str] = set()
    deleted: set[str] = set()
    normalized: list[dict[str, Any]] = []
    for entry in entries:
        status = entry["status"]
        paths = entry["paths"]
        if status.startswith(("R", "C")) and len(paths) == 2:
            old, new = paths
            # `git diff --name-status -z` prints old then new for renames.
            new_path = new if (repo / new).exists() else (old if (repo / old).exists() else new)
            old_path = old if new_path == new else new
            if (repo / new_path).exists():
                changed.add(new_path)
            else:
                deleted.add(new_path)
            if old_path != new_path and not (repo / old_path).exists():
                deleted.add(old_path)
            normalized.append({"status": status, "path": new_path, "old_path": old_path})
        else:
            path = paths[0] if paths else ""
            if not path:
                continue
            if status.startswith("D") or not (repo / path).exists():
                deleted.add(path)
            else:
                changed.add(path)
            normalized.append({"status": status, "path": path})
    for path in untracked:
        if (repo / path).is_file():
            changed.add(path)
    return {
        "changed": sorted(changed),
        "deleted": sorted(deleted),
        "untracked": sorted(untracked_set),
        "diff_entries": normalized,
    }


def resolve_base(repo: Path, explicit: str | None) -> tuple[str, str, str, dict[str, Any]]:
    if explicit:
        sha = rev_parse(repo, explicit)
        if not sha:
            raise RuntimeError(f"base ref {explicit!r} does not resolve to a commit")
        changes = diff_changes(repo, explicit)
        if changes is None:
            raise RuntimeError(f"git diff against {explicit!r} failed")
        return explicit, sha, "explicit", changes

    candidates: list[str] = []
    for ref in ("origin/main", "origin/master", "main", "master"):
        if rev_parse(repo, ref) and ref not in candidates:
            candidates.append(ref)
    if rev_parse(repo, "HEAD~1"):
        candidates.append("HEAD~1")
    candidates.append("HEAD")

    fallback: tuple[str, dict[str, Any]] | None = None
    for ref in candidates:
        changes = diff_changes(repo, ref)
        if changes is None:
            continue
        if fallback is None:
            fallback = (ref, changes)
        if changes["changed"]:
            return ref, (rev_parse(repo, ref) or ""), f"auto:{ref}", changes
    if fallback is None:
        raise RuntimeError("could not resolve any base ref")
    ref, changes = fallback
    return ref, (rev_parse(repo, ref) or ""), f"auto:{ref} (no changed files detected)", changes


# ---------------------------------------------------------------------------
# Lean comment stripping + forbidden-term scanning
# ---------------------------------------------------------------------------


CHAR_LITERAL_RE = re.compile(r"'(?:\\.|[^'\\\r\n])'")


def strip_lean_comments(text: str) -> tuple[str, int | None]:
    """Replace Lean comments with spaces, preserving newlines and offsets.

    Handles nested block comments (`/- ... -/`, including `/--` and `/-!`),
    line comments (`--`), string literals and simple char literals.  Returns
    (masked_text, opening_offset_of_unclosed_comment_or_None).
    """
    out = list(text)
    n = len(text)
    i = 0
    depth = 0
    unclosed_at: int | None = None
    while i < n:
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                out[i] = out[i + 1] = " "
                i += 2
                continue
            if text.startswith("-/", i):
                depth -= 1
                out[i] = out[i + 1] = " "
                i += 2
                if depth == 0:
                    unclosed_at = None
                continue
            if text[i] not in "\r\n":
                out[i] = " "
            i += 1
            continue

        ch = text[i]
        if ch == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                    continue
                if text[j] == '"':
                    j += 1
                    break
                j += 1
            i = j
            continue
        if ch == "'":
            m = CHAR_LITERAL_RE.match(text, i)
            if m:
                i = m.end()
                continue
            i += 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "-":
            depth = 1
            unclosed_at = i
            out[i] = out[i + 1] = " "
            i += 2
            continue
        if ch == "-" and i + 1 < n and text[i + 1] == "-":
            j = i
            while j < n and text[j] not in "\r\n":
                out[j] = " "
                j += 1
            i = j
            continue
        i += 1

    if depth > 0 and unclosed_at is not None:
        return "".join(out), unclosed_at
    return "".join(out), None


def lean_print_axioms_commands(masked_text: str) -> list[dict[str, Any]]:
    commands: list[dict[str, Any]] = []
    for lineno, line in enumerate(masked_text.split("\n"), 1):
        for m in LEAN_PRINT_AXIOMS_RE.finditer(line):
            commands.append({"line": lineno, "name": m.group(1)})
    return commands


def scan_terms(masked_text: str) -> list[dict[str, Any]]:
    starts = line_starts(masked_text)
    matches: list[dict[str, Any]] = []
    for term, pattern in FORBIDDEN_TERMS:
        for m in pattern.finditer(masked_text):
            line, col = offset_to_line_col(masked_text, m.start(), starts)
            line_text = masked_text.split("\n")[line - 1]
            matches.append(
                {
                    "term": term,
                    "line": line,
                    "column": col,
                    "snippet": short_snippet(line_text),
                }
            )
    matches.sort(key=lambda x: (x["line"], x["column"], x["term"]))
    return matches


def lean_term_disposition(term: str, rel: str, allow_opaque: bool = True) -> str:
    """Return 'info' for the lead-approved opaque interface markers, else 'error'."""
    if allow_opaque and term == "opaque" and rel in OPAQUE_ALLOWLIST:
        return "info"
    return "error"


def audit_lean_forbidden(
    repo: Path,
    changed_lean: list[str],
    allow_opaque: bool = True,
) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    findings: list[dict[str, Any]] = []
    files: list[dict[str, Any]] = []
    error_matches = 0
    info_matches = 0
    allowed_markers: list[dict[str, Any]] = []
    legacy = set(LEGACY_READONLY)
    scanned = 0
    for rel in changed_lean:
        if rel in legacy:
            continue
        path = repo / rel
        text = read_text(path)
        if text is None:
            findings.append(finding("forbidden_lean", "error", "cannot read changed Lean file", file=rel))
            continue
        scanned += 1
        masked, unclosed_at = strip_lean_comments(text)
        matches = scan_terms(masked)
        # classify path
        if rel.startswith("erdos-364/lean/pure/"):
            kind = "pure"
        elif rel.startswith("erdos-364/if/"):
            kind = "conditional"
        else:
            kind = "other-lean"
        for match in matches:
            disposition = lean_term_disposition(match["term"], rel, allow_opaque)
            match["severity"] = disposition
            if disposition == "info":
                info_matches += 1
                match["allowed_interface_marker"] = True
                allowed_markers.append(
                    {
                        "file": rel,
                        "line": match["line"],
                        "term": match["term"],
                        "snippet": match["snippet"],
                    }
                )
                findings.append(
                    finding(
                        "forbidden_lean_allowed",
                        "info",
                        f"lead-approved `opaque` interface marker (informational only; original forbidden list includes `opaque`; allowed in {rel} only)",
                        file=rel,
                        line=match["line"],
                        column=match["column"],
                        term=match["term"],
                        snippet=match["snippet"],
                        lean_kind=kind,
                        allowed_interface_marker=True,
                    )
                )
            else:
                error_matches += 1
                findings.append(
                    finding(
                        "forbidden_lean",
                        "error",
                        f"forbidden term '{match['term']}' in Lean code (comments stripped)",
                        file=rel,
                        line=match["line"],
                        column=match["column"],
                        term=match["term"],
                        snippet=match["snippet"],
                        lean_kind=kind,
                    )
                )
        if unclosed_at is not None:
            line, _ = offset_to_line_col(masked, unclosed_at)
            findings.append(
                finding(
                    "forbidden_lean",
                    "warning",
                    "unclosed Lean block comment (stripped to end of file)",
                    file=rel,
                    line=line,
                )
            )
        file_error_count = sum(1 for m in matches if m.get("severity") == "error")
        file_info_count = sum(1 for m in matches if m.get("severity") == "info")
        files.append(
            {
                "file": rel,
                "lean_kind": kind,
                "sha256": sha256_file(path),
                "lines": len(text.splitlines()),
                "matches": matches,
                "match_count": file_error_count,
                "error_match_count": file_error_count,
                "info_match_count": file_info_count,
                "print_axioms_commands": len(lean_print_axioms_commands(masked)),
                "unclosed_comment_line": (offset_to_line_col(masked, unclosed_at)[0] if unclosed_at is not None else None),
            }
        )
    section = {
        "files_scanned": scanned,
        "files": files,
        "match_count": error_matches,
        "error_match_count": error_matches,
        "info_match_count": info_matches,
        "allowed_interface_markers": allowed_markers,
        "opaque_exception_enabled": allow_opaque,
        "opaque_allowlist": sorted(OPAQUE_ALLOWLIST) if allow_opaque else [],
        "legacy_files_excluded": sorted(rel for rel in changed_lean if rel in legacy),
    }
    return section, findings


def audit_markdown_forbidden(docs: dict[str, "MdDoc"], changed_md: list[str]) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Informational prose scan of new/modified Markdown.

    Markdown prose routinely says things like "standard axiom footprint", "no
    sorry", "not an axiom", or "no Real"; those are not forbidden Lean
    constructs.  This scan therefore records *informational* prose mentions
    only and emits no findings (so it never affects errors/warnings).  Lean
    code is covered strictly by `audit_lean_forbidden`.
    """
    files: list[dict[str, Any]] = []
    total = 0
    per_term: dict[str, int] = {}
    for rel in sorted(set(changed_md)):
        doc = docs.get(rel)
        if doc is None:
            continue
        matches: list[dict[str, Any]] = []
        for lineno, line in enumerate(doc.masked_lines, 1):
            masked_inline = mask_inline_code(line)
            for term, pattern in FORBIDDEN_TERMS:
                for m in pattern.finditer(masked_inline):
                    matches.append(
                        {
                            "term": term,
                            "line": lineno,
                            "column": m.start() + 1,
                            "snippet": short_snippet(line),
                        }
                    )
                    per_term[term] = per_term.get(term, 0) + 1
        matches.sort(key=lambda x: (x["line"], x["column"], x["term"]))
        total += len(matches)
        if matches:
            files.append({"file": rel, "matches": matches, "match_count": len(matches)})
    section = {
        "files_scanned": len(set(changed_md)),
        "files": files,
        "match_count": total,
        "matches_by_term": per_term,
        "advisory_only": True,
        "informational_only": True,
        "note": "Prose mentions are informational and are not findings; Markdown code blocks, inline code and HTML comments are stripped first.",
    }
    return section, []


# ---------------------------------------------------------------------------
# Markdown structure, masking, links, tables, Mermaid
# ---------------------------------------------------------------------------


@dataclass
class MdDoc:
    rel: str
    path: Path
    text: str
    lines: list[str]
    masked_lines: list[str]
    fences: list[dict[str, Any]] = field(default_factory=list)


def parse_markdown_structure(lines: list[str]) -> tuple[list[str], list[dict[str, Any]]]:
    """Mask fenced code blocks and HTML comments; return (masked_lines, fences)."""
    n = len(lines)
    if n == 0:
        return [], []
    masked = [""] * n
    fences: list[dict[str, Any]] = []
    i = 0
    while i < n:
        m = FENCE_OPEN_RE.match(lines[i])
        if m:
            marker = m.group(1)
            ch = marker[0]
            length = len(marker)
            info = m.group(2).strip()
            start = i
            j = i + 1
            while j < n:
                if re.match(r"^ {0,3}" + re.escape(ch) + "{" + str(length) + r",}[ \t]*$", lines[j]):
                    break
                j += 1
            if j < n:
                content = lines[start + 1 : j]
                fences.append(
                    {
                        "start_line": start + 1,
                        "end_line": j + 1,
                        "info": info,
                        "lang": (info.split()[0].lower().strip("{}") if info else ""),
                        "content": content,
                        "content_start_line": start + 2,
                        "unclosed": False,
                    }
                )
                for k in range(start, j + 1):
                    masked[k] = ""
                i = j + 1
            else:
                content = lines[start + 1 :]
                fences.append(
                    {
                        "start_line": start + 1,
                        "end_line": n,
                        "info": info,
                        "lang": (info.split()[0].lower().strip("{}") if info else ""),
                        "content": content,
                        "content_start_line": start + 2,
                        "unclosed": True,
                    }
                )
                for k in range(start, n):
                    masked[k] = ""
                i = n
        else:
            masked[i] = lines[i]
            i += 1

    raw = "\n".join(masked)

    def _comment_repl(match: re.Match[str]) -> str:
        return "".join("\n" if c == "\n" else " " for c in match.group(0))

    raw = re.sub(r"<!--.*?(?:-->|$)", _comment_repl, raw, flags=re.S)
    out = raw.split("\n")
    if len(out) < n:
        out += [""] * (n - len(out))
    elif len(out) > n:
        out = out[:n]
    return out, fences


def build_md_doc(rel: str, path: Path, text: str) -> MdDoc:
    lines = text.splitlines()
    masked_lines, fences = parse_markdown_structure(lines)
    return MdDoc(rel=rel, path=path, text=text, lines=lines, masked_lines=masked_lines, fences=fences)


def mask_inline_code(line: str) -> str:
    """Replace inline code spans (backtick runs) with spaces, preserving length."""
    chars = list(line)
    n = len(line)
    i = 0
    while i < n:
        if line[i] != "`":
            i += 1
            continue
        j = i
        while j < n and line[j] == "`":
            j += 1
        run = j - i
        k = j
        closed = False
        while k < n:
            if line[k] == "`":
                m = k
                while m < n and line[m] == "`":
                    m += 1
                if m - k == run:
                    for p in range(i, m):
                        chars[p] = " "
                    i = m
                    closed = True
                    break
                k = m
            else:
                k += 1
        if not closed:
            i = j
    return "".join(chars)


def parse_link_destination(line: str, k: int) -> tuple[str, int] | None:
    """Parse a link destination starting at index k (just after `(`).

    Returns (destination, index_after_closing_paren) or None.
    """
    n = len(line)
    start_k = k
    while k < n and line[k] in " \t":
        k += 1
    if k >= n:
        return None
    if line[k] == "<":
        end = k + 1
        while end < n and line[end] != ">":
            if line[end] == "\\" and end + 1 < n:
                end += 2
            else:
                end += 1
        if end >= n:
            return None
        dest = line[k + 1 : end]
        k = end + 1
    else:
        start = k
        depth = 0
        while k < n:
            c = line[k]
            if c == "\\" and k + 1 < n:
                k += 2
                continue
            if c == "(":
                depth += 1
                k += 1
                continue
            if c == ")":
                if depth == 0:
                    break
                depth -= 1
                k += 1
                continue
            if c in " \t":
                break
            k += 1
        dest = line[start:k]
    while k < n and line[k] in " \t":
        k += 1
    if k < n and line[k] in "\"'(":
        opener = line[k]
        closer = ")" if opener == "(" else opener
        k += 1
        while k < n:
            if line[k] == "\\" and k + 1 < n:
                k += 2
                continue
            if line[k] == closer:
                k += 1
                break
            k += 1
        while k < n and line[k] in " \t":
            k += 1
    if k < n and line[k] == ")":
        return dest, k + 1
    return None


def iter_inline_links(line: str) -> Iterator[tuple[str, int, bool]]:
    """Yield (destination, column_of_open_paren, is_image) for inline links."""
    i = 0
    n = len(line)
    while True:
        j = line.find("](", i)
        if j == -1:
            break
        if is_escaped(line, j):
            i = j + 2
            continue
        parsed = parse_link_destination(line, j + 2)
        if parsed is None:
            i = j + 2
            continue
        dest, end = parsed
        # Find matching '[' to detect an image prefix.
        b = j
        while b >= 0 and line[b] != "[":
            b -= 1
        is_image = b > 0 and line[b - 1] == "!"
        if dest.strip():
            yield dest, j + 2, is_image
        i = end


def normalize_ref_label(label: str) -> str:
    return " ".join(label.split()).casefold()


def extract_markdown_links(doc: MdDoc) -> list[dict[str, Any]]:
    links: list[dict[str, Any]] = []
    ref_defs: dict[str, dict[str, Any]] = {}
    for lineno, raw_line in enumerate(doc.masked_lines, 1):
        line = mask_inline_code(raw_line)
        # Reference definition: [label]: destination
        m = re.match(
            r"^ {0,3}\[([^\]]+)\]:[ \t]*(?:<([^>]*)>|(\S+?))(?:[ \t]+(?:\"[^\"]*\"|'[^']*'|\([^)]*\)))?[ \t]*$",
            line,
        )
        if m:
            label = normalize_ref_label(m.group(1))
            target = m.group(2) if m.group(2) is not None else (m.group(3) or "")
            entry = {
                "line": lineno,
                "column": m.start() + 1,
                "target": target,
                "kind": "refdef",
                "label": label,
                "scope": "existing",  # scope filled by caller
            }
            links.append(entry)
            ref_defs.setdefault(label, entry)
            continue  # a definition line is not a normal prose line
        for dest, col, is_image in iter_inline_links(line):
            links.append(
                {
                    "line": lineno,
                    "column": col,
                    "target": dest,
                    "kind": "image" if is_image else "inline",
                    "scope": "existing",
                }
            )
        for m in re.finditer(r"!?\[([^\]]+)\]\[([^\]]*)\]", line):
            label = normalize_ref_label(m.group(2) or m.group(1))
            links.append(
                {
                    "line": lineno,
                    "column": m.start() + 1,
                    "target": None,
                    "kind": "refusage",
                    "label": label,
                    "scope": "existing",
                }
            )
        for m in re.finditer(r"\b(?:href|src)\s*=\s*(?:\"([^\"]*)\"|'([^']*)')", line, flags=re.I):
            target = m.group(1) if m.group(1) is not None else (m.group(2) or "")
            links.append(
                {
                    "line": lineno,
                    "column": m.start() + 1,
                    "target": target,
                    "kind": "html",
                    "scope": "existing",
                }
            )
    # Resolve reference usages to their definitions; only definitions are
    # target-audited (avoid duplicate findings).
    for entry in links:
        if entry["kind"] == "refusage":
            definition = ref_defs.get(entry["label"])
            if definition is not None:
                entry["target"] = definition["target"]
                entry["resolved_via"] = definition["line"]
                entry["skip_target_audit"] = True
                entry["ref_resolved"] = True
            else:
                entry["ref_resolved"] = False
    return links


# ----- GitHub heading slugs ------------------------------------------------


def clean_heading_text(text: str) -> str:
    s = text.strip()
    s = re.sub(r"`([^`]*)`", r"\1", s)
    s = re.sub(r"!\[([^\]]*)\]\([^)]*\)", r"\1", s)
    s = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", s)
    s = re.sub(r"<[^>]+>", "", s)
    s = re.sub(r"[*_~]", "", s)
    return s


def github_slug(text: str) -> str:
    s = clean_heading_text(text).strip().lower()
    kept: list[str] = []
    for ch in s:
        if ch.isalnum() or ch in " -_":
            kept.append(ch)
    return "".join(kept).replace(" ", "-")


def heading_slugs_from_masked(masked_lines: list[str]) -> list[str]:
    headings: list[str] = []
    n = len(masked_lines)
    for i, line in enumerate(masked_lines):
        m = ATX_HEADING_RE.match(line)
        if m:
            headings.append(m.group(2))
            continue
        if SETEXT_UNDERLINE_RE.match(line) and i > 0:
            prev = masked_lines[i - 1]
            if (
                prev.strip()
                and not re.match(r"^ {0,3}(?:#|>|\||[-*+]\s|\d+[.)]\s)", prev)
                and not SETEXT_UNDERLINE_RE.match(prev)
            ):
                headings.append(prev.strip())
    slugs: list[str] = []
    counts: dict[str, int] = {}
    for heading in headings:
        base = github_slug(heading)
        n_seen = counts.get(base, 0)
        slug = base if n_seen == 0 else f"{base}-{n_seen}"
        counts[base] = n_seen + 1
        slugs.append(slug)
    return slugs


# ----- Link audit ----------------------------------------------------------


EXTERNAL_RE = re.compile(r"^[A-Za-z][A-Za-z0-9+.-]*:")
LINE_ANCHOR_RE = re.compile(r"^[Ll](\d+)(?:-[Ll](\d+))?$")


class TargetCache:
    def __init__(self, repo: Path):
        self.repo = repo
        self._lines: dict[Path, list[str] | None] = {}
        self._slugs: dict[Path, list[str] | None] = {}

    def lines(self, path: Path) -> list[str] | None:
        key = path.resolve()
        if key not in self._lines:
            text = read_text(key)
            self._lines[key] = text.splitlines() if text is not None else None
        return self._lines[key]

    def slugs(self, path: Path) -> list[str] | None:
        key = path.resolve()
        if key not in self._slugs:
            text = read_text(key)
            if text is None:
                self._slugs[key] = None
            else:
                masked, _ = parse_markdown_structure(text.splitlines())
                self._slugs[key] = heading_slugs_from_masked(masked)
        return self._slugs[key]


def classify_anchor_plausibility(lines: list[str], a: int, b: int) -> tuple[str, str]:
    """Advisory classification of a #L anchor in a Lean file.

    Returns (classification, target_line_text).  Classification is one of
    'declaration', 'declaration_nearby', 'comment', 'implausible'.
    """
    n = len(lines)
    lo = max(1, a - 4)
    hi = min(n, b + 4)
    target_line = lines[a - 1] if 1 <= a <= n else ""
    window_kinds: list[str] = []
    for idx in range(lo, hi + 1):
        text = lines[idx - 1]
        if LEAN_DECL_RE.match(text):
            window_kinds.append("declaration")
        elif LEAN_COMMENT_RE.match(text):
            window_kinds.append("comment")
        else:
            window_kinds.append("other")
    target_kind = "declaration" if LEAN_DECL_RE.match(target_line) else (
        "comment" if LEAN_COMMENT_RE.match(target_line) else "other"
    )
    if "declaration" in window_kinds:
        return ("declaration" if target_kind == "declaration" else "declaration_nearby"), target_line
    if target_kind == "comment" or "comment" in window_kinds:
        return "comment", target_line
    return "implausible", target_line


def audit_markdown_links(
    repo: Path,
    docs: dict[str, MdDoc],
    changed_md: set[str],
) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    findings: list[dict[str, Any]] = []
    cache = TargetCache(repo)
    stats: dict[str, Any] = {
        "markdown_files_audited": len(docs),
        "links_total": 0,
        "by_kind": {},
        "external_skipped": 0,
        "relative_targets_checked": 0,
        "anchor_only_links": 0,
        "line_anchors_checked": 0,
        "line_anchor_single": 0,
        "line_anchor_range": 0,
        "heading_anchors_checked": 0,
        "other_fragments": 0,
        "targets_missing": 0,
        "line_anchors_out_of_range": 0,
        "heading_anchors_unresolved": 0,
        "anchor_warnings": 0,
        "anchor_plausibility": {
            "declaration": 0,
            "declaration_nearby": 0,
            "comment": 0,
            "implausible": 0,
            "n/a": 0,
        },
        "changed_markdown_files": sorted(changed_md),
    }
    anchor_warnings: list[dict[str, Any]] = []
    heading_checks: list[dict[str, Any]] = []
    by_kind: dict[str, int] = {}

    for rel in sorted(docs):
        doc = docs[rel]
        scope = "changed" if rel in changed_md else "existing"
        links = extract_markdown_links(doc)
        for link in links:
            link["scope"] = scope
            stats["links_total"] += 1
            kind = link["kind"]
            by_kind[kind] = by_kind.get(kind, 0) + 1
            if link.get("skip_target_audit"):
                continue
            raw_target = link.get("target")
            if raw_target is None:
                if link["kind"] == "refusage" and not link.get("ref_resolved"):
                    findings.append(
                        finding(
                            "link_reference_unresolved",
                            "warning",
                            f"reference-style link label [{link.get('label')}] has no matching definition",
                            file=rel,
                            line=link["line"],
                            column=link.get("column"),
                            scope=scope,
                        )
                    )
                continue

            target = raw_target.strip()
            if target.startswith("<") and target.endswith(">"):
                target = target[1:-1]
            if not target:
                continue
            if target.startswith("//") or EXTERNAL_RE.match(target):
                stats["external_skipped"] += 1
                continue
            if target.startswith("/"):
                findings.append(
                    finding(
                        "link_absolute_path",
                        "warning",
                        f"root-absolute link target {target!r} is not a repository-relative path and cannot be verified",
                        file=rel,
                        line=link["line"],
                        column=link.get("column"),
                        target=target,
                        scope=scope,
                    )
                )
                continue

            if "#" in target:
                path_part, fragment = target.split("#", 1)
            else:
                path_part, fragment = target, None
            path_part = path_part.split("?", 1)[0]
            path_part = urllib.parse.unquote(path_part)
            fragment = urllib.parse.unquote(fragment) if fragment is not None else None
            if fragment == "":
                fragment = None

            if path_part == "":
                resolved = doc.path.resolve()
                display_target = rel + (f"#{fragment}" if fragment else "")
                stats["anchor_only_links"] += 1
            else:
                resolved = (doc.path.parent / path_part).resolve()
                display_target = target
                stats["relative_targets_checked"] += 1

            if not resolved.exists():
                stats["targets_missing"] += 1
                findings.append(
                    finding(
                        "link_target_missing",
                        "error",
                        f"relative link target does not exist: {target}",
                        file=rel,
                        line=link["line"],
                        column=link.get("column"),
                        target=target,
                        scope=scope,
                    )
                )
                continue

            if fragment is None:
                continue

            # --- #L line anchor (any target type) ---
            lm = LINE_ANCHOR_RE.match(fragment)
            if lm:
                stats["line_anchors_checked"] += 1
                if lm.group(2):
                    stats["line_anchor_range"] += 1
                else:
                    stats["line_anchor_single"] += 1
                if not resolved.is_file():
                    findings.append(
                        finding(
                            "anchor_target_not_file",
                            "error",
                            f"line anchor #{fragment} targets a directory, not a file",
                            file=rel,
                            line=link["line"],
                            target=target,
                            scope=scope,
                        )
                    )
                    continue
                lines = cache.lines(resolved)
                if lines is None:
                    findings.append(
                        finding(
                            "anchor_target_unreadable",
                            "error",
                            f"cannot read line-anchor target {display_target}",
                            file=rel,
                            line=link["line"],
                            target=target,
                            scope=scope,
                        )
                    )
                    continue
                total_lines = len(lines)
                a = int(lm.group(1))
                b = int(lm.group(2)) if lm.group(2) else a
                if a < 1 or b < a or b > total_lines:
                    stats["line_anchors_out_of_range"] += 1
                    findings.append(
                        finding(
                            "anchor_out_of_range",
                            "error",
                            f"line anchor #{fragment} is outside target range 1..{total_lines} (target has {total_lines} lines)",
                            file=rel,
                            line=link["line"],
                            column=link.get("column"),
                            target=target,
                            anchor=fragment,
                            scope=scope,
                            target_lines=total_lines,
                        )
                    )
                    continue
                if resolved.suffix.lower() == ".lean":
                    plausibility, target_text = classify_anchor_plausibility(lines, a, b)
                else:
                    plausibility, target_text = "n/a", lines[a - 1]
                stats["anchor_plausibility"][plausibility] = stats["anchor_plausibility"].get(plausibility, 0) + 1
                if plausibility == "implausible":
                    stats["anchor_warnings"] += 1
                    anchor_warnings.append(
                        {
                            "file": rel,
                            "line": link["line"],
                            "target": target,
                            "anchor": fragment,
                            "target_line": a,
                            "target_text": short_snippet(target_text),
                            "scope": scope,
                        }
                    )
                    findings.append(
                        finding(
                            "anchor_implausible",
                            "warning",
                            f"line anchor #{fragment} is in range but does not point at a declaration, doc comment, or nearby declaration (advisory)",
                            file=rel,
                            line=link["line"],
                            column=link.get("column"),
                            target=target,
                            anchor=fragment,
                            target_line=a,
                            target_text=short_snippet(target_text),
                            scope=scope,
                        )
                    )
                continue

            # --- malformed #L-like fragments ---
            if re.match(r"^[Ll]\d", fragment):
                findings.append(
                    finding(
                        "anchor_malformed",
                        "warning",
                        f"unrecognized line-anchor syntax #{fragment}; expected #Lnn or #Lnn-Lmm",
                        file=rel,
                        line=link["line"],
                        target=target,
                        anchor=fragment,
                        scope=scope,
                    )
                )
                continue

            # --- heading anchors ---
            if resolved.suffix.lower() == ".md" and resolved.is_file():
                stats["heading_anchors_checked"] += 1
                slugs = cache.slugs(resolved) or []
                ok = fragment in slugs
                heading_checks.append(
                    {
                        "file": rel,
                        "line": link["line"],
                        "target": target,
                        "anchor": fragment,
                        "resolved": ok,
                        "scope": scope,
                    }
                )
                if not ok:
                    stats["heading_anchors_unresolved"] += 1
                    findings.append(
                        finding(
                            "anchor_heading_unresolved",
                            "error",
                            f"heading anchor #{fragment} was not found in target Markdown (GitHub slug lookup)",
                            file=rel,
                            line=link["line"],
                            column=link.get("column"),
                            target=target,
                            anchor=fragment,
                            scope=scope,
                        )
                    )
            else:
                stats["other_fragments"] += 1
                findings.append(
                    finding(
                        "anchor_unverifiable",
                        "warning",
                        f"fragment #{fragment} targets a non-Markdown file and cannot be verified",
                        file=rel,
                        line=link["line"],
                        target=target,
                        anchor=fragment,
                        scope=scope,
                    )
                )

    stats["by_kind"] = by_kind
    section = {
        "stats": stats,
        "errors": [f for f in findings if f["severity"] == "error"],
        "warnings": [f for f in findings if f["severity"] == "warning"],
        "heading_anchors": heading_checks,
        "anchor_warnings": anchor_warnings,
        "files_with_findings": sorted({f["file"] for f in findings if "file" in f}),
    }
    return section, findings


# ----- GFM table audit -----------------------------------------------------


def is_table_delimiter(line: str) -> bool:
    s = line.strip()
    if "|" not in s:
        return False
    if any(ch not in "|-: \t" for ch in s):
        return False
    parts = s.split("|")
    if s.startswith("|"):
        parts = parts[1:]
    if s.endswith("|"):
        parts = parts[:-1]
    if not parts:
        return False
    return all(re.fullmatch(r"\s*:?-+:?\s*", p) for p in parts)


def scan_table_row_math(raw_line: str) -> dict[str, Any]:
    """Find math spans and pipes inside them in one GFM table row."""
    s = mask_inline_code(raw_line)
    n = len(s)
    spans: list[dict[str, Any]] = []
    issues: list[dict[str, Any]] = []
    escaped_pipes: list[dict[str, Any]] = []
    i = 0
    while i < n:
        if s[i] != "$" or is_escaped(s, i):
            i += 1
            continue
        if i + 1 < n and s[i + 1] == "$" and not is_escaped(s, i + 1):
            close = s.find("$$", i + 2)
            if close != -1:
                body = s[i + 2 : close]
                spans.append({"start": i + 1, "end": close + 2, "body": body, "display": True})
                i = close + 2
                continue
            i += 2
            continue
        j = i + 1
        while j < n:
            if s[j] == "$" and not is_escaped(s, j):
                break
            j += 1
        if j < n:
            body = s[i + 1 : j]
            spans.append({"start": i + 1, "end": j + 1, "body": body, "display": False})
            i = j + 1
        else:
            i += 1
    for span in spans:
        body = span["body"]
        for k, ch in enumerate(body):
            if ch != "|":
                continue
            col = span["start"] + 1 + k  # 1-based column of the pipe in masked row
            if backslash_run_before(body, k) % 2 == 0:
                issues.append(
                    {
                        "column": col,
                        "math_span": "$" + body + "$",
                        "display_math": span["display"],
                    }
                )
            else:
                escaped_pipes.append(
                    {
                        "column": col,
                        "math_span": "$" + body + "$",
                        "display_math": span["display"],
                    }
                )
    dollar_count = sum(1 for idx, ch in enumerate(s) if ch == "$" and not is_escaped(s, idx))
    return {
        "unmasked_inline_code": False,
        "inline_code_masked": True,
        "math_spans": spans,
        "math_span_count": len(spans),
        "issues": issues,
        "escaped_pipes": escaped_pipes,
        "unescaped_pipe_count": len(issues),
        "escaped_pipe_count": len(escaped_pipes),
        "unbalanced_dollars": bool(dollar_count % 2),
        "dollar_count": dollar_count,
    }


def audit_tables(
    docs: dict[str, MdDoc],
    changed_md: set[str],
) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    findings: list[dict[str, Any]] = []
    stats: dict[str, Any] = {
        "markdown_files_audited": len(docs),
        "tables": 0,
        "rows": 0,
        "header_rows": 0,
        "body_rows": 0,
        "math_spans": 0,
        "unescaped_math_pipes": 0,
        "escaped_math_pipes": 0,
        "unbalanced_math_rows": 0,
    }
    tables: list[dict[str, Any]] = []
    for rel in sorted(docs):
        doc = docs[rel]
        scope = "changed" if rel in changed_md else "existing"
        masked = doc.masked_lines
        n = len(masked)
        i = 0
        while i < n:
            if (
                i + 1 < n
                and "|" in masked[i]
                and is_table_delimiter(masked[i + 1])
            ):
                start = i
                rows: list[tuple[int, str]] = [(i, "header")]
                j = i + 2
                while j < n:
                    s = masked[j]
                    if not s.strip() or "|" not in s:
                        break
                    if s.lstrip().startswith("#"):
                        break
                    if is_table_delimiter(s):
                        break
                    if j + 1 < n and is_table_delimiter(masked[j + 1]):
                        break
                    rows.append((j, "body"))
                    j += 1
                table_info = {
                    "file": rel,
                    "line": start + 1,
                    "rows": len(rows),
                    "scope": scope,
                    "issues": [],
                }
                stats["tables"] += 1
                for row_idx, role in rows:
                    stats["rows"] += 1
                    if role == "header":
                        stats["header_rows"] += 1
                    else:
                        stats["body_rows"] += 1
                    raw = doc.lines[row_idx]
                    result = scan_table_row_math(raw)
                    stats["math_spans"] += result["math_span_count"]
                    for issue in result["issues"]:
                        stats["unescaped_math_pipes"] += 1
                        msg = (
                            "unescaped ASCII '|' inside $...$ math in a GFM table row; "
                            "use \\lvert / \\rvert for absolute values and \\mid / \\nmid for divisibility"
                        )
                        table_info["issues"].append(
                            {"line": row_idx + 1, "role": role, **issue}
                        )
                        findings.append(
                            finding(
                                "table_math_pipe",
                                "error",
                                msg,
                                file=rel,
                                line=row_idx + 1,
                                column=issue["column"],
                                row_role=role,
                                math_span=issue["math_span"],
                                snippet=short_snippet(raw),
                                scope=scope,
                            )
                        )
                    for issue in result["escaped_pipes"]:
                        stats["escaped_math_pipes"] += 1
                        table_info["issues"].append(
                            {"line": row_idx + 1, "role": role, "escaped": True, **issue}
                        )
                        findings.append(
                            finding(
                                "table_math_escaped_pipe",
                                "warning",
                                "escaped '\\|' inside $...$ math in a GFM table row; prefer \\lvert / \\rvert or \\mid / \\nmid",
                                file=rel,
                                line=row_idx + 1,
                                column=issue["column"],
                                row_role=role,
                                math_span=issue["math_span"],
                                snippet=short_snippet(raw),
                                scope=scope,
                            )
                        )
                    if result["unbalanced_dollars"]:
                        stats["unbalanced_math_rows"] += 1
                        table_info["issues"].append({"line": row_idx + 1, "role": role, "unbalanced_dollars": True})
                        findings.append(
                            finding(
                                "table_unbalanced_math",
                                "warning",
                                "unbalanced '$' math delimiter(s) in a GFM table row; math spans on this row could not be fully checked",
                                file=rel,
                                line=row_idx + 1,
                                row_role=role,
                                snippet=short_snippet(raw),
                                scope=scope,
                            )
                        )
                tables.append(table_info)
                i = j
            else:
                i += 1
    section = {
        "stats": stats,
        "tables": tables,
        "errors": [f for f in findings if f["severity"] == "error"],
        "warnings": [f for f in findings if f["severity"] == "warning"],
    }
    return section, findings


# ----- Mermaid audit -------------------------------------------------------


def audit_mermaid(docs: dict[str, MdDoc], changed_md: set[str]) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    findings: list[dict[str, Any]] = []
    stats: dict[str, Any] = {
        "markdown_files_audited": len(docs),
        "mermaid_blocks": 0,
        "html_tag_issues": 0,
        "raw_newline_issues": 0,
    }
    blocks: list[dict[str, Any]] = []
    for rel in sorted(docs):
        doc = docs[rel]
        scope = "changed" if rel in changed_md else "existing"
        for fence in doc.fences:
            if fence["lang"] != "mermaid":
                continue
            stats["mermaid_blocks"] += 1
            content = fence["content"]
            content_start = fence["content_start_line"]
            block = "\n".join(content)
            block_findings: list[dict[str, Any]] = []

            # HTML tags anywhere in the Mermaid block.
            for m in HTML_TAG_RE.finditer(block):
                tag_name = m.group(1).lower()
                if tag_name not in HTML_TAG_NAMES:
                    continue
                line = content_start + block[: m.start()].count("\n")
                stats["html_tag_issues"] += 1
                snippet = short_snippet(block.split("\n")[line - content_start])
                f = finding(
                    "mermaid_html",
                    "error",
                    f"prohibited HTML tag {m.group(0)!r} in Mermaid; use Mermaid-native labels/`\\n` instead",
                    file=rel,
                    line=line,
                    column=1,
                    tag=m.group(0),
                    snippet=snippet,
                    scope=scope,
                )
                block_findings.append(f)
                findings.append(f)

            # Raw newlines inside quoted strings / bracketed node labels.
            in_quote = False
            quote_start: int | None = None
            quote_reported = False
            bracket_stack: list[tuple[str, int]] = []
            reported_brackets: set[tuple[int, str]] = set()
            in_directive = False
            for off, line in enumerate(content):
                lineno = content_start + off
                if in_directive:
                    if "}%%" in line:
                        in_directive = False
                    continue
                stripped = line.lstrip()
                if stripped.startswith("%%{") and "}%%" not in stripped:
                    in_directive = True
                    continue
                i = 0
                ln = len(line)
                while i < ln:
                    c = line[i]
                    if in_quote:
                        if c == "\\" and i + 1 < ln:
                            i += 2
                            continue
                        if c == '"':
                            in_quote = False
                            quote_start = None
                            quote_reported = False
                        i += 1
                        continue
                    if c == '"':
                        in_quote = True
                        quote_start = lineno
                        quote_reported = False
                        i += 1
                        continue
                    if c == "%" and i + 1 < ln and line[i + 1] == "%":
                        break  # Mermaid comment to end of line
                    if c in "[({":
                        bracket_stack.append((c, lineno))
                        i += 1
                        continue
                    if c in "])}":
                        if bracket_stack:
                            bracket_stack.pop()
                        i += 1
                        continue
                    i += 1
                # End of line: anything still open spans a raw newline.
                if in_quote and not quote_reported:
                    quote_reported = True
                    stats["raw_newline_issues"] += 1
                    snippet = short_snippet(line)
                    f = finding(
                        "mermaid_raw_newline",
                        "error",
                        "raw newline inside a quoted Mermaid label/string; use the two-character escape `\\n` instead",
                        file=rel,
                        line=quote_start or lineno,
                        column=1,
                        label_kind="quoted",
                        snippet=snippet,
                        scope=scope,
                    )
                    block_findings.append(f)
                    findings.append(f)
                if bracket_stack and not in_quote:
                    for opener, open_line in list(bracket_stack):
                        key = (open_line, opener)
                        if key in reported_brackets:
                            continue
                        reported_brackets.add(key)
                        stats["raw_newline_issues"] += 1
                        snippet = short_snippet(line)
                        f = finding(
                            "mermaid_raw_newline",
                            "error",
                            f"raw newline inside a bracketed Mermaid label opened with '{opener}' on line {open_line}; keep the label on one line or use a quoted label with `\\n` escapes",
                            file=rel,
                            line=open_line,
                            column=1,
                            label_kind="bracket",
                            opener=opener,
                            snippet=snippet,
                            scope=scope,
                        )
                        block_findings.append(f)
                        findings.append(f)
            blocks.append(
                {
                    "file": rel,
                    "start_line": fence["start_line"],
                    "end_line": fence["end_line"],
                    "lines": len(content),
                    "scope": scope,
                    "issues": block_findings,
                }
            )
    section = {
        "stats": stats,
        "blocks": blocks,
        "errors": [f for f in findings if f["severity"] == "error"],
        "warnings": [f for f in findings if f["severity"] == "warning"],
    }
    return section, findings


# ----- Lean compilation / axiom audit --------------------------------------


def parse_axiom_output(text: str) -> list[dict[str, Any]]:
    clean = ANSI_RE.sub("", text)
    flat = re.sub(r"\s+", " ", clean)
    found: list[tuple[int, dict[str, Any]]] = []
    for m in re.finditer(r"'(.+?)' depends on axioms: \[([^\]]*)\]", flat):
        axioms = [a.strip() for a in m.group(2).split(",") if a.strip()]
        found.append(
            (
                m.start(),
                {
                    "name": m.group(1),
                    "axioms": axioms,
                    "depends": True,
                    "raw": m.group(0),
                },
            )
        )
    for m in re.finditer(r"'(.+?)' does not depend on any axioms", flat):
        found.append(
            (
                m.start(),
                {
                    "name": m.group(1),
                    "axioms": [],
                    "depends": False,
                    "raw": m.group(0),
                },
            )
        )
    found.sort(key=lambda x: x[0])
    return [item for _, item in found]


def parse_lean_messages(text: str) -> tuple[list[str], list[str]]:
    clean = ANSI_RE.sub("", text)
    warnings: list[str] = []
    errors: list[str] = []
    for line in clean.splitlines():
        if "declaration uses 'sorry'" in line:
            warnings.append(line.strip())
        elif re.search(r"\bwarning:", line):
            warnings.append(line.strip())
        elif re.search(r"\berror:", line):
            errors.append(line.strip())
    # De-duplicate while preserving order.
    warnings = list(dict.fromkeys(warnings))
    errors = list(dict.fromkeys(errors))
    return warnings, errors


def audit_lean_compile(
    repo: Path,
    lean_exe: Path | None,
    lean_timeout: float,
    changed_lean: list[str],
    logs_dir: Path,
    compile_enabled: bool,
) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    findings: list[dict[str, Any]] = []
    files: list[dict[str, Any]] = []
    skip_reason: str | None = None
    if not compile_enabled:
        skip_reason = "disabled by --no-compile"
    elif lean_exe is None or not lean_exe.is_file():
        skip_reason = f"lean executable not found: {lean_exe}"
        findings.append(
            finding(
                "lean_compile_setup",
                "error",
                f"cannot compile Lean files: {skip_reason}",
            )
        )

    lean_version = None
    if lean_exe is not None and lean_exe.is_file():
        rc, out, err = run_cmd([str(lean_exe), "--version"], cwd=repo, timeout=60)
        text = out.decode("utf-8", "replace") + err.decode("utf-8", "replace")
        lean_version = (text.strip().splitlines() or [""])[0] if rc == 0 else None
        if rc != 0:
            findings.append(
                finding("lean_compile_setup", "error", f"lean --version failed (exit {rc}): {text.strip()[:300]}")
            )

    logs_dir.mkdir(parents=True, exist_ok=True)
    any_disallowed: list[dict[str, Any]] = []
    all_axiom_sets: set[tuple[str, ...]] = set()
    all_reports = 0

    for rel in changed_lean:
        path = repo / rel
        if not path.is_file():
            findings.append(finding("lean_compile", "error", "changed Lean file is missing", file=rel))
            continue
        text = read_text(path) or ""
        source_text = text
        masked_source, _ = strip_lean_comments(source_text)
        source_commands = lean_print_axioms_commands(masked_source)
        entry: dict[str, Any] = {
            "file": rel,
            "sha256_before": None,
            "sha256_after": None,
            "lines": len(text.splitlines()),
            "source_print_axioms_commands": len(source_commands),
            "source_print_axioms": source_commands,
            "attempts": 0,
            "exit_code": None,
            "timed_out": False,
            "duration_sec": None,
            "compile_skipped": False,
            "skip_reason": skip_reason,
            "log_path": None,
            "warnings": [],
            "errors": [],
            "axiom_reports": [],
            "reported_axioms": 0,
            "disallowed_axioms": [],
            "changed_during_compile": False,
            "source_command_mismatch": False,
        }
        if skip_reason is not None:
            entry["compile_skipped"] = True
            files.append(entry)
            continue

        assert lean_exe is not None
        max_attempts = 2
        attempt = 0
        before = sha256_file(path)
        after = before
        stdout = ""
        stderr = ""
        exit_code: int | None = None
        timed_out = False
        duration = 0.0
        while attempt < max_attempts:
            attempt += 1
            before = sha256_file(path)
            t0 = time.monotonic()
            rc, out_b, err_b = run_cmd([str(lean_exe), str(path.resolve())], cwd=repo, timeout=lean_timeout)
            duration = time.monotonic() - t0
            stdout = out_b.decode("utf-8", "replace")
            stderr = err_b.decode("utf-8", "replace")
            exit_code = rc
            timed_out = rc is None and "[timeout]" in stderr
            after = sha256_file(path)
            if before == after or attempt >= max_attempts:
                break
        entry["attempts"] = attempt
        entry["sha256_before"] = before
        entry["sha256_after"] = after
        entry["lines"] = len((read_text(path) or "").splitlines())
        entry["exit_code"] = exit_code
        entry["timed_out"] = timed_out
        entry["duration_sec"] = round(duration, 3)
        entry["changed_during_compile"] = before != after
        combined = stdout + "\n" + stderr
        warnings, errors = parse_lean_messages(combined)
        reports = parse_axiom_output(combined)
        entry["warnings"] = warnings
        entry["errors"] = errors
        entry["axiom_reports"] = reports
        entry["reported_axioms"] = len(reports)
        entry["source_command_mismatch"] = len(reports) != len(source_commands)

        # Save full log.
        safe_name = re.sub(r"[^A-Za-z0-9._-]", "__", rel)
        log_path = logs_dir / (safe_name + ".log")
        log_path.write_text(
            "\n".join(
                [
                    f"file: {rel}",
                    f"command: {lean_exe} {path.resolve()}",
                    f"attempts: {attempt}",
                    f"sha256_before: {before}",
                    f"sha256_after: {after}",
                    f"exit_code: {exit_code}",
                    f"timed_out: {timed_out}",
                    f"duration_sec: {round(duration, 3)}",
                    "--- stdout ---",
                    stdout,
                    "--- stderr ---",
                    stderr,
                    "",
                ]
            ),
            encoding="utf-8",
        )
        entry["log_path"] = log_path.relative_to(logs_dir.parent).as_posix() if logs_dir.parent in log_path.parents else str(log_path)

        # Findings for this file.
        if timed_out:
            findings.append(
                finding(
                    "lean_compile_timeout",
                    "error",
                    f"Lean compilation timed out after {lean_timeout:g}s",
                    file=rel,
                    log_path=entry["log_path"],
                )
            )
        elif exit_code != 0:
            detail = errors[0] if errors else (stderr.strip().splitlines()[-1] if stderr.strip() else "no compiler output")
            findings.append(
                finding(
                    "lean_compile_failed",
                    "error",
                    f"Lean compilation failed with exit code {exit_code}: {short_snippet(detail, 300)}",
                    file=rel,
                    exit_code=exit_code,
                    log_path=entry["log_path"],
                )
            )
        elif errors:
            findings.append(
                finding(
                    "lean_error_output",
                    "error",
                    f"Lean emitted error text despite exit code 0: {short_snippet(errors[0], 300)}",
                    file=rel,
                    log_path=entry["log_path"],
                )
            )
        for warning in warnings:
            if "declaration uses 'sorry'" in warning:
                findings.append(
                    finding(
                        "lean_sorry_warning",
                        "error",
                        f"Lean reports a declaration using 'sorry': {short_snippet(warning, 300)}",
                        file=rel,
                        log_path=entry["log_path"],
                    )
                )
            else:
                findings.append(
                    finding(
                        "lean_warning",
                        "warning",
                        f"Lean warning: {short_snippet(warning, 300)}",
                        file=rel,
                        log_path=entry["log_path"],
                    )
                )

        disallowed_for_file: list[dict[str, Any]] = []
        for report in reports:
            all_axiom_sets.add(tuple(report["axioms"]))
            all_reports += 1
            bad = [a for a in report["axioms"] if a not in ALLOWED_AXIOMS]
            report["allowed"] = not bad
            report["disallowed"] = bad
            if bad:
                disallowed_for_file.append(report)
                any_disallowed.append({"file": rel, **report})
                findings.append(
                    finding(
                        "lean_disallowed_axiom",
                        "error",
                        f"#print axioms '{report['name']}' reports axiom(s) outside [propext, Classical.choice, Quot.sound]: {', '.join(bad)}",
                        file=rel,
                        theorem=report["name"],
                        axioms=report["axioms"],
                        disallowed_axioms=bad,
                        log_path=entry["log_path"],
                    )
                )
        entry["disallowed_axioms"] = disallowed_for_file

        if len(source_commands) == 0:
            findings.append(
                finding(
                    "lean_no_print_axioms",
                    "warning",
                    "no '#print axioms' command found in this changed Lean file; axiom footprint is not self-reported",
                    file=rel,
                )
            )
        elif len(reports) != len(source_commands):
            findings.append(
                finding(
                    "lean_axiom_report_mismatch",
                    "warning",
                    f"source contains {len(source_commands)} '#print axioms' command(s) but compiler emitted {len(reports)} report(s)",
                    file=rel,
                    source_commands=len(source_commands),
                    reports=len(reports),
                    log_path=entry["log_path"],
                )
            )
        if before != after:
            findings.append(
                finding(
                    "lean_changed_during_compile",
                    "warning",
                    "file content changed while it was being compiled (after one retry); compile results refer to the recorded sha256 and may be stale",
                    file=rel,
                    sha256_before=before,
                    sha256_after=after,
                )
            )
        files.append(entry)

    if skip_reason is not None:
        if compile_enabled:
            # setup failure already reported
            pass
        else:
            findings.append(
                finding(
                    "lean_compile_skipped",
                    "warning",
                    "Lean compilation skipped (--no-compile); axiom footprints are not verified in this run",
                )
            )

    section = {
        "compile_skipped": skip_reason is not None,
        "skip_reason": skip_reason,
        "lean_exe": str(lean_exe) if lean_exe is not None else None,
        "lean_version": lean_version,
        "lean_timeout_sec": lean_timeout,
        "allowed_axioms": list(ALLOWED_AXIOMS),
        "files": files,
        "reports_total": all_reports,
        "distinct_axiom_sets": [list(s) for s in sorted(all_axiom_sets)],
        "disallowed_reports": any_disallowed,
        "all_reports_allowed": not any_disallowed,
        "logs_dir": str(logs_dir),
    }
    return section, findings


# ----- Historical read-only files ------------------------------------------


def audit_historical(repo: Path, base: str, statuses: list[dict[str, Any]]) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    findings: list[dict[str, Any]] = []
    files: list[dict[str, Any]] = []
    for rel in LEGACY_READONLY:
        path = repo / rel
        exists = path.is_file()
        text = read_text(path) if exists else None
        rc1, out1, err1 = git(repo, "diff", "--name-only", base, "--", rel)
        rc2, out2, err2 = git(repo, "diff", "--name-only", "HEAD", "--", rel)
        related_status = [e for e in statuses if e.get("path") == rel or e.get("old_path") == rel]
        diff_empty = rc1 == 0 and rc2 == 0 and out1.strip() == "" and out2.strip() == ""
        status_clean = not related_status
        ok = exists and diff_empty and status_clean
        entry = {
            "file": rel,
            "exists": exists,
            "lines": len(text.splitlines()) if text is not None else None,
            "sha256": sha256_file(path) if exists else None,
            "diff_vs_base_empty": rc1 == 0 and out1.strip() == "",
            "diff_vs_HEAD_empty": rc2 == 0 and out2.strip() == "",
            "git_diff_empty": diff_empty,
            "status_clean": status_clean,
            "status_entries": related_status,
            "ok": ok,
        }
        files.append(entry)
        if not exists:
            findings.append(
                finding(
                    "historical_file_missing",
                    "error",
                    f"historically read-only file is missing: {rel}",
                    file=rel,
                )
            )
        elif not ok:
            details = []
            if not entry["diff_vs_base_empty"]:
                details.append(f"git diff {base} -- {rel} not empty")
            if not entry["diff_vs_HEAD_empty"]:
                details.append(f"git diff HEAD -- {rel} not empty")
            if related_status:
                details.append(f"git status entries: {[e['status'] for e in related_status]}")
            findings.append(
                finding(
                    "historical_file_modified",
                    "error",
                    "historically read-only file must have an empty git diff: " + "; ".join(details),
                    file=rel,
                    status_entries=related_status,
                )
            )
    section = {"files": files, "ok": not findings}
    return section, findings


# ----- git diff --check ----------------------------------------------------


DIFF_CHECK_COMMANDS: list[tuple[str, list[str]]] = [
    ("worktree_vs_index", ["diff", "--check"]),
    ("index_vs_HEAD", ["diff", "--cached", "--check"]),
]


def audit_diff_check(repo: Path, base: str) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    findings: list[dict[str, Any]] = []
    runs: list[dict[str, Any]] = []
    checks: list[tuple[str, list[str]]] = list(DIFF_CHECK_COMMANDS) + [
        (f"base({base})_vs_worktree", ["diff", "--check", base])
    ]
    seen_commands: set[tuple[str, ...]] = set()
    for name, args in checks:
        key = tuple(args)
        if key in seen_commands:
            continue
        seen_commands.add(key)
        rc, out, err = git(repo, *args)
        runs.append(
            {
                "name": name,
                "command": "git " + " ".join(args),
                "exit_code": rc,
                "stdout": out,
                "stderr": err,
            }
        )
        if out.strip():
            for line in out.splitlines():
                if not line.strip():
                    continue
                m = re.match(r"^(.*?):(\d+): (.*)$", line)
                if m:
                    findings.append(
                        finding(
                            "git_diff_check",
                            "error",
                            m.group(3),
                            file=m.group(1),
                            line=int(m.group(2)),
                            command="git " + " ".join(args),
                        )
                    )
                else:
                    findings.append(
                        finding(
                            "git_diff_check",
                            "error",
                            line.strip(),
                            command="git " + " ".join(args),
                        )
                    )
        elif rc != 0:
            findings.append(
                finding(
                    "git_diff_check",
                    "error",
                    f"git {' '.join(args)} failed with exit code {rc}: {short_snippet(err, 300)}",
                    command="git " + " ".join(args),
                )
            )
    section = {
        "ok": not findings,
        "runs": runs,
        "errors": [f for f in findings if f["severity"] == "error"],
    }
    return section, findings


# ---------------------------------------------------------------------------
# Self-tests
# ---------------------------------------------------------------------------


def run_self_tests() -> int:
    failures: list[str] = []

    def check(name: str, condition: bool, detail: str = "") -> None:
        if not condition:
            failures.append(f"{name}: {detail}" if detail else name)

    # 1. Lean comment stripping.
    src = (
        "-- sorry axiom native_decide\n"
        "theorem t : True := by\n"
        "  /- outer /- nested sorry -/ still axiom -/\n"
        "  trivial\n"
    )
    masked, unclosed = strip_lean_comments(src)
    present = [term for term, pat in FORBIDDEN_TERMS if pat.search(masked)]
    check("lean: comments stripped", present == [] and unclosed is None, f"present={present} unclosed={unclosed}")
    src2 = src + "theorem u : True := by\n  native_decide\n"
    masked2, _ = strip_lean_comments(src2)
    present2 = [term for term, pat in FORBIDDEN_TERMS if pat.search(masked2)]
    check("lean: real forbidden token found", present2 == ["native_decide"], f"present={present2}")
    src3 = 'def s := "-- not a comment sorry"\n'
    masked3, _ = strip_lean_comments(src3)
    check("lean: string preserved", "sorry" in masked3, "string content was stripped")
    src4 = "theorem a : True := by\n  trivial\n/- unclosed"
    masked4, unclosed4 = strip_lean_comments(src4)
    check("lean: unclosed comment flagged", unclosed4 is not None, "unclosed comment not reported")

    # 2. Table math pipes.
    row_ok = r"| $\lvert x \rvert$ | $a \mid b$ | $x$ | $y$ |"
    r = scan_table_row_math(row_ok)
    check("table: clean row", r["unescaped_pipe_count"] == 0 and r["math_span_count"] == 4, repr(r))
    row_bad = r"| $|x|$ | $\lvert y \rvert$ |"
    r = scan_table_row_math(row_bad)
    check(
        "table: unescaped pipes in abs value",
        r["unescaped_pipe_count"] == 2 and r["math_span_count"] == 2,
        repr(r),
    )
    row_sep = "| alpha | beta | gamma |"
    r = scan_table_row_math(row_sep)
    check("table: separators not flagged", r["unescaped_pipe_count"] == 0 and r["math_span_count"] == 0, repr(r))
    row_esc = r"| $\|x\|$ |"
    r = scan_table_row_math(row_esc)
    check(
        "table: escaped pipe is warning not error",
        r["unescaped_pipe_count"] == 0 and r["escaped_pipe_count"] == 2,
        repr(r),
    )
    row_code = "| `$|x|$` | plain |"
    r = scan_table_row_math(row_code)
    check("table: inline code masked", r["unescaped_pipe_count"] == 0 and r["math_span_count"] == 0, repr(r))
    row_unbal = "| $|x| | plain |"
    r = scan_table_row_math(row_unbal)
    check("table: unbalanced dollars", r["unbalanced_dollars"] and r["unescaped_pipe_count"] == 0, repr(r))
    check(
        "table: delimiter detection",
        is_table_delimiter("|---|---|") and is_table_delimiter("| :---: | --- |") and not is_table_delimiter("| a | b |"),
        "delimiter detection wrong",
    )

    # 3. Mermaid.
    md_text = (
        "```mermaid\n"
        "flowchart TD\n"
        '    A["line1\n'
        'line2"]\n'
        '    B["x<br/>y"]\n'
        '    C["ok\\nline"]\n'
        "    D[raw\n"
        "label]\n"
        "```\n"
    )
    doc = build_md_doc("x.md", Path("x.md"), md_text)
    _section, mfindings = audit_mermaid({"x.md": doc}, {"x.md"})
    kinds = [f["category"] for f in mfindings]
    check(
        "mermaid: html + raw newlines",
        kinds.count("mermaid_html") == 1
        and kinds.count("mermaid_raw_newline") == 2
        and any(f.get("label_kind") == "quoted" for f in mfindings)
        and any(f.get("label_kind") == "bracket" for f in mfindings),
        repr(mfindings),
    )

    # 4. Slugs and links.
    check(
        "slug: english theorem",
        github_slug("Theorem 3. Descent of a fundamental solution across Pell curves")
        == "theorem-3-descent-of-a-fundamental-solution-across-pell-curves",
        github_slug("Theorem 3. Descent of a fundamental solution across Pell curves"),
    )
    check(
        "slug: cjk heading",
        github_slug("定理三：跨双曲线基本解下降定理") == "定理三跨双曲线基本解下降定理",
        github_slug("定理三：跨双曲线基本解下降定理"),
    )
    line = 'See [x](<a b.md#L2-L3> "t") and [y](path(1).md#sec).'
    parsed = [(d, img) for d, _c, img in iter_inline_links(line)]
    check(
        "links: destination parsing",
        [d for d, _ in parsed] == ["a b.md#L2-L3", "path(1).md#sec"],
        repr(parsed),
    )

    # 5. Axiom parser.
    out = (
        "'Foo.bar' depends on axioms: [propext,\n"
        " Classical.choice,\n"
        " Quot.sound]\n"
        "'Foo.baz' does not depend on any axioms\n"
    )
    reports = parse_axiom_output(out)
    check(
        "axioms: wrapped parsing",
        len(reports) == 2
        and reports[0]["name"] == "Foo.bar"
        and reports[0]["axioms"] == ["propext", "Classical.choice", "Quot.sound"]
        and reports[1]["axioms"] == [],
        repr(reports),
    )
    bad = parse_axiom_output("'X' depends on axioms: [propext, sorryAx]")
    check("axioms: disallowed detection", bad and bad[0]["axioms"] == ["propext", "sorryAx"], repr(bad))
    check(
        "forbidden: opaque exception is file-scoped",
        lean_term_disposition("opaque", "erdos-364/if/P364FromAlpogeMordellAndFields.lean") == "info"
        and lean_term_disposition("opaque", "erdos-364/if/P364FromAlpogeClaudeABC.lean") == "error"
        and lean_term_disposition("opaque", "erdos-364/if/P364FromAlpogeMordellAndFields.lean", allow_opaque=False) == "error",
        "opaque disposition wrong",
    )

    # 6. Markdown masking.
    md2 = "text\n```python\n[sorry](missing.md)\n```\n<!-- [x](y.md) -->\n[ok](target.md)\n"
    d2 = build_md_doc("m.md", Path("m.md"), md2)
    links = [l["target"] for l in extract_markdown_links(d2) if l["kind"] == "inline"]
    check("markdown: code/comments masked for links", links == ["target.md"], repr(links))

    if failures:
        print("SELF-TEST FAILURES:")
        for f in failures:
            print("  -", f)
        return 1
    print("self-test: all checks passed")
    return 0


# ---------------------------------------------------------------------------
# Summary rendering
# ---------------------------------------------------------------------------


def render_summary(report: dict[str, Any]) -> str:
    r = report
    lines: list[str] = []
    add = lines.append
    counts = r["counts"]
    git_info = r["git"]
    wt = r["working_tree"]
    verdict = r["verdict"]
    add("# GX-Math Repository Audit — Current Snapshot")
    add("")
    add(f"- **Generated:** {r['generated_at']} (local; scan {r['scan_started_at']} → {r['scan_finished_at']})")
    add(f"- **Repository:** `{r['repo_root']}`")
    add(
        f"- **Git:** branch `{git_info['branch']}` · HEAD `{git_info['head_sha'][:12]}` ({git_info['head_subject']}) · "
        f"base `{git_info['base_ref']}` (`{git_info['base_sha'][:12]}`, {git_info['base_selection']})"
    )
    add(
        f"- **Working tree:** {'clean' if wt['clean'] else 'DIRTY'} "
        f"({len(wt['entries'])} status entr{'y' if len(wt['entries']) == 1 else 'ies'}); "
        f"changed files: {len(git_info['changed_files']['all'])} "
        f"(Lean {len(git_info['changed_files']['lean'])}, Markdown {len(git_info['changed_files']['markdown'])}, "
        f"other {len(git_info['changed_files']['other'])})"
    )
    add(f"- **Verdict:** **{verdict['label']}** — errors: **{counts['errors']}**, warnings: **{counts['warnings']}**, info: {counts['info']}")
    if r["final_gate_reasons"]:
        add(f"- **Final gate:** NOT MET — {'; '.join(r['final_gate_reasons'])}")
    else:
        add("- **Final gate:** OK (no errors, working tree clean, Lean compile complete, snapshot stable)")
    add("")
    if not wt["clean"]:
        add("> **In-progress snapshot.** The working tree is not clean, so this report is not a final audit gate. Rerun after the final commit.")
        add("")
    if r.get("files_changed_during_audit"):
        add(
            "> **Audit consistency warning:** these files changed while the audit was running; results may be stale: "
            + ", ".join(f"`{f}`" for f in r["files_changed_during_audit"])
        )
        add("")

    add("## Current findings")
    add("")
    errors = [f for f in r["findings"] if f["severity"] == "error"]
    warnings = [f for f in r["findings"] if f["severity"] == "warning"]
    infos = [f for f in r["findings"] if f["severity"] == "info"]
    if errors:
        add(f"### Errors ({len(errors)})")
        add("")
        add("| # | Category | Location | Message |")
        add("|---|---|---|---|")
        for f in errors:
            loc = f"{f.get('file', '')}:{f['line']}" if f.get("line") is not None else f.get("file", "—")
            msg = f["message"].replace("|", "\\|").replace("\n", " ")
            add(f"| {f['id']} | `{f['category']}` | `{loc}` | {msg} |")
        add("")
    else:
        add("**No errors found in this snapshot.**")
        add("")
    if warnings:
        add(f"### Warnings ({len(warnings)})")
        add("")
        add("| # | Category | Location | Message |")
        add("|---|---|---|---|")
        warn_limit = 80
        for f in warnings[:warn_limit]:
            loc = f"{f.get('file', '')}:{f['line']}" if f.get("line") is not None else f.get("file", "—")
            msg = f["message"].replace("|", "\\|").replace("\n", " ")
            add(f"| {f['id']} | `{f['category']}` | `{loc}` | {msg} |")
        if len(warnings) > warn_limit:
            add(f"| … | | | {len(warnings) - warn_limit} more warning(s) in `audit.json` |")
        add("")
    if infos:
        add(f"### Info ({len(infos)}) — non-blocking")
        add("")
        add("| # | Category | Location | Message |")
        add("|---|---|---|---|")
        for f in infos:
            loc = f"{f.get('file', '')}:{f['line']}" if f.get("line") is not None else f.get("file", "—")
            msg = f["message"].replace("|", "\\|").replace("\n", " ")
            add(f"| {f['id']} | `{f['category']}` | `{loc}` | {msg} |")
        add("")

    # --- Forbidden terms ---
    fl = r["forbidden_terms"]["lean"]
    fm = r["forbidden_terms"]["markdown"]
    add("## 1. Forbidden terms")
    add("")
    add(
        f"- Lean files scanned (new/modified, comments stripped): **{fl['files_scanned']}**; forbidden-term errors: "
        f"**{fl['error_match_count']}**; lead-approved interface markers (info): **{fl['info_match_count']}**."
    )
    add(f"- Terms checked: {', '.join('`' + t + '`' for t, _ in FORBIDDEN_TERMS)}.")
    if fl["legacy_files_excluded"]:
        add(f"- Legacy read-only files excluded from term scan (checked separately): {', '.join('`' + x + '`' for x in fl['legacy_files_excluded'])}")
    for entry in fl["files"]:
        add(
            f"- `{entry['file']}`: {entry['error_match_count']} error match(es)"
            + (f", {entry['info_match_count']} allowed interface marker(s)" if entry['info_match_count'] else "")
            + f"; `#print axioms` commands: {entry['print_axioms_commands']}; lines: {entry['lines']}"
        )
    if fl.get("allowed_interface_markers"):
        add(
            "- Lead-approved `opaque` interface markers (info only; original forbidden list includes `opaque`; allowed in "
            + ", ".join(f"`{p}`" for p in fl.get("opaque_allowlist", []))
            + " only; run with `--strict-opaque` to enforce the original rule):"
        )
        for marker in fl["allowed_interface_markers"]:
            add(f"  - `{marker['file']}:{marker['line']}` — `{marker['term']}`: `{marker['snippet']}`")
    add(
        f"- Markdown prose mentions (new/modified only; informational, **not findings**, after stripping fenced/inline "
        f"code and HTML comments): **{fm['files_scanned']}** files scanned; **{fm['match_count']}** mention(s)."
    )
    if fm["match_count"]:
        parts = ", ".join(f"`{k}`×{v}" for k, v in sorted(fm.get("matches_by_term", {}).items()))
        add(f"  - Mentioned terms: {parts}. Prose may legitimately say 'axiom footprint', 'no sorry', 'not an axiom', or 'no Real'; these do not fail the audit.")
        for entry in fm["files"][:12]:
            locs = ", ".join(f"{m['line']}" for m in entry["matches"])
            add(f"  - `{entry['file']}`: line(s) {locs} ({entry['match_count']} mention(s))")
    add("")

    # --- Links ---
    ls = r["markdown_links"]["stats"]
    add("## 2. Markdown relative links and anchors")
    add("")
    add(
        f"- Markdown files audited: **{ls['markdown_files_audited']}**; links total: **{ls['links_total']}**; "
        f"external skipped: {ls['external_skipped']}; relative targets checked: {ls['relative_targets_checked']}."
    )
    add(
        f"- Line anchors checked: **{ls['line_anchors_checked']}** "
        f"(single {ls['line_anchor_single']}, range {ls['line_anchor_range']}); "
        f"out of range: **{ls['line_anchors_out_of_range']}**; missing targets: **{ls['targets_missing']}**."
    )
    add(
        f"- Heading anchors checked: **{ls['heading_anchors_checked']}**; unresolved: **{ls['heading_anchors_unresolved']}**."
    )
    add(
        "- Lean #L plausibility (advisory): "
        + ", ".join(f"{k}={v}" for k, v in ls["anchor_plausibility"].items())
        + f"; implausible warnings: {ls['anchor_warnings']}."
    )
    if r["markdown_links"]["errors"]:
        add("")
        add("**Link/anchor errors:**")
        for f in r["markdown_links"]["errors"]:
            loc = f"{f.get('file','')}:{f.get('line','?')}"
            add(f"- `{loc}` — {f['message']} (`{f.get('target','')}`)")
    if r["markdown_links"]["warnings"]:
        add("")
        add("**Link/anchor warnings:**")
        for f in r["markdown_links"]["warnings"][:40]:
            loc = f"{f.get('file','')}:{f.get('line','?')}"
            add(f"- `{loc}` — {f['message']} (`{f.get('target','')}`)")
        if len(r["markdown_links"]["warnings"]) > 40:
            add(f"- … {len(r['markdown_links']['warnings']) - 40} more in `audit.json`")
    add("")

    # --- Tables ---
    ts = r["table_pipes"]["stats"]
    add("## 3. GFM table pipe audit")
    add("")
    add(
        f"- Markdown files audited: **{ts['markdown_files_audited']}**; tables: **{ts['tables']}**; rows: **{ts['rows']}** "
        f"(header {ts['header_rows']}, body {ts['body_rows']}); math spans: **{ts['math_spans']}**."
    )
    add(
        f"- Unescaped `|` inside `$...$`: **{ts['unescaped_math_pipes']}** error(s); escaped `\\|` inside math: "
        f"{ts['escaped_math_pipes']} warning(s); unbalanced `$` rows: {ts['unbalanced_math_rows']}."
    )
    if r["table_pipes"]["errors"]:
        add("")
        add("**Table math-pipe errors:**")
        for f in r["table_pipes"]["errors"]:
            add(f"- `{f['file']}:{f['line']}` — {f['message']} (span `{f.get('math_span','')}`)")
    if r["table_pipes"]["warnings"]:
        add("")
        add("**Table warnings:**")
        for f in r["table_pipes"]["warnings"][:30]:
            add(f"- `{f['file']}:{f['line']}` — {f['message']} (span `{f.get('math_span','')}`)")
        if len(r["table_pipes"]["warnings"]) > 30:
            add(f"- … {len(r['table_pipes']['warnings']) - 30} more in `audit.json`")
    else:
        add("- No unescaped `|` inside `$...$` in any table row; legitimate column separators were not flagged.")
    add("")

    # --- Mermaid ---
    ms = r["mermaid"]["stats"]
    add("## 4. Mermaid audit")
    add("")
    add(
        f"- Mermaid blocks audited: **{ms['mermaid_blocks']}** across {ms['markdown_files_audited']} Markdown files; "
        f"HTML-tag issues: **{ms['html_tag_issues']}**; raw-newline issues: **{ms['raw_newline_issues']}**."
    )
    for b in r["mermaid"]["blocks"]:
        add(f"- `{b['file']}:{b['start_line']}` — {b['lines']} line(s), {len(b['issues'])} issue(s)")
    if r["mermaid"]["errors"]:
        add("")
        for f in r["mermaid"]["errors"]:
            add(f"- `{f['file']}:{f['line']}` — {f['message']} (`{f.get('tag','')}`)")
    else:
        add("- No HTML tags or raw newlines inside Mermaid labels were found; `\\n` escapes are accepted.")
    add("")

    # --- Lean ---
    lc = r["lean_compile"]
    add("## 5. Lean compile and `#print axioms`")
    add("")
    add(f"- Lean: `{lc.get('lean_version') or 'not run'}`; executable: `{lc.get('lean_exe')}`")
    if lc.get("compile_skipped"):
        add(f"- **Compilation skipped:** {lc.get('skip_reason')}")
    add("")
    if lc["files"]:
        add("| File | Exit | Time (s) | Attempts | Warnings | `#print axioms` src/reports | Disallowed | Log |")
        add("|---|---|---|---|---|---|---|---|")
        for e in lc["files"]:
            dis = e.get("disallowed_axioms") or []
            exit_s = "skipped" if e.get("compile_skipped") else ("timeout" if e.get("timed_out") else str(e.get("exit_code")))
            log_s = f"`{e.get('log_path')}`" if e.get("log_path") else "—"
            add(
                f"| `{e['file']}` | {exit_s} | {e.get('duration_sec', '—')} | {e.get('attempts', 0)} | "
                f"{len(e.get('warnings', []))} | {e.get('source_print_axioms_commands', 0)}/{e.get('reported_axioms', 0)} | "
                f"{len(dis)} | {log_s} |"
            )
        add("")
        add(
            f"- Reports parsed: **{lc['reports_total']}**; distinct axiom sets: "
            + (", ".join("[" + ", ".join(s) + "]" for s in lc["distinct_axiom_sets"]) if lc["distinct_axiom_sets"] else "—")
        )
        if lc["disallowed_reports"]:
            add("- **Disallowed axiom reports:**")
            for rep in lc["disallowed_reports"]:
                add(f"  - `{rep['file']}` — `{rep['name']}`: [{', '.join(rep['axioms'])}] (disallowed: {', '.join(rep['disallowed'])})")
        else:
            add("- All reported axiom footprints are subsets of `[propext, Classical.choice, Quot.sound]` (or empty).")
        if lc["files"]:
            for e in lc["files"]:
                if e.get("warnings"):
                    add(f"- Warnings in `{e['file']}`: {len(e['warnings'])} (see log)")
    else:
        add("- No new/modified `.lean` files were found.")
    add("")

    # --- Historical ---
    hf = r["historical_files"]
    add("## 6. Historical read-only files")
    add("")
    add("| File | Diff vs base empty | Diff vs HEAD empty | Status clean | In tree | SHA-256 |")
    add("|---|---|---|---|---|---|")
    for e in hf["files"]:
        add(
            f"| `{e['file']}` | {'yes' if e['diff_vs_base_empty'] else 'NO'} | "
            f"{'yes' if e['diff_vs_HEAD_empty'] else 'NO'} | {'yes' if e['status_clean'] else 'NO'} | "
            f"{'yes' if e['exists'] else 'MISSING'} | `{e['sha256'] or '—'}` |"
        )
    add("")
    add(f"- Result: **{'OK — empty git diffs' if hf['ok'] else 'FAILED — see errors'}**.")
    add("")

    # --- Git diff check / tree ---
    dc = r["git_diff_check"]
    add("## 7. `git diff --check` and working tree")
    add("")
    for run in dc["runs"]:
        out = run["stdout"].strip()
        status = "clean" if run["exit_code"] == 0 and not out else f"exit {run['exit_code']}"
        add(f"- `{run['command']}` → **{status}**")
        if out:
            for line in out.splitlines():
                add(f"  - `{line}`")
        if run["stderr"].strip():
            add(f"  - stderr: {short_snippet(run['stderr'].replace(chr(10), ' '), 200)}")
    add("")
    add(f"- Working tree clean: **{'yes' if wt['clean'] else 'NO'}** ({len(wt['entries'])} status entr{'y' if len(wt['entries']) == 1 else 'ies'}).")
    if wt["entries"]:
        add("")
        add("| Status | Path |")
        add("|---|---|")
        for e in wt["entries"]:
            add(f"| `{e['status']}` | `{e['path']}` |")
    if wt["clean"]:
        add("")
        add("- The tree is clean at scan time; rerun after committing all changes to confirm the final gate.")
    add("")

    # --- Changed files inventory ---
    add("## Changed/new files (vs `" + git_info["base_ref"] + "`)")
    add("")
    cf = git_info["changed_files"]
    for category, label in (("lean", "Lean"), ("markdown", "Markdown"), ("other", "Other")):
        add(f"- **{label}** ({len(cf[category])}): " + (", ".join(f"`{p}`" for p in cf[category]) or "—"))
    if git_info["deleted"]:
        add("- **Deleted**: " + ", ".join(f"`{p}`" for p in git_info["deleted"]))
    add("")

    add("## Method notes and limitations")
    add("")
    for note in r["notes"]:
        add(f"- {note}")
    add("")
    add("## Rerun")
    add("")
    add("```powershell")
    add("cd E:\\GDBH\\GX-Math")
    add("python erdos-364/tools/audit_repo.py")
    add("```")
    add("")
    add("Machine-readable results: `E:\\GDBH\\work\\audit\\audit.json`. Lean logs: `E:\\GDBH\\work\\audit\\logs\\`.")
    add("")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------


def all_markdown_rels(repo: Path) -> list[str]:
    out: list[str] = []
    for path in sorted(repo.rglob("*.md")):
        if not path.is_file():
            continue
        if any(part == ".git" for part in path.parts):
            continue
        out.append(rel_posix(repo, path))
    return out


def run_audit(args: argparse.Namespace) -> int:
    started = now_iso()
    repo = Path(args.repo).resolve() if args.repo else Path(__file__).resolve().parents[2]
    if not (repo / ".git").exists():
        print(f"error: {repo} is not a git repository", file=sys.stderr)
        return 2
    out_dir = Path(args.out).resolve() if args.out else (repo.parent / "work" / "audit")
    out_dir.mkdir(parents=True, exist_ok=True)
    logs_dir = out_dir / "logs"
    logs_dir.mkdir(parents=True, exist_ok=True)

    # Lean executable selection.
    lean_candidates: list[Path] = []
    if args.lean:
        lean_candidates.append(Path(args.lean))
    if os.environ.get("LEAN_EXE"):
        lean_candidates.append(Path(os.environ["LEAN_EXE"]))
    lean_candidates.append(DEFAULT_LEAN)
    which_lean = shutil.which("lean")
    if which_lean:
        lean_candidates.append(Path(which_lean))
    lean_exe = next((p for p in lean_candidates if p.is_file()), None)

    statuses = git_status_entries(repo)
    working_tree_clean = len(statuses) == 0
    base_ref, base_sha, base_selection, changes = resolve_base(repo, args.base)
    head_sha = rev_parse(repo, "HEAD") or ""
    rc, branch_out, _ = git(repo, "rev-parse", "--abbrev-ref", "HEAD")
    branch = branch_out.strip() if rc == 0 else "?"
    rc, subject_out, _ = git(repo, "log", "-1", "--format=%s", "HEAD")
    head_subject = subject_out.strip() if rc == 0 else ""
    base_sha = base_sha or (rev_parse(repo, base_ref) or "")

    changed_all = changes["changed"]
    changed_lean = [p for p in changed_all if p.lower().endswith(".lean")]
    changed_md = [p for p in changed_all if p.lower().endswith(".md")]
    changed_other = [p for p in changed_all if not p.lower().endswith((".lean", ".md"))]
    changed_md_set = set(changed_md)
    all_md_rels = all_markdown_rels(repo)

    # Build Markdown docs (all Markdown is audited for links/tables/Mermaid).
    docs: dict[str, MdDoc] = {}
    read_failures: list[dict[str, Any]] = []
    for rel in all_md_rels:
        text = read_text(repo / rel)
        if text is None:
            read_failures.append({"file": rel, "error": "cannot read Markdown file"})
            continue
        docs[rel] = build_md_doc(rel, repo / rel, text)
    changed_md_present = [rel for rel in sorted(changed_md_set) if rel in docs]

    # Snapshot hashes for changed files + all Markdown + legacy files.
    snapshot_rels = sorted(set(all_md_rels) | set(changed_all) | set(LEGACY_READONLY))
    snapshot_before = {rel: sha256_file(repo / rel) for rel in snapshot_rels if (repo / rel).is_file()}

    all_findings: list[dict[str, Any]] = []
    for failure in read_failures:
        all_findings.append(finding("markdown_read", "error", failure["error"], file=failure["file"]))

    # 1. Forbidden terms.
    lean_forbidden_section, f1 = audit_lean_forbidden(repo, changed_lean, allow_opaque=not args.strict_opaque)
    md_forbidden_section, f2 = audit_markdown_forbidden(docs, changed_md_present)
    all_findings.extend(f1)
    all_findings.extend(f2)

    # 2. Links/anchors.
    link_section, f3 = audit_markdown_links(repo, docs, changed_md_set)
    all_findings.extend(f3)

    # 3. Tables.
    table_section, f4 = audit_tables(docs, changed_md_set)
    all_findings.extend(f4)

    # 4. Mermaid.
    mermaid_section, f5 = audit_mermaid(docs, changed_md_set)
    all_findings.extend(f5)

    # 5. Lean compile.
    compile_enabled = not args.no_compile
    lean_section, f6 = audit_lean_compile(
        repo,
        lean_exe,
        args.lean_timeout,
        changed_lean,
        logs_dir,
        compile_enabled,
    )
    all_findings.extend(f6)

    # 6. Historical read-only.
    historical_section, f7 = audit_historical(repo, base_ref, statuses)
    all_findings.extend(f7)

    # 7. git diff --check.
    diffcheck_section, f8 = audit_diff_check(repo, base_ref)
    all_findings.extend(f8)

    # Working tree state (warning only; final gate requires clean).
    wt_section = {
        "clean": working_tree_clean,
        "entries": statuses,
        "entry_count": len(statuses),
    }
    if not working_tree_clean:
        all_findings.append(
            finding(
                "working_tree",
                "warning",
                f"working tree is not clean at scan time ({len(statuses)} status entr{'y' if len(statuses) == 1 else 'ies'}); this is expected for an in-progress snapshot",
            )
        )

    # Snapshot consistency.
    snapshot_after = {rel: sha256_file(repo / rel) for rel in snapshot_rels if (repo / rel).is_file()}
    changed_during = sorted(rel for rel in set(snapshot_before) | set(snapshot_after) if snapshot_before.get(rel) != snapshot_after.get(rel))
    if changed_during:
        all_findings.append(
            finding(
                "audit_integrity",
                "warning",
                "files changed while the audit was running; findings may be stale for: " + ", ".join(changed_during),
                files=changed_during,
            )
        )

    # Order findings deterministically, assign IDs.
    severity_order = {"error": 0, "warning": 1, "info": 2}
    category_order = (
        "forbidden_lean",
        "forbidden_markdown",
        "link_target_missing",
        "anchor_out_of_range",
        "anchor_target_not_file",
        "anchor_target_unreadable",
        "anchor_heading_unresolved",
        "anchor_malformed",
        "link_absolute_path",
        "link_reference_unresolved",
        "anchor_unverifiable",
        "anchor_implausible",
        "table_math_pipe",
        "table_math_escaped_pipe",
        "table_unbalanced_math",
        "mermaid_html",
        "mermaid_raw_newline",
        "lean_compile_setup",
        "lean_compile_timeout",
        "lean_compile_failed",
        "lean_error_output",
        "lean_sorry_warning",
        "lean_disallowed_axiom",
        "lean_warning",
        "lean_no_print_axioms",
        "lean_axiom_report_mismatch",
        "lean_changed_during_compile",
        "lean_compile_skipped",
        "historical_file_missing",
        "historical_file_modified",
        "git_diff_check",
        "working_tree",
        "audit_integrity",
        "markdown_read",
        "forbidden_lean_allowed",
    )
    cat_index = {c: i for i, c in enumerate(category_order)}
    all_findings.sort(
        key=lambda f: (
            severity_order.get(f["severity"], 9),
            cat_index.get(f["category"], 99),
            f.get("file", ""),
            f.get("line", 0),
            f.get("column", 0),
            f["message"],
        )
    )
    for idx, f in enumerate(all_findings, 1):
        f["id"] = f"F{idx:04d}"

    counts = {
        "errors": sum(1 for f in all_findings if f["severity"] == "error"),
        "warnings": sum(1 for f in all_findings if f["severity"] == "warning"),
        "info": sum(1 for f in all_findings if f["severity"] == "info"),
    }
    by_category: dict[str, dict[str, int]] = {}
    for f in all_findings:
        by_category.setdefault(f["category"], {"error": 0, "warning": 0, "info": 0})[f["severity"]] += 1

    final_gate_reasons: list[str] = []
    if counts["errors"]:
        final_gate_reasons.append(f"{counts['errors']} audit error(s)")
    if not working_tree_clean:
        final_gate_reasons.append(f"working tree dirty ({len(statuses)} entries)")
    if lean_section["compile_skipped"]:
        final_gate_reasons.append(f"Lean compile skipped ({lean_section.get('skip_reason')})")
    if changed_during:
        final_gate_reasons.append(f"{len(changed_during)} file(s) changed during audit")
    final_gate_ok = not final_gate_reasons
    if counts["errors"]:
        verdict_label = "FAIL"
    elif final_gate_ok:
        verdict_label = "PASS"
    else:
        verdict_label = "CONTENT PASS (final gate not met)"

    finished = now_iso()
    notes = [
        "Scope: all Markdown files in the repository are audited for links, `#L`/heading anchors, GFM table pipes, and Mermaid labels; changed/new Markdown is marked in findings (link/heading/table/Mermaid scope). Forbidden-term scanning is strict (errors) only for new/modified pure/conditional Lean files after Lean comment stripping; new/modified Markdown prose is scanned informatively only (counts recorded in `forbidden_terms.markdown`, never findings), because docs legitimately state things such as 'standard axiom footprint', 'no sorry', or 'not an axiom'.",
        "Forbidden-term regexes are case-sensitive: \\bsorry\\b, \\badmit\\b, \\baxiom\\b, \\bnative_decide\\b, \\b[Pp]ostulate\\b, \\bunsafe\\b, \\bimplemented_by\\b, \\bextern\\b, \\bopaque\\b, \\bimport\\s+Mathlib\\b, \\bReal\\b. `#print axioms` (plural) is not matched by `axiom`; `Real` requires a standalone identifier. Comment stripping handles nested block comments, line comments, string and char literals; forbidden terms inside string literals would still be reported (conservative).",
        "Lead-approved opaque exception (2026-12-15): the original audit request lists `opaque` among forbidden terms. The lead approved reporting `opaque` in `erdos-364/if/P364FromAlpogeMordellAndFields.lean` as an informational interface marker rather than an error, for that file only; `--strict-opaque` restores the error. Any `opaque` elsewhere is an error. Current snapshot: 0 `opaque` occurrences (the two interface markers were refactored into `structure MITMordellRationalHeight`), so the exception is currently unused; it remains recorded in `forbidden_terms.lean.allowed_interface_markers` if re-introduced. Lean's `#print axioms` footprint is checked independently and remained within [propext, Classical.choice, Quot.sound] (or empty).",
        f"Base selection: {base_selection}. The change set is `git diff --name-status <base>` (committed + staged + unstaged) plus untracked files; deleted files are listed but not audited. Auto base prefers a ref that yields changes (origin/main, origin/master, main, master, HEAD~1, HEAD). Pass --base to pin the comparison.",
        "Lean compilation runs the standalone `lean` binary directly on each new/modified `.lean` file (no Lake/Mathlib), with one automatic retry if the file's sha256 changes mid-compile. Axioms outside [propext, Classical.choice, Quot.sound] in `#print axioms` output are errors; warnings and missing/mismatched `#print axioms` output are reported.",
        "`#L` anchors: out-of-range/missing-target/heading errors are hard errors; 'implausible' anchors are advisory warnings (window of ±4 lines around the anchor must contain a declaration or comment). Heading anchors are matched against GitHub-style heading slugs generated from ATX (and simple setext) headings; heading-anchor links in this repository target Markdown files.",
        "GFM table scan only flags unescaped ASCII `|` inside `$...$`/`$$...$$` math spans; legitimate cell-separator pipes are not flagged. Inline code spans are masked. Escaped `\\|` inside math and rows with unbalanced `$` are warnings.",
        "`git diff --check` is run for worktree-vs-index, index-vs-HEAD, and base-vs-worktree (the last covers committed changes since base). Git's LF/CRLF autocrlf notices on stderr are recorded but not treated as audit errors.",
        "The working tree-clean check and file-stability check are reported as warnings/state, not content errors, so an in-progress snapshot can still be used by doc editors; the final gate requires zero errors, a clean tree, completed Lean compile, and no files changing while the audit runs.",
        "This script is read-only with respect to repository content: it only writes `audit.json`, `summary.md`, and `logs/` under the output directory (default `E:\\GDBH\\work\\audit`).",
    ]

    report: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "tool": SCRIPT_REL,
        "generated_at": finished,
        "scan_started_at": started,
        "scan_finished_at": finished,
        "repo_root": str(repo),
        "git": {
            "branch": branch,
            "head_sha": head_sha,
            "head_subject": head_subject,
            "base_ref": base_ref,
            "base_sha": base_sha,
            "base_selection": base_selection,
            "working_tree_clean": working_tree_clean,
            "status_entries": statuses,
            "diff_entries": changes["diff_entries"],
            "untracked": changes["untracked"],
            "deleted": changes["deleted"],
            "changed_files": {
                "all": changed_all,
                "lean": changed_lean,
                "markdown": changed_md,
                "other": changed_other,
            },
        },
        "config": {
            "lean_exe": str(lean_exe) if lean_exe is not None else None,
            "lean_timeout_sec": args.lean_timeout,
            "compile_enabled": compile_enabled,
            "allowed_axioms": list(ALLOWED_AXIOMS),
            "forbidden_terms": [term for term, _ in FORBIDDEN_TERMS],
            "legacy_readonly": list(LEGACY_READONLY),
        },
        "ok": counts["errors"] == 0,
        "final_gate_ok": final_gate_ok,
        "final_gate_reasons": final_gate_reasons,
        "verdict": {
            "label": verdict_label,
            "errors": counts["errors"],
            "warnings": counts["warnings"],
            "final_gate_ok": final_gate_ok,
        },
        "counts": counts,
        "by_category": by_category,
        "findings": all_findings,
        "forbidden_terms": {"lean": lean_forbidden_section, "markdown": md_forbidden_section},
        "markdown_links": link_section,
        "table_pipes": table_section,
        "mermaid": mermaid_section,
        "lean_compile": lean_section,
        "historical_files": historical_section,
        "git_diff_check": diffcheck_section,
        "working_tree": wt_section,
        "files_changed_during_audit": changed_during,
        "notes": notes,
    }

    audit_path = out_dir / "audit.json"
    summary_path = out_dir / "summary.md"
    audit_path.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    summary_path.write_text(render_summary(report), encoding="utf-8")

    # Console summary.
    print(f"audit: {verdict_label} — errors={counts['errors']} warnings={counts['warnings']} (base {base_ref} @ {base_sha[:12]})")
    print(f"audit: changed: {len(changed_lean)} Lean, {len(changed_md)} Markdown, {len(changed_other)} other; "
          f"working tree {'clean' if working_tree_clean else 'DIRTY (' + str(len(statuses)) + ')'}")
    print(f"audit: reports: {out_dir / 'audit.json'} and {out_dir / 'summary.md'}")
    if changed_during:
        print(f"audit: WARNING files changed during audit: {', '.join(changed_during)}")
    if counts["errors"]:
        print("audit: errors:")
        for f in all_findings:
            if f["severity"] == "error":
                loc = f"{f.get('file','')}:{f.get('line','?')}" if f.get("file") else "-"
                print(f"  {f['id']} [{f['category']}] {loc} {f['message']}")
    return 0 if counts["errors"] == 0 else 1


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Read-only repository audit for GX-Math (links, anchors, GFM tables, Mermaid, forbidden Lean terms, Lean compile, axioms, git diff --check).",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=(
            "Outputs: work/audit/audit.json, work/audit/summary.md, work/audit/logs/*.log\n"
            "Exit codes: 0 = no audit errors; 1 = audit errors; 2 = internal/usage error."
        ),
    )
    p.add_argument("--repo", default=None, help="repository root (default: two levels above this script)")
    p.add_argument("--base", default=None, help="git base ref for new/modified files (default: auto: origin/main, else HEAD~1, else HEAD)")
    p.add_argument("--out", default=None, help="output directory (default: <repo>/../work/audit)")
    p.add_argument("--lean", default=None, help="path to lean executable (default: $LEAN_EXE, then E:\\GDBH\\lean-4.36.0-windows\\bin\\lean.exe, then PATH)")
    p.add_argument("--lean-timeout", type=float, default=1800.0, help="per-file Lean compile timeout in seconds (default 1800)")
    p.add_argument("--no-compile", action="store_true", help="skip Lean compilation (fast doc-only audit; final gate will not pass)")
    p.add_argument(
        "--strict-opaque",
        action="store_true",
        help="treat `opaque` in the lead-approved interface file as a forbidden-term error (disables the default info-only exception)",
    )
    p.add_argument("--self-test", action="store_true", help="run built-in detector self-tests and exit")
    return p


def main(argv: list[str] | None = None) -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
        sys.stderr.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    parser = build_arg_parser()
    args = parser.parse_args(argv)
    if args.self_test:
        return run_self_tests()
    try:
        return run_audit(args)
    except RuntimeError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        print("interrupted", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
