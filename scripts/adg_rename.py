#!/usr/bin/env python3
"""Rename GeoCoq predicates to the names chosen by the ADG foundation.

Reference: https://github.com/ADG-Foundation/ADG-Lib/blob/main/Documentation/Signature/onlypoints.rst

Only predicates whose arguments are in the same order in GeoCoq and in ADG-Lib
are renamed (category "exact", plus "approx" with --include-approx).
Predicates that need a permutation of their arguments ("reorder") are listed
but not renamed yet.

Several GeoCoq predicates share their name with an Ltac tactic (Col, Cong,
Par, Perp, Midpoint, ...). An occurrence of such a name is considered to be
the tactic when it is not applied to arguments (followed by '.', ';', '|',
']' or ')'), unless it occurs in an unfold/Hint/Print-like command or in
constr:(...). Occurrences inside strings are never renamed; occurrences inside
comments are renamed only when they look like terms.

Usage:
  scripts/adg_rename.py                 # dry run: report what would change
  scripts/adg_rename.py --apply         # rewrite the files
  scripts/adg_rename.py --only Col,Cong # restrict to some predicates
  scripts/adg_rename.py --list          # print the mapping table
"""

import argparse
import os
import re
import sys
from collections import defaultdict

# (GeoCoq name, ADG name, arity, category, note)
# category: exact   - same argument order, same meaning
#           approx  - same argument order, meaning differs in degenerate cases
#           reorder - same meaning, arguments must be permuted (perm gives,
#                     for each ADG argument, the index of the GeoCoq argument)
MAPPING = [
    ("Bet", "betweenNonStrict", 3, "exact", ""),
    ("BetS", "between", 3, "exact", ""),
    ("Col", "collinear", 3, "exact", ""),
    ("Cong", "congruent", 4, "exact", ""),
    ("CongA", "congruentAngles", 6, "exact", ""),
    ("Midpoint", "midpoint", 3, "exact", ""),
    ("Out", "onRay", 3, "exact", ""),
    ("TS", "oppositeSides", 4, "exact", ""),
    ("OS", "sameSide", 4, "exact", ""),
    ("Per", "rightAngle", 3, "exact", ""),
    ("Perp", "perpendicular", 4, "exact", ""),
    ("Perp_at", "perpendicularAt", 5, "exact", ""),
    ("Perp2", "perpendicular2", 5, "exact", ""),
    ("Par", "parallel", 4, "exact", ""),
    ("Par_strict", "parallelNonReflexive", 4, "exact", ""),
    ("InAngle", "insideAngle", 4, "exact", ""),
    ("LeA", "lessEqualAngles", 6, "exact", ""),
    ("LtA", "lessThanAngles", 6, "exact", ""),
    ("GeA", "greaterEqualAngles", 6, "exact", ""),
    ("GtA", "greaterThanAngles", 6, "exact", ""),
    ("Le", "lessEqual", 4, "exact", ""),
    ("Lt", "lessThan", 4, "exact", ""),
    ("Ge", "greaterEqual", 4, "exact", ""),
    ("Gt", "greaterThan", 4, "exact", ""),
    ("Acute", "acute", 3, "exact", ""),
    ("Obtuse", "obtuse", 3, "exact", ""),
    ("SumA", "sumAngles", 9, "exact", ""),
    ("SAMS", "sumAnglesLessThanStraightAngle", 6, "exact", ""),
    ("SuppA", "supplementary", 6, "exact", ""),
    ("TriSumA", "sumAnglesTriangleCongruent", 6, "exact", ""),
    ("Defect", "sumAnglesDefect", 6, "exact", ""),
    ("SumS", "sumSegments", 6, "exact", ""),
    ("OnCircle", "onCircle", 3, "exact", ""),
    ("InCircle", "insideCircle", 3, "exact", ""),
    ("InCircleS", "insideCircleStrict", 3, "exact", ""),
    ("OutCircle", "outsideCircle", 3, "exact", ""),
    ("OutCircleS", "outsideCircleStrict", 3, "exact", ""),
    ("Diam", "diameter", 4, "exact", ""),
    ("Concyclic", "concyclic", 4, "exact", ""),
    ("Parallelogram", "parallelogram", 4, "exact", ""),
    ("Parallelogram_strict", "parallelogramNdg", 4, "exact", ""),
    ("Parallelogram_flat", "parallelogramFlat", 4, "exact", ""),
    ("Rhombus", "rhombus", 4, "exact", ""),
    ("Kite", "kite", 4, "exact", ""),
    ("Saccheri", "saccheri", 4, "exact", ""),
    ("Lambert", "lambert", 4, "exact", ""),
    ("ReflectL", "reflectionStrict", 4, "exact", ""),
    ("Reflect", "reflection", 4, "exact", ""),
    ("Perp_bisect", "perpendicularBisector", 4, "exact", ""),
    ("Cong_3", "congruentTriangles", 6, "exact", ""),
    ("CongA_3", "similarTriangles", 6, "exact", ""),
    ("is_orthocenter", "orthocenter", 4, "exact", ""),
    ("is_circumcenter", "circumcenter", 4, "exact", ""),
    ("is_gravity_center", "centroid", 4, "exact", ""),
    ("is_incenter", "incenterNdg", 4, "exact", ""),
    ("equilateral_strict", "equilateralNdg", 3, "exact", ""),
    ("Rectangle", "rectangle", 4, "exact",
     "done by hand: the ADG definition (distinct points) was adopted"),
    ("Square", "square", 4, "exact",
     "done by hand: the ADG definition (distinct points) was adopted"),
    ("Is_on_perp_bisect", "onPerpendicularBisector", 3, "approx",
     "ADG additionally requires P to differ from the midpoint of AB"),
    ("Inter", "intersectionLineLine", 5, "reorder",
     "Inter A1 A2 B1 B2 X = intersectionLineLine(X,A1,A2,B1,B2)", [4, 0, 1, 2, 3]),
]

# Files that use Euclid's signature (Elements/OriginalProofs), where names such
# as Cong, BetS, OS, InAngle, Par denote other predicates, sometimes with another
# argument order. Bridge files mix both signatures and must be handled by hand.
EXCLUDED_DIRS = ["theories/Elements/OriginalProofs"]
EXCLUDED_FILES = [
    "theories/Axioms/euclidean_axioms.v",
    "theories/Axioms/euclidean_area_axioms.v",
    "theories/Elements/area_inconsistent.v",
]
MIXED_FILES = [
    "theories/Elements/euclid_to_tarski.v",
    "theories/Elements/euclid_to_area.v",
    "theories/Main/Meta_theory/Models/tarski_to_euclid.v",
]

EUCLID_SIGNATURE = [
    "theories/Axioms/euclidean_axioms.v",
    "theories/Axioms/euclidean_area_axioms.v",
    "theories/Elements/OriginalProofs/euclidean_defs.v",
]

IDENT = r"[A-Za-z0-9_']"
# Constructors of the standard library with the same name as a predicate
# (Lt and Gt of type comparison): only applied occurrences are renamed.
STDLIB_CONSTRUCTORS = {"Lt", "Gt", "Eq"}
APPLIED = re.compile(r"[ \t]+(?!(in|with|as|at|by|using|end|then|else)\b)[A-Za-z_?(@]")
TACTIC_FOLLOW = re.compile(r"\s*(\.(?![A-Za-z0-9_])|;|\||\]|\)|$)")
# Tokens after which a name is in tactic position.
TACTIC_BEFORE = re.compile(
    r"(^|[.;|\[({]|\|\||:=|=>|\b(all|\d+)\s*:|\b(by|try|repeat|solve|first|progress|now|"
    r"do\s+\d+|abstract|time|timeout\s+\d+|idtac|intuition|firstorder|in|then|else)|"
    r"^\s*[-+*]+)\s*$")
COMMAND_BEFORE = re.compile(
    r"\b(unfold|Unfold|Opaque|Transparent|Arguments|Print|Check|About|Locate|"
    r"Search|Hint\s+Unfold|Hint\s+Resolve|Hint\s+Immediate|Constructors)"
    r"\b[^.;|\[\]()]*$|(constr:\(|@)\s*$")


def code_mask(text):
    """Return a list of 'c' (code), 'm' (comment) or 's' (string) per char."""
    mask = ["c"] * len(text)
    i, depth, n = 0, 0, len(text)
    while i < n:
        if depth == 0 and text[i] == '"':
            j = i + 1
            while j < n:
                if text[j] == '"':
                    if j + 1 < n and text[j + 1] == '"':
                        j += 2
                        continue
                    break
                j += 1
            for k in range(i, min(j + 1, n)):
                mask[k] = "s"
            i = j + 1
            continue
        if text.startswith("(*", i):
            depth += 1
            mask[i] = mask[i + 1] = "m"
            i += 2
            continue
        if depth > 0 and text.startswith("*)", i):
            depth -= 1
            mask[i] = mask[i + 1] = "m"
            i += 2
            continue
        if depth > 0:
            mask[i] = "m"
        i += 1
    return mask


def ltac_shadow_regions(text, name):
    """Regions of Ltac definitions that bind `name` as a parameter."""
    regions = []
    for m in re.finditer(r"\bLtac\s+[\w']+((?:\s+[\w']+)*)\s*:=", text):
        if name in m.group(1).split():
            end = re.compile(r"\.(\s|$)").search(text, m.end())
            regions.append((m.start(), end.end() if end else len(text)))
    return regions


def classify(text, mask, start, end, name, arity, is_tactic, shadows):
    """Decide whether the occurrence text[start:end] of `name` is renamed."""
    if mask[start] == "s":
        return "string"
    if any(a <= start < b for a, b in shadows):
        return "shadowed"
    if mask[start] == "m":
        # In comments, only rename applied predicates such as "Col A B C",
        # not prose such as "Saccheri quadrilateral".
        args = rf"(\s+(\??[A-Z][\w']*|\?\w+|\([^()]*\))){{{arity}}}(?!{IDENT})"
        return "rename" if re.compile(args).match(text, end) else "comment"
    before = text[max(text.rfind("\n", 0, start), start - 200) + 1:start]
    if re.search(r"\bLtac\s+$", before):
        return "tactic"
    if COMMAND_BEFORE.search(before) or before.endswith("."):
        # A qualified name (tarski_axioms.Cong) is never a tactic.
        return "rename"
    if name in STDLIB_CONSTRUCTORS:
        return "rename" if APPLIED.match(text, end) else "stdlib"
    if not is_tactic:
        return "rename"
    sentence = text[max(text.rfind(". ", 0, start), text.rfind(".\n", 0, start)) + 1:start]
    if re.match(r"\s*(#\[[^\]]*\]\s*)?((Local|Global|Program)\s+)*(Definition|Let|Fixpoint|Lemma|Theorem|"
                r"Instance|Notation|Coercion|Example|Remark|Fact|Corollary)\b", sentence):
        # Inside a vernacular command: a term, not a tactic.
        return "rename"
    if TACTIC_FOLLOW.match(text, end):
        # Not applied: the tactic, unless it is an argument of an application.
        line_start = text.rfind("\n", 0, start) + 1
        prev = text[max(line_start, start - 200):start]
        if TACTIC_BEFORE.search(prev) or prev.strip() == "":
            return "tactic"
    return "rename"


def collect_files(root):
    files = []
    for d, _, fs in os.walk(os.path.join(root, "theories")):
        rel = os.path.relpath(d, root)
        if any(rel == e or rel.startswith(e + os.sep) for e in EXCLUDED_DIRS):
            continue
        for f in fs:
            if f.endswith(".v"):
                p = os.path.join(rel, f)
                if p not in EXCLUDED_FILES:
                    files.append(p)
    return sorted(files)


def euclid_names(root, text):
    """Names of Euclid's signature (fields and definitions) imported by `text`."""
    names = set()
    for f in EUCLID_SIGNATURE:
        mod = os.path.splitext(os.path.basename(f))[0]
        imported = re.search(rf"\b(Import|Export)\s+([\w.]+\s+)*?[\w.]*\b{mod}\b", text)
        # Modules of OriginalProofs export Euclid's whole signature.
        if not imported and not (re.search(r"\b(Import|Export)\s+GeoCoq\.Elements\.OriginalProofs\.", text)
                                 and "OriginalProofs" in f or "euclidean_axioms" in f
                                 and re.search(r"\b(Import|Export)\s+GeoCoq\.Elements\.OriginalProofs\.", text)):
            continue
        t = open(os.path.join(root, f), encoding="utf-8").read()
        names.update(re.findall(r"^\s*([A-Za-z_][\w']*)\s*:(?!=)", t, re.M))
        # Manifest fields such as "Col A B C := ..." in a class.
        names.update(re.findall(r"^\s+([A-Za-z_][\w']*)(?:\s+[\w']+)*\s*:=", t, re.M))
        names.update(re.findall(r"\bDefinition\s+([\w']+)", t))
    return names


def ltac_names(texts):
    names = set()
    for t in texts.values():
        names.update(re.findall(r"\bLtac\s+([\w']+)", t))
    return names


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument("--apply", action="store_true", help="rewrite the files")
    ap.add_argument("--only", help="comma separated GeoCoq names to rename")
    ap.add_argument("--include-approx", action="store_true",
                    help="also rename predicates whose meaning differs in degenerate cases")
    ap.add_argument("--force", action="store_true",
                    help="rename even when the ADG name already occurs in a file")
    ap.add_argument("--list", action="store_true", help="print the mapping and exit")
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args()

    if args.list:
        for entry in MAPPING:
            g, a, ar, cat, note = entry[:5]
            print(f"{cat:8} {g:22} -> {a:32} arity {ar}  {note}")
        return 0

    cats = {"exact"} | ({"approx"} if args.include_approx else set())
    todo = [e for e in MAPPING if e[3] in cats]
    if args.only:
        wanted = set(args.only.split(","))
        unknown = wanted - {e[0] for e in MAPPING}
        if unknown:
            sys.exit(f"unknown predicates: {', '.join(sorted(unknown))}")
        todo = [e for e in todo if e[0] in wanted]

    root = args.root
    files = collect_files(root)
    texts = {f: open(os.path.join(root, f), encoding="utf-8").read() for f in files}
    masks = {f: code_mask(t) for f, t in texts.items()}
    tactics = ltac_names(texts)

    # Conflicts: the ADG name already occurs as an identifier in the code of a
    # file that uses the GeoCoq name (or anywhere as a definition).
    conflicts = defaultdict(list)
    for g, a, *_ in todo:
        for f, t in texts.items():
            if f in MIXED_FILES:
                continue
            uses = [m for m in re.finditer(rf"(?<!{IDENT}){re.escape(g)}(?!{IDENT})", t)
                    if masks[f][m.start()] == "c"]
            for m in re.finditer(rf"(?<!{IDENT}){re.escape(a)}(?!{IDENT})", t):
                if masks[f][m.start()] != "c":
                    continue
                line = t.count("\n", 0, m.start()) + 1
                bol = t.rfind("\n", 0, m.start()) + 1
                prefix = t[bol:m.start()]
                # Module paths and hint databases live in other namespaces.
                if re.match(r"\s*(From|Require|Import|Export)\b", prefix) or \
                   "HintDb" in prefix or re.search(r"\bwith\s+([\w']+\s+)*$", prefix) or \
                   ("Hint" in prefix and re.search(r":\s*([\w']+\s+)*$", prefix)):
                    continue
                sentence = t[max(t.rfind(". ", 0, m.start()), t.rfind(".\n", 0, m.start())) + 1:m.start()]
                if re.match(r"\s*(#\[\w+\]\s*)?((Local|Global|Export)\s+)?Hint\b", sentence) \
                   and re.search(r":\s*([\w']+\s+)*$", sentence):
                    continue
                defn = re.search(rf"(Definition|Lemma|Theorem|Inductive|Fixpoint|Class|Record)\s+{a}\b|^\s*{a}\s*:",
                                 t[t.rfind("\n", 0, m.start()) + 1:m.end() + 2], re.M)
                if uses or defn:
                    conflicts[g].append(f"{f}:{line}")
    blocked = set() if args.force else {g for g in conflicts}

    stats = defaultdict(lambda: defaultdict(int))
    changed = {}
    for f in files:
        t = texts[f]
        edits = []
        euclid = euclid_names(root, t) if f in MIXED_FILES else set()
        for g, a, arity, *_ in todo:
            if g in blocked:
                continue
            shadows = ltac_shadow_regions(t, g)
            for m in re.finditer(rf"(?<!{IDENT}){re.escape(g)}(?!{IDENT})", t):
                kind = classify(t, masks[f], m.start(), m.end(), g, arity, g in tactics, shadows)
                qualifier = re.search(r"([\w.]*)\.$", t[max(0, m.start() - 80):m.start()])
                euclid_qualified = qualifier and re.search(
                    r"\b(euclidean_axioms|euclidean_area_axioms|euclidean_defs)$", qualifier.group(1))
                if euclid_qualified:
                    kind = "euclid"
                elif kind == "rename" and f in MIXED_FILES and g in euclid and not qualifier:
                    # In files mixing both signatures, an unqualified name
                    # declared by Euclid's signature denotes Euclid's predicate.
                    kind = "euclid"
                stats[g][kind] += 1
                if kind == "rename":
                    edits.append((m.start(), m.end(), a))
                elif args.verbose and kind in ("tactic", "shadowed"):
                    line = t.count("\n", 0, m.start()) + 1
                    print(f"  keep {g} ({kind}) {f}:{line}")
        if edits:
            edits.sort()
            out, last = [], 0
            for s, e, a in edits:
                out.append(t[last:s])
                out.append(a)
                last = e
            out.append(t[last:])
            changed[f] = "".join(out)
            stats["_files"][f] = len(edits)

    print("Predicates (GeoCoq -> ADG): renamed / kept as tactic / other")
    for g, a, *_ in todo:
        s = stats[g]
        status = "BLOCKED (name clash, see below)" if g in blocked else ""
        print(f"  {g:22} -> {a:32} {s['rename']:6} {s['tactic']:6} "
              f"{s['string'] + s['shadowed'] + s['comment'] + s['stdlib'] + s['euclid']:4} {status}")
    if conflicts:
        print("\nName clashes (the ADG name already occurs as an identifier):")
        for g in conflicts:
            locs = conflicts[g]
            print(f"  {g} -> {dict((e[0], e[1]) for e in MAPPING)[g]}: "
                  f"{', '.join(locs[:6])}{' ...' if len(locs) > 6 else ''}")
    reorder = [e for e in MAPPING if e[3] == "reorder"]
    print("\nNot handled yet (argument order differs):")
    for g, a, ar, cat, note, *_ in reorder:
        print(f"  {g} -> {a}: {note}")
    print("\nFiles mixing Euclid's and Tarski's signatures (only qualified names and names"
          " unknown to Euclid's signature are renamed, please check):")
    for f in MIXED_FILES:
        print(f"  {f}")
    print(f"\n{len(changed)} files {'modified' if args.apply else 'would be modified'}.")

    if args.apply:
        for f, t in changed.items():
            with open(os.path.join(root, f), "w", encoding="utf-8") as fh:
                fh.write(t)
    return 0


if __name__ == "__main__":
    sys.exit(main())
