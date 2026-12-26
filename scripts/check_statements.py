#!/usr/bin/env python3
"""Check that Challenge.lean copies the definitions word for word and states what Solution.lean proves.

Text comparison (whitespace-normalised), run by verify.sh. Nothing here is a Lean check: the kernel
checks are `lake build`, `leanchecker` and the out-of-band axiom audit of scripts/lean_gate.py, and the
statement match between Challenge.lean and Solution.lean that a registry makes is `lake comparator`.
Four negative controls at the end show that the comparison fails on a changed statement, a missing
statement, a changed definition and a Solution that differs from the Challenge; three further ones do
the same for the theorems and the definition added in version 0.2.0, four for version 0.3.0
(the last one for an `omit ... in` prefix dropped before a compared theorem), four for version
0.4.0 (a changed statement, a changed definition, a changed statement in the Solution, and a dropped
`omit ... in` prefix), and five for version 0.5.0 (a changed statement, a changed field of the
structure `HubTriPeel`, a changed constructor of the inductive `HubPeel2`, a changed statement in the
Solution, and a changed definition `cmnGraphOn`).
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# public name -> source file of its backing theorem NAME_thm
BACKING = {"book_inequality": "BookInequality.lean", "book_lemma": "Book.lean",
           "book_erdos_167": "Book.lean", "K4_sharp": "Sharp.lean",
           "strict_book_lemma": "StrictBook.lean", "book_equality_iff": "StrictBook.lean",
           "strict_book_erdos_167": "StrictBook.lean", "two_hub": "TwoHub.lean",
           "two_hub_erdos_167": "TwoHub.lean", "three_hub": "ThreeHub.lean",
           "three_hub_erdos_167": "ThreeHub.lean", "three_hub_k4": "ThreeHub.lean",
           "K5_free_of_three_hubs": "ThreeHub.lean",
           "leaf_peel": "HubForest.lean", "leaf_peel_erdos_167": "HubForest.lean",
           "forest_hub": "HubForest.lean", "forest_hub_erdos_167": "HubForest.lean",
           "K5_free_of_forest_hubs": "HubForest.lean",
           "hub_peel2": "CyclicHub.lean", "hub_peel2_erdos_167": "CyclicHub.lean",
           "K5_free_of_hub_peel2": "CyclicHub.lean", "cmn_forest_hub": "CyclicHub.lean",
           "cmn_forest_hub_erdos_167": "CyclicHub.lean", "no_cmn_hub": "CyclicHub.lean",
           "no_cmn_hub_erdos_167": "CyclicHub.lean", "hub_tri_peel": "CyclicHub.lean",
           "hub_tri_peel_erdos_167": "CyclicHub.lean", "K5_free_of_hub_tri_peel": "CyclicHub.lean"}
# definition -> source file
DEFINITIONS = {"IsTrianglePacking": "Pinned.lean", "CanBeMadeTriangleFree": "Pinned.lean",
               "erdos_167": "Pinned.lean",
               "deg": "BookCore.lean", "Is2Matching": "BookCore.lean", "IsMatchingEdges": "BookCore.lean",
               "Even2Matching": "BookCore.lean", "Is2Cover": "BookCore.lean", "beta": "BookCore.lean",
               "f": "BookCore.lean",
               "IsTriangle": "Book.lean", "EdgeIn": "Book.lean", "IsTriangleCover": "Book.lean",
               "tau": "Book.lean", "nu": "Book.lean", "bookAdj": "Book.lean", "book": "Book.lean",
               "K4book": "Sharp.lean", "HubPair": "TwoHub.lean", "HubTriple": "ThreeHub.lean",
               "LeafPeel": "HubForest.lean", "hubGraphOn": "HubForest.lean",
               "hubGraph": "HubForest.lean",
               # version 0.5.0: the definitions reached by the statements of CyclicHub.lean
               "layerEdges": "HubForest.lean", "lam": "HubForest.lean", "lpDeleted": "HubForest.lean",
               "lpPeeled": "HubForest.lean", "ends": "TwoHub.lean",
               "HubPeel2": "CyclicHub.lean", "cmnGraphOn": "CyclicHub.lean", "HubTriPeel": "CyclicHub.lean"}


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def strip_docs(text):
    text = re.sub(r"(?m)^\s*--.*$", "", text)            # line comments
    return re.sub(r"/--.*?-/\n", "", text, flags=re.S)   # docstrings


def decl(text, name):
    """A definition, structure or abbrev, from its keyword to the next top-level line."""
    m = re.search(r"(?m)^(?:noncomputable\s+)?(?:def|structure|abbrev|inductive)\s+" + re.escape(name) + r"(?![\w.])", text)
    assert m, f"definition {name} not found"
    lines = text[m.start():].split("\n")[1:]
    out = []
    for i, l in enumerate(lines):
        if l.startswith((" ", "\t")):
            out.append(l)
        elif not l.strip() and i + 1 < len(lines) and lines[i + 1].startswith((" ", "\t")):
            out.append(l)
        else:
            break
    return norm("\n".join([text[m.start():].split("\n")[0]] + out))


def prefix_before(text, decl_pattern):
    """The `open ... in` / `omit ... in` lines right before the declaration (a doc comment, on one or
    several lines, may sit between)."""
    m = re.search(r"(?m)" + decl_pattern, text)
    assert m, decl_pattern
    lines = text[:m.start()].rstrip("\n").split("\n")
    if lines and lines[-1].rstrip().endswith("-/"):
        i = len(lines) - 1
        while i >= 0 and not lines[i].lstrip().startswith("/--"):
            i -= 1
        if i >= 0:                     # a doc comment: drop it, with everything that follows its first line
            lines = lines[:i]
    out = []
    while lines and re.match(r"^(open|omit)\b.*\bin$", lines[-1].strip()):
        out.insert(0, lines[-1].strip())
        lines = lines[:-1]
    return out


def check(challenge_text, solution_text, root=ROOT):
    challenge = strip_docs(challenge_text)

    # 1. the pinned upstream declarations and the twenty-eight project definitions the statements reach:
    #    Challenge.lean == source file
    for name, source in DEFINITIONS.items():
        src = strip_docs((root / source).read_text(encoding="utf-8"))
        assert decl(src, name) == decl(challenge, name), \
            f"Challenge.lean: definition {name} differs from {source}"
    print(f"PASS: the {len(DEFINITIONS)} definitions are identical in Challenge.lean and the project files")

    # 2. the statements: Challenge.lean == Solution.lean == backing theorem, `open ... in` prefixes included
    c = {m.group(1): norm(m.group(2)) for m in
         re.finditer(r"(?m)^theorem (\w+) (.*?):= by\n  sorry$", challenge_text, re.S)}
    s = {m.group(1): norm(m.group(2)) for m in
         re.finditer(r"(?m)^theorem (\w+) (.*?) :=", solution_text, re.S)}
    expected = sorted(BACKING)
    assert sorted(c) == expected, f"Challenge.lean states {sorted(c)}"
    assert sorted(s) == expected, f"Solution.lean proves {sorted(s)}"
    for name in expected:
        src = (root / BACKING[name]).read_text(encoding="utf-8")
        m = re.search(r"(?m)^theorem " + name + r"_thm\b(.*?) :=", src, re.S)
        assert m, f"{BACKING[name]}: missing {name}_thm"
        assert c[name] == s[name] == norm(m.group(1)), (name, c[name], s[name], norm(m.group(1)))
        pc = prefix_before(challenge_text, r"^theorem " + name + r" ")
        ps = prefix_before(solution_text, r"^theorem " + name + r" ")
        pb = prefix_before(src, r"^theorem " + name + r"_thm")
        assert pc == ps == pb, (name, pc, ps, pb)
    print(f"PASS: the {len(expected)} statements are identical in Challenge.lean, Solution.lean and the project files")


def main():
    challenge_text = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    solution_text = (ROOT / "Solution.lean").read_text(encoding="utf-8")
    check(challenge_text, solution_text)
    if "--no-controls" in sys.argv:
        return
    # negative controls: each changed copy must be rejected
    controls = [
        ("a changed statement (book_lemma: 2 * nu -> 3 * nu)", "challenge",
         lambda t: t.replace("tau (book C) ≤ 2 * nu (book C) := by", "tau (book C) ≤ 3 * nu (book C) := by", 1)),
        ("a missing statement (K4_sharp dropped)", "challenge",
         lambda t: re.sub(r"(?m)^/--[^\n]*`K4_sharp_thm`[^\n]*\ntheorem K4_sharp .*?:= by\n  sorry\n\n", "", t, flags=re.S)),
        ("a changed definition (X.card = n -> X.card = n + 1 in tau)", "challenge",
         lambda t: t.replace("∧ X.card = n}", "∧ X.card = n + 1}", 1)),
        ("Solution differing from Challenge (2 * beta G - 1 -> 2 * beta G in book_inequality)", "solution",
         lambda t: t.replace("f G ≤ 2 * beta G - 1 :=", "f G ≤ 2 * beta G :=", 1)),
        ("a changed statement added in 0.2.0 (strict_book_lemma: 2 * nu - 1 -> 2 * nu)", "challenge",
         lambda t: t.replace("tau (book C) ≤ 2 * nu (book C) - 1 := by",
                             "tau (book C) ≤ 2 * nu (book C) := by", 1)),
        ("a changed definition added in 0.2.0 (HubPair: or -> and)", "challenge",
         lambda t: t.replace("IsTriangle G t → u ∈ t ∨ v ∈ t", "IsTriangle G t → u ∈ t ∧ v ∈ t", 1)),
        ("a changed statement added in 0.2.0 (two_hub_erdos_167: 2 * k -> 3 * k in Solution)", "solution",
         lambda t: t.replace("    G.CanBeMadeTriangleFree (2 * k) :=\n  two_hub_erdos_167_thm huv hp k hk",
                             "    G.CanBeMadeTriangleFree (3 * k) :=\n  two_hub_erdos_167_thm huv hp k hk", 1)),
        ("a changed statement added in 0.3.0 (three_hub: HubTriple -> HubPair)", "challenge",
         lambda t: t.replace("theorem three_hub {G : SimpleGraph V} {u v w : V} (hp : HubTriple G u v w) :\n"
                             "    tau G ≤ 2 * nu G := by",
                             "theorem three_hub {G : SimpleGraph V} {u v w : V} (hp : HubPair G v w) :\n"
                             "    tau G ≤ 2 * nu G := by", 1)),
        ("a changed definition added in 0.3.0 (HubTriple: or -> and in meets)", "challenge",
         lambda t: t.replace("IsTriangle G t → u ∈ t ∨ v ∈ t ∨ w ∈ t",
                             "IsTriangle G t → u ∈ t ∧ v ∈ t ∧ w ∈ t", 1)),
        ("a changed statement added in 0.3.0 (K5_free_of_three_hubs: 5 -> 6 in Solution)", "solution",
         lambda t: t.replace("    G.CliqueFree 5 :=\n  K5_free_of_three_hubs_thm hp",
                             "    G.CliqueFree 6 :=\n  K5_free_of_three_hubs_thm hp", 1)),
        ("a dropped `omit ... in` prefix before K5_free_of_three_hubs in Challenge.lean (version 0.3.0)", "challenge",
         lambda t: t.replace("omit [Fintype V] in\n/-- The statement of `K5_free_of_three_hubs_thm`",
                              "/-- The statement of `K5_free_of_three_hubs_thm`", 1)),
        ("a changed statement added in 0.4.0 (leaf_peel: LeafPeel G w j r -> LeafPeel G w r j)", "challenge",
         lambda t: t.replace("theorem leaf_peel {G : SimpleGraph V} {w j r : V} (h : LeafPeel G w j r) : tau G ≤ 2 * nu G := by",
                             "theorem leaf_peel {G : SimpleGraph V} {w j r : V} (h : LeafPeel G w r j) : tau G ≤ 2 * nu G := by", 1)),
        ("a changed definition added in 0.4.0 (hubGraph: hubGraphOn G S S -> hubGraphOn G S ∅)", "challenge",
         lambda t: t.replace("def hubGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph V := hubGraphOn G S S",
                             "def hubGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph V := hubGraphOn G S ∅", 1)),
        ("a changed statement added in 0.4.0 (forest_hub: 2 * nu -> 3 * nu in Solution)", "solution",
         lambda t: t.replace("    tau G ≤ 2 * nu G :=\n  forest_hub_thm hS hmeets hacy",
                             "    tau G ≤ 3 * nu G :=\n  forest_hub_thm hS hmeets hacy", 1)),
        ("a dropped `omit ... in` prefix before K5_free_of_forest_hubs in Challenge.lean (version 0.4.0)", "challenge",
         lambda t: t.replace("omit [Fintype V] [DecidableEq V] in\n/-- The statement of `K5_free_of_forest_hubs_thm`",
                              "/-- The statement of `K5_free_of_forest_hubs_thm`", 1)),
        ("a changed statement added in 0.5.0 (hub_tri_peel: 2 * nu -> 3 * nu)", "challenge",
         lambda t: t.replace("theorem hub_tri_peel {G : SimpleGraph V} {w j r : V} (h : HubTriPeel G w j r) : tau G ≤ 2 * nu G := by",
                             "theorem hub_tri_peel {G : SimpleGraph V} {w j r : V} (h : HubTriPeel G w j r) : tau G ≤ 3 * nu G := by", 1)),
        ("a changed definition added in 0.5.0 (HubTriPeel: no_cmn and -> or)", "challenge",
         lambda t: t.replace("¬ (G.Adj w z ∧ G.Adj r z)", "¬ (G.Adj w z ∨ G.Adj r z)", 1)),
        ("a changed definition added in 0.5.0 (HubPeel2: noTouch and -> or in the constructor)", "challenge",
         lambda t: t.replace("x ∉ insert w S → y ∉ insert w S → ¬ (G.Adj s x ∨ G.Adj s y))",
                             "x ∉ insert w S → y ∉ insert w S → ¬ (G.Adj s x ∧ G.Adj s y))", 1)),
        ("a changed statement added in 0.5.0 (hub_peel2_erdos_167: 2 * k -> 3 * k in Solution)", "solution",
         lambda t: t.replace(": G.CanBeMadeTriangleFree (2 * k) :=\n  hub_peel2_erdos_167_thm h k hk",
                             ": G.CanBeMadeTriangleFree (3 * k) :=\n  hub_peel2_erdos_167_thm h k hk", 1)),
        ("a changed definition added in 0.5.0 (cmnGraphOn: a ≠ b -> a = b)", "challenge",
         lambda t: t.replace("Adj a b := a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ∃ x, G.Adj a x ∧ G.Adj b x",
                             "Adj a b := a ∈ S ∧ b ∈ S ∧ a = b ∧ ∃ x, G.Adj a x ∧ G.Adj b x", 1)),
    ]
    for label, which, mutate in controls:
        c2 = mutate(challenge_text) if which == "challenge" else challenge_text
        s2 = mutate(solution_text) if which == "solution" else solution_text
        assert (c2 != challenge_text) == (which == "challenge") and (s2 != solution_text) == (which == "solution"), \
            f"control did not change anything: {label}"
        try:
            check(c2, s2)
        except AssertionError:
            print(f"PASS: negative control rejected ({label})")
        else:
            raise AssertionError(f"negative control NOT rejected: {label}")


if __name__ == "__main__":
    main()
