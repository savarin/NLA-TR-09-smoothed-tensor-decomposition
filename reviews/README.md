# Reviews

Audits of the written proof in `paper/`. Catalogs and registries ask who checked the argument;
this folder is the answer.

One file per audit, named `<yyyy-mm-dd>-ai-<kind>[-<n>].md` after what was checked, not the tool that
ran it (`2026-12-13-ai-reader-test-1.md`). The kinds: `referee` (the written proof, line by line),
`mathematics-check` (every derivation of the paper), `reader-test` (a fresh reader of the paper),
`statement-review` (the Lean statement against the problem), `lean-review` (the Lean proof's structure)
and `records-audit` (the public records). A human audit uses `human` in place of `ai`. Anything else an
audit produced or read, such as parts, input lists or scripts, goes in a folder of the same name beside
it, `2026-12-13-ai-reader-test-1/`. Each audit says, in this order:

1. **Verdict**, in one line: correct, correct after fixes, or gap found.
2. **What was read**: the file, its revision and its SHA-256. If that revision is not a commit of
   this repository, keep a byte-for-byte copy in `revisions/`, so anyone can check the hash. A cited
   file that is someone else's is linked at a fixed commit instead; one that is lost, or must not be
   published, says so with its reason. Both go in a `| SHA-256 | File | Where |` table under
   `## Cited files kept elsewhere`, after this folder's other sections.
3. **Who**: the reviewer as the subject, by model or name ("GPT 6.1 Sol read…"), and whether they
   took any part in writing the text they checked.
4. **What was checked**, step by step, and how: by hand, numerically, or in Lean.
5. **What was not checked**, said plainly.

After the audits, list what changed in the paper since the last one, so that no audit is credited
with text it never read. A record kept in `revisions/` beside the copies, such as the author's notes on
what changed between readings or the list of files a reader was given, is listed under
`## Records kept with the revisions`, one line each: `` - `revisions/<file>`: what it is ``.

An example verdict line:

> Correct. Read `paper/preprint.tex` at `1b4fde1` (SHA-256 `3f2a…`); every step re-derived by hand;
> the remark in Section 3 not checked.

## Audits in this folder

| Audit | Read | Verdict |
|---|---|---|
| [Referee](2026-12-15-ai-referee.md), 12-15 | Astra's manuscript `unique-als.md` (`7c5b5be3…`), then its revision `unique-als-v2.md` (`26b1d935…`), and the catalog question | first: one error, in the witness of the manuscript's §6.1 (R₀ = A(2I − eeᵀ), not A), all else checked; addendum: correct for v2 |
| [Referee](2026-12-20-ai-referee.md), 12-20 | the 17-page paper `paper.tex` (`9bc69c88…`), the catalog question (`6c193a28…`) and `lean/Challenge.lean` (`82aa08bd…`) | correct: the proof of Theorem 1, Theorem 1 against `main_theorem` clause by clause, and every condition of the catalog question; no issue |

On 15 December 2026, five days before this paper was written, a fresh GPT 6.1 Sol session checked Astra's manuscript
line by line and wrote its verdict before opening the author's notes or check scripts. It found one error: for the
witness of the manuscript's §6.1 (the paper's §8.2), the matrix after the first fits is R₀ = A(2I − eeᵀ), not A as
claimed, and it gave an exact failing instance. Everything else checked out, including the final interpolation and
the uniqueness of the joint solves; exact rational runs completed all 3, 128 and 194 solves for r = 1, 2, 3, each
ending at zero residual, and all 64 sign choices at rank two completed in arithmetic modulo a prime, not real
arithmetic. Astra's revision changes only the witness lines, replacing Cᵀu = 2·1 with Cᵀu = 1 + e, which gives R₀ =
A. The reviewer re-checked the changed lines and every step that depends on them; its dated addendum, from line 405,
finds the revision correct. The paper is written from that revision, and its `changes.md` (item C12) cites this
correction as `sources/review-report.md`, which is this report byte for byte.

Both manuscript versions are kept byte for byte in [revisions/](revisions/); the report's `../tr09-check/` is the
folder that held them. Its scripts, outputs and the reviewer's own README are in
[2026-12-15-ai-referee/](2026-12-15-ai-referee/). Its `hashes.txt` lists the files as written: two outputs of a
file-rule check of the workspace are not kept, the report is this folder's `2026-12-15-ai-referee.md`, and the
first line of `commands.txt`, a machine path, is shortened to `~`, so that file's digest differs. Every other file
matches.

On 20 December, GPT 6.1 Sol, a fresh reader who took no part in writing the paper, read it line by line against the
catalog question and the Lean statement, and wrote its three verdicts before opening the author's list of where the
paper goes beyond its source manuscript (`changes.md`); it read no other review. It also re-derived the constants and
the interpolation steps in exact arithmetic and replayed the algorithm: in rational arithmetic for one rank-two input
(128 solves, final residual exactly zero) and to high precision up to rank three. Its scripts and their outputs are
in [2026-12-20-ai-referee/](2026-12-20-ai-referee/); the numerical runs are supporting evidence only. No human has
reviewed the proof.

The revision it read, its PDF and `changes.md` are kept byte for byte in [revisions/](revisions/). Paths in the
report name the folders it was written in: `tr09-paper/paper/` is that revision, and `tr09-paper/sources/` held the
catalog question, the [catalog's TR-09 page at `a80a92e`](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/a80a92e75fe1cc51c038c1cc9e572ef7860f09eb/tensor-computations/TR-09/README.md)
byte for byte (`6c193a28…`). One machine path in the report, the Lean repository's, is shortened to `~`, as in the
verification records; the report is otherwise unchanged. The report calls the paper `paper.tex`, its file name until
20 December; it is now `paper/preprint.tex`. The report's closing section describes a file-rule check
of the author's workspace; that check's output concerns the workspace, not the proof, and is not kept.

## What changed since the last audit

The paper is the reviewed revision with three changes, and its files are renamed: `paper/paper.tex` and
`paper/paper.pdf` are now `paper/preprint.tex` and `paper/preprint.pdf`. The AI disclosure section is added before
the references. The title is given as `\title{…}`, with the short running head set by `\renewcommand{\shorttitle}`
instead of `\title[…]`, so that the records check finds it; the PDF's text is unchanged. Page one's foot says
"Preprint, 20 December 2026. Not peer reviewed." Nothing else in the paper, `paper/refs.bib` or `paper/style.sty` has
changed.
