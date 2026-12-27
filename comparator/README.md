# comparator/: how to check the claim

This directory lets a reader check the Lean result without trusting the project's own definitions.
It is set up for [leanprover/comparator](https://github.com/leanprover/comparator). It answers one
question: are the stated theorems proved, exactly as stated? It says nothing about novelty.

There is one group, [`Headline/`](Headline/).

| File | Purpose |
|---|---|
| `Challenge.lean` | imports Mathlib only; all definitions and the headline theorems, with `sorry` as proofs |
| `Solution.lean` | imports the project; the same definitions and statements, with proofs |
| `config.json` | the comparator configuration: modules, theorem names, permitted axioms |
| `axiom-audit.lean` | one `#print axioms` line per headline theorem |
| `formalization.yaml` | metadata: sources, scope, hypotheses, how it was produced, review status |

To know what is claimed, read `Challenge.lean`.

| Name | Project theorem | Statement |
|---|---|---|
| `Headline.landauK_lt` | `Erdos222Sharp.landauK_lt` | the Landau–Ramanujan constant satisfies `K < 0.76423` (unconditional) |
| `Headline.harmonic_le` | `Erdos222Sharp.harmonic_le` | Lemma A.1, upper half: `∑_{v ≤ V odd, v ∈ B} 1/v ≤ (1 + η) K √(log V)` for large `V` |
| `Headline.survivor_upper` | `Erdos222Sharp.survivor_upper` | Lemma A.2: `|S| ≤ (1 + η) · 2K · d · √(log 4k) / log z` |
| `Headline.reduction` | `Erdos222Sharp.reduction` | Theorem A (§A.4): `LinearCover c` gives empty intervals of length `≥ (1 - η)(c/2K) F(X)` in every window `[y, y + X)` |
| `Headline.windows_sharp` | `Erdos222Sharp.windows_sharp` | empty intervals of length `> F(Y)/25426.9` in every window `[y, y + Y)` |
| `Headline.many_pairs` | `Erdos222Sharp.many_pairs` | Theorem B: at least `X^{1-ε}` consecutive pairs in `(X/2, X)` with difference `> ε F(X)/25427` |
| `Headline.max_gap` | `Erdos222Sharp.max_gap` | Theorem B: `G(X) > F(X)/25427` for all large `X` |

Every theorem except `landauK_lt` has the hypothesis `LandauRamanujan` (Landau's theorem,
1908: `B(x) √(log x) / x → K`), which is not in mathlib. W. Chen's theorems `sharp_linear`,
`distribution` and `count_from_windows` come from his Lean project
([exact-gaps-lean](https://github.com/mengxing2514/exact-gaps-lean) at commit
`29110cb4838488837d1bdaa09e5d530bfe597ab5`), a Lake dependency, and are proved there; they are
not hypotheses. The prime number theorem for primes `≡ 3 (mod 4)` is mathlib's
`Nat.tendsto_card_prime_modEq_mul_log_div_atTop`.

Both modules use the namespace `Headline`, because the comparator looks up each name in both. The
definitions are restated in both files with the same bodies as Chen's (`TwoSquares`, `Inert`,
`Gap`, `EmptyInterior`, `realPairs`, `maxGapReal`, `longPairs`, `logThree`, `fullScale`,
`LinearCover`, `oddNorms`) and the project's (`survivors`, `landauK`, `countB`,
`LandauRamanujan`); the comparator compares them too.

## Quick check

From the repository root (needs `lake` and `jq`):

```bash
lake exe cache get                  # mathlib build cache
comparator/check-conformance.sh     # builds the group and audits the axioms
```

This does not compare the two modules. The next step does.

## Full comparator run

The comparator exports both modules with `lean4export`, checks that definitions and statements agree
and that only `propext`, `Quot.sound` and `Classical.choice` are used, and rechecks the proofs with
the [nanoda](https://github.com/ammkrn/nanoda_lib) kernel and with the Lean kernel. A successful run
ends with `Your solution is okay!`.

This repository uses Lean v4.36.0 and the mathlib commit that Chen's project pins
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Mathlib v4.36.0). leanprover/comparator has no tag for
Lean v4.36. We build commit `865edc14486c3388e9225daa971da8e157488c3e` with the toolchain of this
repository; its manifest pins `lean4export` at `5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe`. No
source change is needed for v4.36.0. Do not run `lake update` there.

```bash
REPO="$PWD"                         # root of this repository
TOOLS="$(mktemp -d)"

git clone https://github.com/leanprover/comparator "$TOOLS/cmp"
cd "$TOOLS/cmp"
git checkout 865edc14486c3388e9225daa971da8e157488c3e
cp "$REPO/lean-toolchain" lean-toolchain
lake build comparator lean4export

git clone https://github.com/ammkrn/nanoda_lib "$TOOLS/nanoda"
cd "$TOOLS/nanoda"
git checkout 7aa17cf6d5aca6a298db935f5a317076db2d1e25
cargo build --release

cd "$REPO"
lake build Erdos222Sharp Headline
COMPARATOR_LANDRUN="$TOOLS/cmp/scripts/fake-landrun.sh" \
COMPARATOR_LEAN4EXPORT="$TOOLS/cmp/.lake/packages/lean4export/.lake/build/bin/lean4export" \
COMPARATOR_NANODA="$TOOLS/nanoda/target/release/nanoda_bin" \
  lake env "$TOOLS/cmp/.lake/build/bin/comparator" comparator/Headline/config.json
```

`fake-landrun.sh` is the comparator's stand-in for systems without the Linux sandbox
[landrun](https://github.com/Zouuup/landrun), such as macOS. It gives no isolation. On Linux use the
real `landrun`, as [the workflow](../.github/workflows/comparator.yml) does.
