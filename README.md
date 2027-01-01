# This fork: smaller states for `#model_check`

A fork of [verse-lab/veil](https://github.com/verse-lab/veil). This branch is a small diff on top of its `main`. A spec
says "a set of messages" or "a relation". Here the checker can store both as bits, and work on them with bit operations,
in Veil's own search. The steps and the properties of the model stay as they are.

Paxos with 3 acceptors, 3 values and `maxBallot := 2`, on one thread:

| [`Examples/TLA/Paxos.lean`](Examples/TLA/Paxos.lean) | Time |
|---|---|
| Veil's `main` | 6.9 s |
| sets as bits, and loops over them as masks | 2.1 s |
| **and the other fields packed** | **1.7 s** |

All of them find the same 362,361 states and no violation. Medians of seven whole runs of the compiled
checker, in turns, on a shared 4-core Xeon at 2.1 GHz.

## 1. A loop over a set becomes one bit operation

Many guards ask something about a set of messages. Paxos has this one in `Phase2a`, shortened here:

```lean
require ¬ ∃ m ∈ msgs, m is a 2a message of ballot b
```

The search answers it by walking through `msgs`, in every state and for every `b`. When there are finitely many
possible messages, the set can be stored as bits, one for each possible message. That alone doesn't remove the loop, and
with the loops as written the bits take twice as long as the sorted list. But the condition is a set too, the set of all 2a messages of ballot `b`.
So `#model_check` makes one mask for each `b` before the search starts, and the guard becomes

```lean
msgs &&& mask[b] = 0
```

The same goes for `∀ m ∈ msgs, …`, for `filter`, for picking a message that satisfies a condition, and for
`∀ a ∈ Q, vote a v ∈ msgs`, "all of `Q` voted for `v`", where `msgs` has to cover the mask. The actions and the
properties are both rewritten.

**Use it** by naming `WordSet` in place of `OrdList`:

```lean
deriving instance Veil.FinEncodable for Msg   -- numbers the messages
#model_check { …, MsgSet := WordSet _ } {}
```

**Where it helps.** The elements of the set come from a type with few enough values, and the actions keep asking about
the set. Of the examples we have only measured a gain on Paxos. In `MultiPaxos` a message carries a whole set of votes, so there
are too many possible messages. A condition with more than 4,096 values for the things it depends on stays a loop.

**Where it is.**

- [`WordSet`](Veil/Frontend/DSL/State/WordSet.lean) is the set, with 62 bits in each `Nat`. This Paxos has 244 possible
  messages. In one `Nat` of 244 bits every operation allocates memory, and the masks were slower than the sorted list.
- [`State/SetMask.lean`](Veil/Frontend/DSL/State/SetMask.lean) has the masks, and one lemma for each kind of loop. A mask
  knows which of its words have a bit, and only those are compared.
- [`Util/SetMask.lean`](Veil/Frontend/DSL/Module/Util/SetMask.lean) unfolds the actions and properties of the model that is
  being checked, finds the loops and lets `simp` rewrite them with those lemmas. What doesn't depend on `x` is asked before
  a loop over `x`. A question about `s.filter p` becomes one about `s`, so the filtered set is never built.

## 2. The other fields are packed

**Use it** by naming the packed types in the model, before `#gen_state`:

```lean
veil_set_field_representation relation Veil.BitVecAsFinset
veil_set_field_representation function Veil.BitVecAsFinmap
```

Veil has both types already, and proves that they behave like a relation and a function. They were slow, because each
read and write called the library for big numbers. A field with up to 62 bits is one unboxed `Nat`, and now a read is a
shift and a mask.

| Model | States | Packed, before | Arrays | **Packed, now** |
|---|---|---|---|---|
| Two-phase commit, 8 managers | 1,745,408 | 19 s | 5.9 s | **5.3 s** |
| German's cache, 3 nodes, 2 values | 1,663,929 | 15 s | 5.1 s | **5.5 s** |

So packed fields are about three times faster than they were. Against arrays they are 10% faster or slower in these two
models, and about 20% faster in Paxos.

**Where it doesn't help.** Every field needs a fixed number of values. About 12 of the 30 models in `Examples/TLA` have
that, and the others have counters without a bound, or lists. A field with more than 62 bits is a big number again: in
`BcastByz`, where nodes map to sets of messages, packing takes 1.5 s in place of 0.17 s. So it is a choice, not a default.

## 3. Two changes to the search

- **It is written against "a map" and "a list".** Its seen set is any `MapShard`, the class that the parallel search
  already uses, and its list of states to visit any `SearchQueue`, five laws about membership. Its proofs use the laws
  only. The options are `log` and `queue`, and the defaults are what was fixed before.
- **A choice without results costs nothing** ([`Extract.lean`](Veil/Frontend/DSL/Action/Extract.lean)). Each choice of a pick
  gives a list of next states, and most are empty because a `require` fails. This helps models with picks, with or without the
  rest: 9% on `Bakery`, 5% on `MultiPaxos`, and nothing on `Raft` and `Percolator`.

We also tried a flat hash table in place of `Std.HashMap`, and left it out. It gained 5% on two-phase commit and nothing on
Paxos. Veil's seen set holds a 63-bit hash of each state, which `Std.HashMap` stores unboxed already.

## What is proved

**For each model,** the system that is searched equals the one that was written, as a theorem `system_eq` that Lean's
kernel checks, and the same for each property, `property_eq`. For Paxos they depend only on `propext`, `Classical.choice`
and `Quot.sound`. The packed types and the search keep Veil's own laws and theorems, proved again for the new code.

**Only tested:** that the whole command gives the same answer. [`VeilTest/SetMask.lean`](VeilTest/SetMask.lean) compares the
number of states and the counterexample on a model that has all of these loops, and checks that no loop over the messages
is left in Paxos.

To run the comparison: `lake build Veil Examples.TLA.Paxos && lake env lean Benchmarks/SetMask.lean`. With the two lines
of part 2 in `Examples/TLA/Paxos.lean`, its third checker is the 1.7 s one.

The commits can be read in order. This page is one of its own, so that it is easy to leave out.

---

# Veil: A Multi-Modal Verifier for Transition Systems

<!-- [![Actions status](https://github.com/verse-lab/veil/actions/workflows/ci.yml/badge.svg)](https://github.com/verse-lab/veil/actions) -->
[![License](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](https://opensource.org/licenses/Apache-2.0)
<a href="https://leanprover.zulipchat.com/#narrow/channel/537982-Veil"><img src="https://img.shields.io/badge/zulip-join_chat-brightgreen.svg" /></a>

Veil is a _foundational_ framework for (1) specifying, (2)
implementing, (3) model-checking, and (4) proving safety and liveness properties of state transition systems, with a focus on distributed protocols.

Veil is embedded in the [Lean 4 proof assistant](https://lean-lang.org/) and provides push-button
verification for transition systems and their properties expressed in
decidable fragments of first-order logic, with the full power of a
modern higher-order proof assistant for when automation falls short.

[Website](https://veil.dev/) · [Online playground](https://try.veil.dev/)

## Veil 2.0

This is Veil 2.0, the second major version of Veil. Veil 1.0 is available
under the tag [`v1.0.0`](https://github.com/verse-lab/veil/tree/v1.0.0).

If you encounter issues, please [report them to
us](https://github.com/verse-lab/veil/issues/new). You can ask questions on the
[Veil channel](https://leanprover.zulipchat.com/#narrow/channel/537982-Veil) on
the Lean Zulip, and we will be happy to answer.

## Learn Veil

Start with the extensively commented walkthroughs in
[Examples/Tutorial](Examples/Tutorial):

- [Examples/Tutorial/Ring.lean](Examples/Tutorial/Ring.lean) — the Ring Leader
  Election protocol, introducing Veil's syntax and its main commands
  (`#check_invariants`, `#model_check`, `sat`/`unsat trace`).

- [Examples/Tutorial/FloodSet.lean](Examples/Tutorial/FloodSet.lean) — a
  complete walkthrough of Veil's multi-modal workflow via the FloodSet
  synchronous crash-fault agreement protocol: modelling, testing via concrete and
  symbolic model checking, counterexample-driven invariant discovery, and an
  interactive Lean proof

These files are also available in the [online playground](https://try.veil.dev/), under the Examples button.

For liveness, [Examples/Demo/FloodSet/FloodSetLiveness.lean](Examples/Demo/FloodSet/FloodSetLiveness.lean)
adds temporal properties to the FloodSet protocol, model checks them with
`#temporal_check`, and proves one of them with `prove_temporal_by`.

The [docs/](docs/) directory documents the Veil DSL and its tools:

- [DSL-Reference.md](docs/DSL-Reference.md) — the constructs of the Veil DSL
  and its commands.
- [Distributed-DSL.md](docs/Distributed-DSL.md) — message-passing protocols
  written as the program each node runs, connected by a network with chosen assumptions.
- [ModelChecker-Guide.md](docs/ModelChecker-Guide.md) — explicit-state model
  checking with `#model_check`.
- [TemporalChecker-Guide.md](docs/TemporalChecker-Guide.md) — model checking
  temporal properties with `#temporal_check`.
- [Synthesizer-Guide.md](docs/Synthesizer-Guide.md) — invariant synthesis
  with `#updr`.

## Examples

Other examples in [Examples/](Examples/) are organised as follows:

| Directory | Contents |
| --- | --- |
| [TLA/](Examples/TLA/) | Translations and adaptations of TLA+ specifications. |
| [Ivy/](Examples/Ivy/) | Ivy-style first-order protocol models. |
| [Synchronous/](Examples/Synchronous/) | Synchronous consensus protocols with crash faults. |
| [Simulate/](Examples/Simulate/) | Simulation testing examples using `#simulate`. |
| [Puzzles/](Examples/Puzzles/) | State-machine models of recreational puzzles. |
| [AWS/](Examples/AWS/) | Buggy and fixed models of an AWS DNS race. |
| [StellarConsensus/](Examples/StellarConsensus/) | The Stellar Consensus Protocol and its supporting theory. |
| [Liveness/](Examples/Liveness/) | Temporal properties proved with `prove_temporal_by`. |
| [LivenessMC/](Examples/LivenessMC/) | Temporal properties model checked with `#temporal_check`, including TLA+ specifications and CAVA benchmarks. |
| [Demo/](Examples/Demo/) | Standalone demos: FloodSet, including its temporal properties, and the Ring protocol in three encodings. |

## Build

Install the system dependencies for your platform, then follow the shared setup
instructions below.

### 1. Install system dependencies

<details>
<summary>Ubuntu/Debian</summary>

```bash
sudo apt-get update &&
sudo apt-get install -y --no-install-recommends \
  ca-certificates curl git unzip clang lld libc++-dev libc++abi-dev
```

</details>

<details>
<summary>macOS</summary>

Install the XCode Command Line Tools (they provide `clang` and `git`):

```bash
xcode-select --install
```

</details>

### 2. Install Lean

On both Linux and macOS, install [Lean 4](https://github.com/leanprover/lean4)
through [Elan](https://github.com/leanprover/elan). Elan will
install the Lean version specified in `lean-toolchain` when you first run
`lake` in the repository:

```bash
set -o pipefail &&
(curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none) &&
. "$HOME/.elan/env"
```

### 3. Clone and build Veil

Clone Veil, enter the repository, and build it:

```bash
git clone https://github.com/verse-lab/veil.git
cd veil
lake build
```

### Prebuilt releases

For tagged releases, `lake build` automatically uses prebuilt artifacts for
Linux x86-64 and macOS ARM64 when available, falling back to a source build
otherwise. Dependencies may still need to compile.

### Troubleshooting

**(NPM errors)** npm is only needed when building modified widgets; see
[widget development](widget/README.md).

**(cvc5 errors)** If you see an error about `cvc5`, run:

```bash
rm -rf .lake/packages/cvc5
lake build
```

There is a sporadic issue in the build process for
[`lean-cvc5`](https://github.com/abdoo8080/lean-cvc5). Trying to build again
often fixes the problem.

## VS Code extension (optional)

The [Veil Verifier extension](https://marketplace.visualstudio.com/items?itemName=verse-lab.veil-verifier) provides an optional
VS Code interface for safety model checking with `#model_check`: creating
model-checking configurations, running model checkers, tracking progress, and
inspecting counterexamples. It works alongside the Lean 4 extension.
Veil's verification and model-checking commands can be used without this
extension.

See the [extension README](editors/vscode/README.md) for installation
and usage instructions.

## Agent skills

[.agents/skills/](.agents/skills/) holds skills for AI coding agents. Claude
Code loads them automatically in this repository (through `.claude/skills`).
To use one in your own project, copy or link its directory into your agent's
skills directory.

- [tla-to-veil](.agents/skills/tla-to-veil/SKILL.md): translating TLA+
  specifications into Veil, reviewing such translations, and checking them
  against TLC.

## Benchmarking

[scripts/tlc-vs-veil-mc-evaluation.py](scripts/tlc-vs-veil-mc-evaluation.py)
compares TLC and Veil on safety model checking: it runs TLC on 20 TLA+
benchmarks and `#model_check` on their translations, and generates
execution-time and peak-memory comparison plots.

See the [benchmark instructions](Benchmarks/TLA/scripts/README.md#tlc-and-veil-comparison)
for prerequisites and an example command, or run
`python3 scripts/tlc-vs-veil-mc-evaluation.py --help` for options.
