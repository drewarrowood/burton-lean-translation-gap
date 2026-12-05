# burton-lean-translation-gap

This repository proves that two formal renderings of one labelled claim about freedom — every agent can determine some act, and some act holds here and fails at an accessible world — are not equivalent, and that under Scott's axioms with universal accessibility the second rendering is refuted while the first is neither refuted nor derived.

The certificate does not show that either rendering is what an informal text meant: Lean checks steps, not definitions, premises, or data, and a certificate of a formal statement is not a certificate that the formalization matches the informal original.

This repository is a Lean 4 formalization under the likeness of Richard Francis Burton, in Drew Arrowood's house. No sentence below is offered as a quotation from Burton, Kant, Aristotle, or Scott.

## The two renderings

Both are predicates on one signature, `FreedomScene` (`BurtonTranslationGap/Freedom.lean`). The signature has a world type, an accessibility relation, agents, acts, a predicate `holds` (an act obtains at a world), and a predicate `canDetermine` (an agent can determine an act). The two fields are separate.

They are tagged as renderings of one label, `freedomClaim`, whose tag is the string `freedom`. Sharing that label records the intention to compare them. It does not certify that they formalize one sentence of a book.

| | Statement | Shape in [`god-freedom-immortality`](https://github.com/drewarrowood/god-freedom-immortality) at `3953154` |
| --- | --- | --- |
| Practical determination | `freedomAsPractical`: every agent can determine some act | `KantPracticalFreedom` (`freedomAsPractical_is_KantPracticalFreedom`, proved by `rfl`) |
| Contingency | `freedomAsContingency`: some act obtains at a world and fails at an accessible world | `ContingentAct`, with the act read as a property of a dummy individual (`freedomAsContingency_iff_ContingentAct`) |

**Hypothesis.** Both are formalizations one might offer for a single informal claim about freedom. Competence and fidelity to a text are not theorems. The cited package already treats the two shapes as different `Prop`s: practical freedom is a postulate shape, and contingency is the predicate modal collapse rules out. This repository proves they disagree. It does not decide whether either shape is Kant's.

The comparison of the two statements does not use Scott's hypotheses. The frame is applied after the diff, in `BurtonTranslationGap/ScottFrame.lean`.

## What is proved

### The diff

`freedom_statement_diff` names the two scenes.

- `PracticalOnly.scene`. One world, total accessibility, the only act obtains, the only agent can determine it. Practical determination holds. Contingency fails, because the act does not fail anywhere.
- `ContingencyOnly.scene`. Worlds `here` and `there`, total accessibility, the act obtains only at `here`, the agent determines nothing. Contingency holds. Practical determination fails.

`freedom_renderings_not_equivalent` is that pair of witnesses as `NotEquivalent`. `freedom_neither_entails_the_other` says neither universal closure entails the other. `freedom_certificate_does_not_transfer` says a `Certificate` of either rendering — a proof of that predicate, with no field for fidelity to a text — does not yield the other.

These four theorems depend on no axioms.

### The frame splits them

The frame is the one in the dependency: rigid `Positive` (Scott's A4 absorbed, positivity not indexed by a world), hypotheses A1, A2, A3, and A5R, and `Universal` accessibility. Definitions and the incompatibility theorem are the dependency's, at commit `3953154d21ad52dd8b90022bf08a25aa78e32487`. This repository does not re-prove modal collapse.

The dependency's README attributes `ContingentR_incompatible_with_Universal_Scott` to the collapse discussed by Sobel and by Benzmüller et al., and calls the formalization there a rediscovery. This repository reuses the theorem and adds no priority claim. The result is about that rigid encoding. It is not a theorem about world-relative positivity.

- `practical_witness_compatible_with_universal_scott`. The dependency's one-world toy (`TriadToy`) supplies A1, A2, A3, and A5R. `PracticalOnly.scene` is that same universal relation. Practical determination holds and contingency fails. No axioms.
- `contingencyOnly_frame_is_universal`. The second scene really is universal, so the next theorem is not the exclusion of a weaker frame. No axioms.
- `contingency_witness_incompatible_with_universal_scott`. On `ContingencyOnly`, for every individual type, no `Positive` satisfies A1, A2, A3, and A5R together. Axioms: `propext`, `Classical.choice`, `Quot.sound`, inherited from the dependency's collapse proof.
- `practical_independent_of_universal_scott`. Beside one and the same universal Scott toy, `KantPracticalFreedom` holds for `TriadToy.canDetermine` and fails for `noDetermination`. The frame does not derive the practical rendering, and it does not refute it. No axioms.
- `universal_scott_refutes_every_contingent_proposition`. Under those hypotheses, every `ContingentR` fails. Same three axioms.
- `frame_splits_freedom_renderings`. The refutation for every model of the frame, conjoined with the independence of the practical rendering on the toy. Same three axioms, from the refutation conjunct. The independence conjunct is the axiom-free theorem above.

`cited_S5_scott_does_not_rule_out_ContingentR` restates the dependency's theorem that an S5 frame which is not universal, together with A1, A2, A3, and A5R, does not rule contingency out. `Universal` is load-bearing for the refutation. Axiom: `propext` only, matching that package's own table. This is not a new countermodel.

## Precedent

Russell's lecture [*Barbara in the Machine*](https://drewarrowood.github.io/russell-essays/barbara-in-the-machine/) is the published precedent, not a development this repository repeats. The lecture shows that Darapti and Felapton do not go through on the modern reading of the universal, and do go through once an existential-import hypothesis is added, and that the machine does not settle which reading of Aristotle was meant. The syllogistic is not re-implemented here.

## `#print axioms`

Lean 4.34.0 (`293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`), recorded 5 December 2026, after `lake build`. The commands are in `BurtonTranslationGap/AxiomsReport.lean`. The compiler's print, including its own line breaks, is [`AXIOMS.txt`](AXIOMS.txt). Regenerate with `scripts/print-axioms.sh`. CI diffs the file against a fresh run.

| Theorem | Axioms |
| --- | --- |
| `neither_entails_the_other` | none |
| `certificate_does_not_transfer` | none |
| `freedom_statement_diff` | none |
| `freedom_renderings_not_equivalent` | none |
| `freedom_neither_entails_the_other` | none |
| `freedom_certificate_does_not_transfer` | none |
| `freedomAsPractical_is_KantPracticalFreedom` | none |
| `freedomAsContingency_iff_ContingentAct` | none |
| `contingencyOnly_frame_is_universal` | none |
| `practical_witness_compatible_with_universal_scott` | none |
| `contingency_witness_incompatible_with_universal_scott` | `propext`, `Classical.choice`, `Quot.sound` |
| `practical_independent_of_universal_scott` | none |
| `universal_scott_refutes_every_contingent_proposition` | `propext`, `Classical.choice`, `Quot.sound` |
| `frame_splits_freedom_renderings` | `propext`, `Classical.choice`, `Quot.sound` |
| `cited_S5_scott_does_not_rule_out_ContingentR` | `propext` |

There is no `sorry` in the library.

## Build

[Lean 4](https://lean-lang.org/) 4.34.0, pinned in `lean-toolchain`, same release as the dependency. No Mathlib.

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
source "$HOME/.elan/env"
lake build
```

`GodFreedomImmortality` is required from <https://github.com/drewarrowood/god-freedom-immortality> at `3953154d21ad52dd8b90022bf08a25aa78e32487`. CI is [`.github/workflows/ci.yml`](.github/workflows/ci.yml).

## Layout

```
BurtonTranslationGap.lean                  library root
BurtonTranslationGap/Gap.lean              label, rendering, certificate, non-entailment
BurtonTranslationGap/Freedom.lean          the two renderings and the two scenes
BurtonTranslationGap/ScottFrame.lean       the frame splits the renderings
BurtonTranslationGap/AxiomsReport.lean     #print axioms
AXIOMS.txt                                 recorded output
```

## House index

Meant to be listed at <https://drewarrowood.github.io/house-lean-builds/> ([`drewarrowood/house-lean-builds`](https://github.com/drewarrowood/house-lean-builds)).

**Shows.** Two renderings of one labelled freedom claim are not equivalent, and a certificate of either does not yield the other. Under rigid-`Positive` Scott A1, A2, A3, and A5R with universal accessibility, from `god-freedom-immortality` at `3953154`, contingency is refuted and practical determination is neither refuted nor derived. The diff uses no axioms. The refutation uses `propext`, `Classical.choice`, and `Quot.sound`. The cited S5 fact, that contingency can survive without `Universal`, uses only `propext`.

**Does not show.** That either rendering matches an informal original. Lean checks steps, not definitions, premises, or data. A certificate of a formal statement is not a certificate that the formalization matches the informal original. It does not show that the practical rendering is a doctrine of Kant, or that the refutation of contingency is a refutation of Kant.

## Sources

- [`drewarrowood/god-freedom-immortality`](https://github.com/drewarrowood/god-freedom-immortality) at `3953154`, in particular `GodFreedomImmortality/Freedom.lean`, `Collapse.lean`, and `Triad.lean`. The Scott hypotheses, `ContingentR` / `ContingentAct`, `KantPracticalFreedom`, and `ContingentR_incompatible_with_Universal_Scott` are used from that package.
- Russell, [*Barbara in the Machine*](https://drewarrowood.github.io/russell-essays/barbara-in-the-machine/), in [*Lectures on Logic and Lean*](https://drewarrowood.github.io/russell-essays/). Precedent for a reading-dependent certificate (Darapti and Felapton need existential import). Not a dependency.
