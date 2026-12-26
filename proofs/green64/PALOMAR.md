# Palomar submission configuration

The selected project is `proofs/green64` in the proof collection. Palomar
supports a project below the repository root under
[policy section 6.1](https://github.com/PalomarRegistry/PalomarPolicy/blob/28bd48b9b71bbb2a82c718ce761d5a4220ef8e60/CONTRIBUTING.md#61-a-lean-project-below-the-repository-root).
The selected directory supplies its toolchain, Lake configuration and metadata;
the repository root supplies `LICENSE`. The other proof remains an independent
project. Palomar's source-format checks inspect all repository Lean files.

The submission selects a commit of `main` using these repository-relative paths:

| Field | Value |
| --- | --- |
| Repository | `inozemtsev/formal-math` |
| Selected project | `proofs/green64` |
| Comparator configuration | `proofs/green64/comparator.json` |
| Metadata | `proofs/green64/formalization.yaml` |
| Challenge module | `Challenge` |
| Solution module | `Solution` |
| Compared declaration | `Green64.green_64` |

The configuration prepares version 2 of
[PALOMAR-2026-11-13-000010](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-13-000010&version=1).
It selects the infinitude theorem as the single principal result;
`Green64.primes_unbounded` remains a supporting lemma in the proof.
The submission uses the same identifier through `existing_id`.

The full mechanical workflow selects the exact commit through `github.sha`.
A workflow run is a preflight check, not registration or editorial approval.

## Required toolchain

The authoritative minimum is recorded in
[PalomarSubmission/toolchains.json](https://github.com/PalomarRegistry/PalomarSubmission/blob/14aa8d6b3c2f14a8540605e37144560b9a00e7e7/toolchains.json):

```json
{"schema_version":2,"minimum":"v4.35.0-rc2"}
```

This requirement is more specific than the short submission guide. This
project uses Lean `4.35.0-rc2` and canonical Mathlib revision
`065356127b1dc0016f66b7283ce0ce2c4055aa55`; that revision's
[lean-toolchain](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/lean-toolchain)
specifies the same compiler. All nine Git packages are pinned by full commit
SHA in the manifest. Mathlib remains the sole direct Lake dependency.

## Statement separation and checks

`Challenge.lean` imports only Mathlib and declares `Green64.green_64`.
Its deliberate `sorry` is the statement hole. `Solution.lean` imports the
complete proof through `Green64`, independently of the Challenge.
The compared theorem has no extra hypotheses or substituted definitions.
The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

After downloading the Mathlib cache, run from this directory:

```sh
lake exe cache get
LEAN_NUM_THREADS=2 python3 scripts/verify.py
LEAN_NUM_THREADS=1 bash scripts/verify-comparator.sh
```

The local comparison uses the pinned compiler's `lake comparator`, Lean
kernel, NanoDa and con-ron, with bubblewrap enabled. Its temporary kernel
configuration is kept outside the submitted `comparator.json`. Both external
kernels must accept for this local command to succeed. The registry's runner
has additional protected-build and provenance checks; it also distinguishes
specified con-ron support/capacity declines from proof rejection. A local
command is not a Palomar verification or editorial-review result.

Current results and source-hash receipts are in [VERIFICATION.md](VERIFICATION.md).
The prose description, source relationships, AI contribution, scope and review
status are recorded in [formalization.yaml](formalization.yaml). The
[proof idea](docs/proof-idea.md), [full Markdown proof](docs/proof.md) and
[PDF article](paper/green64.pdf) are included, with [article sources](paper/README.md).

## Registry execution profile

At the verifier revision cited above, the default approved profile is
`palomar-namespace-16x32-v1`: a 16-CPU runner, with at least 28 GiB of
effective memory and 20 GiB of free workspace. The shared execution budget is
19,800 seconds (5 hours 30 minutes), within a 350-minute workflow job timeout.
The budget includes trusted setup and the subsequent verification phases.
These settings are published in the
[execution-profile catalogue](https://github.com/PalomarRegistry/PalomarSubmission/blob/14aa8d6b3c2f14a8540605e37144560b9a00e7e7/execution-profiles.json)
and the common
[verification profile](https://github.com/PalomarRegistry/PalomarSubmission/blob/14aa8d6b3c2f14a8540605e37144560b9a00e7e7/verification-profile.json).

An external caller of the reusable GitHub workflow must instead select
`execution_profile: palomar-standard-v1`, as specified in the
[workflow instructions](https://github.com/PalomarRegistry/PalomarSubmission/blob/14aa8d6b3c2f14a8540605e37144560b9a00e7e7/README.md#L117).
That profile uses GitHub-hosted Ubuntu, requires at least 14 GiB of effective
memory and 20 GiB of free workspace, and has the same time budget. The
Namespace runner labels belong to Palomar. The profile is a workflow input,
not a field in the submitted Comparator configuration.

After clearing reproducible build caches on 12 November 2026, the local
machine passes the `palomar-standard-v1` capacity check with more than 24 GiB
of free workspace. Cgroup delegation and the pinned bubblewrap 0.12.0
namespace test also pass after installation of the official path-specific
AppArmor profile; see [HOST_PREFLIGHT.json](HOST_PREFLIGHT.json). The Namespace
profile's CPU and memory requirements remain above this machine's capacity.

These setup checks do not establish that the complete protected workflow
fits the registry's resource budget. An incremental build time must not
be reported as a fresh submission's verification time.

## Full mechanical workflow

[palomar-preflight.yml](../../.github/workflows/palomar-preflight.yml) calls
the official reusable workflow in `mode: full`, with both its workflow and
pipeline revision pinned to `14aa8d6b3c2f14a8540605e37144560b9a00e7e7`.
It selects `palomar-standard-v1` and the project paths above. A successful
local source build or standalone Comparator run does not replace this check.
The first version passed the complete workflow in CI, the protected local
verifier and Palomar's own verification. [VERIFICATION.md](VERIFICATION.md)
links those successful runs and their original reports. The revised Challenge
and selection require a fresh full workflow. For submission, its passing report
must identify the exact selected revision, including any documentation changes.

## Third-party licence request

The qualification in [THIRD_PARTY.md](THIRD_PARTY.md) remains unresolved.
A licence clarification request was sent to the repository maintainer by
email on 12 November 2026; a reply and permission are pending. The root
Apache-2.0 licence does not supply missing third-party permission.

## The p − 1 entry

The same selected project carries a second, separate submission for the
`p - 1` variant. One Comparator configuration makes one entry
([policy section 2](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md#2-prepare-an-ordinary-submission)),
and the metadata path may point anywhere in the repository if its basename is
`formalization.yaml`
([section 6.2](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md#62-explicit-metadata-and-comparator-paths)).

| Field | Value |
| --- | --- |
| Repository | `inozemtsev/formal-math` |
| Selected project | `proofs/green64` |
| Comparator configuration | `proofs/green64/comparator-p-sub-one.json` |
| Metadata | `proofs/green64/Green64PSubOne/formalization.yaml` |
| Challenge module | `ChallengePSubOne` |
| Solution module | `SolutionPSubOne` |
| Compared declaration | `Green64.green_64.variants.p_sub_one` |

`ChallengePSubOne.lean` imports only Mathlib and states the formal-conjectures
proposition with a deliberate `sorry`. `SolutionPSubOne.lean` imports the
proof from `Green64PSubOne`, which imports the `Green64` library unchanged and
adds copies, with suffix `Four` or `_four`, of the declarations that depend on
the shift `u + 2`. None of these libraries is a default Lake target, so the
build and checks of the Green 64 entry are unchanged.

```sh
LEAN_NUM_THREADS=2 lake build Green64PSubOne ChallengePSubOne SolutionPSubOne
lake env lean scripts/PSubOneStatementTests.lean
lake env lean scripts/PSubOneAxiomAudit.lean
LEAN_NUM_THREADS=1 bash scripts/verify-comparator.sh comparator-p-sub-one.json
```

[palomar-preflight-p-sub-one.yml](../../.github/workflows/palomar-preflight-p-sub-one.yml)
runs the full mechanical workflow for this configuration on manual dispatch
and on pushes that change its files. Its pipeline revision is pinned to
`e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`, the PalomarSubmission main branch
on 26 December 2026; the Green 64 workflow keeps its own pin. The third-party qualification
above applies to this entry too: declarations from the `Chen` namespaces are
in the dependency closure of `Green64.green_64.variants.p_sub_one`.
