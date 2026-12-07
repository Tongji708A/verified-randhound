# Verified RandHound Bias-Resistant Sharded Randomness Beacon in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-randhound/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-randhound/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Scalable Bias-Resistant Distributed Randomness* by Ewa Syta, Philipp Jovanovic, Eleftherios Kokoris-Kogias, Nicolas Gailly, Linus Gasser, Ismail Khoffi, Michael J. Fischer, and Bryan Ford (IEEE Symposium on Security and Privacy 2017, pp. 444–460 / [IACR ePrint 2016/1067](https://eprint.iacr.org/2016/1067)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **RandHound** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Unbiasable Honest-Contribution Mixing (`PVSSCommitDealRecover.lean`)**: Proves that for any `|Q| ≥ f + 1` committed deals with at most `f` corrupt dealers, `Q` contains an honest secret `s_h` and `s_h ↦ s_h + S_adv` is a bijection—making the sum uniform regardless of corrupt shares!
- **Quadratic-Factor Sharding Speedup (`ShardedCommitteeComplexity.lean`)**: Proves `(c * m ^ 3) < (c * m) ^ 3` (`c^2 > 1` for `c ≥ 2, m ≥ 1` — `100×` less work at `c = 10` shards!).
- **Pre-Decryption Transcript Lock (`TranscriptBindingNoLookahead.lean`)**: Proves that once the leader's CoSi-witnessed deal subset `Q` is committed, post-commit subset swapping `Q' ≠ Q` is rejected.
- **Last-Revealer Bias Attack vs. PVSS Public Recovery (`RandHoundSoundnessExtractor.lean`)**: Exhibits how an abortable commit-reveal XOR beacon gives the last revealer 2 distinct selectable outcomes (`x_honest` vs `x_honest + x_adv`), whereas PVSS threshold recovery reconstructs the unique committed `s_adv` even if the adversary refuses to open!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Threshold PVSS deal aggregation `B = ∑_{i ∈ Q} s_i` containing at least one uniform honest secret `s_{h*}` when `|Q| ≥ f + 1` | `honest_secret_bijection_prevents_bias`, `f_plus_one_deals_contain_honest_dealer`, `pvss_recovery_quorum_available`, `deal_sum_independent_of_summation_order`, `unique_reconstructed_secret_from_commitment` | [`PVSSCommitDealRecover.lean`](VerifiedRandHound/PVSSCommitDealRecover.lean) |
| RandHound's sharding of `N = c · m` trustees into `c` committees of size `m`, cutting `O(N^3)` unsharded PVSS work to `c · m^3 = m^2 · N` | `sharded_pvss_factor_c_squared`, `sharded_strictly_beats_unsharded`, `concrete_10_shards_100x_speedup`, `linear_in_N_for_fixed_shard_size`, `per_node_bandwidth_constant_in_c` | [`ShardedCommitteeComplexity.lean`](VerifiedRandHound/ShardedCommitteeComplexity.lean) |
| CoSi-signed transcript commitment fixing the qualified deal set `Q` BEFORE any decryption share is revealed | `post_commit_subset_swap_rejected`, `decrypt_before_commit_rejected`, `minimum_qualified_deals_enforced`, `transcript_hash_binds_session_nonce`, `cosi_witness_requires_honest_validators` | [`TranscriptBindingNoLookahead.lean`](VerifiedRandHound/TranscriptBindingNoLookahead.lean) |
| Naive commit-and-reveal last-actor abort bias (`adv` chooses between `R` and `R_fallback`) vs. PVSS inescapable reconstruction determinism | `naive_commit_reveal_last_actor_two_choices`, `pvss_public_recovery_eliminates_abort_choice`, `sub_threshold_deal_set_allows_100_percent_corrupt`, `parity_bias_witness_in_abortable_beacon` | [`RandHoundSoundnessExtractor.lean`](VerifiedRandHound/RandHoundSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Leader Selective Deal Subset Grinding If `Q` Is Chosen After Seeing Plaintext Secrets ([`RandHoundSoundnessExtractor.lean`](VerifiedRandHound/RandHoundSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: In RandHound, a client/leader proposes which subset `Q` (`|Q| ≥ f + 1`) of PVSS deals enters the final beacon; if dealers revealed decrypted secrets BEFORE the leader committed `Q` via CoSi, a malicious leader could pick among `binom(n, f+1)` subsets to bias the output!
   - **Our Solution**: We formalize why `Q` must be transcript-locked while secrets remain encrypted, and prove uniqueness of the recovered beacon whether corrupt dealers cooperate or stay silent.
2. **Sub-Threshold PVSS Recovery Failure WhenShard Size Drops Below `3f + 1` ([`PVSSCommitDealRecover.lean`](VerifiedRandHound/PVSSCommitDealRecover.lean))**:
   - **Open Problem During Verification**: Recovering an uncooperative dealer's PVSS secret requires `f + 1` honest share decryptions out of `m - f` online nodes.
   - **Our Solution**: We prove `m - f ≥ 2 * f + 1 ≥ f + 1` under `m = 3 * f + 1`!

## Scope

This repository mechanizes PVSS honest-deal bijection, `O(m^2 N)` vs. `O(N^3)` sharded PVSS complexity, transcript subset locking, and last-revealer bias elimination of RandHound.

## Axiom Audit

[`VerifiedRandHound/Audit/Axioms.lean`](VerifiedRandHound/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedRandHound/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_randhound,
  author       = {Xu, Hao},
  title        = {{Verified RandHound}: A {Lean~4} Formalization of Scrape-PVSS Bias-Free Beacon Reconstruction, Sharded Committee $\mathcal{O}(m^2 N)$ Scaling, Commit-Then-Reveal Transcript Binding, and Last-Revealer Defenses},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-randhound}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Scalable Bias-Resistant Distributed Randomness* by Ewa Syta, Philipp Jovanovic, Eleftherios Kokoris-Kogias, Nicolas Gailly, Linus Gasser, Ismail Khoffi, Michael J. Fischer, and Bryan Ford (IEEE Symposium on Security and Privacy 2017, pp. 444–460 / [IACR ePrint 2016/1067](https://eprint.iacr.org/2016/1067)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
