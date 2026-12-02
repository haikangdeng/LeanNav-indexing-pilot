# LeanNav live-indexing pilot

**Index `LeanNavCases.lean`.** It imports twelve accepted proofs: two [FATE-H](https://github.com/frenzymath/FATE-H) problems × two provers (Kimi K3 and Gemini 3.1 Pro) × three workflows. Each proof has its own module and fully qualified theorem name. Within each problem, the six theorem statements agree apart from that name. These are matched examples for inspecting different proof routes, not a performance sample.

## Build

From the directory containing `lakefile.toml`, with [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

`lean-toolchain` selects Lean **4.28.0-rc1**. `lakefile.toml` requires [Mathlib at the experiment commit](https://github.com/leanprover-community/mathlib4/tree/5352afccd6866369be9de43f5b7ec47203555f44), and `lake-manifest.json` locks the dependency tree. The cache command fetches prebuilt Mathlib artifacts; there is no dependency on the LeanNav search service or an API key.

## Start with the subgroup example

In **Problem 7**, Kimi's [automatic proof, line 21](LeanNavCases/FateH007/Kimi/Automatic.lean#L21) and Gemini's [interactive proof, line 28](LeanNavCases/FateH007/Gemini/Interactive.lean#L28) both invoke `Subgroup.normal_subgroupOf_iff` to use a normality hypothesis in a conjugation argument. The [automatic search log](metadata/FateH007-kimi-Automatic.json) first returned it as a **sibling**, in repair 1, query 2, rank 8. The [interactive log](metadata/FateH007-gemini-Interactive.json) records discovery through **dependency inspection**, returned in repair 1, query 5, rank 5. Compare with the [Kimi](LeanNavCases/FateH007/Kimi/CompilerOnly.lean) and [Gemini](LeanNavCases/FateH007/Gemini/CompilerOnly.lean) compiler-only proofs of the same statement. Problem 34 provides a different setting, a polynomial irreducibility and field-extension proof.

Neither compiler-only proof for Problem 7 references that lemma in its compiled body. That makes this a useful side-by-side example of the same goal proved through different library interfaces.

## Join the proof graph to the search history

- [cases.json](cases.json) maps each case to its Lean declaration, source file, and corresponding metadata. Compiler-only means **no external retrieval**; the prover can still use Mathlib.
- `metadata/*.json → search_rounds`: a round is indexed by the repair attempt it **precedes**. Each query has its ranked list of returned declarations. Interactive cases also record tool operations in execution order. These lists say what the prover was shown, not what it used.
- `compiled_proof.returned_and_referenced` gives the **intersection** of the search results and the external constants in the compiled proof body, following helpers generated in the same module but stopping at library declarations. It records the repair, query and return rank at every occurrence. The full list of body constants is available for the compiler-only controls as well.
- `graph_discovered_and_used` identifies graph-first declarations from the prior proof-use audit. Where available, source line numbers locate literal name mentions and historical step IDs refer to that audit, not to the live index. An empty line list does not rule out implicit use.
- `attempts` links the accepted source and earlier unsuccessful Lean drafts, in order. Attempt 0 is the initial proof. Unsuccessful drafts are plain text under `history/` and are deliberately excluded from the build. The records do not include private model reasoning.

**Question for the indexer:** Can an indexed proof expose individual proof steps, their source spans and referenced declaration names? We can then overlay the recorded retrieval events on the steps that used the results. The logs establish **when a declaration was returned** and the compiled proof establishes **where it appears**; neither on its own establishes that retrieval was necessary.
