# Local verification of SharpIID.zolotarev

On 13 December 2026, Comparator accepted [the proof revision](https://github.com/rodziewiczk/zolotarev-palomar/tree/a6ee7097cb06b26bb57bab3e4fe3a3c64f72fcda) in **1 h 36 min 44 s**. It averaged 1.01 CPU cores. The independent con-ron kernel accepted all 64,123 declarations. NanoDa reached its 30-minute cap without a verdict. This was a local test. No registry submission was made.

| Stage | Result | hh:mm:ss | Mean cores | Peak GiB |
|---|---|---:|---:|---:|
| Project build | Passed | 00:24:13 | 7.32 | 12.64 |
| Challenge export | Passed | 00:00:12 | 0.97 | 0.51 |
| Solution export | Passed | 00:00:38 | 0.98 | 1.10 |
| Comparator including Lean replay | Passed | 01:36:44 | 1.01 | 4.73 |
| con-ron | Passed | 00:25:01 | 2.02 | 3.69 |
| NanoDa | Timeout | 00:30:01 | 4.04 | 6.25 |

The clean build and the independent checks overlapped with Comparator. Adding the rows would overstate elapsed wall time. The Comparator row includes setup and the final comparison. Its log ended with

```text
Lean default kernel accepts the solution
Your solution is okay!
```

## How to interpret the run

- The host ran Ubuntu 24.04 under WSL with 16 logical CPUs and about 23 GiB of RAM. Each measurement scope had a 19,500 MiB memory limit.
- Lean 4.35.0 built 910 project modules from a clean checkout with cached dependencies. Lake used eight threads and each Lean invocation used one. See [the build settings](../lakefile.toml).
- The export targets came from [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/e54accd4d2753bddebc7a485cad6f6ca73ec6df5). Comparator used both precomputed exports with [this configuration](../comparator.json). Lean reported only `propext`, `Classical.choice` and `Quot.sound` as dependencies on axioms.
- con-ron from Lean 4.37.0-rc2 ran with `--verified --jobs=2`. NanoDa from Lean 4.35.0 used four threads on the same solution export. The [registry procedure](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/README.md#L292-L314) treats this NanoDa timeout as advisory.
- The local orchestration script encountered a shell error after saving Comparator's exit code 0. The independent checks ran separately. Their saved results were matched to the solution export by SHA-256.
- [Machine-readable measurements](timings.json) give elapsed seconds, exit codes, export hashes and memory in bytes. CPU averages use time-weighted cgroup samples including sandboxed processes. Peak GiB is the largest sampled sum of anonymous and file-mapped memory. The separate `peak_cgroup` value includes cache. Sampling was approximately every 0.8 seconds.

For a fresh build and comparison, follow the [repository instructions](../README.md). The benchmark timed exports separately and passed their paths to Comparator with `--challenge-from-export` and `--solution-from-export`.
