# Scherzer's (1936) Blur of Round Electron Lenses Has a Hard 3D Floor Set by Field Strength and Bore Size

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/JNSJJ.VMVGC  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25762807  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25762806

## Abstract

Scherzer (1936) proved that static round electron lenses without space charge blur: their coefficients $`C_s`$ and $`C_c`$ of spherical and chromatic aberration are positive. How small can they be when the field is limited? We prove five laws for static fields without charges or currents in an infinite cylinder of radius $R$, at whose wall the magnetic field is at most $`B_{\mathrm{sat}}`$ or the electric field at most $`E_{\mathrm{br}}`$. (1) For round magnetic lenses we give explicit relativistic lower bounds for $`C_s`$, for $`C_c`$ and for both together, also for specimens inside the field. The separate bounds grow with $R$ if the field vanishes at the specimen. Electrostatic lenses have a similar bound for $`C_c`$. (2) A straight column of magnetic multipoles that forms a stigmatic image has chromatic aberration in every direction, with an explicit lower bound for its $`2\times2`$ matrix. (3) Crossed electric and magnetic quadrupoles can remove it. At constant axial potential, with distance $L$ from object to image, this needs $`E_{\mathrm{br}}L^2/R\ge\pi^2(mc^2/e)\gamma^3\beta^2`$, and explicit fields do it with a peak wall field below $2.84$ times this bound when $L/R$ is large. (4) An octupole of length $`L_c`$ changes the isotropic spherical wave aberration of a beam that fits into it by at most $`\frac{3}{64}B_{\mathrm{sat}}RL_c/(h/2e)`$ wavelengths. (5) With real pupil functions and any defocus, the root-mean-square probe radius is at least $`c\,C_s^{1/4}\lambda^{3/4}`$ at wavelength $`\lambda`$, with the best constant $`c=0.3422692200\ldots`$ (computer-assisted proof, exact integer arithmetic). For uncorrected round magnetic lenses it is also at least $`\sqrt{\pi\hbar\sigma_\delta/(eB_{\mathrm{sat}})}`$, where $`\sigma_\delta`$ is the relative spread of the relativistic beam potential. At fixed $`\sigma_\delta`$ this bound is independent of the voltage, and no energy-independent static phase plate lowers it.

## Contents

- `paper/charged_particle_optics_five_laws_v1.pdf`: the paper (v1, 41 pages).
- `paper/charged_particle_optics_five_laws_v1.tex`: its LaTeX source.
- `paper/fig1_law1_clear_bore_pareto.pdf, paper/fig2_law2_law3_multipole_achromat.pdf, paper/fig3_law4_correctors_crossover.pdf, paper/fig4_law5_wave_resolution_benchmarks.pdf`: the figures.
- `lean/`: Lean 4 (`v4.37.1`) formalization (`RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, `scripts/check.sh`).
- `LICENSE`: copyright and licensing terms.
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_charged_particle_optics_five_laws/tree/main/lean

The `lean/` folder contains a Lean 4 (`v4.37.1`) formalization of 27 compared statements (`13` unconditional and `14` conditional, no custom axioms) from the five laws of version 1 of the paper, checked with Lean 4, `nanoda`, and `lake comparator` (`RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, and `scripts/check.sh`). This is a partial formalization: cited classical background results, one named external computer check (assumed and not proved in this repository), and several intermediate steps of this paper's own proof are supplied as explicit typed hypotheses rather than proved in this repository (summarized in [`lean/README.md`](https://github.com/david44hello/paper_charged_particle_optics_five_laws/blob/main/lean/README.md) and [`lean/WHAT_TO_READ.md`](https://github.com/david44hello/paper_charged_particle_optics_five_laws/blob/main/lean/WHAT_TO_READ.md); read each Lean declaration and its referenced definitions for every hypothesis).

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](https://github.com/david44hello/paper_charged_particle_optics_five_laws/blob/main/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_charged_particle_optics_five_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_charged_particle_optics_five_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 17:36:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982205** (`2026-12-29 19:19:59 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_charged_particle_optics_five_laws/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_charged_particle_optics_five_laws/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (25 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-30 00:14:40 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 00:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
